//! Check which logical constraints placement assigns to each group before lowering.
//! Gate and polynomial indices follow declaration order, starting at zero. The row
//! in a selection is the absolute row where the gate is active. A rotated query
//! can read a cell on a different row. Lookup selections likewise record the
//! active row and the indices of the logical tuples declared in the batch.
use super::Selection;
use crate::{
    lookups::{
        callbacks::{DefaultLookupCallbacks, LookupCallbacks, LookupError, LookupResult},
        table::LookupTableGenerator,
    },
    temps::Temps,
};
use ff::Field;
use halo2curves::bn256::Fr;
use haloumi_core::{query::Fixed, synthesis::SynthesizerLike, table::Any};
use haloumi_mock_halo2::plonk::{Challenge, Column, Expression, Selector};
use haloumi_synthesis::eq_constraint::EqConstraint;
use haloumi_synthesis::{lookups::Lookup, synthesizer::Synthesizer};

use crate::groups::test_support::*;

fn selections<'a>(
    circuit: &'a Circuit,
    callbacks: &dyn LookupCallbacks<Fr, Expression<Fr>>,
) -> Vec<(&'a str, Selection<Fr>)> {
    let selected = super::distribute(circuit, callbacks).unwrap();
    assert_eq!(selected.len(), circuit.groups().len());
    circuit
        .groups()
        .iter()
        .map(|g| g.name())
        .zip(selected)
        .collect()
}

fn gate_at_row(gate: usize, anchor_row: usize, polynomials: &[usize]) -> Selection<Fr> {
    Selection {
        gates: [(
            gate,
            polynomials.iter().map(|&poly| (poly, anchor_row)).collect(),
        )]
        .into(),
        ..Default::default()
    }
}

fn lookup_tuples_at_row(row: usize, tuples: &[usize]) -> Selection<Fr> {
    Selection {
        lookups: [(row, tuples.to_vec())].into(),
        ..Default::default()
    }
}

fn assert_placement_error(
    circuit: &Circuit,
    callbacks: &dyn LookupCallbacks<Fr, Expression<Fr>>,
    expected: &str,
) {
    match super::distribute(circuit, callbacks) {
        Err(super::IRGroupGenError::Placement(message)) => {
            assert!(message.contains(expected), "{message}")
        }
        Err(other) => panic!("unexpected error: {other}"),
        Ok(_) => panic!("expected placement to fail with {expected}"),
    }
}

/// The split gate is active at row zero and reads three advice cells at row one.
/// Each group must receive exactly the polynomials whose cells it can see. Only
/// Main sees both endpoints of the copy between the left and right siblings.
#[test]
fn places_rotated_polynomials_and_sibling_copy_in_every_visible_group() {
    let circuit = synthesize!(
        |cs, c| {
            cs.create_gate("split", |v| {
                let s = v.query_selector(c.selector);
                [c.left, c.right, c.nested]
                    .map(|col| s.clone() * v.query_advice(col, 1))
                    .to_vec()
            });
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
            sibling_layout(syn, c);
            syn.copy(c.left, 1, c.right, 1);
        }
    );
    let split_gate = 0;
    let anchor_row = 0;
    let [left, right, nested] = [0, 1, 2]; // Polynomial order in the split gate.
    let sibling_copy = EqConstraint::AnyToAny(
        Column::new(0, Any::Advice),
        1,
        Column::new(1, Any::Advice),
        1,
    );
    assert_eq!(
        selections(&circuit, &DefaultLookupCallbacks),
        [
            ("left", gate_at_row(split_gate, anchor_row, &[left])),
            ("nested", gate_at_row(split_gate, anchor_row, &[nested])),
            (
                "right",
                gate_at_row(split_gate, anchor_row, &[right, nested])
            ),
            (
                "Main",
                Selection {
                    copies: vec![sibling_copy],
                    ..gate_at_row(split_gate, anchor_row, &[left, right])
                }
            ),
        ]
    );
}

/// A selector beyond the last advice assignment extends the child's region.
/// The gate on that unassigned advice cell belongs in the child alone.
#[test]
fn places_gate_in_child_when_selector_extends_region() {
    let circuit = synthesize!(
        |cs, c| {
            cs.create_gate("zero", |v| {
                vec![v.query_selector(c.selector) * v.query_advice(c.left, 0)]
            });
        },
        |syn, c| {
            syn.enter_group("child".into(), 1u64);
            syn.enter_region("region".into(), Some(0.into()), Some(0.into()));
            syn.on_advice_assigned(c.left, 0);
            syn.enable_selector(&c.selector, 2);
            syn.exit_region();
            syn.exit_group(Interface::default());
        }
    );
    let zero_gate = 0;
    let polynomial = 0;
    let selector_row = 2;
    assert_eq!(
        selections(&circuit, &DefaultLookupCallbacks),
        [
            ("child", gate_at_row(zero_gate, selector_row, &[polynomial])),
            ("Main", Selection::default()),
        ]
    );
}

/// The first sibling enables the gate on a row shared by both regions.
/// The second sibling assigns the queried cell there, so it alone gets the gate.
#[test]
fn places_gate_with_assigning_sibling_when_selector_extends_into_its_region() {
    let circuit = synthesize!(
        |cs, c| {
            cs.create_gate("zero", |v| {
                vec![v.query_selector(c.selector) * v.query_advice(c.left, 0)]
            });
        },
        |syn, c| {
            syn.enter_group("first".into(), 1u64);
            syn.enter_region("first region".into(), Some(0.into()), Some(0.into()));
            syn.on_advice_assigned(c.left, 0);
            syn.enable_selector(&c.selector, 2);
            syn.exit_region();
            syn.exit_group(Interface::default());

            syn.enter_group("second".into(), 2u64);
            syn.enter_region("second region".into(), Some(1.into()), Some(2.into()));
            syn.on_advice_assigned(c.left, 2);
            syn.exit_region();
            syn.exit_group(Interface::default());
        }
    );
    let selector_row = 2;
    let groups = circuit.groups();
    assert_eq!(groups[0].regions()[0].rows(), 0..3);
    assert_eq!(groups[1].regions()[0].rows(), 2..3);
    let zero_gate = 0;
    let polynomial = 0;
    assert_eq!(
        selections(&circuit, &DefaultLookupCallbacks),
        [
            ("first", Selection::default()),
            (
                "second",
                gate_at_row(zero_gate, selector_row, &[polynomial])
            ),
            ("Main", Selection::default()),
        ]
    );
}

/// The left and nested advice cells are separately visible, but their sum requires a group that sees both.
#[test]
fn rejects_gate_with_no_admissible_group() {
    let circuit = synthesize!(
        |cs, c| {
            cs.create_gate("split", |v| {
                vec![
                    v.query_selector(c.selector)
                        * (v.query_advice(c.left, 1) + v.query_advice(c.nested, 1)),
                ]
            });
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
            sibling_layout(syn, c);
        }
    );
    assert_placement_error(&circuit, &DefaultLookupCallbacks, "no admissible group");
}

/// A copy requires one group with access to both endpoints, even when each endpoint has an owner.
#[test]
fn rejects_copy_with_no_admissible_group() {
    let circuit = synthesize!(|_cs, _c| {}, |syn, c| {
        sibling_layout(syn, c);
        syn.copy(c.left, 1, c.nested, 1);
    });
    assert_placement_error(&circuit, &DefaultLookupCallbacks, "no admissible group");
}

/// An ungated advice query also applies beyond the recorded rows, so placement needs the domain size.
#[test]
fn ungated_polynomial_requires_domain_size() {
    let circuit = synthesize!(
        |cs, c| {
            cs.create_gate("always", |v| vec![v.query_advice(c.left, 1)]);
        },
        |_syn, _c| {}
    );
    assert_placement_error(&circuit, &DefaultLookupCallbacks, "domain size (k)");
}

/// A rotation of −1 at absolute row zero wraps to the final domain row, whose index depends on k.
#[test]
fn rotation_before_row_zero_requires_domain_size() {
    let circuit = synthesize!(
        |cs, c| {
            cs.create_gate("previous", |v| {
                vec![v.query_selector(c.selector) * v.query_advice(c.left, -1)]
            });
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
        }
    );
    assert_placement_error(&circuit, &DefaultLookupCallbacks, "domain size (k)");
}

/// The previous row wraps at row zero, but every possible target has fixed value one.
#[test]
fn folds_wrapped_fixed_query_with_assigned_prefix_and_uniform_fill() {
    let circuit = synthesize!(
        |cs, c| {
            let fixed = cs.fixed_column();
            cs.create_gate("previous fixed is one", |v| {
                vec![
                    v.query_selector(c.selector)
                        * (v.query_fixed(fixed, -1) - Expression::Constant(Fr::ONE)),
                ]
            });
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
            let fixed = Column::new(0, Fixed);
            syn.on_fixed_assigned(fixed, 0, Fr::ONE);
            syn.fill_from_row(fixed, 1, Fr::ONE);
        }
    );
    assert_eq!(
        selections(&circuit, &DefaultLookupCallbacks),
        [("Main", Selection::default())]
    );
}

/// At domain size four the rotation lands in the unassigned gap at row one.
/// For larger domains it lands in the blanket fill, so placement needs k.
#[test]
fn wrapped_fixed_query_with_a_gap_still_needs_domain_size() {
    let circuit = synthesize!(
        |cs, c| {
            let fixed = cs.fixed_column();
            cs.create_gate("previous fixed", |v| {
                vec![v.query_selector(c.selector) * v.query_fixed(fixed, -3)]
            });
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
            let fixed = Column::new(0, Fixed);
            syn.on_fixed_assigned(fixed, 0, Fr::ONE);
            syn.fill_from_row(fixed, 3, Fr::ONE);
        }
    );
    assert_placement_error(&circuit, &DefaultLookupCallbacks, "domain size (k)");
}

/// At the enabled row the gate folds to one, violating the requirement that a gate polynomial equal zero.
#[test]
fn rejects_nonzero_constant_gate() {
    let circuit = synthesize!(
        |cs, c| {
            cs.create_gate("nonzero", |v| {
                vec![v.query_selector(c.selector) * Expression::Constant(Fr::ONE)]
            });
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
        }
    );
    assert_placement_error(&circuit, &DefaultLookupCallbacks, "invalid constant gate");
}

/// Both copy endpoints are known during placement. Their unequal values must cause an error.
#[test]
fn rejects_copy_between_unequal_fixed_values() {
    let circuit = synthesize!(|_cs, _c| {}, |syn, _c| {
        let fixed = Column::new(0, Fixed);
        syn.on_fixed_assigned(fixed, 0, Fr::ONE);
        syn.on_fixed_assigned(fixed, 1, Fr::ZERO);
        syn.copy(fixed, 0, fixed, 1);
    });
    assert_placement_error(&circuit, &DefaultLookupCallbacks, "invalid constant copy");
}

/// An instance cell exposed as a child input makes its gate visible to the child and its caller only.
#[test]
fn places_instance_input_gate_in_callee_and_caller() {
    let circuit = synthesize!(
        instance_io = |c| InstanceIO::from_inputs(&[(c.instance, &[1])]),
        |cs, c| {
            cs.create_gate("instance", |v| {
                vec![v.query_selector(c.selector) * v.query_instance(c.instance, 1)]
            });
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
            let cell = enter_group(syn, "child", 1, c.left);
            let input = haloumi_core::table::Cell {
                column: c.instance.into(),
                ..cell
            };
            syn.exit_group(Interface {
                inputs: vec![input],
                ..Default::default()
            });
            enter_group(syn, "unrelated", 2, c.right);
            syn.exit_group(Interface::default());
        }
    );
    let instance_gate = 0;
    let instance_polynomial = 0;
    let anchor_row = 0;
    assert_eq!(
        selections(&circuit, &DefaultLookupCallbacks),
        [
            (
                "child",
                gate_at_row(instance_gate, anchor_row, &[instance_polynomial])
            ),
            ("unrelated", Selection::default()),
            (
                "Main",
                gate_at_row(instance_gate, anchor_row, &[instance_polynomial])
            ),
        ]
    );
}

/// A challenge has no cell dependencies but still has a symbolic value during placement.
#[test]
fn challenge_only_polynomial_is_not_a_constant() {
    let circuit = synthesize!(
        |cs, c| {
            cs.create_gate("challenge", |v| {
                vec![v.query_selector(c.selector) * Expression::Challenge(Challenge::new(0, 0))]
            });
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
        }
    );
    assert_placement_error(
        &circuit,
        &DefaultLookupCallbacks,
        "unresolved symbolic dependencies",
    );
}

/// Main owns the uncovered advice cell at row zero and sees both sibling outputs used by the copy at row one.
#[test]
fn root_owns_uncovered_advice_and_connects_sibling_outputs() {
    let circuit = synthesize!(
        |cs, c| {
            cs.create_gate("uncovered row zero", |v| {
                vec![v.query_selector(c.selector) * v.query_advice(c.left, 0)]
            });
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
            let left = enter_group(syn, "left", 1, c.left);
            syn.exit_group(Interface {
                outputs: vec![left],
                ..Default::default()
            });
            let right = enter_group(syn, "right", 2, c.right);
            syn.exit_group(Interface {
                outputs: vec![right],
                ..Default::default()
            });
            syn.copy(c.left, 1, c.right, 1);
        }
    );
    let sibling_copy = EqConstraint::AnyToAny(
        Column::new(0, Any::Advice),
        1,
        Column::new(1, Any::Advice),
        1,
    );
    let uncovered_gate = 0;
    let uncovered_polynomial = 0;
    let anchor_row = 0;
    assert_eq!(
        selections(&circuit, &DefaultLookupCallbacks),
        [
            ("left", Selection::default()),
            ("right", Selection::default()),
            (
                "Main",
                Selection {
                    copies: vec![sibling_copy],
                    ..gate_at_row(uncovered_gate, anchor_row, &[uncovered_polynomial])
                }
            ),
        ]
    );
}

/// Under the coverage rule, when no group sees all dependencies, placement must fail before emitting.
#[test]
fn rejects_dependencies_that_are_individually_visible_but_never_visible_together() {
    let circuit = synthesize!(|_cs, _c| {}, |syn, c| {
        sibling_layout(syn, c);
    });
    let groups = circuit.groups();
    let cells = [0, 2].map(|col| (Column::new(col, Any::Advice), 1));
    for cell in cells {
        assert!(groups.iter().any(|g| g.bounds().within_bounds(cell)));
    }
    let constraint = super::Folded::<Fr> {
        value: None,
        cells: cells.to_vec(),
    };
    let result = super::place(
        groups,
        &constraint,
        || "split polynomial".into(),
        |id| panic!("unexpected placement in group {id}"),
    );
    assert!(
        matches!(result, Err(super::IRGroupGenError::Placement(message)) if message.contains("split polynomial has no admissible group"))
    );
}

fn batch(cs: &mut CS, c: Columns, selector: Option<Selector>) {
    let table = cs.lookup_table_column();
    cs.batched_lookup("batch", selector, |v| {
        vec![(
            [c.left, c.right, c.nested]
                .map(|col| v.query_advice(col, 1))
                .to_vec(),
            table,
        )]
    });
}

struct EqualsOne;
impl LookupCallbacks<Fr, Expression<Fr>> for EqualsOne {
    fn on_lookup<'a>(
        &self,
        _: &'a Lookup<Expression<Fr>>,
        _: &dyn LookupTableGenerator<Fr>,
        _: &mut Temps,
    ) -> LookupResult<'a, Expression<Fr>> {
        panic!("placement must not lower a lookup")
    }
    fn constant_membership(
        &self,
        _: &Lookup<Expression<Fr>>,
        tuple: &[Fr],
        _: &[Fr],
    ) -> Result<Option<bool>, LookupError> {
        Ok(Some(tuple == [Fr::ONE]))
    }
}

/// Each tuple reads a different cell at row one. At the active row, each group must receive exactly its visible tuples.
#[test]
fn splits_batched_lookup_by_tuple_visibility() {
    let circuit = synthesize!(
        |cs, c| {
            batch(cs, c, Some(c.selector));
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
            sibling_layout(syn, c);
        }
    );
    let anchor_row = 0;
    let [left, right, nested] = [0, 1, 2]; // Tuple order in the batch.
    assert_eq!(
        selections(&circuit, &DefaultLookupCallbacks),
        [
            ("left", lookup_tuples_at_row(anchor_row, &[left])),
            ("nested", lookup_tuples_at_row(anchor_row, &[nested])),
            ("right", lookup_tuples_at_row(anchor_row, &[right, nested])),
            ("Main", lookup_tuples_at_row(anchor_row, &[left, right])),
        ]
    );
}

/// Assigning the lookup inputs is insufficient to activate the batch when its selector is disabled.
#[test]
fn disabled_lookup_is_absent() {
    let circuit = synthesize!(
        |cs, c| {
            batch(cs, c, Some(c.selector));
        },
        |syn, c| {
            syn.enter_region("lookup inputs".into(), None, Some(0.into()));
            for column in [c.left, c.right, c.nested] {
                syn.on_advice_assigned(column, 1);
            }
            syn.exit_region();
        }
    );
    assert_eq!(
        selections(&circuit, &DefaultLookupCallbacks),
        [("Main", Selection::default())]
    );
}

/// An always-active lookup reads advice beyond the recorded rows and requires the domain size.
#[test]
fn always_active_lookup_requires_domain_size() {
    let circuit = synthesize!(
        |cs, c| {
            batch(cs, c, None);
        },
        |_syn, _c| {}
    );
    assert_placement_error(&circuit, &DefaultLookupCallbacks, "domain size (k)");
}

/// The first tuple reads the left cell. Its callback also reads the nested cell, so no group can evaluate the full tuple.
#[test]
fn lookup_rewrite_dependency_must_be_visible_with_its_tuple() {
    struct ReadsNested;
    impl LookupCallbacks<Fr, Expression<Fr>> for ReadsNested {
        fn additional_dependencies(&self, lookup: &Lookup<Expression<Fr>>) -> Vec<Expression<Fr>> {
            if lookup.idx() == 0 {
                vec![Column::new(2, haloumi_core::query::Advice).query_cell(1)]
            } else {
                vec![]
            }
        }
        fn on_lookup<'a>(
            &self,
            _: &'a Lookup<Expression<Fr>>,
            _: &dyn LookupTableGenerator<Fr>,
            _: &mut Temps,
        ) -> LookupResult<'a, Expression<Fr>> {
            panic!("placement must reject the inaccessible dependency before rewriting")
        }
    }
    let circuit = synthesize!(
        |cs, c| {
            batch(cs, c, Some(c.selector));
        },
        |syn, c| {
            enable_at_zero(syn, c.selector);
            sibling_layout(syn, c);
        }
    );
    assert_placement_error(&circuit, &ReadsNested, "no admissible group");
}

fn constant_lookup() -> Circuit {
    synthesize!(
        |cs, _c| {
            let table = cs.lookup_table_column();
            cs.lookup("constant", |_| vec![(Expression::Constant(Fr::ONE), table)]);
        },
        |syn, _c| {
            syn.on_fixed_assigned(Column::new(0, Fixed), 0, Fr::ONE);
        }
    )
}

#[test]
fn accepts_constant_lookup_value_from_blanket_fill() {
    let circuit = synthesize!(
        |cs, c| {
            let table = cs.lookup_table_column();
            cs.lookup("blanket-filled lookup", |v| {
                vec![(
                    v.query_selector(c.selector) * v.query_advice(c.left, 0),
                    table,
                )]
            });
        },
        |syn, c| {
            syn.enter_region("lookup input".into(), None, Some(0.into()));
            syn.enable_selector(&c.selector, 0);
            syn.on_advice_assigned(c.left, 0);
            syn.exit_region();

            let table = Column::new(0, Fixed);
            syn.enter_region("lookup table".into(), None, Some(0.into()));
            syn.on_fixed_assigned(table, 0, Fr::ONE);
            syn.fill_from_row(table, 1, Fr::ZERO);
            syn.exit_region();
            syn.mark_region_as_table();
        }
    );

    // At inactive rows the lookup input folds to zero, which is present in the
    // table's blanket-filled suffix. Only the active row needs a lookup in IR.
    assert_eq!(
        selections(&circuit, &DefaultLookupCallbacks),
        [("Main", lookup_tuples_at_row(0, &[0]))]
    );
}

/// The membership callback verifies the constant tuple, leaving the group with an empty selection.
#[test]
fn discards_verified_constant_lookup() {
    assert_eq!(
        selections(&constant_lookup(), &EqualsOne),
        [("Main", Selection::default())]
    );
}

/// Without a membership decision or a concrete table, placement must report the constant tuple as unverifiable.
#[test]
fn rejects_unverifiable_constant_lookup() {
    assert_placement_error(
        &constant_lookup(),
        &DefaultLookupCallbacks,
        "cannot verify constant",
    );
}

/// The tuple is constant across rows, but its membership also depends on a fixed value that is nonzero at row zero.
#[test]
fn constant_lookup_membership_depends_on_the_fixed_value_at_each_row() {
    struct RequiresZero;
    impl LookupCallbacks<Fr, Expression<Fr>> for RequiresZero {
        fn additional_dependencies(&self, _: &Lookup<Expression<Fr>>) -> Vec<Expression<Fr>> {
            vec![Column::new(0, Fixed).query_cell(0)]
        }
        fn constant_membership(
            &self,
            _: &Lookup<Expression<Fr>>,
            _: &[Fr],
            extra: &[Fr],
        ) -> Result<Option<bool>, LookupError> {
            Ok(Some(extra == [Fr::ZERO]))
        }
        fn on_lookup<'a>(
            &self,
            _: &'a Lookup<Expression<Fr>>,
            _: &dyn LookupTableGenerator<Fr>,
            _: &mut Temps,
        ) -> LookupResult<'a, Expression<Fr>> {
            panic!("invalid constant lookup reached rewriting")
        }
    }
    assert_placement_error(&constant_lookup(), &RequiresZero, "invalid constant Lookup");
}
