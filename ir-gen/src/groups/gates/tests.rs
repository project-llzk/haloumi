//! Exercise gate lowering with explicit selections, independently of placement.
use super::*;
use crate::{
    gates::{
        callbacks::DefaultGateCallbacks,
        rewrite::{MatchAndRewriteResult, RewriteOutput},
    },
    groups::test_support::*,
    patterns::load_patterns,
};
use halo2curves::bn256::Fr;
use haloumi_core::{felt::Felt, synthesis::SynthesizerLike};
use haloumi_ir::{Slot, expr::IRAexpr};
use haloumi_mock_halo2::plonk::{Column, Expression};
use haloumi_synthesis::synthesizer::Synthesizer;
use std::borrow::Cow;

fn lower_in_root(
    circuit: &Circuit,
    selected: &Selection<Fr>,
    patterns: &RewritePatternSet<Fr, Expression<Fr>>,
) -> Result<Vec<IRStmt<IRAexpr>>, IRGroupGenError> {
    let root = circuit.groups().last().unwrap().bounds();
    let io = circuit.groups().groups_io();
    let size = circuit.minimum_domain_size();
    let row = Row::new(
        0,
        io.advice_io(root.id()),
        io.instance_io(root.id()),
        circuit.fixed_data(),
    )
    .with_layout(circuit.groups().selectors(), size)
    .for_group(root);
    Ok(lower_gates(
        circuit,
        root.id(),
        selected,
        root,
        size,
        patterns,
        row,
        false,
    )?
    .into_iter()
    .map(|stmt| stmt.try_map(&mut IRAexpr::try_from).unwrap())
    .collect())
}

/// Only the selected polynomial at each anchor is emitted. Its rotation determines
/// the advice cell in the equality, while the metadata records the anchor itself.
#[test]
fn lowers_selected_polynomials_at_their_absolute_rows() {
    let circuit = synthesize!(
        |cs, cols| {
            cs.create_gate("unused", |v| vec![v.query_advice(cols.nested, 0)]);
            cs.create_gate("rotations", |v| {
                vec![v.query_advice(cols.left, 1), v.query_advice(cols.right, -1)]
            });
        },
        |syn, cols| {
            syn.enter_region("advice".into(), None, Some(4.into()));
            syn.on_advice_assigned(cols.left, 5);
            syn.on_advice_assigned(cols.right, 6);
            syn.on_advice_assigned(cols.right, 7);
            syn.exit_region();
        }
    );
    let rotations_gate = 1;
    let (next_left, previous_right) = (0, 1); // Polynomial indices in declaration order.
    let selected = Selection {
        gates: [(rotations_gate, vec![(next_left, 4), (previous_right, 7)])].into(),
        ..Default::default()
    };
    let actual = lower_in_root(&circuit, &selected, &load_patterns(&DefaultGateCallbacks)).unwrap();
    let expected_equality = |column, offset, anchor| {
        let mut stmt = IRStmt::eq(
            IRAexpr::slot(Slot::advice_rel(column, 4, offset)),
            IRAexpr::constant(Felt::new(Fr::ZERO)),
        );
        stmt.meta_mut().at_row(anchor);
        stmt.meta_mut().at_group_gate("rotations");
        stmt
    };
    let mut expected = IRStmt::seq([expected_equality(0, 1, 4), expected_equality(1, 2, 7)]);
    expected.meta_mut().at_group_gate("rotations");
    let [gate] = actual.as_slice() else {
        panic!("expected exactly the selected gate, got {actual:?}")
    };
    assert_eq!(gate, &expected);
    assert!(
        gate.exact_eq(&expected),
        "gate or row metadata differs: {gate:?}"
    );
}

struct TestRewrite(Option<RewriteOutput<'static, Expression<Fr>>>);
impl GateRewritePattern<Fr, Expression<Fr>> for TestRewrite {
    fn match_and_rewrite<'syn>(
        &self,
        _: GateScope<'syn, '_, Fr, Expression<Fr>>,
    ) -> MatchAndRewriteResult<'syn, Expression<Fr>> {
        Ok(self.0.clone())
    }
}

fn root_gate() -> Circuit {
    synthesize!(
        |cs, cols| {
            cs.create_gate("root gate", |v| vec![v.query_advice(cols.left, 0)]);
        },
        |syn, cols| {
            syn.enter_region("root cells".into(), None, Some(1.into()));
            syn.on_advice_assigned(cols.left, 1);
            syn.exit_region();
            enter_group(syn, "child", 1, cols.right);
            syn.exit_group(Interface::default());
        }
    )
}

fn root_gate_at_row_one() -> Selection<Fr> {
    Selection {
        gates: [(0, vec![(0, 1)])].into(),
        ..Default::default()
    }
}

/// A callback cannot move a selected equality to a different anchor.
#[test]
fn rejects_rewrite_at_unselected_row() {
    let zero = (2, Cow::Owned(Expression::Constant(Fr::ZERO)));
    let patterns = RewritePatternSet::new(TestRewrite(Some(IRStmt::eq(zero.clone(), zero))));
    let error = lower_in_root(&root_gate(), &root_gate_at_row_one(), &patterns).unwrap_err();
    assert!(
        matches!(error, IRGroupGenError::Placement(message) if message.contains("rewrite for 'root gate' returned unselected row 2"))
    );
}

/// Even on a selected row, the root cannot lower a rewrite that reads a child's private cell.
#[test]
fn rejects_rewrite_reading_private_child_advice() {
    let private = Column::new(1, haloumi_core::query::Advice).query_cell(0);
    let stmt = IRStmt::eq(
        (1, Cow::Owned(private)),
        (1, Cow::Owned(Expression::Constant(Fr::ZERO))),
    );
    let patterns = RewritePatternSet::new(TestRewrite(Some(stmt)));
    let error = lower_in_root(&root_gate(), &root_gate_at_row_one(), &patterns).unwrap_err();
    assert!(
        matches!(error, IRGroupGenError::Placement(message) if message.contains("gate 'root gate'") && message.contains("row 1") && message.contains("references inaccessible cell"))
    );
}

/// A selected gate must produce a statement or report that no rewrite matched.
#[test]
fn reports_unmatched_selected_gate() {
    let error = lower_in_root(
        &root_gate(),
        &root_gate_at_row_one(),
        &RewritePatternSet::new(TestRewrite(None)),
    )
    .unwrap_err();
    assert!(
        matches!(error, IRGroupGenError::Placement(message) if message.contains("unmatched gate 'root gate'"))
    );
}

/// A gate callback may assume determinism for root advice, but the child's cell is private.
#[test]
fn checks_advice_slot_in_gate_assume_deterministic() {
    let circuit = root_gate();
    let selected = root_gate_at_row_one();
    let rewrite =
        |slot| RewritePatternSet::new(TestRewrite(Some(IRStmt::assume_deterministic(slot))));
    let visible = Slot::advice_abs(0, 1);
    let statements = lower_in_root(&circuit, &selected, &rewrite(visible)).unwrap();
    assert_eq!(statements, [IRStmt::assume_deterministic(visible)]);

    let private = Slot::advice_abs(1, 1);
    let error = lower_in_root(&circuit, &selected, &rewrite(private)).unwrap_err();
    assert!(matches!(error, IRGroupGenError::Placement(message)
        if message.contains("gate 'root gate'") && message.contains("inaccessible advice cell (1, 1)")));
}
