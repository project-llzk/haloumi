use haloumi_synthesis::groups::GroupBounds;
use std::{collections::HashMap, convert::Infallible};

use super::placement::{Selection, check_rewrite, check_rewrite_slots};
use ff::Field;
use haloumi_core::expressions::{EvaluableExpr, ExprBuilder, ExpressionInfo};
use haloumi_ir::{Slot, meta::HasMeta as _, stmt::IRStmt};
use haloumi_synthesis::{SynthesizedCircuit, regions::TableData};

use crate::{
    expressions::{ScopedExpression, UnresolvedExpr},
    groups::{IRGroupGenError, prepend_comment},
    lookups::{
        callbacks::LookupCallbacks,
        table::{LookupTableGenerator, tables_for_lookup},
    },
    regions::row::Row,
    temps::{ExprOrTemp, Temp, Temps},
};

pub fn codegen_lookup_invocations<'sco, 'syn, 'ctx, 'cb, F, E>(
    syn: &'syn SynthesizedCircuit<F, E>,
    selected: &Selection<F>,
    bounds: GroupBounds<'_>,
    size: usize,
    scope_row: Row<'ctx, 'syn, F>,
    lookup_cb: &'cb dyn LookupCallbacks<F, E>,
    generate_debug_comments: bool,
) -> Result<Vec<IRStmt<UnresolvedExpr<'syn, 'sco, F, E>>>, IRGroupGenError>
where
    'syn: 'sco,
    'ctx: 'sco + 'syn,
    'cb: 'sco + 'syn,
    F: Field + Ord,
    E: Clone + ExpressionInfo + EvaluableExpr<F> + ExprBuilder<F> + std::fmt::Debug,
{
    let lookups = syn.lookups().iter().collect::<Vec<_>>();
    let tables_sto = lookups
        .iter()
        .map(|lookup| tables_for_lookup(syn, lookup, TableData::get_rows))
        .collect::<Vec<_>>();
    let tables = tables_sto
        .iter()
        .map(|t| -> &dyn LookupTableGenerator<F> { t })
        .collect::<Vec<_>>();
    let mut temps = Temps::new();
    let mut templates = HashMap::new();
    let mut statements = Vec::new();
    for (&row, active) in &selected.lookups {
        let ir = match templates.entry(active) {
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::hash_map::Entry::Vacant(e) => {
                let tuples = active.iter().map(|&i| lookups[i]).collect::<Vec<_>>();
                let relations = active.iter().map(|&i| tables[i]).collect::<Vec<_>>();
                e.insert(lookup_cb.on_lookups(&tuples, &relations, &mut temps)?)
            }
        };
        let rr = scope_row.at(row);
        let mut region_ir = ir.map_into(&mut |e| {
            e.map_into(|e| ScopedExpression::from_ref(e.as_ref(), rr).simplified())
        });
        region_ir.try_map_inplace(&mut |value| {
            if let ExprOrTemp::Expr(e) = value {
                check_rewrite(e.as_ref(), row, size, bounds, || {
                    format!("lookup tuples {active:?}")
                })?;
            }
            Ok::<_, IRGroupGenError>(())
        })?;
        check_rewrite_slots(&mut region_ir, bounds, || {
            format!("lookup tuples {active:?} at row {row}")
        })?;
        region_ir.meta_mut().at_row(row);

        // Cloned templates must use fresh temporaries on each row.
        if !statements.is_empty() {
            rebase_temps(&mut region_ir, &mut temps);
        }

        statements.push(prepend_comment(
            region_ir,
            || IRStmt::comment(format!("Lookups @ row {row}")),
            generate_debug_comments,
        ));
    }
    Ok(statements)
}

/// Renames all temporaries in call outputs and [`ExprOrTemp::Temp`] to a fresh new set.
///
/// It doesn't go inside `T` so it won't rename temporaries inside it.
fn rebase_temps<T: std::fmt::Debug>(stmt: &mut IRStmt<ExprOrTemp<T>>, temps: &mut Temps) {
    log::debug!("Rebasing lookup IR: {stmt:?}");
    let mut local_temps = HashMap::new();
    stmt.try_map_inplace(&mut |expr| -> Result<(), Infallible> {
        if let ExprOrTemp::Temp(temp) = expr {
            let new_temp = *local_temps
                .entry(*temp)
                .or_insert_with(|| temps.next().unwrap());
            log::debug!("Replacing temp {temp:?} in expr with {new_temp:?}");
            *temp = new_temp;
        }
        Ok(())
    })
    .unwrap();
    stmt.try_map_slot_inplace(&mut |slot| -> Result<(), Infallible> {
        if let Slot::Temp(temp) = slot {
            let new_temp = **local_temps
                .entry(Temp(*temp))
                .or_insert_with(|| temps.next().unwrap());
            log::debug!("Replacing temp {temp:?} in slot with {new_temp:?}");
            *temp = new_temp;
        }
        Ok(())
    })
    .unwrap();
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The callback's direct advice slot belongs to a sibling of the group lowering the lookup.
    #[test]
    fn checks_advice_slot_in_lookup_assume_deterministic() {
        use crate::{groups::test_support::*, lookups::callbacks::LookupResult};
        use halo2curves::bn256::Fr;
        use haloumi_core::synthesis::SynthesizerLike;
        use haloumi_mock_halo2::plonk::Expression;
        use haloumi_synthesis::{lookups::Lookup, synthesizer::Synthesizer};

        struct AssumeSiblingAdvice;
        impl LookupCallbacks<Fr, Expression<Fr>> for AssumeSiblingAdvice {
            fn on_lookup<'a>(
                &self,
                _: &'a Lookup<Expression<Fr>>,
                _: &dyn LookupTableGenerator<Fr>,
                _: &mut Temps,
            ) -> LookupResult<'a, Expression<Fr>> {
                Ok(IRStmt::assume_deterministic(Slot::advice_rel(1, 1, 0)))
            }
        }

        let circuit = synthesize!(
            |cs, c| {
                let table = cs.lookup_table_column();
                cs.lookup("left advice", |v| vec![(v.query_advice(c.left, 0), table)]);
            },
            |syn, c| {
                enter_group(syn, "left", 1, c.left);
                syn.exit_group(Interface::default());
                enter_group(syn, "right", 2, c.right);
                syn.exit_group(Interface::default());
            }
        );
        let groups = circuit.groups();
        let bounds = groups[0].bounds();
        let io = groups.groups_io();
        let size = circuit.minimum_domain_size();
        let row = Row::new(
            0,
            io.advice_io(bounds.id()),
            io.instance_io(bounds.id()),
            circuit.fixed_data(),
        )
        .with_layout(groups.selectors(), size)
        .for_group(bounds);
        let selected = Selection {
            lookups: [(1, vec![0])].into(),
            ..Default::default()
        };
        let error = codegen_lookup_invocations(
            &circuit,
            &selected,
            bounds,
            size,
            row,
            &AssumeSiblingAdvice,
            false,
        )
        .unwrap_err();
        assert!(matches!(error, IRGroupGenError::Placement(message)
            if message.contains("lookup tuples [0]") && message.contains("inaccessible advice cell (1, 1)")));
    }

    type S = IRStmt<ExprOrTemp<()>>;

    #[test]
    fn test_rebase_temps() {
        let mut temps = Temps::new();

        let mut input_stmt = S::call(
            "called module",
            [ExprOrTemp::Temp(temps.next().unwrap())],
            [temps.next().unwrap().into()],
        );
        let expected_stmt = S::call(
            "called module",
            [ExprOrTemp::Temp(Temp(2))],
            [Slot::Temp(3)],
        );

        rebase_temps(&mut input_stmt, &mut temps);
        assert_eq!(input_stmt, expected_stmt);
    }

    #[test]
    fn test_rebase_temps_2() {
        let mut temps = Temps::new();

        let base_input_stmt = S::call(
            "called module",
            [ExprOrTemp::Temp(temps.next().unwrap())],
            [temps.next().unwrap().into()],
        );
        let mut input_stmt = [base_input_stmt.clone(), base_input_stmt];
        let expected_stmt = [
            S::call(
                "called module",
                [ExprOrTemp::Temp(Temp(2))],
                [Slot::Temp(3)],
            ),
            S::call(
                "called module",
                [ExprOrTemp::Temp(Temp(4))],
                [Slot::Temp(5)],
            ),
        ];

        for stmt in &mut input_stmt {
            rebase_temps(stmt, &mut temps);
        }
        assert_eq!(input_stmt, expected_stmt);
    }

    #[test]
    fn test_rebase_temps_3() {
        let mut temps = Temps::new();

        let base_input_stmt = S::seq([
            S::comment("begin block"),
            S::call(
                "called module",
                [ExprOrTemp::Temp(temps.next().unwrap())],
                [temps.next().unwrap().into()],
            ),
            S::call(
                "second module",
                [ExprOrTemp::Temp(temps.next().unwrap())],
                [temps.next().unwrap().into()],
            ),
            S::comment("end block"),
        ]);
        let mut input_stmt = [
            base_input_stmt.clone(),
            base_input_stmt.clone(),
            base_input_stmt,
        ];
        let expected_stmt = S::seq([
            S::comment("begin block"),
            S::call(
                "called module",
                [ExprOrTemp::Temp(Temp(0))],
                [Slot::Temp(1)],
            ),
            S::call(
                "second module",
                [ExprOrTemp::Temp(Temp(2))],
                [Slot::Temp(3)],
            ),
            S::comment("end block"),
            S::comment("begin block"),
            S::call(
                "called module",
                [ExprOrTemp::Temp(Temp(4))],
                [Slot::Temp(6)],
            ),
            S::call(
                "second module",
                [ExprOrTemp::Temp(Temp(5))],
                [Slot::Temp(7)],
            ),
            S::comment("end block"),
            S::comment("begin block"),
            S::call(
                "called module",
                [ExprOrTemp::Temp(Temp(8))],
                [Slot::Temp(10)],
            ),
            S::call(
                "second module",
                [ExprOrTemp::Temp(Temp(9))],
                [Slot::Temp(11)],
            ),
            S::comment("end block"),
        ]);

        for (n, stmt) in input_stmt.iter_mut().enumerate() {
            if n > 0 {
                rebase_temps(stmt, &mut temps);
            }
        }
        let input_stmt = S::seq(input_stmt);
        assert_eq!(input_stmt, expected_stmt);
    }
}
