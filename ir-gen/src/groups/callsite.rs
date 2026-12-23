//! Structs for handling calls between groups.

use crate::regions::row::Row;
use crate::{expressions::ScopedExpression, temps::ExprOrTemp};
use ff::Field;
use haloumi_core::expressions::ExprBuilder;
use haloumi_ir::groups::callsite::CallSite;

use haloumi_synthesis::groups::{Group, GroupCell};

#[derive(Debug, thiserror::Error)]
pub enum CallsiteGenError {
    #[error("Region with index {0} is not a known region")]
    UnknownRegion(usize),
    #[error("Region with index {0} does not have a start")]
    RegionWithoutStart(usize),
    #[error("Top level cannot be called by other group")]
    CalledTopLevelGroup,
}

fn cells_to_exprs<'e, 's, 'syn, 'cb, 'io, F, E>(
    cells: &[GroupCell],
    ctx: &super::GroupIRCtx<'cb, '_, 'syn, F, E>,
    scope: Row<'io, 'syn, F>,
) -> Result<Vec<ExprOrTemp<ScopedExpression<'e, 's, F, E>>>, CallsiteGenError>
where
    'syn: 's,
    'io: 's,
    F: Field,
    E: Clone + ExprBuilder<F>,
{
    let mut args = Vec::new();
    for cell in cells {
        let start = match cell.region_index() {
            Some(i) => ctx
                .regions_by_index()
                .get(&i)
                .ok_or(CallsiteGenError::UnknownRegion(*i))?
                .start()
                .ok_or(CallsiteGenError::RegionWithoutStart(*i))?,
            None => 0,
        };
        let (col, row) = cell.absolute(|_| start);
        args.push((
            !col.is_instance(),
            ExprOrTemp::Expr(ScopedExpression::new(cell.to_expr(), scope.at(row))),
        ));
    }
    // Callee signatures place instance slots before advice slots.
    args.sort_by_key(|(advice, _)| *advice);
    Ok(args.into_iter().map(|(_, expr)| expr).collect())
}

pub(super) fn new_callsite<'s, 'e, 'syn, 'ctx, F, E>(
    callee: &Group,
    callee_id: usize,
    ctx: &super::GroupIRCtx<'_, '_, 'syn, F, E>,
    call_no: usize,
    scope: Row<'ctx, 'syn, F>,
) -> Result<CallSite<ExprOrTemp<ScopedExpression<'e, 's, F, E>>>, CallsiteGenError>
where
    'syn: 's,
    'ctx: 's,
    F: Field,
    E: Clone + ExprBuilder<F>,
{
    let callee_key = callee.key().ok_or_else(
        || CallsiteGenError::CalledTopLevelGroup, //anyhow::anyhow!("Top level cannot be called by other group")
    )?;

    let inputs = cells_to_exprs(callee.inputs(), ctx, scope)?;
    let outputs = cells_to_exprs(callee.outputs(), ctx, scope)?;

    Ok(CallSite::new(
        call_no,
        callee.name().to_owned(),
        callee_key,
        callee_id,
        inputs,
        outputs,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        IRGenParams,
        groups::test_support::*,
        resolvers::{QueryResolver, ResolvedQuery},
    };
    use halo2curves::bn256::Fr;
    use haloumi_core::{synthesis::SynthesizerLike, table::Cell};
    use haloumi_ir::{Slot, expr::IRAexpr};
    use haloumi_mock_halo2::plonk::Expression;
    use haloumi_synthesis::synthesizer::Synthesizer;

    /// Every slot the child resolves for an interface cell must bind that same cell
    /// in the parent, regardless of the ordering convention used by the two sides.
    #[test]
    fn interleaved_callsite_bindings_match_child_slots() {
        let circuit = synthesize!(
            instance_io = |c| InstanceIO::new(&[(c.instance, &[5, 7])], &[(c.instance, &[4, 6])]),
            |_cs, _cols| {},
            |syn, cols| {
                syn.enter_group("parent".into(), 1u64);
                syn.enter_group("child".into(), 2u64);
                syn.enter_region("child cells".into(), Some(0.into()), Some(4.into()));
                for row in 4..8 {
                    syn.on_advice_assigned(cols.left, row);
                }
                syn.exit_region();
                let cell = |column, row_offset| Cell {
                    column,
                    region_index: 0.into(),
                    row_offset,
                };
                let advice = |offset| cell(cols.left.into(), offset);
                let instance = |offset| cell(cols.instance.into(), offset);
                syn.exit_group(Interface {
                    inputs: vec![advice(3), instance(3), advice(1), instance(1)],
                    outputs: vec![advice(2), instance(2), advice(0), instance(0)],
                });
                syn.exit_group(Interface {
                    inputs: vec![instance(1), instance(3)],
                    outputs: vec![instance(0), instance(2)],
                });
            }
        );

        let ctx = crate::ctx::GroupIRCtx::new(&circuit, IRGenParams::new());
        let parent = circuit
            .groups()
            .iter()
            .find(|g| g.name() == "parent")
            .unwrap();
        let (child_id, child) = parent.children(circuit.groups())[0];
        let io = circuit.groups().groups_io();
        let parent_id = parent.bounds().id();
        let scope = Row::new(
            0,
            io.advice_io(parent_id),
            io.instance_io(parent_id),
            circuit.fixed_data(),
        )
        .for_group(parent.bounds());
        let call = new_callsite(child, child_id, &ctx, 0, scope)
            .unwrap()
            .try_map(&mut IRAexpr::try_from)
            .unwrap();

        let child_scope = Row::new(
            0,
            io.advice_io(child_id),
            io.instance_io(child_id),
            circuit.fixed_data(),
        )
        .for_group(child.bounds());
        let region_starts = circuit.groups().region_starts();
        for (cells, bindings, slots) in [
            (
                child.inputs(),
                call.inputs(),
                Slot::args(child.inputs().len()),
            ),
            (
                child.outputs(),
                call.outputs(),
                Slot::outputs(child.outputs().len()),
            ),
        ] {
            assert_eq!(bindings.len(), cells.len());
            for cell in cells {
                let (column, row) = cell.absolute(|region| region_starts[&region]);
                let expr: Expression<Fr> = cell.to_expr();
                let child_row = child_scope.at(row);
                let resolved = match &expr {
                    Expression::Advice(q) => child_row.resolve_advice_query(q),
                    Expression::Instance(q) => child_row.resolve_instance_query(q),
                    _ => panic!("unexpected interface expression {expr:?}"),
                }
                .unwrap();
                let ResolvedQuery::IO(slot) = resolved else {
                    panic!("expected a child IO slot");
                };
                let position = slots
                    .iter()
                    .position(|s| *s == slot)
                    .expect("slot in child's signature");
                let expected =
                    IRAexpr::try_from(ScopedExpression::new(expr, scope.at(row))).unwrap();
                assert_eq!(
                    bindings[position], expected,
                    "child slot {slot:?} for {column:?} at absolute row {row}"
                );
            }
        }
    }

    /// A child's instance input must resolve in its caller even if the child declares it.
    #[test]
    fn rejects_child_instance_input_missing_from_caller_io() {
        let circuit = synthesize!(|_cs, _cols| {}, |syn, cols| {
            let cell = enter_group(syn, "child", 0, cols.left);
            syn.exit_group(Interface {
                inputs: vec![Cell {
                    column: cols.instance.into(),
                    ..cell
                }],
                ..Default::default()
            });
        });
        let mut generator = crate::IRGenerationUser::new();
        let ir = generator.generate_ir(&circuit, IRGenParams::new()).unwrap();
        let error = ir.resolve().unwrap_err().to_string();
        assert!(
            error.contains("cell (0, 1)") && error.contains("fallback value was required"),
            "{error}"
        );
    }
}
