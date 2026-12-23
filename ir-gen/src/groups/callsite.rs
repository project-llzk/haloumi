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
        let (_, row) = cell.absolute(|_| start);
        args.push(ExprOrTemp::Expr(ScopedExpression::new(
            cell.to_expr(),
            scope.at(row),
        )));
    }
    Ok(args)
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
    use crate::{IRGenParams, groups::test_support::*};
    use halo2curves::bn256::Fr;
    use haloumi_core::{synthesis::SynthesizerLike, table::Cell};
    use haloumi_synthesis::synthesizer::Synthesizer;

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
