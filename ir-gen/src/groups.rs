//! Structs for handling the IR of groups of regions inside the circuit.

use ff::{Field, PrimeField};
use haloumi_core::expressions::{EvaluableExpr, ExprBuilder, ExpressionInfo};
use haloumi_ir::{groups::IRGroup, stmt::IRStmt};
use haloumi_synthesis::{
    groups::Group,
    io::{AdviceIO, InstanceIO},
    regions::RegionData,
};

use crate::{
    ctx::GroupIRCtx,
    error::Error,
    expressions::{ExpressionError, ExpressionInRow, ScopedExpression},
    gates::rewrite::RewriteError,
    groups::{
        callsite::{CallsiteGenError, new_callsite},
        constraints::{inter_region_constraints, search_double_annotated},
        gates::lower_gates,
        lookups::codegen_lookup_invocations,
    },
    lookups::{callbacks::LookupError, table::TableGenError},
    temps::ExprOrTemp,
};

pub mod callsite;
mod constraints;
mod gates;
mod lookups;
pub(crate) mod placement;
#[cfg(test)]
mod test_support;

pub type UnresolvedIRGroup<'syn, 'sco, F, E> =
    IRGroup<ExprOrTemp<ScopedExpression<'syn, 'sco, F, E>>>;

#[derive(Debug, thiserror::Error)]
pub(crate) enum IRGroupGenError {
    #[error(transparent)]
    Callsite(#[from] CallsiteGenError),
    #[error("{0}")]
    Placement(String),
    #[error(transparent)]
    TableGen(#[from] TableGenError),
    #[error("failed to generate ir for gate: {0}")]
    Rewrite(RewriteError),
    #[error("failed to generate ir for lookup: {0}")]
    Lookup(LookupError),
}

impl From<IRGroupGenError> for Error {
    fn from(value: IRGroupGenError) -> Self {
        Error::new(value)
    }
}

impl From<LookupError> for IRGroupGenError {
    fn from(value: LookupError) -> Self {
        Self::Lookup(value)
    }
}

impl From<RewriteError> for IRGroupGenError {
    fn from(value: RewriteError) -> Self {
        Self::Rewrite(value)
    }
}

pub(super) fn new_group<'cb, 'syn, 'ctx, 'sco, F, E>(
    group: &'syn Group,
    id: usize,
    ctx: &GroupIRCtx<'cb, '_, 'syn, F, E>,
    selected: &placement::Selection<F>,
    size: usize,
    advice_io: &'ctx AdviceIO,
    instance_io: &'ctx InstanceIO,
) -> Result<UnresolvedIRGroup<'syn, 'sco, F, E>, IRGroupGenError>
where
    F: Ord,
    E: ExprBuilder<F> + ExpressionInfo + EvaluableExpr<F>,
    'cb: 'sco + 'syn,
    'syn: 'sco,
    'ctx: 'sco + 'syn,
    F: PrimeField,
    E: Clone + std::fmt::Debug,
{
    let bounds = group.bounds();
    let row = crate::regions::row::Row::new(0, advice_io, instance_io, ctx.syn().fixed_data())
        .with_layout(ctx.syn().groups().selectors(), size)
        .for_group(bounds);
    log::debug!("Lowering call-sites for group {:?}", group.name());
    let callsites = {
        group
            .children(ctx.groups())
            .into_iter()
            .enumerate()
            .map(|(call_no, (callee_id, callee))| {
                new_callsite(callee, callee_id, ctx, call_no, row)
            })
            .collect::<Result<Vec<_>, _>>()?
    };

    log::debug!("Lowering gates for group {:?}", group.name());
    let gates = IRStmt::seq(
        lower_gates(
            ctx.syn(),
            id,
            selected,
            bounds,
            size,
            ctx.patterns(),
            row,
            ctx.generate_debug_comments(),
        )?
        .into_iter()
        .map(|stmt| stmt.map(&mut ExprOrTemp::Expr)),
    );

    log::debug!(
        "Lowering inter region equality constraints for group {:?}",
        group.name()
    );

    let mut eq_constraints = inter_region_constraints(selected.copies.iter().copied(), row);
    let extra_eq_constraints = search_double_annotated(group, row, ctx.regions_by_index());
    eq_constraints.extend(extra_eq_constraints);
    let eq_constraints = IRStmt::seq(
        eq_constraints
            .into_iter()
            .map(|stmt| stmt.map(&mut ExprOrTemp::Expr)),
    );

    log::debug!("Lowering lookups for group {:?}", group.name());
    let lookups = IRStmt::seq(codegen_lookup_invocations(
        ctx.syn(),
        selected,
        bounds,
        size,
        row,
        ctx.lookup_cb(),
        ctx.generate_debug_comments(),
    )?);

    Ok(IRGroup::new(group.name().to_owned(), id)
        .with_input_count(instance_io.inputs().len() + advice_io.inputs().len())
        .with_output_count(instance_io.outputs().len() + advice_io.outputs().len())
        .with_key(group.key())
        .with_callsites(callsites)
        .with_gates(gates)
        .with_copy_constraints(eq_constraints)
        .with_lookups(lookups)
        .do_debug_comments(ctx.generate_debug_comments()))
}

/// Injects IR into the group scoped by the region.
pub(super) fn inject_ir<'cb, 'syn, 'ctx, 'sco, F, E>(
    group: &mut UnresolvedIRGroup<'syn, 'sco, F, E>,
    region: RegionData<'syn>,
    ir: IRStmt<ExpressionInRow<'syn, E, F>>,
    scope: crate::regions::row::Row<'ctx, 'syn, F>,
) -> Result<(), ExpressionError>
where
    'cb: 'sco + 'syn,
    'syn: 'sco,
    'ctx: 'sco + 'syn,
    F: Field,
    E: Clone + std::fmt::Debug,
{
    group.inject(ir.try_map(&mut |expr| {
        expr.scoped_in_region_row(region, scope)
            .map(ExprOrTemp::Expr)
    })?);
    Ok(())
}

/// If the given statement is not empty prepends a comment
/// with contextual information.
#[inline]
pub fn prepend_comment<E>(
    stmt: IRStmt<E>,
    comment: impl FnOnce() -> IRStmt<E>,
    generate_debug_comments: bool,
) -> IRStmt<E> {
    if stmt.is_empty() || !generate_debug_comments {
        return stmt;
    }
    [comment(), stmt].into_iter().collect()
}
