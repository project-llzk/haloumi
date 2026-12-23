use super::{
    IRGroupGenError,
    placement::{Selection, check_rewrite, check_rewrite_slots},
    prepend_comment,
};
use crate::{
    expressions::ScopedExpression,
    gates::{
        GateScope,
        rewrite::{GateRewritePattern, RewritePatternSet},
    },
    regions::row::Row,
};
use ff::Field;
use haloumi_core::expressions::{EvaluableExpr, ExprBuilder, ExpressionInfo};
use haloumi_ir::{meta::HasMeta, stmt::IRStmt};
use haloumi_synthesis::SynthesizedCircuit;
use haloumi_synthesis::groups::GroupBounds;

pub(super) fn lower_gates<'syn, F, E>(
    syn: &'syn SynthesizedCircuit<F, E>,
    group_id: usize,
    selected: &Selection<F>,
    bounds: GroupBounds<'_>,
    size: usize,
    patterns: &RewritePatternSet<F, E>,
    scope_row: Row<'syn, 'syn, F>,
    comments: bool,
) -> Result<Vec<IRStmt<ScopedExpression<'syn, 'syn, F, E>>>, IRGroupGenError>
where
    F: Field,
    E: Clone + ExprBuilder<F> + EvaluableExpr<F> + ExpressionInfo,
{
    let group = &syn.groups()[group_id];
    selected
        .gates
        .iter()
        .map(|(&id, instances)| {
            let gate = &syn.gates()[id];
            let scope = GateScope::new(gate, group.name(), instances, scope_row);
            let stmt = patterns.match_and_rewrite(scope)?.ok_or_else(|| {
                IRGroupGenError::Placement(format!(
                    "unmatched gate '{}' in group {group_id}",
                    gate.name()
                ))
            })?;
            let rows: std::collections::BTreeSet<_> =
                instances.iter().map(|&(_, row)| row).collect();
            let mut stmt = stmt.try_map(&mut |(row, expr)| {
                if !rows.contains(&row) {
                    return Err(IRGroupGenError::Placement(format!(
                        "rewrite for '{}' returned unselected row {row}",
                        gate.name()
                    )));
                }
                let scope = scope_row.at(row);
                let expression = ScopedExpression::from_cow(expr, scope).simplified();
                check_rewrite(expression.as_ref(), row, size, bounds, || {
                    format!("gate '{}'", gate.name())
                })?;
                Ok(expression)
            })?;
            check_rewrite_slots(&mut stmt, bounds, || format!("gate '{}'", gate.name()))?;
            stmt.meta_mut().at_group_gate(gate.name());
            stmt.propagate_meta();
            Ok(prepend_comment(
                stmt,
                || {
                    IRStmt::comment(format!(
                        "gate '{}' in group '{}'",
                        gate.name(),
                        group.name()
                    ))
                },
                comments,
            ))
        })
        .collect()
}

#[cfg(test)]
mod tests;
