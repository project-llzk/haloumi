use ff::{Field, PrimeField};
use haloumi_core::{
    constraints::CopyConstraint,
    expressions::ExprBuilder,
    table::{Rotation, RotationExt as _},
};
use haloumi_ir::{Felt, meta::HasMeta as _, stmt::IRStmt};
use haloumi_synthesis::{eq_constraint::EqConstraint, groups::Group};

use crate::{
    expressions::ScopedExpression,
    regions::{RegionByIndex, row::Row},
    utils,
};

/// Generates constraint expressions for the equality constraints.
///
/// This function accepts an iterator of equality constraints to facilitate
/// filtering the equality constraints of a group from the global equality constraints graph.
pub fn inter_region_constraints<'e, 's, F, E>(
    constraints: impl IntoIterator<Item = EqConstraint<F>>,
    scope: Row<'s, 's, F>,
) -> Vec<IRStmt<ScopedExpression<'e, 's, F, E>>>
where
    F: PrimeField,
    E: Clone + ExprBuilder<F>,
{
    constraints
        .into_iter()
        .map(|constraint| match constraint {
            EqConstraint::AnyToAny(from, from_row, to, to_row) => {
                let lhs =
                    ScopedExpression::new(from.query_cell(Rotation::cur()), scope.at(from_row));
                let rhs = ScopedExpression::new(to.query_cell(Rotation::cur()), scope.at(to_row));
                let mut stmt = IRStmt::eq(lhs, rhs);
                stmt.meta_mut()
                    .at_copy_constraint(CopyConstraint::Cells(from, from_row, to, to_row));
                stmt
            }
            EqConstraint::FixedToConst(column, row, f) => {
                let lhs = ScopedExpression::new(column.query_cell(Rotation::cur()), scope.at(row));
                let rhs = ScopedExpression::new(E::constant(f), scope.at(row));
                let mut stmt = IRStmt::eq(lhs, rhs);
                stmt.meta_mut().at_copy_constraint(CopyConstraint::Fixed(
                    column,
                    row,
                    Felt::new(f),
                ));
                stmt
            }
        })
        .collect()
}

/// Searches for cells that are annotated as both inputs and outputs and generates constraints that
/// connects the input variable with the output variable.
///
/// Returns a list of statements with the constraints.
pub fn search_double_annotated<'e, 'io, 'syn, 'sco, F, E>(
    group: &Group,
    scope: Row<'io, 'syn, F>,
    regions_by_index: &RegionByIndex<'syn>,
) -> Vec<IRStmt<ScopedExpression<'e, 'sco, F, E>>>
where
    'syn: 'sco,
    'io: 'sco + 'syn,
    F: Field,
    E: Clone + ExprBuilder<F>,
{
    utils::product(group.inputs(), group.outputs())
        .filter_map(|(i, o)| {
            if i != o {
                return None;
            }

            let (_, row) = i.absolute(|idx| regions_by_index[&idx].start().unwrap_or_default());
            let lhs = ScopedExpression::new(i.to_expr(), scope.at(row).prioritize_inputs());
            let rhs = ScopedExpression::new(o.to_expr(), scope.at(row).prioritize_outputs());
            Some(IRStmt::eq(lhs, rhs))
        })
        .collect()
}
