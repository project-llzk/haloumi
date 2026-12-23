//! Instantiate globally, then distribute logical instances to their visible groups.
use super::IRGroupGenError;
use crate::{
    expressions::constant_folding::ConstantFolding,
    lookups::{
        callbacks::LookupCallbacks,
        table::{LookupTableGenerator, tables_for_lookup},
    },
    regions::row::Row,
};
use ff::{Field, PrimeField};
use haloumi_core::{
    expressions::{EvalExpression, EvaluableExpr, ExprBuilder, ExpressionInfo, ExpressionTypes},
    info_traits::QueryInfo,
    lookups::LookupActivation,
    table::{Any, Column},
};
use haloumi_ir::{Slot, stmt::IRStmt};
use haloumi_synthesis::groups::{Group, GroupBounds};

use haloumi_synthesis::{
    SynthesizedCircuit,
    eq_constraint::EqConstraint,
    io::{AdviceIO, InstanceIO},
    regions::TableData,
};
use std::collections::BTreeMap;

type Cell = (Column<Any>, usize);
trait ConstraintDependencies {
    fn dependencies(&self) -> impl Iterator<Item = Cell>;
    fn is_visible_in(&self, bounds: GroupBounds<'_>) -> bool {
        self.dependencies().all(|c| bounds.within_bounds(c))
    }
}

#[derive(Default)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) struct Selection<F: Field> {
    pub gates: BTreeMap<usize, Vec<(usize, usize)>>, // polynomial index, absolute row
    pub copies: Vec<EqConstraint<F>>,
    pub lookups: BTreeMap<usize, Vec<usize>>, // row to logical tuple indices
}

impl<F: Field> ConstraintDependencies for EqConstraint<F> {
    fn dependencies(&self) -> impl Iterator<Item = Cell> {
        let endpoints = match *self {
            Self::AnyToAny(a, i, b, j) => Some([(a, i), (b, j)]),
            Self::FixedToConst(..) => None,
        };
        endpoints
            .into_iter()
            .flatten()
            .filter(|(col, _)| !matches!(col.column_type(), Any::Fixed))
    }
}

/// A folded polynomial or tuple, with its remaining absolute cell references.
struct Folded<T> {
    value: Option<T>,
    cells: Vec<Cell>,
}
impl<T> ConstraintDependencies for Folded<T> {
    fn dependencies(&self) -> impl Iterator<Item = Cell> {
        self.cells.iter().copied()
    }
}

struct CellsAt {
    row: usize,
    minimum_domain: usize,
}
impl CellsAt {
    fn cell(&self, kind: Any, query: &impl QueryInfo) -> Result<Vec<Cell>, String> {
        let row = crate::regions::row::rotated_row(self.row, query.rotation(), self.minimum_domain)
            .map_err(|e| e.to_string())?;
        Ok(vec![(Column::new(query.column_index(), kind), row)])
    }
}
impl<F, E: ExpressionTypes> EvalExpression<F, E> for CellsAt {
    type Output = Result<Vec<Cell>, String>;
    fn constant(&self, _: &F) -> Self::Output {
        Ok(vec![])
    }
    fn selector(&self, _: &E::Selector) -> Self::Output {
        Err("unresolved selector".into())
    }
    fn fixed(&self, q: &E::FixedQuery) -> Self::Output {
        self.cell(Any::Fixed, q)?;
        Err("unresolved fixed query".into())
    }
    fn advice(&self, q: &E::AdviceQuery) -> Self::Output {
        self.cell(Any::Advice, q)
    }
    fn instance(&self, q: &E::InstanceQuery) -> Self::Output {
        self.cell(Any::Instance, q)
    }
    fn challenge(&self, _: &E::Challenge) -> Self::Output {
        Ok(vec![])
    }
    fn negated(&self, x: Self::Output) -> Self::Output {
        x
    }
    fn sum(&self, x: Self::Output, y: Self::Output) -> Self::Output {
        let mut x = x?;
        x.extend(y?);
        Ok(x)
    }
    fn product(&self, x: Self::Output, y: Self::Output) -> Self::Output {
        <Self as EvalExpression<F, E>>::sum(self, x, y)
    }
    fn scaled(&self, x: Self::Output, _: &F) -> Self::Output {
        x
    }
}

pub(crate) fn check_rewrite<F: Field, E: EvaluableExpr<F>>(
    expr: &E,
    row: usize,
    size: usize,
    bounds: GroupBounds<'_>,
    source: impl Fn() -> String,
) -> Result<(), IRGroupGenError> {
    let context = || format!("{} rewrite in group {} at row {row}", source(), bounds.id());
    let cells = expr
        .evaluate(&CellsAt {
            row,
            minimum_domain: size,
        })
        .map_err(|e| IRGroupGenError::Placement(format!("{}: {e}", context())))?;
    if let Some(cell) = cells.iter().find(|&&cell| !bounds.within_bounds(cell)) {
        return Err(IRGroupGenError::Placement(format!(
            "{} references inaccessible cell {cell:?}",
            context()
        )));
    }
    Ok(())
}

/// Check advice operands stored directly in the statement, outside its expressions.
pub(super) fn check_rewrite_slots<T>(
    stmt: &mut IRStmt<T>,
    bounds: GroupBounds<'_>,
    source: impl Fn() -> String,
) -> Result<(), IRGroupGenError> {
    stmt.try_map_slot_inplace(&mut |slot| {
        if let Slot::Advice(cell) = slot {
            let (col, row) = (cell.col(), cell.row());
            if !bounds.within_bounds((Column::new(col, Any::Advice), row)) {
                return Err(IRGroupGenError::Placement(format!(
                    "{} rewrite in group {} references inaccessible advice cell ({col}, {row})",
                    source(),
                    bounds.id()
                )));
            }
        }
        Ok(())
    })
}

pub(crate) fn distribute<F, E>(
    syn: &SynthesizedCircuit<F, E>,
    cb: &dyn LookupCallbacks<F, E>,
) -> Result<Vec<Selection<F>>, IRGroupGenError>
where
    F: PrimeField + Ord,
    E: Clone + EvaluableExpr<F> + ExpressionInfo + ExprBuilder<F> + std::fmt::Debug,
{
    let groups = syn.groups();
    let mut selected: Vec<Selection<F>> = (0..groups.len()).map(|_| Selection::default()).collect();
    select_copies(syn, &mut selected)?;
    let advice = AdviceIO::empty();
    let instance = InstanceIO::empty();
    let rows = Row::new(0, &advice, &instance, syn.fixed_data());
    let fold = |expr: &E, row| {
        // The unobserved suffix includes anchors arbitrarily close to wraparound.
        // Only current-row or row-independent fixed values are known throughout it.
        let limit = if row == syn.recorded_rows_end() {
            0
        } else {
            syn.minimum_domain_size()
        };
        let scope = rows.at(row).with_layout(groups.selectors(), limit);
        match expr.evaluate(&ConstantFolding::new(&scope)) {
            Ok(value) => Ok(Folded {
                value: Some(value),
                cells: Vec::new(),
            }),
            Err(expr) => Ok(Folded {
                value: None,
                cells: expr.evaluate(&CellsAt {
                    row,
                    minimum_domain: limit,
                })?,
            }),
        }
    };
    select_gates(syn, &mut selected, &fold)?;
    select_lookups(syn, &mut selected, &fold, cb)?;
    Ok(selected)
}

fn select_copies<F: Field, E>(
    syn: &SynthesizedCircuit<F, E>,
    selected: &mut [Selection<F>],
) -> Result<(), IRGroupGenError> {
    for copy in syn.constraints().edges() {
        if copy.dependencies().next().is_none() {
            let fixed = |col: usize, row| syn.fixed_data().resolve_fixed(col, row);
            let valid = match copy {
                EqConstraint::AnyToAny(a, i, b, j) => fixed(a.index(), i) == fixed(b.index(), j),
                EqConstraint::FixedToConst(c, r, v) => fixed(c.index(), r) == v,
            };
            if !valid {
                return Err(IRGroupGenError::Placement(format!(
                    "invalid constant copy {copy:?}"
                )));
            }
        } else {
            place(
                syn.groups(),
                &copy,
                || format!("copy {copy:?}"),
                |id| selected[id].copies.push(copy),
            )?;
        }
    }
    Ok(())
}

fn select_gates<F, E>(
    syn: &SynthesizedCircuit<F, E>,
    selected: &mut [Selection<F>],
    fold: &impl Fn(&E, usize) -> Result<Folded<F>, String>,
) -> Result<(), IRGroupGenError>
where
    F: Field,
    E: EvaluableExpr<F>,
{
    let groups = syn.groups();
    let tail = syn.recorded_rows_end();
    for (gate_id, gate) in syn.gates().iter().enumerate() {
        for (poly, expr) in gate.polynomials().iter().enumerate() {
            let factors = crate::patterns::find_selector_factors(expr);
            let rows: Box<dyn Iterator<Item = usize>> = if factors.is_empty() {
                Box::new(std::iter::once(tail).chain(0..tail))
            } else {
                Box::new(
                    groups
                        .selectors()
                        .iter()
                        .filter(|(_, s)| factors.iter().all(|i| s.contains(i)))
                        .map(|(&r, _)| r),
                )
            };
            for row in rows {
                let name = || format!("gate '{}' polynomial {poly} at row {row}", gate.name());
                let folded = fold(expr, row)
                    .map_err(|e| IRGroupGenError::Placement(format!("{}: {e}", name())))?;
                if let Some(value) = folded.value {
                    if value != F::ZERO {
                        return Err(IRGroupGenError::Placement(format!(
                            "invalid constant {}: {value:?}",
                            name()
                        )));
                    }
                    continue;
                }
                if row == tail {
                    return Err(IRGroupGenError::Placement(format!(
                        "{} requires the circuit domain size (k)",
                        name()
                    )));
                }
                if folded.cells.is_empty() {
                    return Err(IRGroupGenError::Placement(format!(
                        "{} has unresolved symbolic dependencies",
                        name()
                    )));
                }
                place(groups, &folded, name, |id| {
                    selected[id]
                        .gates
                        .entry(gate_id)
                        .or_default()
                        .push((poly, row))
                })?;
            }
        }
    }
    Ok(())
}

fn select_lookups<F, E>(
    syn: &SynthesizedCircuit<F, E>,
    selected: &mut [Selection<F>],
    fold: &impl Fn(&E, usize) -> Result<Folded<F>, String>,
    cb: &dyn LookupCallbacks<F, E>,
) -> Result<(), IRGroupGenError>
where
    F: Field + Ord,
    E: ExpressionInfo + EvaluableExpr<F>,
{
    let groups = syn.groups();
    let tail = syn.recorded_rows_end();
    for lookup in syn.lookups() {
        let table = tables_for_lookup(
            syn,
            lookup,
            TableData::get_rows_including_blanket_fill_starts,
        );
        let extra = cb.additional_dependencies(lookup);
        let mut valid_constants = std::collections::BTreeSet::new();
        let mut factors = lookup
            .inputs()
            .iter()
            .chain(&extra)
            .map(crate::patterns::find_selector_factors);
        let mut common = factors.next().unwrap_or_default();
        for set in factors {
            common.intersect_with(&set);
        }
        let rows: Box<dyn Iterator<Item = usize>> = match lookup.activation() {
            LookupActivation::Selector(id) => Box::new(
                groups
                    .selectors()
                    .iter()
                    .filter(move |(_, s)| s.contains(id))
                    .map(|(&row, _)| row),
            ),
            _ if !common.is_empty() => Box::new(
                std::iter::once(tail).chain(
                    groups
                        .selectors()
                        .iter()
                        .filter(|(_, s)| common.iter().all(|i| s.contains(i)))
                        .map(|(&row, _)| row),
                ),
            ),
            _ => Box::new(std::iter::once(tail).chain(0..tail)),
        };
        for row in rows {
            let name = || format!("{lookup} at row {row}");
            let mut tuple = Folded {
                value: Some(Vec::new()),
                cells: Vec::new(),
            };
            for expr in lookup.inputs().iter().chain(&extra) {
                let folded = fold(expr, row)
                    .map_err(|e| IRGroupGenError::Placement(format!("{}: {e}", name())))?;
                tuple.cells.extend(folded.cells);
                match (folded.value, tuple.value.as_mut()) {
                    (None, _) => tuple.value = None,
                    (Some(value), Some(values)) => values.push(value),
                    _ => {}
                }
            }
            if let Some(tuple) = tuple.value {
                if valid_constants.contains(&tuple) {
                    continue;
                }
                validate_constant_tuple(lookup, row, &tuple, &table, cb)?;
                valid_constants.insert(tuple);
                continue;
            }
            if row == tail {
                return Err(IRGroupGenError::Placement(format!(
                    "{} requires the circuit domain size (k)",
                    name()
                )));
            }
            if tuple.cells.is_empty() {
                return Err(IRGroupGenError::Placement(format!(
                    "{} has unresolved symbolic dependencies",
                    name()
                )));
            }
            place(groups, &tuple, name, |id| {
                selected[id]
                    .lookups
                    .entry(row)
                    .or_default()
                    .push(lookup.idx())
            })?;
        }
    }
    Ok(())
}

fn validate_constant_tuple<F: Field, E: ExpressionInfo>(
    lookup: &haloumi_synthesis::lookups::Lookup<E>,
    row: usize,
    values: &[F],
    table: &dyn LookupTableGenerator<F>,
    cb: &dyn LookupCallbacks<F, E>,
) -> Result<(), IRGroupGenError> {
    let name = || format!("{lookup} at row {row}");
    let (tuple, additional) = values.split_at(lookup.inputs().len());
    let member = match cb.constant_membership(lookup, tuple, additional)? {
        Some(valid) => valid,
        None => {
            let queries = lookup.table_queries().map_err(|e| {
                IRGroupGenError::Placement(format!("cannot verify constant {}: {e}", name()))
            })?;
            if queries.is_empty() || queries.iter().any(|q| q.rotation() != 0) {
                return Err(IRGroupGenError::Placement(format!(
                    "cannot verify empty or rotated table membership for {}",
                    name()
                )));
            }
            table
                .table()
                .map_err(|e| {
                    IRGroupGenError::Placement(format!("cannot verify constant {}: {e}", name()))
                })?
                .iter()
                .any(|r| {
                    queries.len() == tuple.len()
                        && queries.iter().zip(tuple).all(|(q, v)| r[*q] == *v)
                })
        }
    };
    if !member {
        return Err(IRGroupGenError::Placement(format!(
            "invalid constant {}: {tuple:?}",
            name()
        )));
    }
    Ok(())
}

fn place(
    groups: &[Group],
    constraint: &impl ConstraintDependencies,
    name: impl FnOnce() -> String,
    mut emit: impl FnMut(usize),
) -> Result<(), IRGroupGenError> {
    let mut placed = false;
    for (id, group) in groups.iter().enumerate() {
        if constraint.is_visible_in(group.bounds()) {
            emit(id);
            placed = true;
        }
    }
    if !placed {
        return Err(IRGroupGenError::Placement(format!(
            "{} has no admissible group among 0..{} for cells {:?}",
            name(),
            groups.len(),
            constraint.dependencies().collect::<Vec<_>>()
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
