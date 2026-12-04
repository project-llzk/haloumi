//! Group-oriented scopes for gate rewriting.
use crate::{expressions::constant_folding::ConstantFolding, regions::row::Row};
use ff::Field;
use haloumi_core::expressions::{EvaluableExpr, ExprBuilder, ExpressionInfo};
use haloumi_synthesis::gates::Gate;

pub mod callbacks;
pub mod rewrite;

/// A gate's selected polynomial instances in one concrete group.
#[derive(Debug)]
pub struct GateScope<'syn, 'selection, F: Field, E> {
    gate: &'syn Gate<E>,
    group: &'syn str,
    selection: &'selection [(usize, usize)],
    scope: Row<'syn, 'syn, F>,
}
impl<F: Field, E> Copy for GateScope<'_, '_, F, E> {}
impl<F: Field, E> Clone for GateScope<'_, '_, F, E> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'syn, 'selection, F: Field, E> GateScope<'syn, 'selection, F, E> {
    pub(crate) fn new(
        gate: &'syn Gate<E>,
        group: &'syn str,
        selection: &'selection [(usize, usize)],
        scope: Row<'syn, 'syn, F>,
    ) -> Self {
        Self {
            gate,
            group,
            selection,
            scope,
        }
    }
    /// Name of the configured gate.
    pub fn gate_name(&self) -> &str {
        self.gate.name()
    }
    /// Name of the receiving group instance.
    pub fn group_name(&self) -> &str {
        self.group
    }
    /// Each selected polynomial index, absolute row, and configured expression.
    pub fn instances(&self) -> impl Iterator<Item = (usize, usize, &'syn E)> + '_ {
        self.selection
            .iter()
            .map(|&(i, row)| (i, row, &self.gate.polynomials()[i]))
    }
    /// Selected instances with globally resolved selectors and fixed values.
    pub fn folded_instances(&self) -> impl Iterator<Item = (usize, usize, E)> + '_
    where
        E: Clone + EvaluableExpr<F> + ExprBuilder<F> + ExpressionInfo,
    {
        self.instances().map(|(i, row, expr)| {
            (
                i,
                row,
                ConstantFolding::new(&self.scope.at(row)).constant_fold(expr),
            )
        })
    }
}
