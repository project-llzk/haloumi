use super::{GroupVisitor, IRGroup, callsite::CallSite};
use crate::{
    CmpOp, Slot,
    expr::{IRAexpr, IRAexprImpl, IRBexpr},
    stmt::{IRStmt, IRStmtVisitor},
};
use std::collections::HashMap;

impl IRGroup<IRAexpr> {
    /// Numbers advice cells by first occurrence across the entire group body.
    /// Equal entries denote references to the same absolute cell within this group.
    pub fn advice_alias_pattern(&self) -> Vec<usize> {
        let mut aliases = AdviceAliases::default();
        self.visit(&mut aliases);
        aliases.pattern
    }
}

#[derive(Default)]
struct AdviceAliases {
    cells: HashMap<(usize, usize), usize>,
    pattern: Vec<usize>,
}

impl AdviceAliases {
    fn slot(&mut self, slot: Slot) {
        if let Slot::Advice(cell) = slot {
            let next = self.cells.len();
            let id = self.cells.entry((cell.col(), cell.row())).or_insert(next);
            self.pattern.push(*id);
        }
    }

    fn expr(&mut self, expr: &IRAexpr) {
        match &expr.0 {
            IRAexprImpl::Constant(_) => {}
            IRAexprImpl::IO(slot) => self.slot(*slot),
            IRAexprImpl::Negated(inner) => self.expr(inner),
            IRAexprImpl::Sum(lhs, rhs) | IRAexprImpl::Product(lhs, rhs) => {
                self.expr(lhs);
                self.expr(rhs);
            }
        }
    }

    fn condition(&mut self, condition: &IRBexpr<IRAexpr>) {
        condition.visit_operands(&mut |expr| self.expr(expr));
    }
}

impl GroupVisitor<IRAexpr> for AdviceAliases {
    fn on_callsite(&mut self, call: &CallSite<IRAexpr>) {
        for expr in call.inputs().iter().chain(call.outputs()) {
            self.expr(expr);
        }
    }
}

impl IRStmtVisitor<IRAexpr> for AdviceAliases {
    fn on_call(&mut self, _: &str, inputs: &[IRAexpr], outputs: &[Slot]) {
        for input in inputs {
            self.expr(input);
        }
        for output in outputs {
            self.slot(*output);
        }
    }

    fn on_constraint(&mut self, _: CmpOp, lhs: &IRAexpr, rhs: &IRAexpr) {
        self.expr(lhs);
        self.expr(rhs);
    }

    fn on_assume_deterministic(&mut self, slot: Slot) {
        self.slot(slot);
    }

    fn on_assert(&mut self, cond: &IRBexpr<IRAexpr>) {
        self.condition(cond);
    }

    fn on_post_cond(&mut self, cond: &IRBexpr<IRAexpr>) {
        self.condition(cond);
    }

    fn on_cond_block(&mut self, cond: &IRBexpr<IRAexpr>, body: &IRStmt<IRAexpr>) {
        self.condition(cond);
        body.visit(self);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A cell returned by a child is also used in a gate and in a direct slot operand.
    #[test]
    fn tracks_aliases_between_callsites_and_statements() {
        let input = Slot::advice_rel(0, 3, 0);
        let output = Slot::advice_rel(0, 7, 0);
        let call = CallSite::new(
            0,
            "child".into(),
            1,
            0,
            vec![IRAexpr::slot(input)],
            vec![IRAexpr::slot(output)],
        );
        let group = IRGroup::new("parent".into(), 1)
            .with_callsites([call])
            .with_gates([IRStmt::assert(IRBexpr::det(
                IRAexpr::slot(Slot::advice_abs(0, 7)) + IRAexpr::slot(input),
            ))])
            .with_lookups([IRStmt::assume_deterministic(output)]);
        assert_eq!(group.advice_alias_pattern(), [0, 1, 1, 0, 1]);
    }
}
