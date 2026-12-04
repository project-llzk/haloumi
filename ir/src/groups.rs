//! IR for representing groups.

use crate::{
    diagnostics::{SimpleDiagnostic, Validation},
    groups::callsite::CallSite,
    printer::IRPrintable,
    stmt::{IRStmt, IRStmtVisitor},
    traits::{Canonicalize, ConstantFolding, Validatable},
};
use eqv::{EqvRelation, equiv};
use haloumi_core::eqv::SymbolicEqv;
use haloumi_lowering::{
    Lowering,
    lowerable::{LowerableExpr, LowerableStmt},
};
use std::fmt::Write;
use thiserror::Error;

#[cfg(any(test, feature = "arbitrary"))]
use quickcheck::Arbitrary;

/// Uniquely identifies groups that represent the same semantics.
pub type GroupKey = u64;

mod advice;
pub mod callsite;

/// A structure-aware visitor for a group's executable contents.
///
/// Group roots are visited in lowering order.  The default implementations
/// walk statement roots, while leaving callsites available to clients that
/// care about group-to-group calls.
pub(crate) trait GroupVisitor<E>: IRStmtVisitor<E> {
    fn on_callsite(&mut self, _callsite: &CallSite<E>) {}

    fn on_gates(&mut self, gates: &IRStmt<E>) {
        gates.visit(self);
    }

    fn on_copy_constraints(&mut self, constraints: &IRStmt<E>) {
        constraints.visit(self);
    }

    fn on_lookups(&mut self, lookups: &IRStmt<E>) {
        lookups.visit(self);
    }

    fn on_injected(&mut self, injected: &IRStmt<E>) {
        injected.visit(self);
    }
}

/// Body of a group.
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct IRGroup<E> {
    name: String,
    /// Position in this group's namespace.
    ///
    /// Main groups and prelude groups have separate namespaces.
    id: usize,
    input_count: usize,
    output_count: usize,
    key: Option<GroupKey>,
    gates: IRStmt<E>,
    eq_constraints: IRStmt<E>,
    callsites: Vec<CallSite<E>>,
    lookups: IRStmt<E>,
    injected: Vec<IRStmt<E>>,
    generate_debug_comments: bool,
}

#[cfg(any(test, feature = "arbitrary"))]
impl<E: Arbitrary> Arbitrary for IRGroup<E> {
    fn arbitrary(g: &mut quickcheck::Gen) -> Self {
        let mut group = Self::new(String::arbitrary(g), usize::arbitrary(g))
            .with_input_count(usize::arbitrary(g))
            .with_output_count(usize::arbitrary(g))
            .with_key(Option::<GroupKey>::arbitrary(g))
            .with_gates(IRStmt::arbitrary(g))
            .with_copy_constraints(IRStmt::arbitrary(g))
            .with_callsites(Vec::<CallSite<E>>::arbitrary(g))
            .with_lookups(IRStmt::arbitrary(g))
            .do_debug_comments(bool::arbitrary(g));
        group.inject(IRStmt::arbitrary(g));
        group
    }
}

impl<E> IRGroup<E> {
    /// Creates a new empty group.
    pub fn new(name: String, id: usize) -> Self {
        Self {
            name,
            id,
            input_count: Default::default(),
            output_count: Default::default(),
            key: Default::default(),
            gates: Default::default(),
            eq_constraints: Default::default(),
            callsites: Default::default(),
            lookups: Default::default(),
            injected: Default::default(),
            generate_debug_comments: Default::default(),
        }
    }

    /// Updates the input count of the group.
    pub fn with_input_count(mut self, input_count: usize) -> Self {
        self.input_count = input_count;
        self
    }

    /// Updates the output count of the group.
    pub fn with_output_count(mut self, output_count: usize) -> Self {
        self.output_count = output_count;
        self
    }

    /// Updates the group key.
    pub fn with_key(mut self, key: Option<GroupKey>) -> Self {
        self.key = key;
        self
    }

    /// Removes the group key.
    pub fn no_key(mut self) -> Self {
        self.key = None;
        self
    }

    /// Updates the IR of the PLONK gates.
    pub fn with_gates(mut self, gates: impl IntoIterator<Item = IRStmt<E>>) -> Self {
        self.gates = IRStmt::from_iter(gates);
        self
    }

    /// Updates the IR of the copy constraints.
    pub fn with_copy_constraints(
        mut self,
        constraints: impl IntoIterator<Item = IRStmt<E>>,
    ) -> Self {
        self.eq_constraints = IRStmt::from_iter(constraints);
        self
    }

    /// Adds a callsite to the group.
    pub fn with_callsites(mut self, callsites: impl IntoIterator<Item = CallSite<E>>) -> Self {
        self.callsites = Vec::from_iter(callsites);
        self
    }

    /// Updates the IR of the lookups.
    pub fn with_lookups(mut self, lookups: impl IntoIterator<Item = IRStmt<E>>) -> Self {
        self.lookups = IRStmt::from_iter(lookups);
        self
    }

    /// Injects IR into the body of the group.
    pub fn inject(&mut self, ir: IRStmt<E>) {
        self.injected.push(ir);
    }

    /// Returns the number of statements injected into this group.
    pub fn injected_count(&self) -> usize {
        self.injected.len()
    }

    /// Sets the flag that control the generation of debug comments.
    pub fn do_debug_comments(mut self, do_it: bool) -> Self {
        self.generate_debug_comments = do_it;
        self
    }

    /// Returns true if the group is the top-level.
    pub fn is_main(&self) -> bool {
        self.key.is_none()
    }

    /// Returns the name of the group.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns a mutable reference to the group's name.
    pub fn name_mut(&mut self) -> &mut String {
        &mut self.name
    }

    /// Returns this group's position in its namespace.
    pub fn id(&self) -> usize {
        self.id
    }

    /// Sets this group's position in its namespace.
    pub fn set_id(&mut self, id: usize) {
        self.id = id;
    }

    /// Returns the number of inputs.
    pub fn input_count(&self) -> usize {
        self.input_count
    }

    /// Returns the number of outputs.
    pub fn output_count(&self) -> usize {
        self.output_count
    }

    /// Returns the key of the group.
    pub fn key(&self) -> Option<GroupKey> {
        self.key
    }

    /// Returns a referece to the callsites.
    pub fn callsites(&self) -> &[CallSite<E>] {
        &self.callsites
    }

    /// Returns a list with the callee's names.
    pub fn callees(&self) -> Vec<String>
    where
        crate::expr::IRBexpr<E>: ConstantFolding<T = bool>,
    {
        struct Callees(Vec<String>);

        impl<E> IRStmtVisitor<E> for Callees
        where
            crate::expr::IRBexpr<E>: ConstantFolding<T = bool>,
        {
            fn on_call(&mut self, callee: &str, _: &[E], _: &[haloumi_core::slot::Slot]) {
                self.0.push(callee.to_owned());
            }

            fn on_cond_block(&mut self, cond: &crate::expr::IRBexpr<E>, body: &IRStmt<E>) {
                match cond.const_value() {
                    Some(false) => (),
                    _ => body.visit(self),
                }
            }
        }

        impl<E> GroupVisitor<E> for Callees
        where
            crate::expr::IRBexpr<E>: ConstantFolding<T = bool>,
        {
            fn on_callsite(&mut self, callsite: &CallSite<E>) {
                self.0.push(callsite.name().to_owned());
            }
        }

        let mut visitor = Callees(Vec::new());
        self.visit(&mut visitor);
        visitor.0
    }

    /// Returns a mutable referece to the callsites.
    pub fn callsites_mut(&mut self) -> &mut Vec<CallSite<E>> {
        &mut self.callsites
    }

    /// Returns an iterator with all the [`IRStmt`] in the group.
    pub fn statements(&self) -> impl Iterator<Item = &IRStmt<E>> {
        self.gates
            .iter()
            .chain(self.eq_constraints.iter())
            .chain(self.lookups.iter())
            .chain(self.injected.iter().flatten())
    }

    /// Visits callsites and statement roots in the group's execution order.
    pub(crate) fn visit<V: GroupVisitor<E> + ?Sized>(&self, visitor: &mut V) {
        for callsite in &self.callsites {
            visitor.on_callsite(callsite);
        }
        visitor.on_gates(&self.gates);
        visitor.on_copy_constraints(&self.eq_constraints);
        visitor.on_lookups(&self.lookups);
        for injected in &self.injected {
            visitor.on_injected(injected);
        }
    }

    /// Tries to convert the inner expression type to another.
    pub fn try_map<O, Err>(
        self,
        f: &mut impl FnMut(E) -> Result<O, Err>,
    ) -> Result<IRGroup<O>, Err> {
        Ok(IRGroup {
            name: self.name,
            id: self.id,
            input_count: self.input_count,
            output_count: self.output_count,
            key: self.key,
            gates: self.gates.try_map(f)?,
            eq_constraints: self.eq_constraints.try_map(f)?,
            callsites: self
                .callsites
                .into_iter()
                .map(|cs| cs.try_map(f))
                .collect::<Result<Vec<_>, _>>()?,
            lookups: self.lookups.try_map(f)?,
            injected: self
                .injected
                .into_iter()
                .map(|i| i.try_map(f))
                .collect::<Result<Vec<_>, _>>()?,
            generate_debug_comments: self.generate_debug_comments,
        })
    }

    fn validate_callsite(
        &self,
        callsite: &CallSite<E>,
        groups: &[Self],
    ) -> Result<(), ValidationErrors> {
        let callee_id = callsite.callee_id();
        let callee = groups
            .get(callee_id)
            .ok_or(ValidationErrors::CalleeNotFound { callee_id })?;
        if callee.id() != callee_id {
            return Err(ValidationErrors::WrongCallee {
                callsite_id: callee_id,
                callee_id: callee.id(),
            });
        }
        if callee.input_count != callsite.inputs().len() {
            return Err(ValidationErrors::UnexpectedInputs {
                callee_name: callee.name().to_string(),
                callee_id: callee.id(),
                callee_count: callee.input_count,
                callsite_count: callsite.inputs().len(),
            });
        }
        if callee.output_count != callsite.outputs().len() {
            return Err(ValidationErrors::UnexpectedOutputs {
                callee_name: callee.name().to_string(),
                callee_id: callee.id(),
                callee_count: callee.output_count,
                callsite_count: callsite.outputs().len(),
            });
        }
        if callsite.outputs().len() != callsite.output_vars().len() {
            return Err(ValidationErrors::UnexpectedOutputsVars {
                callsite_name: callsite.name().to_string(),
                callsite_id: callee_id,
                callsite_count: callsite.outputs().len(),
                callsite_vars_count: callsite.output_vars().len(),
            });
        }

        Ok(())
    }

    /// Returns a mutable reference to the copy constraints.
    pub fn eq_constraints_mut(&mut self) -> &mut IRStmt<E> {
        &mut self.eq_constraints
    }

    /// Returns true iff the two groups are structurally equal.
    ///
    /// This method is useful when you need to check if two groups are
    /// exactly equal to each other.
    ///
    /// The implementation of `PartialEq` used by this type will check that
    /// two groups are semantically equal.
    pub fn exact_eq(&self, other: &Self) -> bool
    where
        E: PartialEq,
    {
        self.name.eq(&other.name)
            && self.id == other.id
            && self.input_count == other.input_count
            && self.output_count == other.output_count
            && self.key == other.key
            && self.gates.exact_eq(&other.gates)
            && self.eq_constraints.exact_eq(&other.eq_constraints)
            && self.callsites.eq(&other.callsites)
            && self.lookups.exact_eq(&other.lookups)
            && self.injected.len() == other.injected.len()
            && std::iter::zip(&self.injected, &other.injected).all(|(lhs, rhs)| lhs.exact_eq(rhs))
            && self.generate_debug_comments == other.generate_debug_comments
    }
}

impl<E> Validatable for IRGroup<E>
where
    IRStmt<E>: Validatable<Diagnostic = SimpleDiagnostic, Context = ()>,
{
    type Diagnostic = SimpleDiagnostic;

    type Context = [Self];

    fn validate_with_context(
        &self,
        groups: &Self::Context,
    ) -> Result<Vec<Self::Diagnostic>, Vec<Self::Diagnostic>> {
        let mut validation = Validation::new();

        // Check 1. Consistency of callsites arity.
        validation.with_errors(self.callsites().iter().enumerate().filter_map(
            |(call_no, callsite)| match self.validate_callsite(callsite, groups) {
                Ok(_) => None,
                Err(err) => Some(SimpleDiagnostic::error(format!(
                    "on callsite {call_no}: {err}"
                ))),
            },
        ));

        // Check 2. Each's statement validation.
        validation.append_from_result(self.gates.validate(), "on gates");
        validation.append_from_result(self.eq_constraints.validate(), "on copy constraints");
        validation.append_from_result(self.lookups.validate(), "on lookups");
        for ir in &self.injected {
            validation.append_from_result(ir.validate(), "on injected ir");
        }

        validation.into()
    }
}

/// Error type for when validation fails.
#[derive(Error, Debug)]
#[error("Validation of group {name} failed with {error_count} errors")]
pub struct ValidationFailed {
    pub(crate) name: String,
    pub(crate) error_count: usize,
}

impl ValidationFailed {
    /// Returns the number of errors
    pub fn error_count(&self) -> usize {
        self.error_count
    }
}

#[derive(Error, Debug)]
enum ValidationErrors {
    #[error("Callee with id {callee_id} was not found")]
    CalleeNotFound { callee_id: usize },
    #[error("Callsite points to group {callsite_id} but group has id {callee_id}")]
    WrongCallee {
        callsite_id: usize,
        callee_id: usize,
    },
    #[error(
        "Callee \"{callee_name}\" ({callee_id}) was expecting {callee_count} inputs but callsite has {callsite_count}"
    )]
    UnexpectedInputs {
        callee_name: String,
        callee_id: usize,
        callee_count: usize,
        callsite_count: usize,
    },
    #[error(
        "Callee \"{callee_name}\" ({callee_id}) was expecting {callee_count} outputs but callsite has {callsite_count}"
    )]
    UnexpectedOutputs {
        callee_name: String,
        callee_id: usize,
        callee_count: usize,
        callsite_count: usize,
    },
    #[error(
        "Call to \"{callsite_name}\" ({callsite_id}) has {callsite_count} outputs but declared {callsite_vars_count} output variables"
    )]
    UnexpectedOutputsVars {
        callsite_name: String,
        callsite_id: usize,
        callsite_count: usize,
        callsite_vars_count: usize,
    },
}

impl<E: ConstantFolding> ConstantFolding for IRGroup<E>
where
    IRStmt<E>: ConstantFolding,
{
    type Error = ConstantFoldingError<E>;

    type T = ();

    fn constant_fold(&mut self) -> Result<(), Self::Error> {
        self.gates
            .constant_fold()
            .map_err(ConstantFoldingError::Stmt)?;
        self.eq_constraints
            .constant_fold()
            .map_err(ConstantFoldingError::Stmt)?;
        self.lookups
            .constant_fold()
            .map_err(ConstantFoldingError::Stmt)?;
        self.callsites
            .constant_fold()
            .map_err(ConstantFoldingError::CallsiteArg)?;
        self.injected
            .constant_fold()
            .map_err(ConstantFoldingError::Stmt)
    }
}

/// Error type for constant folding of [`IRGroup`].
#[derive(Error)]
pub enum ConstantFoldingError<E>
where
    IRStmt<E>: ConstantFolding,
    E: ConstantFolding,
{
    /// Case where the error happened while folding a statement.
    #[error(transparent)]
    Stmt(<IRStmt<E> as ConstantFolding>::Error),
    /// Case where the error happened while folding a callsite argument.
    #[error(transparent)]
    CallsiteArg(<E as ConstantFolding>::Error),
}

impl<E, Err1, Err2> std::fmt::Debug for ConstantFoldingError<E>
where
    IRStmt<E>: ConstantFolding<Error = Err1>,
    E: ConstantFolding<Error = Err2>,
    Err1: std::fmt::Debug,
    Err2: std::fmt::Debug,
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Stmt(e) => std::fmt::Debug::fmt(e, f),
            Self::CallsiteArg(e) => std::fmt::Debug::fmt(e, f),
        }
    }
}

impl<E> Canonicalize for IRGroup<E>
where
    IRStmt<E>: Canonicalize,
    CallSite<E>: Canonicalize,
{
    fn canonicalize(&mut self) {
        self.gates.canonicalize();
        self.eq_constraints.canonicalize();
        self.lookups.canonicalize();
        self.callsites.canonicalize();
        self.injected.canonicalize();
    }
}

impl<E> EqvRelation<IRGroup<E>> for SymbolicEqv
where
    SymbolicEqv: EqvRelation<E>,
{
    /// Two groups are equivalent if the code they represent is equivalent and have the same key.
    ///
    /// Special case is main which is never equivalent to anything.
    fn equivalent(lhs: &IRGroup<E>, rhs: &IRGroup<E>) -> bool {
        // Main is never equivalent to others
        if lhs.is_main() || rhs.is_main() {
            return false;
        }

        let lhs_key = lhs.key.unwrap();
        let rhs_key = rhs.key.unwrap();

        let k = lhs_key == rhs_key;
        log::debug!("[equivalent({} ~ {})] key: {k}", lhs.id(), rhs.id());
        let io = lhs.input_count == rhs.input_count && lhs.output_count == rhs.output_count;
        log::debug!("[equivalent({} ~ {})] io: {io}", lhs.id(), rhs.id());
        let gates = equiv! { Self | &lhs.gates, &rhs.gates };
        log::debug!("[equivalent({} ~ {})] gates: {gates}", lhs.id(), rhs.id());
        let eqc = equiv! { Self | &lhs.eq_constraints, &rhs.eq_constraints };
        log::debug!("[equivalent({} ~ {})] eqc: {eqc}", lhs.id(), rhs.id());
        let lookups = equiv! { Self | &lhs.lookups, &rhs.lookups };
        log::debug!(
            "[equivalent({} ~ {})] lookups: {lookups}",
            lhs.id(),
            rhs.id()
        );
        let callsites = equiv! { Self | &lhs.callsites, &rhs.callsites };
        log::debug!(
            "[equivalent({} ~ {})] callsites: {callsites}",
            lhs.id(),
            rhs.id()
        );

        k && io && gates && eqc && lookups && callsites
    }
}

impl<E> LowerableStmt for IRGroup<E>
where
    E: LowerableExpr + std::fmt::Debug,
    CallSite<E>: LowerableStmt,
    IRStmt<E>: LowerableStmt,
{
    fn lower<L>(self, l: &L) -> haloumi_lowering::Result<()>
    where
        L: Lowering + ?Sized,
    {
        log::debug!("Lowering {self:?}");
        if self.generate_debug_comments {
            l.generate_comment("Calls to subgroups".to_owned())?;
        }
        log::debug!("  Lowering callsites");
        for callsite in self.callsites {
            callsite.lower(l)?;
        }
        if self.generate_debug_comments {
            l.generate_comment("Gate constraints".to_owned())?;
        }
        log::debug!("  Lowering gates");
        self.gates.lower(l)?;
        if self.generate_debug_comments {
            l.generate_comment("Equality constraints".to_owned())?;
        }
        log::debug!("  Lowering equality constraints");
        self.eq_constraints.lower(l)?;
        if self.generate_debug_comments {
            l.generate_comment("Lookups".to_owned())?;
        }
        log::debug!("  Lowering lookups");
        self.lookups.lower(l)?;
        if self.generate_debug_comments {
            l.generate_comment("Injected".to_owned())?;
        }
        log::debug!("  Lowering injected IR");
        for stmt in self.injected {
            stmt.lower(l)?;
        }

        Ok(())
    }
}

impl<E: IRPrintable> IRPrintable for IRGroup<E> {
    fn fmt(&self, ctx: &mut crate::printer::IRPrinterCtx<'_, '_>) -> crate::printer::Result {
        ctx.block("group", |ctx| {
            writeln!(
                ctx,
                "{} \"{}\" (inputs {}) (outputs {})",
                self.id(),
                self.name(),
                self.input_count(),
                self.output_count()
            )?;

            for callsite in self.callsites() {
                ctx.fmt_call(
                    callsite.name(),
                    callsite.inputs(),
                    callsite.outputs(),
                    Some(callsite.callee_id()),
                )?;
                ctx.nl()?;
            }

            for stmt in self.statements() {
                stmt.fmt(ctx)?;
                ctx.nl()?;
            }

            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    #[cfg(feature = "serde")]
    use quickcheck_macros::quickcheck;

    use super::*;
    use crate::{expr::IRAexpr, stmt::EmitIf};

    fn group(id: usize) -> IRGroup<IRAexpr> {
        IRGroup::new(format!("group-{id}"), id).with_key(Some(id as GroupKey))
    }

    fn callsite(callee_id: usize) -> CallSite<IRAexpr> {
        CallSite::new(
            0,
            format!("group-{callee_id}"),
            callee_id as GroupKey,
            callee_id,
            vec![],
            vec![],
        )
    }

    #[test]
    fn validates_callsite_with_positional_callee_id() {
        let caller = group(0).with_callsites([callsite(1)]);
        let callee = group(1);

        assert!(
            caller
                .validate_with_context(&[caller.clone(), callee])
                .is_ok()
        );
    }

    #[test]
    fn rejects_callsite_with_missing_callee_id() {
        let caller = group(0).with_callsites([callsite(1)]);

        assert!(
            caller
                .validate_with_context(std::slice::from_ref(&caller))
                .is_err()
        );
    }

    #[test]
    #[should_panic(expected = "Callsite points to group 1 but group has id 0")]
    fn rejects_callsite_when_group_id_does_not_match_its_position() {
        let caller = group(0).with_callsites([callsite(1)]);
        let callee = group(0);

        caller
            .validate_with_context(&[caller.clone(), callee])
            .unwrap();
    }

    #[test]
    fn rejects_callsite_with_wrong_input_arity() {
        let caller = group(0).with_callsites([callsite(1)]);
        let callee = group(1).with_input_count(1);

        assert!(
            caller
                .validate_with_context(&[caller.clone(), callee])
                .is_err()
        );
    }

    #[test]
    fn rejects_callsite_with_wrong_output_arity() {
        let caller = group(0).with_callsites([callsite(1)]);
        let callee = group(1).with_output_count(1);

        assert!(
            caller
                .validate_with_context(&[caller.clone(), callee])
                .is_err()
        );
    }

    #[test]
    fn group_visitor_walks_sections_in_order_and_callees_include_nested_calls() {
        struct Recorder(Vec<String>);

        impl IRStmtVisitor<()> for Recorder {
            fn on_call(&mut self, callee: &str, _: &[()], _: &[haloumi_core::slot::Slot]) {
                self.0.push(callee.to_owned());
            }
        }

        impl GroupVisitor<()> for Recorder {
            fn on_callsite(&mut self, callsite: &CallSite<()>) {
                self.0.push(callsite.name().to_owned());
            }

            fn on_injected(&mut self, injected: &IRStmt<()>) {
                self.0.push("injected".to_owned());
                injected.visit(self);
            }
        }

        let mut group = IRGroup::new("g".to_owned(), 0)
            .with_callsites([CallSite::new(
                0,
                "group-call".to_owned(),
                1,
                1,
                vec![],
                vec![],
            )])
            .with_gates([IRStmt::call("gate-call", [], [])]);
        group.inject(IRStmt::call("injected-call", [], []));

        let mut recorder = Recorder(Vec::new());
        group.visit(&mut recorder);
        assert_eq!(
            recorder.0,
            ["group-call", "gate-call", "injected", "injected-call"]
        );
        assert_eq!(
            group.callees(),
            ["group-call", "gate-call", "injected-call"]
        );
    }

    #[test]
    fn callees_skip_literal_false_conditional_blocks() {
        let group = group(0).with_gates([
            IRStmt::call("always-called", [], []),
            [IRStmt::call("not-called", [], [])].emit_unless_false(false.into()),
            [IRStmt::call("still-called", [], [])].emit_unless_false(true.into()),
        ]);

        assert_eq!(group.callees(), ["always-called", "still-called"]);
    }

    #[cfg(feature = "serde")]
    #[quickcheck]
    fn group_round_trips(value: IRGroup<()>) {
        assert!(value.exact_eq(&crate::serde_tests_helpers::round_trip(&value)));
    }
}
