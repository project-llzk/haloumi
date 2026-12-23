//! Structs for representing statements of the circuit's logic.

use super::expr::IRBexpr;
use crate::{
    diagnostics::{Diagnostic, Validation},
    error::Error,
    expr::{ExprProperties, IRAexpr, IRConstBexpr},
    meta::{HasMeta, Meta},
    printer::IRPrintable,
    traits::{Canonicalize, ConstantFolding, Evaluate, Validatable},
};
use eqv::{EqvRelation, equiv};
use haloumi_core::{cmp::CmpOp, eqv::SymbolicEqv, slot::Slot};
use haloumi_lowering::{
    Lowering,
    lowerable::{LowerableExpr, LowerableStmt},
};
use std::fmt::Write;

#[cfg(any(test, feature = "arbitrary"))]
use quickcheck::Arbitrary;

mod assert;
mod assume_determ;
mod block_comment;
mod call;
mod comment;
mod cond_block;
mod constraint;
mod post_cond;
mod seq;

use assert::Assert;
use assume_determ::AssumeDeterministic;
use block_comment::BlockComment;
use call::Call;
use comment::Comment;
use cond_block::CondBlock;
use constraint::Constraint;
use post_cond::PostCond;
use seq::Seq;

mod sealed {
    pub trait EmitIfSealed {}
}

/// Trait that enables wrapping IR statements into conditionally emitted blocks.
pub trait EmitIf<T>: sealed::EmitIfSealed {
    /// Creates a conditional block.
    fn emit_if(self, cond: IRConstBexpr<T>) -> IRStmt<T>;

    /// Creates a conditional block that only gets folded if the boolean expression folds to false.
    fn emit_unless_false(self, cond: IRBexpr<T>) -> IRStmt<T>;
}

impl<T, I> EmitIf<T> for I
where
    I: IntoIterator<Item = IRStmt<T>>,
{
    fn emit_if(self, cond: IRConstBexpr<T>) -> IRStmt<T> {
        CondBlock::new(cond.into(), self.into_iter().collect()).into()
    }

    fn emit_unless_false(self, cond: IRBexpr<T>) -> IRStmt<T> {
        CondBlock::new(cond, self.into_iter().collect()).into()
    }
}
impl<T, I> sealed::EmitIfSealed for I where I: IntoIterator<Item = IRStmt<T>> {}

/// IR for operations that occur in the main circuit.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct IRStmt<T>(IRStmtImpl<T>, Meta);

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
enum IRStmtImpl<T> {
    /// A call to another module.
    ConstraintCall(Call<T>),
    /// A constraint between two expressions.
    Constraint(Constraint<T>),
    /// A text comment.
    Comment(Comment),
    /// Indicates that a [`Slot`] must be assumed deterministic by the backend.
    AssumeDeterministic(AssumeDeterministic),
    /// A constraint that a [`IRBexpr`] must be true.
    Assert(Assert<T>),
    /// A sequence of statements.
    Seq(Seq<T>),
    /// A post-condition expression.
    PostCond(PostCond<T>),
    /// A conditionally emitted block.
    CondBlock(CondBlock<T>),
    /// A block of code with a header comment.
    BlockComment(BlockComment<T>),
}

#[cfg(any(test, feature = "arbitrary"))]
impl<T: Arbitrary> Arbitrary for IRStmt<T> {
    fn arbitrary(g: &mut quickcheck::Gen) -> Self {
        fn arbitrary_with_depth<T: Arbitrary>(g: &mut quickcheck::Gen, depth: usize) -> IRStmt<T> {
            if depth == 0 {
                return IRStmt::constraint(CmpOp::arbitrary(g), T::arbitrary(g), T::arbitrary(g));
            }
            match u8::arbitrary(g) % 9 {
                0 => IRStmt::call(
                    String::arbitrary(g),
                    Vec::<T>::arbitrary(g),
                    Vec::<usize>::arbitrary(g).into_iter().map(Slot::Temp),
                ),
                1 => IRStmt::constraint(CmpOp::arbitrary(g), T::arbitrary(g), T::arbitrary(g)),
                2 => IRStmt::comment(String::arbitrary(g)),
                3 => IRStmt::assume_deterministic(Slot::arbitrary(g)),
                4 => IRStmt::assert(IRBexpr::arbitrary(g)),
                5 => IRStmt::post_cond(IRBexpr::arbitrary(g)),
                6 => IRStmt::seq(
                    (0..(usize::arbitrary(g) % 32))
                        .map(|_| arbitrary_with_depth::<T>(g, depth - 1)),
                ),
                7 => {
                    arbitrary_with_depth::<T>(g, depth - 1).emit_unless_false(IRBexpr::arbitrary(g))
                }
                _ => arbitrary_with_depth::<T>(g, depth - 1).with_comment(String::arbitrary(g)),
            }
        }

        arbitrary_with_depth(g, g.size().min(5))
    }
}

impl<T> HasMeta for IRStmt<T> {
    fn meta(&self) -> &Meta {
        &self.1
    }

    fn meta_mut(&mut self) -> &mut Meta {
        &mut self.1
    }
}

impl<T: PartialEq> PartialEq for IRStmt<T> {
    /// Equality is defined by the sequence of statements regardless of how they are structured
    /// inside.
    ///
    /// For example:
    /// ```text
    ///     Seq([a, Seq([b, c])]) == Seq([a, b, c])
    ///     a == Seq([a])
    /// ```
    fn eq(&self, other: &Self) -> bool {
        flat_cmp(self, other, |lhs, rhs| match (&lhs.0, &rhs.0) {
            (IRStmtImpl::ConstraintCall(lhs), IRStmtImpl::ConstraintCall(rhs)) => lhs == rhs,
            (IRStmtImpl::Constraint(lhs), IRStmtImpl::Constraint(rhs)) => lhs == rhs,
            (IRStmtImpl::Comment(lhs), IRStmtImpl::Comment(rhs)) => lhs == rhs,
            (IRStmtImpl::AssumeDeterministic(lhs), IRStmtImpl::AssumeDeterministic(rhs)) => {
                lhs == rhs
            }
            (IRStmtImpl::Assert(lhs), IRStmtImpl::Assert(rhs)) => lhs == rhs,
            (IRStmtImpl::PostCond(lhs), IRStmtImpl::PostCond(rhs)) => lhs == rhs,
            (IRStmtImpl::CondBlock(lhs), IRStmtImpl::CondBlock(rhs)) => {
                lhs.cond() == rhs.cond() && lhs.body() == rhs.body()
            }
            (IRStmtImpl::BlockComment(lhs), IRStmtImpl::BlockComment(rhs)) => {
                lhs.value() == rhs.value() && lhs.body() == rhs.body()
            }
            (IRStmtImpl::Seq(_), _) | (_, IRStmtImpl::Seq(_)) => unreachable!(),
            _ => false,
        })
    }
}

/// A structure-aware visitor for statements.
///
/// This is deliberately crate-private: it exposes the semantic contents of a
/// statement without making the representation (or its metadata) part of an
/// extension API.
pub(crate) trait IRStmtVisitor<T> {
    fn on_call(&mut self, _callee: &str, _inputs: &[T], _outputs: &[Slot]) {}
    fn on_constraint(&mut self, _op: CmpOp, _lhs: &T, _rhs: &T) {}
    fn on_comment(&mut self, _comment: &str) {}
    fn on_assume_deterministic(&mut self, _slot: Slot) {}
    fn on_assert(&mut self, _cond: &IRBexpr<T>) {}
    fn on_post_cond(&mut self, _cond: &IRBexpr<T>) {}

    fn on_seq(&mut self, children: &[IRStmt<T>]) {
        walk_seq(self, children);
    }

    fn on_cond_block(&mut self, _cond: &IRBexpr<T>, body: &IRStmt<T>) {
        body.visit(self);
    }

    fn on_block_comment(&mut self, _comment: Option<&str>, body: &IRStmt<T>) {
        body.visit(self);
    }
}

pub(crate) fn walk_seq<T, V: IRStmtVisitor<T> + ?Sized>(visitor: &mut V, children: &[IRStmt<T>]) {
    for child in children {
        child.visit(visitor);
    }
}

fn flat_cmp<L, R>(
    lhs: &IRStmt<L>,
    rhs: &IRStmt<R>,
    mut compare: impl FnMut(&IRStmt<L>, &IRStmt<R>) -> bool,
) -> bool {
    let mut lhs_nodes = Vec::new();
    let mut rhs_nodes = Vec::new();
    flatten_seqs(lhs, &mut lhs_nodes);
    flatten_seqs(rhs, &mut rhs_nodes);
    lhs_nodes.len() == rhs_nodes.len()
        && std::iter::zip(lhs_nodes, rhs_nodes).all(|(lhs, rhs)| compare(lhs, rhs))
}

fn flatten_seqs<'a, T>(stmt: &'a IRStmt<T>, output: &mut Vec<&'a IRStmt<T>>) {
    match &stmt.0 {
        IRStmtImpl::Seq(seq) => {
            for child in seq.iter() {
                flatten_seqs(child, output);
            }
        }
        _ => output.push(stmt),
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for IRStmt<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.0 {
            IRStmtImpl::ConstraintCall(call) => write!(f, "{call:?}"),
            IRStmtImpl::Constraint(constraint) => write!(f, "{constraint:?}"),
            IRStmtImpl::Comment(comment) => write!(f, "{comment:?}"),
            IRStmtImpl::AssumeDeterministic(assume_deterministic) => {
                write!(f, "{assume_deterministic:?}")
            }
            IRStmtImpl::Assert(assert) => write!(f, "{assert:?}"),
            IRStmtImpl::PostCond(pc) => write!(f, "{pc:?}"),
            IRStmtImpl::CondBlock(cb) => write!(f, "{cb:?}"),
            IRStmtImpl::Seq(seq) => write!(f, "{seq:?}"),
            IRStmtImpl::BlockComment(bc) => write!(f, "{bc:?}"),
        }
    }
}

impl<T> IRStmt<T> {
    /// Creates a call to another module.
    ///
    /// These statements are not meant for defining calls to another group since that's
    /// handled automatically by the framework. The intended use case for these is to call
    /// modules defined on the fly (i.e. for calling to an opaque lookup).
    ///
    /// # Panics
    ///
    /// If the output slots are not temporaries.
    pub fn call(
        callee: impl AsRef<str>,
        inputs: impl IntoIterator<Item = T>,
        outputs: impl IntoIterator<Item = Slot>,
    ) -> Self {
        Call::new(callee, inputs, outputs).into()
    }

    /// Creates a post condition formula.
    pub fn post_cond(cond: IRBexpr<T>) -> Self {
        PostCond::new(cond).into()
    }

    /// Creates a constraint between two expressions.
    pub fn constraint(op: CmpOp, lhs: T, rhs: T) -> Self {
        Constraint::new(op, lhs, rhs).into()
    }

    #[inline]
    /// Creates a constraint with [`CmpOp::Eq`] between two expressions.
    pub fn eq(lhs: T, rhs: T) -> Self {
        Self::constraint(CmpOp::Eq, lhs, rhs)
    }

    #[inline]
    /// Creates a constraint with [`CmpOp::Lt`] between two expressions.
    pub fn lt(lhs: T, rhs: T) -> Self {
        Self::constraint(CmpOp::Lt, lhs, rhs)
    }

    #[inline]
    /// Creates a constraint with [`CmpOp::Le`] between two expressions.
    pub fn le(lhs: T, rhs: T) -> Self {
        Self::constraint(CmpOp::Le, lhs, rhs)
    }

    #[inline]
    /// Creates a constraint with [`CmpOp::Gt`] between two expressions.
    pub fn gt(lhs: T, rhs: T) -> Self {
        Self::constraint(CmpOp::Gt, lhs, rhs)
    }

    #[inline]
    /// Creates a constraint with [`CmpOp::Ge`] between two expressions.
    pub fn ge(lhs: T, rhs: T) -> Self {
        Self::constraint(CmpOp::Ge, lhs, rhs)
    }

    /// Creates a text comment.
    pub fn comment(s: impl AsRef<str>) -> Self {
        Comment::new(s).into()
    }

    /// Indicates that the [`Slot`] must be assumed deterministic by the backend.
    pub fn assume_deterministic(f: impl Into<Slot>) -> Self {
        AssumeDeterministic::new(f.into()).into()
    }

    /// Creates an assertion in the circuit.
    pub fn assert(cond: IRBexpr<T>) -> Self {
        Assert::new(cond).into()
    }

    /// Creates a statement that is a sequence of other statements.
    pub fn seq<I>(stmts: impl IntoIterator<Item = IRStmt<I>>) -> Self
    where
        I: Into<T>,
    {
        Seq::new(stmts).into()
    }

    /// Creates an empty statement.
    pub fn empty() -> Self {
        Seq::empty().into()
    }

    /// Returns true if the statement is empty.
    pub fn is_empty(&self) -> bool {
        match &self.0 {
            IRStmtImpl::Seq(s) => s.is_empty(),
            _ => false,
        }
    }

    /// Prepends a comment to the statement.
    pub fn with_comment(self, comment: String) -> Self {
        let meta = self.1;
        Self(
            IRStmtImpl::BlockComment(BlockComment::new(Some(comment), self)),
            meta,
        )
    }

    /// Transforms the inner expression type into another.
    pub fn map<O>(self, f: &mut impl FnMut(T) -> O) -> IRStmt<O> {
        let mut mapped: IRStmt<O> = match self.0 {
            IRStmtImpl::ConstraintCall(call) => call.map(f).into(),
            IRStmtImpl::Constraint(constraint) => constraint.map(f).into(),
            IRStmtImpl::Comment(comment) => Comment::new(comment.value()).into(),
            IRStmtImpl::AssumeDeterministic(ad) => AssumeDeterministic::new(ad.value()).into(),
            IRStmtImpl::Assert(assert) => assert.map(f).into(),
            IRStmtImpl::PostCond(pc) => pc.map(f).into(),
            IRStmtImpl::CondBlock(cb) => cb.map(f).into(),
            IRStmtImpl::Seq(seq) => Seq::new(seq.into_iter().map(|s| s.map(f))).into(),
            IRStmtImpl::BlockComment(bc) => {
                BlockComment::new(bc.value().map(ToOwned::to_owned), bc.take_body().map(f)).into()
            }
        };
        mapped.1 = self.1;
        mapped
    }

    /// Maps the statement's inner type to a tuple with the passed value.
    pub fn with<O>(self, other: O) -> IRStmt<(O, T)>
    where
        O: Clone,
    {
        self.map(&mut |t| (other.clone(), t))
    }

    /// Maps the statement's inner type to a tuple with the result of the closure.
    pub fn with_fn<O>(self, other: impl Fn() -> O) -> IRStmt<(O, T)> {
        self.map(&mut |t| (other(), t))
    }

    /// Transforms the inner expression type using [`Into::into`].
    pub fn into<O>(self) -> IRStmt<O>
    where
        O: From<T> + Evaluate<ExprProperties>,
    {
        self.map(&mut Into::into)
    }

    /// Transforms the inner expression type using [`From::from`].
    pub fn from<O>(value: IRStmt<O>) -> Self
    where
        O: Into<T>,
    {
        value.map(&mut Into::into)
    }

    /// Appends the given statement to the current one.
    pub fn then(self, other: impl Into<Self>) -> Self {
        match self.0 {
            IRStmtImpl::Seq(mut seq) => {
                seq.push(other.into());
                seq.into()
            }
            this => Seq::new([Self(this, self.1), other.into()]).into(),
        }
    }

    /// Transforms the inner expression type into another, without moving.
    pub fn map_into<O>(&self, f: &mut impl FnMut(&T) -> O) -> IRStmt<O> {
        let mut mapped: IRStmt<O> = match &self.0 {
            IRStmtImpl::ConstraintCall(call) => call.map_into(f).into(),
            IRStmtImpl::Constraint(constraint) => constraint.map_into(f).into(),
            IRStmtImpl::Comment(comment) => Comment::new(comment.value()).into(),
            IRStmtImpl::AssumeDeterministic(ad) => AssumeDeterministic::new(ad.value()).into(),
            IRStmtImpl::Assert(assert) => assert.map_into(f).into(),
            IRStmtImpl::PostCond(pc) => pc.map_into(f).into(),
            IRStmtImpl::CondBlock(cb) => cb.map_into(f).into(),
            IRStmtImpl::Seq(seq) => Seq::new(seq.iter().map(|s| s.map_into(f))).into(),
            IRStmtImpl::BlockComment(bc) => {
                BlockComment::new(bc.value().map(ToOwned::to_owned), bc.body().map_into(f)).into()
            }
        };
        mapped.1 = self.1;
        mapped
    }

    /// Tries to transform the inner expression type into another.
    pub fn try_map<O, E>(self, f: &mut impl FnMut(T) -> Result<O, E>) -> Result<IRStmt<O>, E> {
        let mut mapped: IRStmt<O> = match self.0 {
            IRStmtImpl::ConstraintCall(call) => call.try_map(f)?.into(),
            IRStmtImpl::Constraint(constraint) => constraint.try_map(f)?.into(),
            IRStmtImpl::Comment(comment) => Comment::new(comment.value()).into(),
            IRStmtImpl::AssumeDeterministic(ad) => AssumeDeterministic::new(ad.value()).into(),
            IRStmtImpl::Assert(assert) => assert.try_map(f)?.into(),
            IRStmtImpl::PostCond(pc) => pc.try_map(f)?.into(),
            IRStmtImpl::CondBlock(cb) => cb.try_map(f)?.into(),
            IRStmtImpl::Seq(seq) => Seq::new(
                seq.into_iter()
                    .map(|s| s.try_map(f))
                    .collect::<Result<Vec<_>, _>>()?,
            )
            .into(),
            IRStmtImpl::BlockComment(bc) => BlockComment::new(
                bc.value().map(ToOwned::to_owned),
                bc.take_body().try_map(f)?,
            )
            .into(),
        };
        mapped.1 = self.1;
        Ok(mapped)
    }

    /// Modifies the inner expression type in place.
    pub fn map_inplace(&mut self, f: &mut impl FnMut(&mut T)) {
        match &mut self.0 {
            IRStmtImpl::ConstraintCall(call) => call.map_inplace(f),
            IRStmtImpl::Constraint(constraint) => constraint.map_inplace(f),
            IRStmtImpl::Assert(assert) => assert.map_inplace(f),
            IRStmtImpl::PostCond(pc) => pc.map_inplace(f),
            IRStmtImpl::CondBlock(cb) => cb.map_inplace(f),
            IRStmtImpl::Seq(seq) => seq.iter_mut().for_each(|stmt| stmt.map_inplace(f)),

            IRStmtImpl::BlockComment(bc) => bc.body_mut().map_inplace(f),
            _ => {}
        }
    }

    /// Tries to modify the inner expression type in place.
    pub fn try_map_inplace<E>(
        &mut self,
        f: &mut impl FnMut(&mut T) -> Result<(), E>,
    ) -> Result<(), E> {
        match &mut self.0 {
            IRStmtImpl::ConstraintCall(call) => call.try_map_inplace(f),
            IRStmtImpl::Constraint(constraint) => constraint.try_map_inplace(f),
            IRStmtImpl::Assert(assert) => assert.try_map_inplace(f),
            IRStmtImpl::PostCond(pc) => pc.try_map_inplace(f),
            IRStmtImpl::CondBlock(cb) => cb.try_map_inplace(f),
            IRStmtImpl::Seq(seq) => seq.iter_mut().try_for_each(|stmt| stmt.try_map_inplace(f)),
            IRStmtImpl::BlockComment(bc) => bc.body_mut().try_map_inplace(f),
            _ => Ok(()),
        }
    }

    /// Modifies the inner slots in place.
    pub fn map_slot_inplace(&mut self, f: &mut impl FnMut(&mut Slot)) {
        match &mut self.0 {
            IRStmtImpl::ConstraintCall(call) => call.outputs_mut().iter_mut().for_each(f),
            IRStmtImpl::AssumeDeterministic(det) => f(det.value_mut()),
            IRStmtImpl::Seq(seq) => seq.iter_mut().for_each(|stmt| stmt.map_slot_inplace(f)),
            IRStmtImpl::CondBlock(cb) => cb.body_mut().map_slot_inplace(f),
            IRStmtImpl::BlockComment(bc) => bc.body_mut().map_slot_inplace(f),
            _ => {}
        }
    }

    /// Tries to modify the inner slots n place.
    pub fn try_map_slot_inplace<E>(
        &mut self,
        f: &mut impl FnMut(&mut Slot) -> Result<(), E>,
    ) -> Result<(), E> {
        match &mut self.0 {
            IRStmtImpl::ConstraintCall(call) => call.outputs_mut().iter_mut().try_for_each(f),
            IRStmtImpl::AssumeDeterministic(det) => f(det.value_mut()),
            IRStmtImpl::Seq(seq) => seq
                .iter_mut()
                .try_for_each(|stmt| stmt.try_map_slot_inplace(f)),
            IRStmtImpl::CondBlock(cb) => cb.body_mut().try_map_slot_inplace(f),
            IRStmtImpl::BlockComment(bc) => bc.body_mut().try_map_slot_inplace(f),
            _ => Ok(()),
        }
    }

    /// Returns an iterator of references to the statements.
    pub fn iter(&self) -> IRStmtRefIter<'_, T> {
        IRStmtRefIter { stack: vec![self] }
    }

    /// Returns an iterator of mutable references to the statements.
    pub fn iter_mut(&mut self) -> IRStmtRefMutIter<'_, T> {
        IRStmtRefMutIter { stack: vec![self] }
    }

    /// Visits this statement while preserving all structural wrappers.
    pub(crate) fn visit<V: IRStmtVisitor<T> + ?Sized>(&self, visitor: &mut V) {
        match &self.0 {
            IRStmtImpl::ConstraintCall(call) => {
                visitor.on_call(call.callee(), call.inputs(), call.outputs())
            }
            IRStmtImpl::Constraint(constraint) => {
                visitor.on_constraint(constraint.op(), constraint.lhs(), constraint.rhs())
            }
            IRStmtImpl::Comment(comment) => visitor.on_comment(comment.value()),
            IRStmtImpl::AssumeDeterministic(deterministic) => {
                visitor.on_assume_deterministic(deterministic.value())
            }
            IRStmtImpl::Assert(assert) => visitor.on_assert(assert.cond()),
            IRStmtImpl::PostCond(post_cond) => visitor.on_post_cond(post_cond.cond()),
            IRStmtImpl::Seq(seq) => visitor.on_seq(seq.as_slice()),
            IRStmtImpl::CondBlock(block) => visitor.on_cond_block(block.cond(), block.body()),
            IRStmtImpl::BlockComment(block) => {
                visitor.on_block_comment(block.value(), block.body())
            }
        }
    }

    /// Propagates the metadata of this statement to the inner statements.
    pub fn propagate_meta(&mut self) {
        if let IRStmtImpl::Seq(s) = &mut self.0 {
            for stmt in s.iter_mut() {
                stmt.meta_mut().complete_with(self.1);
            }
        }
    }

    /// If the statement is a call, return the name of the callee.
    pub fn callee_name(&self) -> Option<&str> {
        match &self.0 {
            IRStmtImpl::ConstraintCall(call) => Some(call.callee()),
            _ => None,
        }
    }

    /// Returns true iff the two statements are structurally equal.
    ///
    /// This method is useful when you need to check if two statements are
    /// exactly equal to each other.
    ///
    /// The implementation of `PartialEq` used by this type will check that
    /// two statements are semantically equal.
    pub fn exact_eq(&self, other: &Self) -> bool
    where
        T: PartialEq,
    {
        if self.meta() != other.meta() {
            return false;
        }
        match (&self.0, &other.0) {
            (IRStmtImpl::ConstraintCall(lhs), IRStmtImpl::ConstraintCall(rhs)) => lhs.eq(rhs),
            (IRStmtImpl::Constraint(lhs), IRStmtImpl::Constraint(rhs)) => lhs.eq(rhs),
            (IRStmtImpl::Comment(lhs), IRStmtImpl::Comment(rhs)) => lhs.eq(rhs),
            (IRStmtImpl::AssumeDeterministic(lhs), IRStmtImpl::AssumeDeterministic(rhs)) => {
                lhs.eq(rhs)
            }
            (IRStmtImpl::Assert(lhs), IRStmtImpl::Assert(rhs)) => lhs.eq(rhs),
            (IRStmtImpl::PostCond(lhs), IRStmtImpl::PostCond(rhs)) => lhs.eq(rhs),
            (IRStmtImpl::CondBlock(lhs), IRStmtImpl::CondBlock(rhs)) => {
                lhs.cond() == rhs.cond() && lhs.body().exact_eq(rhs.body())
            }
            (IRStmtImpl::BlockComment(lhs), IRStmtImpl::BlockComment(rhs)) => {
                lhs.value() == rhs.value() && lhs.body().exact_eq(rhs.body())
            }
            (IRStmtImpl::Seq(lhs), IRStmtImpl::Seq(rhs)) => {
                lhs.len() == rhs.len()
                    && std::iter::zip(lhs.iter(), rhs.iter()).all(|(lhs, rhs)| lhs.exact_eq(rhs))
            }
            _ => false,
        }
    }
}

impl<T> ConstantFolding for IRStmt<T>
where
    T: ConstantFolding + std::fmt::Debug + Clone,
    Error: From<T::Error>,
    T::T: Eq + Ord,
{
    type Error = Error;
    type T = ();

    /// Folds the statements if the expressions are constant.
    /// If a assert-like statement folds into a tautology (i.e. `(= 0 0 )`) gets removed. If it
    /// folds into a unsatisfiable proposition the method returns an error.
    fn constant_fold(&mut self) -> Result<(), Error> {
        match &mut self.0 {
            IRStmtImpl::ConstraintCall(call) => call.constant_fold()?,
            IRStmtImpl::Constraint(constraint) => {
                if let Some(replacement) = constraint.constant_fold(self.1)? {
                    *self = replacement;
                }
            }
            IRStmtImpl::Comment(_) => {}
            IRStmtImpl::AssumeDeterministic(_) => {}
            IRStmtImpl::Assert(assert) => {
                if let Some(replacement) = assert.constant_fold(self.1)? {
                    *self = replacement;
                }
            }
            IRStmtImpl::PostCond(pc) => {
                if let Some(replacement) = pc.constant_fold(self.1)? {
                    *self = replacement;
                }
            }
            IRStmtImpl::CondBlock(cb) => {
                if let Some(replacement) = cb.constant_fold()? {
                    *self = replacement;
                }
            }
            IRStmtImpl::Seq(seq) => seq.constant_fold()?,
            IRStmtImpl::BlockComment(bc) => bc.constant_fold()?,
        }
        Ok(())
    }
}

impl Canonicalize for IRStmt<IRAexpr> {
    /// Matches the statements against a series of known patterns and applies rewrites if able to.
    fn canonicalize(&mut self) {
        match &mut self.0 {
            IRStmtImpl::ConstraintCall(call) => call.canonicalize(),
            IRStmtImpl::Constraint(constraint) => constraint.canonicalize(),
            IRStmtImpl::Comment(_) => {}
            IRStmtImpl::AssumeDeterministic(_) => {}
            IRStmtImpl::Assert(assert) => assert.canonicalize(),
            IRStmtImpl::PostCond(pc) => pc.canonicalize(),
            IRStmtImpl::CondBlock(cb) => cb.canonicalize(),
            IRStmtImpl::Seq(seq) => seq.canonicalize(),
            IRStmtImpl::BlockComment(bc) => bc.canonicalize(),
        }
    }
}

impl<T, D> Validatable for IRStmt<T>
where
    IRConstBexpr<T>: Validatable<Diagnostic = D, Context = ()>,
    D: Diagnostic,
{
    type Diagnostic = D;

    type Context = ();

    fn validate_with_context(
        &self,
        _: &Self::Context,
    ) -> Result<Vec<Self::Diagnostic>, Vec<Self::Diagnostic>> {
        // Nothing that requires validation anymore.
        Validation::new().into()
    }
}

/// IRStmt transilitively inherits the [`SymbolicEqv`] equivalence relation.
impl<L, R> EqvRelation<IRStmt<L>, IRStmt<R>> for SymbolicEqv
where
    SymbolicEqv: EqvRelation<L, R> + EqvRelation<Slot, Slot>,
{
    /// Two statements are equivalent if they are structurally equal and their inner entities
    /// are equivalent.
    fn equivalent(lhs: &IRStmt<L>, rhs: &IRStmt<R>) -> bool {
        flat_cmp(lhs, rhs, |lhs, rhs| match (&lhs.0, &rhs.0) {
            (IRStmtImpl::ConstraintCall(lhs), IRStmtImpl::ConstraintCall(rhs)) => {
                equiv! { SymbolicEqv | lhs, rhs }
            }
            (IRStmtImpl::Constraint(lhs), IRStmtImpl::Constraint(rhs)) => {
                equiv! { SymbolicEqv | lhs, rhs }
            }
            (IRStmtImpl::Comment(_), IRStmtImpl::Comment(_)) => true,
            (IRStmtImpl::AssumeDeterministic(lhs), IRStmtImpl::AssumeDeterministic(rhs)) => {
                equiv! { SymbolicEqv | lhs, rhs }
            }
            (IRStmtImpl::Assert(lhs), IRStmtImpl::Assert(rhs)) => {
                equiv! { SymbolicEqv | lhs, rhs }
            }
            (IRStmtImpl::PostCond(lhs), IRStmtImpl::PostCond(rhs)) => {
                equiv! { SymbolicEqv | lhs, rhs }
            }
            (IRStmtImpl::CondBlock(lhs), IRStmtImpl::CondBlock(rhs)) => {
                let cond = equiv! { SymbolicEqv | lhs.cond(), rhs.cond() };
                cond && SymbolicEqv::equivalent(lhs.body(), rhs.body())
            }
            (IRStmtImpl::BlockComment(lhs), IRStmtImpl::BlockComment(rhs)) => {
                SymbolicEqv::equivalent(lhs.body(), rhs.body())
            }
            (IRStmtImpl::Seq(_), _) | (_, IRStmtImpl::Seq(_)) => unreachable!(),
            _ => false,
        })
    }
}

/// Iterator over references.
#[derive(Debug)]
pub struct IRStmtRefIter<'a, T> {
    stack: Vec<&'a IRStmt<T>>,
}

impl<'a, T> Iterator for IRStmtRefIter<'a, T> {
    type Item = &'a IRStmt<T>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(node) = self.stack.pop() {
            match &node.0 {
                IRStmtImpl::Seq(children) => {
                    // Reverse to preserve left-to-right order
                    self.stack.extend(children.iter().rev());
                }
                _ => return Some(node),
            }
        }
        None
    }
}

/// Iterator over mutable references.
#[derive(Debug)]
pub struct IRStmtRefMutIter<'a, T> {
    stack: Vec<&'a mut IRStmt<T>>,
}

impl<'a, T> Iterator for IRStmtRefMutIter<'a, T> {
    type Item = &'a mut IRStmt<T>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(node) = self.stack.pop() {
            if let IRStmt(IRStmtImpl::Seq(children), _) = node {
                // Reverse to preserve left-to-right order
                self.stack.extend(children.iter_mut().rev());
            } else {
                return Some(node);
            }
        }
        None
    }
}

impl<T> Default for IRStmt<T> {
    fn default() -> Self {
        Self::empty()
    }
}

/// Iterator of statements.
#[derive(Debug)]
pub struct IRStmtIter<T> {
    stack: Vec<IRStmt<T>>,
}

impl<T> Iterator for IRStmtIter<T> {
    type Item = IRStmt<T>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(node) = self.stack.pop() {
            match node {
                IRStmt(IRStmtImpl::Seq(children), _) => {
                    // Reverse to preserve left-to-right order
                    self.stack.extend(children.into_iter().rev());
                }
                stmt => return Some(stmt),
            }
        }
        None
    }
}

impl<T> IntoIterator for IRStmt<T> {
    type Item = Self;

    type IntoIter = IRStmtIter<T>;

    fn into_iter(self) -> Self::IntoIter {
        IRStmtIter { stack: vec![self] }
    }
}

impl<'a, T> IntoIterator for &'a IRStmt<T> {
    type Item = Self;

    type IntoIter = IRStmtRefIter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a, T> IntoIterator for &'a mut IRStmt<T> {
    type Item = Self;

    type IntoIter = IRStmtRefMutIter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<I> FromIterator<IRStmt<I>> for IRStmt<I> {
    fn from_iter<T: IntoIterator<Item = IRStmt<I>>>(iter: T) -> Self {
        Self::seq(iter)
    }
}

impl<T> From<Call<T>> for IRStmt<T> {
    fn from(value: Call<T>) -> Self {
        Self(IRStmtImpl::ConstraintCall(value), Default::default())
    }
}
impl<T> From<Constraint<T>> for IRStmt<T> {
    fn from(value: Constraint<T>) -> Self {
        Self(IRStmtImpl::Constraint(value), Default::default())
    }
}
impl<T> From<Comment> for IRStmt<T> {
    fn from(value: Comment) -> Self {
        Self(IRStmtImpl::Comment(value), Default::default())
    }
}
impl<T> From<AssumeDeterministic> for IRStmt<T> {
    fn from(value: AssumeDeterministic) -> Self {
        Self(IRStmtImpl::AssumeDeterministic(value), Default::default())
    }
}
impl<T> From<Assert<T>> for IRStmt<T> {
    fn from(value: Assert<T>) -> Self {
        Self(IRStmtImpl::Assert(value), Default::default())
    }
}
impl<T> From<PostCond<T>> for IRStmt<T> {
    fn from(value: PostCond<T>) -> Self {
        Self(IRStmtImpl::PostCond(value), Default::default())
    }
}
impl<T> From<CondBlock<T>> for IRStmt<T> {
    fn from(value: CondBlock<T>) -> Self {
        Self(IRStmtImpl::CondBlock(value), Default::default())
    }
}
impl<T> From<Seq<T>> for IRStmt<T> {
    fn from(value: Seq<T>) -> Self {
        Self(IRStmtImpl::Seq(value), Default::default())
    }
}
impl<T> From<BlockComment<T>> for IRStmt<T> {
    fn from(value: BlockComment<T>) -> Self {
        Self(IRStmtImpl::BlockComment(value), Default::default())
    }
}

/// Error raised while lowering if the lowered statement was a conditionally emitted block what was
/// not resolved yet.
#[derive(Debug)]
pub struct UnresolvedCondBlockError;

impl std::fmt::Display for UnresolvedCondBlockError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "attempted to lower an unresolved conditionally emitted block"
        )
    }
}

impl std::error::Error for UnresolvedCondBlockError where Self: std::fmt::Debug {}

impl<T: LowerableExpr> LowerableStmt for IRStmt<T>
where
    CondBlock<T>: LowerableStmt,
{
    fn lower<L>(self, l: &L) -> haloumi_lowering::Result<()>
    where
        L: Lowering + ?Sized,
    {
        match self.0 {
            IRStmtImpl::ConstraintCall(call) => call.lower(l),
            IRStmtImpl::Constraint(constraint) => constraint.lower(l),
            IRStmtImpl::Comment(comment) => comment.lower(l),
            IRStmtImpl::AssumeDeterministic(ad) => ad.lower(l),
            IRStmtImpl::Assert(assert) => assert.lower(l),
            IRStmtImpl::PostCond(pc) => pc.lower(l),
            IRStmtImpl::CondBlock(cb) => cb.lower(l),
            IRStmtImpl::Seq(seq) => seq.lower(l),
            IRStmtImpl::BlockComment(block_comment) => block_comment.lower(l),
        }
    }
}

impl<T: Clone> Clone for IRStmt<T> {
    fn clone(&self) -> Self {
        match &self.0 {
            IRStmtImpl::ConstraintCall(call) => call.clone().into(),
            IRStmtImpl::Constraint(c) => c.clone().into(),
            IRStmtImpl::Comment(c) => c.clone().into(),
            IRStmtImpl::AssumeDeterministic(func_io) => func_io.clone().into(),
            IRStmtImpl::Assert(e) => e.clone().into(),
            IRStmtImpl::PostCond(e) => e.clone().into(),
            IRStmtImpl::CondBlock(e) => e.clone().into(),
            IRStmtImpl::Seq(stmts) => stmts.clone().into(),
            IRStmtImpl::BlockComment(block_comment) => block_comment.clone().into(),
        }
    }
}

impl<T: IRPrintable> IRPrintable for IRStmt<T> {
    fn fmt(&self, ctx: &mut crate::printer::IRPrinterCtx<'_, '_>) -> crate::printer::Result {
        match &self.0 {
            IRStmtImpl::ConstraintCall(call) => {
                ctx.fmt_call(call.callee(), call.inputs(), call.outputs(), None)
            }
            IRStmtImpl::Constraint(constraint) => {
                ctx.block(format!("assert/{}", constraint.op()).as_str(), |ctx| {
                    if constraint.lhs().depth() == 1 {
                        writeln!(ctx, " ")?;
                    }
                    constraint.lhs().fmt(ctx)?;
                    if constraint.rhs().depth() > 1 {
                        ctx.nl()?;
                    } else {
                        writeln!(ctx, " ")?;
                    }
                    constraint.rhs().fmt(ctx)
                })
            }
            IRStmtImpl::Comment(comment) => {
                ctx.nl()?;
                writeln!(ctx, "; {}", comment.value())
            }
            IRStmtImpl::AssumeDeterministic(assume_deterministic) => ctx
                .list_nl("assume-deterministic", |ctx| {
                    assume_deterministic.value().fmt(ctx)
                }),
            IRStmtImpl::Assert(assert) => ctx.block("assert", |ctx| assert.cond().fmt(ctx)),
            IRStmtImpl::Seq(seq) => {
                for stmt in seq.iter() {
                    stmt.fmt(ctx)?;
                }
                Ok(())
            }
            IRStmtImpl::CondBlock(cb) => ctx.block("emit-if", |ctx| {
                cb.cond().fmt(ctx)?;
                ctx.nl()?;
                cb.body().fmt(ctx)
            }),
            IRStmtImpl::PostCond(post_cond) => {
                ctx.block("post-cond", |ctx| post_cond.cond().fmt(ctx))
            }
            IRStmtImpl::BlockComment(block_comment) => {
                if let Some(comment) = block_comment.value() {
                    ctx.nl()?;
                    writeln!(ctx, "; {}", comment)?;
                }
                block_comment.body().fmt(ctx)
            }
        }
    }
}

/// Errors caused by failable map operations
#[derive(Debug, thiserror::Error)]
#[error(transparent)]
pub struct TryMapError(#[from] Box<dyn std::error::Error>);

#[cfg(test)]
mod test;
