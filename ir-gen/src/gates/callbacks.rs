//! Traits for passing custom behaviors for IR generation of PLONK gates.

use ff::Field;

use crate::gates::rewrite::GateRewritePattern;

/// User configuration for the lowering process of gates.
pub trait GateCallbacks<F, E> {
    /// Asks for a list of patterns that are checked before the default ones.
    fn patterns(&self) -> Vec<&dyn GateRewritePattern<F, E>>
    where
        F: Field;
}

/// Default gate callbacks.
pub(crate) struct DefaultGateCallbacks;

impl<F, E> GateCallbacks<F, E> for DefaultGateCallbacks {
    fn patterns(&self) -> Vec<&dyn GateRewritePattern<F, E>>
    where
        F: Field,
    {
        vec![]
    }
}

/// Basic gate callbacks container that stores a list of callbacks
/// on the heap.
pub struct SimpleGateCallbacks<F, E> {
    callbacks: Vec<Box<dyn GateRewritePattern<F, E>>>,
}

impl<F, E> SimpleGateCallbacks<F, E> {
    /// Creates a new instance.
    pub fn new() -> Self {
        Self {
            callbacks: Default::default(),
        }
    }

    /// Adds a new pattern to the list.
    pub fn add(&mut self, pattern: impl GateRewritePattern<F, E> + 'static) {
        self.callbacks.push(Box::new(pattern))
    }
}

impl<F, E> Default for SimpleGateCallbacks<F, E> {
    fn default() -> Self {
        Self::new()
    }
}

impl<F, E> GateCallbacks<F, E> for SimpleGateCallbacks<F, E> {
    fn patterns(&self) -> Vec<&dyn GateRewritePattern<F, E>>
    where
        F: Field,
    {
        self.callbacks.iter().map(|p| p.as_ref()).collect()
    }
}

impl<F, E> std::fmt::Debug for SimpleGateCallbacks<F, E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SimpleGateCallbacks")
            .field("callbacks", &self.callbacks.len())
            .finish()
    }
}
