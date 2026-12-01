//! Structs for handling lookups.

/// Lightweight representation of a lookup that is cheap to copy
#[derive(Debug, Copy, Clone)]
pub struct LookupData<'syn, E> {
    /// Name of the lookup.
    pub name: &'syn str,
    /// Expressions representing the arguments of the lookup.
    pub arguments: &'syn [E],
    /// Expressions representing the columns of the table.
    pub table: &'syn [E],
}

/// Determines which synthesized rows participate in a lookup.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LookupActivation {
    /// Use the legacy input-expression gating heuristic.
    Inferred,
    /// Check every input row.
    Always,
    /// Check rows where this selector is enabled.
    Selector(usize),
}
