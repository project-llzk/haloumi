//! Definition of the synthesizer.

use std::collections::HashSet;

use ff::Field;
use haloumi_core::{
    info_traits::{ConstraintSystemInfo, GroupInfo, SelectorInfo},
    query::{Advice, Fixed},
    synthesis::{GroupKey, SynthesizerLike},
    table::{Any, Column, RegionIndex, RegionStart},
};

use crate::{
    SynthesizedCircuit,
    eq_constraint::{EqConstraint, EqConstraintArg, EqConstraintGraph},
    error::Error,
    gates::Gate,
    groups::{GroupBuilder, Groups},
    io::{AdviceIO, InstanceIO},
    lookups::Lookup,
    regions::{FixedData, TableData},
};

/// Collects the information from the synthesis.
///
/// Use this struct to give information about the structure of the circuit during the call to
/// [`CircuitSynthesis::synthesize`](crate::CircuitSynthesis::synthesize). The synthesis of the circuit is divided in groups and
/// these are divided in regions. Groups can contain others groups inside them, forming a tree.
///
/// Before synthesis a default top-level group is initialized such that you don't need to do
/// anything with them if your use case doesn't need dividing the circuit into groups.
///
/// The circuit is represented as a table of cells divided into regions. The region boundaries are
/// represented by a set of columns and an interval of the rows of the table. Regions may overlap in absolute coordinates. During synthesis one region is active at a time.
///
/// Regions can represent lookup tables and these can only contain fixed columns.
///
/// Selector enables and explicit advice assignments are recorded at absolute rows.
/// Finalization combines them across regions before group placement.
pub struct Synthesizer<F: Field> {
    // Unique identifier wrt a driver instance for this synthesis process.
    id: usize,
    // Keeps track of the construction of the groups tree.
    groups: GroupBuilder,
    // Data for the columns containing fixed values.
    fixed: FixedData<F>,
    // Undirected graph of equality constraints between cells in the table.
    eq_constraints: EqConstraintGraph<F>,
    // A list of set of columns. Represents the regions that need to be converted into tables.
    // After a region has finished processing, if it was marked as a table the information about
    // it in the regions list is discarded and the set of columns that comprise the table is moved
    // to this list.
    tables: Vec<HashSet<Column<Fixed>>>,
    // This iterator yields indices for the regions inside the circuit. Each region has an unique
    // index. Regions marked as tables discard their index, that is reused for the next
    // region.
    next_index: Box<dyn Iterator<Item = RegionIndex>>,
}

impl<F: Field> Synthesizer<F> {
    pub(crate) fn new(id: usize) -> Self {
        Self {
            id,
            groups: Default::default(),
            fixed: Default::default(),
            eq_constraints: Default::default(),
            tables: Default::default(),
            next_index: Box::new((0..).map(RegionIndex::from)),
        }
    }

    /// Configures the IO of the circuit.
    pub(crate) fn configure_io(&mut self, advice_io: AdviceIO, instance_io: InstanceIO) {
        self.groups.add_root_io(&advice_io);
        self.groups.add_root_io(&instance_io);
    }

    /// Builds a [`SynthesizedCircuit`] with the information recollected about the circuit.
    pub(crate) fn build<CS>(
        mut self,
        cs: CS,
    ) -> Result<SynthesizedCircuit<F, CS::Polynomial>, Error>
    where
        CS: ConstraintSystemInfo<F> + 'static,
    {
        // A table loaded last has no subsequent region to finalize it.
        self.groups
            .regions_mut()
            .move_latest_to_tables(&mut self.tables);
        add_fixed_to_const_constraints(&mut self.eq_constraints, &self.fixed);

        let mut groups = self.groups.into_root().flatten();
        groups.propagate_selectors();
        groups.finalize_ownership()?;

        Ok(SynthesizedCircuit {
            recorded_rows_end: recorded_rows_end(&groups, &self.fixed, &self.eq_constraints)?,
            id: self.id,
            gates: cs.gates().into_iter().map(Gate::new).collect(),
            lookups: Lookup::load(&cs),
            eq_constraints: self.eq_constraints,
            tables: fill_tables(self.tables, &self.fixed)?,
            fixed: self.fixed,
            groups,
        })
    }
}

impl<F: Field> SynthesizerLike<F> for Synthesizer<F> {
    /// Enters a new region of the circuit.
    ///
    /// Panics if the synthesizer entered a region already and didn't exit.
    fn enter_region(
        &mut self,
        region_name: String,
        region_index: Option<RegionIndex>,
        region_start: Option<RegionStart>,
    ) {
        self.groups.regions_mut().push(
            || region_name,
            &mut self.next_index,
            &mut self.tables,
            region_index,
            region_start,
        );
    }

    /// Exits the current region of the circuit.
    ///
    /// Panics if the synthesizer didn't entered a region prior.
    fn exit_region(&mut self) {
        self.groups.regions_mut().commit();
    }

    /// Marks the given selector as enabled for the table row.
    fn enable_selector(&mut self, selector: &dyn SelectorInfo, row: usize) {
        self.groups.regions_mut().edit(|region| {
            region.enable_selector(selector, row);
        });
    }

    /// Process that inside the entered region the circuit assigned a value to an advice cell.
    fn on_advice_assigned(&mut self, advice: impl Into<Column<Advice>>, row: usize) {
        let advice = advice.into();
        self.groups.regions_mut().edit(|region| {
            region.update_extent(advice.into(), row);
        });
    }

    /// Process that inside the entered region the circuit assigned a value to a fixed cell.
    fn on_fixed_assigned(&mut self, fixed: impl Into<Column<Fixed>>, row: usize, value: F) {
        let fixed = fixed.into();
        // Assignments to fixed cells can happen outside a region so we write those on the last
        // region if available
        self.groups.regions_mut().edit(|region| {
            region.update_extent(fixed.into(), row);
        });
        self.fixed.assign_fixed(fixed, row, value);
    }

    /// Annotates that the two given cells have a copy constraint between them.
    fn copy(
        &mut self,
        from: impl Into<Column<Any>>,
        from_row: usize,
        to: impl Into<Column<Any>>,
        to_row: usize,
    ) {
        self.eq_constraints.add(EqConstraint::AnyToAny(
            from.into(),
            from_row,
            to.into(),
            to_row,
        ));
    }

    /// Annotates that starting from the given row the given fixed column has that value.
    fn fill_from_row(&mut self, column: impl Into<Column<Fixed>>, row: usize, value: F) {
        let column = column.into();
        log::debug!("fill_from_row{:?}", (column, row, value));
        self.fixed.blanket_fill(column, row, value);
        let r = self.groups.regions_mut();
        r.edit(|region| region.update_extent(column.into(), row));
    }

    /// Marks the current region as a table.
    fn mark_region_as_table(&mut self) {
        self.groups.regions_mut().mark_region()
    }

    /// Pushes a new namespace.
    fn push_namespace(&mut self, name: String) {
        self.groups
            .regions_mut()
            .edit(|region| region.push_namespace(|| name));
    }

    /// Pops the most recent namespace.
    fn pop_namespace(&mut self, name: Option<String>) {
        self.groups
            .regions_mut()
            .edit(|region| region.pop_namespace(name));
    }

    /// Enters a new group, pushing it to the top of the stack.
    ///
    /// This group is then the new active group.
    fn enter_group(&mut self, name: String, key: impl Into<GroupKey>) {
        log::debug!("Entering group '{name}'");
        self.groups.push(name, key.into())
    }

    /// Pops the active group from the stack and marks it as a children of the next group.
    ///
    /// The next group becomes the new active group.
    ///
    /// Panics if attempted to pop a group without pushing one prior.
    fn exit_group(&mut self, meta: impl GroupInfo) {
        for input in meta.inputs() {
            self.groups.add_input(input);
        }
        for output in meta.outputs() {
            self.groups.add_output(output);
        }
        log::debug!("Exiting group '{}'", self.groups.current().name());
        self.groups.pop();
    }
}

impl<F: Field> std::fmt::Debug for Synthesizer<F> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Synthesizer")
            .field("id", &self.id)
            .field("groups", &self.groups)
            .field("fixed", &self.fixed)
            .field("eq_constraints", &self.eq_constraints)
            .field("tables", &self.tables)
            .finish()
    }
}

/// Create TableData structures for lookup tables
fn fill_tables<F: Field>(
    tables: Vec<HashSet<Column<Fixed>>>,
    fixed: &FixedData<F>,
) -> Result<Vec<TableData<F>>, Error> {
    tables
        .into_iter()
        .map(|set| fixed.subset(set).map(TableData::new))
        .collect()
}

fn recorded_rows_end<F: Field>(
    groups: &Groups,
    fixed: &FixedData<F>,
    eq_constraints: &EqConstraintGraph<F>,
) -> Result<usize, Error> {
    let starts = groups.region_starts();
    let interface_rows = groups
        .iter()
        .flat_map(|g| g.inputs().iter().chain(g.outputs()))
        .map(|c| c.absolute(|i| starts[&i]).1);
    let copy_rows = eq_constraints
        .vertices()
        .into_iter()
        .filter_map(|v| match v {
            EqConstraintArg::Any(_, r) | EqConstraintArg::Fixed(_, r) => Some(r),
            EqConstraintArg::Const(_) => None,
        });
    groups
        .iter()
        .flat_map(|g| g.regions())
        .filter_map(|r| r.rows().last())
        .chain(groups.selectors().keys().copied())
        .chain(fixed.last_recorded_row())
        .chain(interface_rows)
        .chain(copy_rows)
        .max()
        .map_or(Ok(0), |last| last.checked_add(1).ok_or(Error::RowOverflow))
}

/// Add edges in the graph from fixed cells to their assigned values.
fn add_fixed_to_const_constraints<F: Field>(
    constraints: &mut EqConstraintGraph<F>,
    fixed: &FixedData<F>,
) {
    let fixed_cells = {
        constraints.vertices().into_iter().filter_map(|v| match v {
            EqConstraintArg::Any(col, row) => {
                let col: Option<Column<Fixed>> = col.try_into().ok();
                col.map(|col| (col, row))
            }
            _ => None,
        })
    };

    for (col, row) in fixed_cells {
        let value = fixed.resolve_fixed(col.index(), row);
        constraints.add(EqConstraint::FixedToConst(col, row, value));
    }
}
