//! Types related to groups.

use std::{
    borrow::Borrow,
    collections::{BTreeMap, HashMap, HashSet},
    ops::{Deref, DerefMut},
};

#[cfg(any(test, feature = "arbitrary"))]
use quickcheck::Arbitrary;

use ff::Field;

use crate::io::{AdviceIO, CircuitIO, IOCell, InstanceIO};
use haloumi_core::{
    expressions::ExprBuilder,
    query::{Advice, Instance},
    table::{Any, Cell, Column, ColumnType, RegionIndex, Rotation, RotationExt},
};

use super::regions::{RegionData, Regions};

mod bounds;
pub use bounds::GroupBounds;

/// Alias to the type representing any group key.
pub type GroupKey = u64;

/// A group can either represent the circuit itself (the top level)
/// or a group declared during synthesis, identified by its key.
#[derive(Debug, Copy, Clone, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub enum GroupKind {
    /// Top-level group, the entry point of the circuit.
    TopLevel,
    /// An inner group, identified by its key.
    Group(GroupKey),
}

/// A cell that could be either assigned during synthesis or declared as circuit IO.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum GroupCell {
    /// A cell that comes from an assigned cell during synthesis.
    Assigned(Cell),
    /// An instance cell that was declared as part of the circuit's IO.
    InstanceIO(IOCell<Instance>),
    /// An advice cell that was declared as part of the circuit's IO.
    AdviceIO(IOCell<Advice>),
}

impl GroupCell {
    /// Converts the cell into a query to it represented by an expression.
    pub fn to_expr<F: Field, E: ExprBuilder<F>>(self) -> E {
        match self {
            GroupCell::Assigned(cell) => cell.column.query_cell(Rotation::cur()),
            GroupCell::InstanceIO((column, _)) => column.query_cell(Rotation::cur()),
            GroupCell::AdviceIO((column, _)) => column.query_cell(Rotation::cur()),
        }
    }

    /// Returns the cell's row.
    pub fn row(&self) -> usize {
        match self {
            GroupCell::Assigned(cell) => cell.row_offset,
            GroupCell::InstanceIO(cell) => cell.1,
            GroupCell::AdviceIO(cell) => cell.1,
        }
    }

    /// Returns the region index of the cell if it's available.
    pub fn region_index(&self) -> Option<RegionIndex> {
        match self {
            GroupCell::Assigned(cell) => Some(cell.region_index),
            _ => None,
        }
    }

    /// Absolute column and row, using the assigning region's base for a region-relative label.
    pub fn absolute(
        &self,
        base: impl FnOnce(RegionIndex) -> usize,
    ) -> (haloumi_core::table::Column<Any>, usize) {
        match self {
            Self::Assigned(c) => (c.column, base(c.region_index) + c.row_offset),
            Self::InstanceIO((col, row)) => ((*col).into(), *row),
            Self::AdviceIO((col, row)) => ((*col).into(), *row),
        }
    }

    /// Returns true if the cell is from a Fixed column.
    pub fn is_fixed(&self) -> bool {
        match self {
            GroupCell::Assigned(cell) => *cell.column.column_type() == Any::Fixed,
            GroupCell::InstanceIO(_) | GroupCell::AdviceIO(_) => false,
        }
    }
}

impl From<Cell> for GroupCell {
    fn from(value: Cell) -> Self {
        Self::Assigned(value)
    }
}

impl From<IOCell<Instance>> for GroupCell {
    fn from(value: IOCell<Instance>) -> Self {
        Self::InstanceIO(value)
    }
}

impl From<IOCell<Advice>> for GroupCell {
    fn from(value: IOCell<Advice>) -> Self {
        Self::AdviceIO(value)
    }
}

/// Shared implementation of a group.
#[derive(Debug)]
pub struct GroupBase {
    kind: GroupKind,
    name: Option<String>,
    inputs: Vec<GroupCell>,
    outputs: Vec<GroupCell>,
    regions: Regions,
}

impl GroupBase {
    /// Constructs an empty top-level group.
    fn top_level() -> Self {
        Self {
            kind: GroupKind::TopLevel,
            name: None,
            inputs: Default::default(),
            outputs: Default::default(),
            regions: Default::default(),
        }
    }

    /// Constructs an named empty group.
    fn empty(name: String, key: GroupKey) -> Self {
        Self {
            kind: GroupKind::Group(key),
            name: Some(name),
            inputs: Default::default(),
            outputs: Default::default(),
            regions: Default::default(),
        }
    }

    /// Returns a list of region data.
    pub fn regions(&self) -> Vec<RegionData<'_>> {
        self.regions.regions()
    }

    /// Returns the name of the group.
    pub fn name(&self) -> &str {
        if self.kind == GroupKind::TopLevel {
            return "Main";
        }
        self.name
            .as_deref()
            .and_then(|s| (!s.is_empty()).then_some(s))
            .unwrap_or("unnamed_group")
    }
}

/// A flat read-only representation of a group.
///
/// The parent-children relation is represented by indices on a vector instead.
#[derive(Debug)]
pub struct Group {
    base: GroupBase,
    children: Vec<usize>,
    id: usize,
    owned_advice: HashMap<usize, Vec<bounds::AdviceRange>>,
    interface_cells: HashMap<(Column<Any>, usize), Option<usize>>,
}

impl Group {
    fn with_children(id: usize, base: GroupBase, children: Vec<usize>) -> Self {
        // Sanity check; if group is top level there cannot be any assigned cells.
        if base.kind == GroupKind::TopLevel {
            assert!(
                base.inputs
                    .iter()
                    .all(|i| !matches!(i, GroupCell::Assigned(_))),
                "Cannot assign input cells in the top level"
            );
            assert!(
                base.outputs
                    .iter()
                    .all(|i| !matches!(i, GroupCell::Assigned(_))),
                "Cannot assign output cells in the top level"
            );
        }
        Self {
            base,
            children,
            id,
            owned_advice: HashMap::new(),
            interface_cells: HashMap::new(),
        }
    }

    /// Visibility and ownership information for this concrete group.
    pub fn bounds(&self) -> GroupBounds<'_> {
        GroupBounds { group: self }
    }

    ///// Returns the regions' rows
    //pub fn region_rows<'a, 'io, 'fq, F: Field>(
    //    &'a self,
    //    advice_io: &'io AdviceIO,
    //    instance_io: &'io InstanceIO,
    //    fqr: &'fq dyn FixedQueryResolver<F>,
    //) -> Vec<RegionRow<'a, 'io, 'fq, F>> {
    //    self.regions()
    //        .into_iter()
    //        .flat_map(move |r| {
    //            r.rows()
    //                .map(move |row| RegionRow::new(r, row, advice_io, instance_io, fqr))
    //        })
    //        .collect()
    //}

    /// Returns the inputs of the group.
    pub fn inputs(&self) -> &[GroupCell] {
        &self.inputs
    }

    /// Returns the outputs of the group.
    pub fn outputs(&self) -> &[GroupCell] {
        &self.outputs
    }

    /// Returns the group objects of the children
    pub fn children<'a>(&'a self, groups: &'a [Group]) -> Vec<(usize, &'a Group)> {
        self.children
            .iter()
            .copied()
            .map(|idx| (idx, groups.get(idx).unwrap()))
            .collect()
    }

    /// Returns the group key
    pub fn key(&self) -> Option<GroupKey> {
        match self.kind {
            GroupKind::TopLevel => None,
            GroupKind::Group(group_key_instance) => Some(group_key_instance),
        }
    }
}

impl Deref for Group {
    type Target = GroupBase;

    fn deref(&self) -> &Self::Target {
        &self.base
    }
}

impl DerefMut for Group {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.base
    }
}

/// A collection of groups.
///
/// It is represented with a newtype to be able to add methods to this type.
#[derive(Debug)]
pub struct Groups {
    groups: Vec<Group>,
    selectors: BTreeMap<usize, crate::selector::SelectorSet>,
}

impl Groups {
    /// Circuit-wide selector assignments by absolute row.
    pub fn selectors(&self) -> &BTreeMap<usize, crate::selector::SelectorSet> {
        &self.selectors
    }

    pub(crate) fn finalize_ownership(&mut self) -> Result<(), crate::error::Error> {
        use bounds::AdviceOwner;
        use std::collections::BTreeSet;
        // Split only at footprint boundaries. Assignments matter where footprints overlap.
        type RegionOwner = (usize, usize, usize);
        #[derive(Default)]
        struct Boundary {
            enter: Vec<RegionOwner>,
            leave: Vec<RegionOwner>,
        }
        let mut columns = BTreeMap::<usize, BTreeMap<usize, Boundary>>::new();
        for (id, group) in self.iter().enumerate() {
            for (index, region) in group.regions().into_iter().enumerate() {
                let rows = region.rows();
                let owner = (id, rows.start, index);
                for col in region.columns().iter().filter(|c| c.is_advice()) {
                    let events = columns.entry(col.index()).or_default();
                    events.entry(rows.start).or_default().enter.push(owner);
                    events.entry(rows.end).or_default().leave.push(owner);
                }
            }
        }
        let root = self.len() - 1;
        // Only exposed advice cells need their region base copied to another group.
        let mut interface_groups = BTreeMap::new();
        let starts = self.region_starts();
        for id in 0..self.len() {
            let mut interface: HashSet<_> = self[id]
                .children(self)
                .into_iter()
                .flat_map(|(_, g)| g.inputs().iter().chain(g.outputs()))
                .map(|c| c.absolute(|i| starts[&i]))
                .collect();
            interface.extend(
                self[id]
                    .inputs()
                    .iter()
                    .chain(self[id].outputs())
                    .map(|c| c.absolute(|i| starts[&i])),
            );
            for &(col, row) in &interface {
                if col.is_advice() {
                    interface_groups
                        .entry((col.index(), row))
                        .or_insert_with(Vec::new)
                        .push(id);
                }
            }
            let group = &mut self.groups[id];
            group.interface_cells = interface.into_iter().map(|cell| (cell, None)).collect();
        }

        for (col, mut events) in columns {
            events.entry(0).or_default(); // Include the root-owned prefix before the first region.
            let mut active = BTreeSet::new();
            let mut events = events.into_iter().peekable();
            while let Some((row, boundary)) = events.next() {
                for region in boundary.leave {
                    active.remove(&region);
                }
                active.extend(boundary.enter);
                let end = events.peek().map_or(usize::MAX, |(next, _)| next - 1);
                let mut owners = Vec::new();
                match active.len() {
                    0 => owners.push((root, AdviceOwner::RootFallback)),
                    1 => {
                        let &(id, base, _) = active.first().unwrap();
                        owners.push((id, AdviceOwner::Region(base)));
                    }
                    _ => {
                        let mut by_group = BTreeMap::new();
                        for &(id, _, index) in &active {
                            by_group.entry(id).or_insert_with(Vec::new).push(index);
                        }
                        let single_group = by_group.len() == 1;
                        for (id, regions) in by_group {
                            let footprint_base = single_group
                                .then(|| self[id].regions.region(regions[0]).rows().start);
                            owners.push((
                                id,
                                AdviceOwner::Overlap {
                                    regions,
                                    footprint_base,
                                },
                            ));
                        }
                    }
                }
                // Across groups, every row of an overlap must have exactly one explicit owner.
                if owners.len() > 1 {
                    for row in row..=end {
                        let mut assigned = owners
                            .iter()
                            .filter(|(id, owner)| {
                                owner.region_base(&self[*id], (col, row)).is_some()
                            })
                            .map(|(id, _)| *id);
                        let groups = match (assigned.next(), assigned.next()) {
                            (Some(_), None) => continue,
                            (Some(first), Some(second)) => {
                                [first, second].into_iter().chain(assigned).collect()
                            }
                            _ => owners.iter().map(|(id, _)| *id).collect(),
                        };
                        return Err(crate::error::Error::AmbiguousOwnership { col, row, groups });
                    }
                }
                for (&(_, row), groups) in interface_groups.range((col, row)..=(col, end)) {
                    let base = owners
                        .iter()
                        .find_map(|(id, owner)| owner.region_base(&self[*id], (col, row)));
                    for &id in groups {
                        self.groups[id]
                            .interface_cells
                            .insert((Column::new(col, Any::Advice), row), base);
                    }
                }
                for (id, owner) in owners {
                    self.groups[id].owned_advice.entry(col).or_default().push(
                        bounds::AdviceRange {
                            rows: row..=end,
                            owner,
                        },
                    );
                }
            }
        }
        Ok(())
    }
}

impl Groups {
    /// Give each region the circuit-wide selector values on the physical rows it covers.
    pub(crate) fn propagate_selectors(&mut self) {
        let mut by_row: BTreeMap<usize, crate::selector::SelectorSet> = BTreeMap::new();
        for group in &self.groups {
            for region in group.regions() {
                for (&row, selectors) in region.enabled_selectors() {
                    by_row.entry(row).or_default().union_with(selectors);
                }
            }
        }
        for group in &mut self.groups {
            group.regions.apply_selectors(&by_row);
        }
        self.selectors = by_row;
    }

    /// Returns a mapping between the region indices and their starting rows.
    pub fn region_starts(&self) -> HashMap<RegionIndex, usize> {
        self.groups
            .iter()
            .flat_map(|g| g.regions())
            .map(|r| {
                let idx = r
                    .index()
                    .unwrap_or_else(|| panic!("Region {r:?} does not have an index"));

                (idx, r.start().unwrap_or_default())
            })
            .collect()
    }

    /// Returns information about the groups inputs and outputs.
    pub fn groups_io(&self) -> GroupsIO {
        /// Constructs a CircuitIO of advice cells.
        fn mk_advice_io(
            inputs: &[GroupCell],
            outputs: &[GroupCell],
            regions: &HashMap<RegionIndex, usize>,
        ) -> crate::io::AdviceIO {
            let filter_fn = |input: &GroupCell| -> Option<IOCell<Advice>> {
                match input {
                    GroupCell::Assigned(cell) => match cell.column.column_type() {
                        Any::Advice => {
                            let row = cell.row_offset + regions[&cell.region_index];
                            Some((cell.column.try_into().unwrap(), row))
                        }
                        Any::Instance => None,
                        Any::Fixed => unreachable!(),
                    },
                    GroupCell::InstanceIO(_) => None,
                    GroupCell::AdviceIO(cell) => Some(*cell),
                }
            };
            CircuitIO::new_from_iocells(
                inputs.iter().filter_map(filter_fn),
                outputs.iter().filter_map(filter_fn),
            )
        }

        /// Constructs a CircuitIO of instance cells.
        fn mk_instance_io(
            inputs: &[GroupCell],
            outputs: &[GroupCell],
            regions: &HashMap<RegionIndex, usize>,
        ) -> crate::io::InstanceIO {
            let filter_fn = |input: &GroupCell| -> Option<IOCell<Instance>> {
                match input {
                    GroupCell::Assigned(cell) => match cell.column.column_type() {
                        Any::Instance => {
                            let row = cell.row_offset + regions[&cell.region_index];
                            Some((cell.column.try_into().unwrap(), row))
                        }
                        Any::Advice => None,
                        Any::Fixed => unreachable!(),
                    },
                    GroupCell::InstanceIO(cell) => Some(*cell),
                    GroupCell::AdviceIO(_) => None,
                }
            };
            CircuitIO::new_from_iocells(
                inputs.iter().filter_map(filter_fn),
                outputs.iter().filter_map(filter_fn),
            )
        }

        let mut io = GroupsIO {
            advice_io: Default::default(),
            instance_io: Default::default(),
        };

        let regions = self.region_starts();
        for (idx, group) in self.iter().enumerate() {
            let advice_io = mk_advice_io(group.inputs(), group.outputs(), &regions);
            let instance_io = mk_instance_io(group.inputs(), group.outputs(), &regions);

            io.advice_io.insert(idx, advice_io);
            io.instance_io.insert(idx, instance_io);
        }

        io
    }
}

impl AsRef<[Group]> for Groups {
    fn as_ref(&self) -> &[Group] {
        self.groups.as_ref()
    }
}

impl Borrow<[Group]> for Groups {
    fn borrow(&self) -> &[Group] {
        self.as_ref()
    }
}

impl Deref for Groups {
    type Target = Vec<Group>;

    fn deref(&self) -> &Self::Target {
        &self.groups
    }
}

/// Contains information about the groups input and output cells.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GroupsIO {
    advice_io: HashMap<usize, AdviceIO>,
    instance_io: HashMap<usize, InstanceIO>,
}

#[cfg(any(test, feature = "arbitrary"))]
impl Arbitrary for GroupsIO {
    fn arbitrary(g: &mut quickcheck::Gen) -> Self {
        let len = usize::arbitrary(g) % (g.size().min(4) + 1);
        Self {
            advice_io: (0..len)
                .map(|index| (index, AdviceIO::arbitrary(g)))
                .collect(),
            instance_io: (0..len)
                .map(|index| (index, InstanceIO::arbitrary(g)))
                .collect(),
        }
    }
}

impl GroupsIO {
    /// Returns the advice IO cells for the given group.
    ///
    /// # Panics
    ///
    /// If the group number is not in the mapping.
    pub fn advice_io(&self, group: usize) -> &AdviceIO {
        &self.advice_io[&group]
    }

    /// Returns the intsnace IO cells for the given group.
    ///
    /// # Panics
    ///
    /// If the group number is not in the mapping.
    pub fn instance_io(&self, group: usize) -> &InstanceIO {
        &self.instance_io[&group]
    }
}

#[cfg(all(test, feature = "serde"))]
mod serde_tests {
    use super::*;
    use quickcheck_macros::quickcheck;

    fn round_trip<T: serde::Serialize + serde::de::DeserializeOwned>(value: T) -> T {
        serde_json::from_slice(&serde_json::to_vec(&value).unwrap()).unwrap()
    }

    #[quickcheck]
    fn groups_io_round_trips(value: GroupsIO) {
        let decoded = round_trip(value.clone());
        assert_eq!(value.advice_io.len(), decoded.advice_io.len());
        assert_eq!(value.instance_io.len(), decoded.instance_io.len());
        for (key, io) in &value.advice_io {
            let other = &decoded.advice_io[key];
            assert_eq!(io.inputs(), other.inputs());
            assert_eq!(io.outputs(), other.outputs());
        }
        for (key, io) in &value.instance_io {
            let other = &decoded.instance_io[key];
            assert_eq!(io.inputs(), other.inputs());
            assert_eq!(io.outputs(), other.outputs());
        }
    }
}

/// Represents a piece of the circuit's constraint system.
///
/// Is meant to be used for constructing the call graph. For
/// lowering use [`Groups`] instead.
/// Has a set of regions of the circuit that represents what gates
/// are enabled in it.
///
/// Can have children blocks that represent subpieces of the logic.
/// The boundary between parent and children is determined by the groups
/// the circuit declares during synthesis.
#[derive(Debug)]
pub(crate) struct GroupTree {
    base: GroupBase,
    children: Vec<GroupTree>,
}

impl GroupTree {
    /// Constructs an empty top-level group.
    fn top_level() -> Self {
        Self {
            base: GroupBase::top_level(),
            children: Default::default(),
        }
    }

    /// Constructs an empty group
    fn new(name: String, key: GroupKey) -> Self {
        Self {
            base: GroupBase::empty(name, key),
            children: Default::default(),
        }
    }

    fn flatten_impl(self, groups: &mut Vec<Group>) {
        let mut child_indices = vec![];
        for child in self.children {
            child.flatten_impl(groups);
            child_indices.push(groups.len() - 1);
        }
        groups.push(Group::with_children(groups.len(), self.base, child_indices));
    }

    /// Transforms the tree into a read-only flat representation.
    pub fn flatten(self) -> Groups {
        let mut groups = vec![];
        self.flatten_impl(&mut groups);
        Groups {
            groups,
            selectors: Default::default(),
        }
    }
}

impl Deref for GroupTree {
    type Target = GroupBase;

    fn deref(&self) -> &Self::Target {
        &self.base
    }
}

impl DerefMut for GroupTree {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.base
    }
}

/// Manages the creation of groups during synthesis.
///
/// Starts with a top level group and automatically handles parent-children relations during
/// construction. New children are pushed into a stack until they are completely built.
/// Once completed they get added to the list of children of the next group in the stack.
///
/// The root group owned by the builder is always a top-level block.
#[derive(Debug)]
pub(crate) struct GroupBuilder {
    root: GroupTree,
    stack: Vec<GroupTree>,
}

impl GroupBuilder {
    /// Creates a builder with a top-level group as the root block.
    pub fn new() -> Self {
        Self {
            root: GroupTree::top_level(),
            stack: vec![],
        }
    }

    /// Returns a mutable reference to the group that is currently being built.
    /// Private to ensure that only the builder can mutate the groups.
    #[inline]
    pub fn current(&self) -> &GroupTree {
        if self.stack.is_empty() {
            &self.root
        } else {
            self.stack.last().unwrap()
        }
    }

    /// Returns a mutable reference to the group that is currently being built.
    /// Private to ensure that only the builder can mutate the groups.
    #[inline]
    fn current_mut(&mut self) -> &mut GroupTree {
        if self.stack.is_empty() {
            &mut self.root
        } else {
            self.stack.last_mut().unwrap()
        }
    }

    /// Returns the root and consumes the builder.
    ///
    /// Panics if there are pending groups on the stack.
    pub fn into_root(self) -> GroupTree {
        assert!(self.stack.is_empty(), "Builder has pending groups");
        self.root
    }

    /// Pushes a new group group into the stack.
    pub fn push(&mut self, name: String, key: GroupKey) {
        self.stack.push(GroupTree::new(name, key))
    }

    /// Pops the top of the stack and moves it to the list of children of the parent element.
    ///
    /// Panics if the stack is empty.
    pub fn pop(&mut self) {
        assert!(!self.stack.is_empty(), "No pending groups");
        let g = self.stack.pop().unwrap();
        self.current_mut().children.push(g);
    }

    /// Adds a cell to the current group's list of inputs.
    ///
    /// If the cell is a fixed cell it is ignored.
    pub fn add_input(&mut self, cell: impl Into<GroupCell>) {
        let cell = cell.into();
        if !cell.is_fixed() {
            self.current_mut().inputs.push(cell)
        }
    }

    /// Adds a cell to the current group's list of outputs.
    ///
    /// If the cell is a fixed cell it is ignored.
    pub fn add_output(&mut self, cell: impl Into<GroupCell>) {
        let cell = cell.into();
        if !cell.is_fixed() {
            self.current_mut().outputs.push(cell)
        }
    }

    /// Adds to the list of input and output cells of the top-level block.
    pub fn add_root_io<C: ColumnType>(&mut self, io: &CircuitIO<C>)
    where
        IOCell<C>: Into<GroupCell>,
    {
        self.root
            .inputs
            .extend(io.inputs().iter().copied().map(Into::into));
        self.root
            .outputs
            .extend(io.outputs().iter().copied().map(Into::into));
    }

    /// Returns a mutable reference to the regions in the current group.
    pub fn regions_mut(&mut self) -> &mut Regions {
        &mut self.current_mut().regions
    }
}

impl Default for GroupBuilder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use haloumi_core::{info_traits::SelectorInfo, table::Column};

    struct Selector;
    impl SelectorInfo for Selector {
        fn id(&self) -> usize {
            0
        }
    }

    fn overlapping_groups(child_rows: &[usize], separate: bool) -> Groups {
        let mut builder = GroupBuilder::new();
        let mut indices = (0..).map(RegionIndex::from);
        let mut tables = Vec::new();
        let mut add_region = |builder: &mut GroupBuilder, rows: &[usize]| {
            let regions = builder.regions_mut();
            regions.push(|| "overlap", &mut indices, &mut tables, None, None);
            regions
                .edit(|r| {
                    for &row in rows {
                        r.update_extent(Column::new(0, Any::Advice), row);
                    }
                })
                .unwrap();
            regions.commit();
        };
        add_region(&mut builder, &[0, 4]);
        if separate {
            builder.push("child".into(), 1);
        }
        add_region(&mut builder, child_rows);
        if separate {
            builder.pop();
        }
        builder.into_root().flatten()
    }

    #[test]
    fn assignment_overrides_footprint_and_outside_defaults_to_root() {
        let mut groups = overlapping_groups(&[1, 2], true);
        groups.groups[0]
            .base
            .outputs
            .push(GroupCell::AdviceIO((Column::new(0, Advice), 2)));
        groups.finalize_ownership().unwrap();
        let child = groups[0].bounds();
        let root = groups[1].bounds();
        assert!(root.within_bounds((Column::new(0, Any::Advice), 2)));
        assert!(!root.owns_advice(0, 2));
        assert_eq!(root.advice_region_base(0, 2), Some(1));
        assert!(root.owns_advice(1, usize::MAX));
        assert!(!child.owns_advice(1, usize::MAX));
        assert!(!root.within_bounds((Column::new(0, Any::Advice), 1)));
        assert_eq!(root.advice_region_base(0, 1), None);
        for (row, child_owns, base) in [(1, true, Some(1)), (3, false, Some(0)), (5, false, None)] {
            assert_eq!(child.owns_advice(0, row), child_owns);
            assert_eq!(root.owns_advice(0, row), !child_owns);
            let owner = if child_owns { child } else { root };
            assert_eq!(owner.advice_region_base(0, row), base);
        }
    }

    #[test]
    fn only_distinct_groups_compete_for_unassigned_cells() {
        let mut groups = overlapping_groups(&[1, 3], true);
        assert!(matches!(
            groups.finalize_ownership(),
            Err(crate::error::Error::AmbiguousOwnership { col: 0, row: 2, .. })
        ));
        let mut groups = overlapping_groups(&[1, 3], false);
        groups.finalize_ownership().unwrap();
        let bounds = groups[0].bounds();
        assert!(bounds.owns_advice(0, 2));
        assert_eq!(bounds.advice_region_base(0, 1), Some(1));
        assert_eq!(bounds.advice_region_base(0, 2), Some(0));
    }

    #[test]
    fn duplicate_advice_assignment_across_groups_is_ambiguous() {
        let mut groups = overlapping_groups(&[0], true);
        assert!(matches!(
            groups.finalize_ownership(),
            Err(crate::error::Error::AmbiguousOwnership { col: 0, row: 0, groups })
                if groups == [0, 1]
        ));
    }

    #[test]
    fn selector_enabled_in_child_is_visible_on_shared_row_in_parent() {
        let mut builder = GroupBuilder::new();
        let mut indices = (0..).map(RegionIndex::from);
        let mut tables = Vec::new();

        let parent = builder.regions_mut();
        parent.push(|| "fixed", &mut indices, &mut tables, None, Some(0.into()));
        parent
            .edit(|r| r.update_extent(Column::new(0, Any::Fixed), 1))
            .unwrap();
        parent.commit();

        builder.push("child".into(), 1);
        let child = builder.regions_mut();
        child.push(
            || "selector",
            &mut indices,
            &mut tables,
            None,
            Some(1.into()),
        );
        child.edit(|r| r.enable_selector(&Selector, 1)).unwrap();
        child.commit();
        builder.pop();

        let mut groups = builder.into_root().flatten();
        groups.propagate_selectors();

        let parent = groups.iter().find(|g| g.name() == "Main").unwrap();
        let region = parent.regions()[0];
        assert!(region.selectors_enabled_for_row(1).contains(Selector.id()));
        assert!(region.selectors_enabled_for_row(0).is_empty());
    }
}
