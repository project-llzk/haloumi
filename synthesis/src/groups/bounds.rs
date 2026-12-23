//! Visibility of absolute cells in a finalized group.
use super::{Group, GroupKind};
use haloumi_core::table::{Any, Column};
use std::ops::RangeInclusive;

#[derive(Debug)]
pub(super) enum AdviceOwner {
    RootFallback,
    Region(usize),
    Overlap {
        // Ordered by region base to break ties within the group.
        regions: Vec<usize>,
        footprint_base: Option<usize>,
    },
}

impl AdviceOwner {
    pub(super) fn region_base(&self, group: &Group, cell: (usize, usize)) -> Option<usize> {
        match self {
            Self::RootFallback => None,
            Self::Region(base) => Some(*base),
            Self::Overlap {
                regions,
                footprint_base,
            } => regions
                .iter()
                .map(|&index| group.regions.region(index))
                .find(|region| region.assigned_advice().contains(&cell))
                .and_then(|region| region.start())
                .or(*footprint_base),
        }
    }
}

#[derive(Debug)]
pub(super) struct AdviceRange {
    pub(super) rows: RangeInclusive<usize>,
    pub(super) owner: AdviceOwner,
}

/// Cells visible to one concrete group.
#[derive(Debug, Copy, Clone)]
pub struct GroupBounds<'a> {
    pub(super) group: &'a Group,
}

impl<'a> GroupBounds<'a> {
    fn owned_range(self, col: usize, row: usize) -> Option<&'a AdviceRange> {
        let ranges = self.group.owned_advice.get(&col)?;
        let index = ranges.partition_point(|range| *range.rows.end() < row);
        ranges.get(index).filter(|range| range.rows.contains(&row))
    }

    /// Concrete group ID.
    pub fn id(self) -> usize {
        self.group.id
    }

    /// Whether this group owns an absolute advice cell.
    pub fn owns_advice(self, col: usize, row: usize) -> bool {
        // Every column seen during synthesis has a root-owned tail after its last region.
        // A column absent from the root's map is therefore entirely root-owned.
        match self.owned_range(col, row) {
            Some(range) => {
                matches!(range.owner, AdviceOwner::RootFallback)
                    || range.owner.region_base(self.group, (col, row)).is_some()
            }
            None => {
                self.group.kind == GroupKind::TopLevel
                    && !self.group.owned_advice.contains_key(&col)
            }
        }
    }

    /// Canonical region base for lowering a visible advice cell, including a callee's IO.
    pub fn advice_region_base(self, col: usize, row: usize) -> Option<usize> {
        self.owned_range(col, row)
            .and_then(|r| r.owner.region_base(self.group, (col, row)))
            .or_else(|| {
                self.group
                    .interface_cells
                    .get(&(Column::new(col, Any::Advice), row))
                    .copied()
                    .flatten()
            })
    }

    /// Whether the group can reference this absolute cell.
    pub fn within_bounds(self, cell: (Column<Any>, usize)) -> bool {
        self.group.interface_cells.contains_key(&cell)
            || (cell.0.is_advice() && self.owns_advice(cell.0.index(), cell.1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::groups::GroupBuilder;
    use haloumi_core::table::RegionIndex;

    #[test]
    fn parent_bounds_exclude_child_region_between_parent_regions() {
        let advice = Column::new(0, Any::Advice);
        let mut builder = GroupBuilder::new();
        let mut indices = (0..).map(RegionIndex::from);
        let mut tables = Vec::new();
        let mut add_region = |builder: &mut GroupBuilder, name: &str, start: usize| {
            let regions = builder.regions_mut();
            regions.push(|| name, &mut indices, &mut tables, None, None);
            regions
                .edit(|region| {
                    for row in start..start + 3 {
                        region.update_extent(advice, row);
                    }
                })
                .unwrap();
            regions.commit();
        };

        builder.push("A".into(), 1);
        add_region(&mut builder, "X", 0);
        builder.push("B".into(), 2);
        add_region(&mut builder, "Y", 3);
        builder.pop();
        add_region(&mut builder, "Z", 6);
        builder.pop();

        let mut groups = builder.into_root().flatten();
        groups.finalize_ownership().unwrap();
        let a = groups.iter().find(|g| g.name() == "A").unwrap().bounds();
        let b = groups.iter().find(|g| g.name() == "B").unwrap().bounds();
        for row in 0..9 {
            let in_y = (3..6).contains(&row);
            assert_eq!(a.within_bounds((advice, row)), !in_y, "A at row {row}");
            assert_eq!(b.within_bounds((advice, row)), in_y, "B at row {row}");
        }
    }
}
