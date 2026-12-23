use crate::regions::RegionResolutionError;
use crate::resolvers::{
    ChallengeResolver, FixedQueryResolver, QueryResolver, ResolutionError, ResolvedQuery,
    ResolvedSelector, SelectorResolver,
};
use ff::Field;
use haloumi_core::slot::{Slot as FuncIO, arg::ArgNo, output::OutputId as FieldId};
use haloumi_core::{
    info_traits::{ChallengeInfo, QueryInfo, SelectorInfo},
    query::{Advice, Fixed, Instance},
    table::{Any, Column, ColumnType, Rotation},
};
use haloumi_synthesis::io::{AdviceIO, CircuitIO, IOCell, InstanceIO};
use haloumi_synthesis::{groups::GroupBounds, selector::SelectorSet};
use std::collections::BTreeMap;

pub(crate) fn rotated_row(
    row: usize,
    rotation: Rotation,
    minimum_domain: usize,
) -> Result<usize, RegionResolutionError> {
    row.checked_add_signed(rotation as isize)
        .filter(|&target| rotation == 0 || target < minimum_domain)
        .ok_or(RegionResolutionError::UnknownRotation { row, rotation })
}

/// When resolving a query it is possible that the same cell is in the input and the output set.
/// This enum configures what kind will be chosen in the case of conflicting.
///
/// The default priority is outputs.
#[derive(Debug, Copy, Clone, Default)]
pub enum ResolutionPriority {
    Input,
    #[default]
    Output,
}

#[derive(Copy, Clone)]
pub struct Row<'io, 'fq, F: Field> {
    pub(super) row: usize,
    advice_io: &'io AdviceIO,
    instance_io: &'io InstanceIO,
    pub(super) fqr: &'fq dyn FixedQueryResolver<F>,
    priority: ResolutionPriority,
    bounds: Option<GroupBounds<'io>>,
    layout: Option<(&'io BTreeMap<usize, SelectorSet>, usize)>,
}

impl<'io, 'fq, F: Field> Row<'io, 'fq, F> {
    pub fn new(
        row: usize,
        advice_io: &'io AdviceIO,
        instance_io: &'io InstanceIO,
        fqr: &'fq dyn FixedQueryResolver<F>,
    ) -> Self {
        Self {
            fqr,
            row,
            advice_io,
            instance_io,
            priority: Default::default(),
            layout: None,
            bounds: None,
        }
    }

    pub(crate) fn with_layout(
        mut self,
        selectors: &'io BTreeMap<usize, SelectorSet>,
        minimum_domain: usize,
    ) -> Self {
        self.layout = Some((selectors, minimum_domain));
        self
    }

    pub(crate) fn for_group(mut self, bounds: GroupBounds<'io>) -> Self {
        self.bounds = Some(bounds);
        self
    }

    fn require_visible(
        &self,
        kind: Any,
        col: usize,
        row: usize,
    ) -> Result<(), RegionResolutionError> {
        let column = Column::new(col, kind);
        if let Some(bounds) = self.bounds {
            if !bounds.within_bounds((column, row)) {
                return Err(RegionResolutionError::Inaccessible {
                    column,
                    row,
                    group: bounds.id(),
                });
            }
        }
        Ok(())
    }

    pub(crate) fn at(mut self, row: usize) -> Self {
        self.row = row;
        self
    }

    /// Changes the priority to inputs.
    pub fn prioritize_inputs(mut self) -> Self {
        self.priority = ResolutionPriority::Input;
        self
    }

    /// Changes the priority to outputs.
    pub fn prioritize_outputs(mut self) -> Self {
        self.priority = ResolutionPriority::Output;
        self
    }

    pub(super) fn resolve_rotation(
        &self,
        rotation: Rotation,
    ) -> Result<usize, RegionResolutionError> {
        rotated_row(
            self.row,
            rotation,
            self.layout.map_or(usize::MAX, |(_, size)| size),
        )
    }

    fn resolve_as<O: From<usize> + Into<FuncIO>, C: ColumnType>(
        &self,
        io: &[IOCell<C>],
        col: usize,
        rot: usize,
    ) -> Option<FuncIO> {
        let target_cell = (col, rot);
        io.iter()
            .map(|(col, row)| (col.index(), *row))
            .enumerate()
            .find_map(|(idx, cell)| {
                if cell == target_cell {
                    Some(O::from(idx))
                } else {
                    None
                }
            })
            .map(Into::into)
    }

    /// Resolves the query of the given column type.
    ///
    /// If the cell was detected as part of the IO returns [`FuncIO::Arg`] or [`FuncIO::Output`].
    /// Otherwise returns the fallback value if given. Otherwise fails.
    fn resolve<C: ColumnType>(
        &self,
        io: &CircuitIO<C>,
        col: usize,
        rot: usize,
        fallback: Option<FuncIO>,
    ) -> Result<FuncIO, RegionResolutionError> {
        let as_input = self.resolve_as::<ArgNo, C>(io.inputs(), col, rot);
        let as_output = self.resolve_as::<FieldId, C>(io.outputs(), col, rot);

        Ok(match (as_input, as_output) {
            (None, None) => {
                fallback.ok_or_else(|| RegionResolutionError::MissingFallbackValue {
                    type_name: std::any::type_name::<C>(),
                    col,
                    rot,
                })?
            }
            (None, Some(r)) => r,
            (Some(r), None) => r,
            // Cell is both input and output so we need to decide based on priority.
            (Some(input), Some(output)) => match self.priority {
                ResolutionPriority::Input => input,
                ResolutionPriority::Output => output,
            },
        })
    }

    fn step_advice_io(&self, io: FuncIO) -> FuncIO {
        match io {
            FuncIO::Arg(arg_no) => (arg_no.offset_by(self.instance_io.inputs().len())).into(),
            FuncIO::Output(field_id) => {
                (field_id.offset_by(self.instance_io.outputs().len())).into()
            }
            io => io,
        }
    }
}

impl<F: Field> QueryResolver<F> for Row<'_, '_, F> {
    fn resolve_fixed_query(
        &self,
        query: &dyn QueryInfo<Kind = Fixed>,
    ) -> Result<ResolvedQuery<F>, ResolutionError> {
        let value = match self.resolve_rotation(query.rotation()) {
            Ok(row) => self.fqr.resolve_query(query, row)?,
            Err(wrap) => self.fqr.uniform_value(query.column_index()).ok_or(wrap)?,
        };
        Ok(ResolvedQuery::Lit(value))
    }

    fn resolve_advice_query(
        &self,
        query: &dyn QueryInfo<Kind = Advice>,
    ) -> Result<ResolvedQuery<F>, ResolutionError> {
        let row = self.resolve_rotation(query.rotation())?;
        let col = query.column_index();
        self.require_visible(Any::Advice, col, row)?;
        let cell = match self.bounds.and_then(|b| b.advice_region_base(col, row)) {
            Some(base) => FuncIO::advice_rel(col, base, row - base),
            None => FuncIO::advice_abs(col, row),
        };
        let slot = self.resolve(self.advice_io, col, row, Some(cell))?;
        Ok(self.step_advice_io(slot).into())
    }

    fn resolve_instance_query(
        &self,
        query: &dyn QueryInfo<Kind = Instance>,
    ) -> Result<ResolvedQuery<F>, ResolutionError> {
        let rot = self.resolve_rotation(query.rotation())?;
        let col = query.column_index();
        self.require_visible(Any::Instance, col, rot)?;
        let r = self.resolve(self.instance_io, col, rot, None)?;
        Ok(r.into())
    }
}

impl<F: Field> SelectorResolver for Row<'_, '_, F> {
    fn resolve_selector(
        &self,
        selector: &dyn SelectorInfo,
    ) -> Result<ResolvedSelector, ResolutionError> {
        let enabled = self
            .layout
            .and_then(|(selectors, _)| selectors.get(&self.row))
            .is_some_and(|s| s.contains(selector.id()));
        Ok(enabled.into())
    }
}

impl<F: Field> ChallengeResolver for Row<'_, '_, F> {
    fn resolve_challenge(&self, challenge: &dyn ChallengeInfo) -> Result<FuncIO, ResolutionError> {
        Ok(FuncIO::Challenge(
            challenge.index(),
            challenge.phase(),
            ArgNo::from(
                self.advice_io.inputs_count() + self.instance_io.inputs_count() + challenge.index(),
            ),
        ))
    }
}

impl<F: Field> std::fmt::Debug for Row<'_, '_, F> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Row")
            .field("row", &self.row)
            .field("advice_io", &self.advice_io)
            .field("instance_io", &self.instance_io)
            .finish()
    }
}
