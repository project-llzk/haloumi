use std::{
    cmp::Ordering,
    collections::{BTreeMap, HashMap, HashSet},
    convert::identity,
};

use haloumi_core::{info_traits::QueryInfo, query::Fixed};

use crate::error::Error;

use super::fixed::FixedData;

/// Key used to represent filled rows in the column
#[derive(Copy, Clone, Debug)]
pub enum Fill {
    Single(usize),
    Many(usize),
}

impl Fill {
    pub fn row(&self) -> usize {
        match self {
            Fill::Single(row) => *row,
            Fill::Many(from) => *from,
        }
    }
}

impl PartialEq for Fill {
    fn eq(&self, other: &Self) -> bool {
        self.row() == other.row()
    }
}

impl Eq for Fill {}

impl PartialOrd for Fill {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Fill {
    fn cmp(&self, other: &Self) -> Ordering {
        self.row().cmp(&other.row())
    }
}

/// Sparse representation of a table.
#[derive(Debug)]
pub struct TableData<F: Copy> {
    values: HashMap<usize, BTreeMap<Fill, F>>,
}

/// Result of calling [`TableData::check_columns`].
#[derive(Debug)]
pub enum ColumnMatch<Q> {
    /// The columns are all contained in the table.
    Contained,
    /// Some columns are missing.
    Missing(Vec<Q>),
}

#[derive(Clone, Copy)]
enum BlanketFillStarts {
    Include,
    NotInclude,
}

impl<F: Copy + Default + std::fmt::Debug> TableData<F> {
    /// Creates a new table from the given fixed values.
    pub fn new(fixed: FixedData<F>) -> Self {
        let (fixed, blanket_fills) = fixed.take();
        let values = fixed
            .into_iter()
            .map(|((col, row), v)| (col, (Fill::Single(row), v)))
            .chain(blanket_fills.into_iter().flat_map(|(col, blanket)| {
                blanket
                    .into_iter()
                    .map(move |(r, v)| (col, (Fill::Many(r.start), v)))
            }))
            .fold(
                HashMap::<usize, BTreeMap<Fill, F>>::new(),
                |mut map, (col, (fill, value))| {
                    map.entry(col).or_default().insert(fill, value);
                    map
                },
            );
        Self { values }
    }

    /// Checks if the table contains the columns queried by the given queries.
    pub fn check_columns<Q: QueryInfo<Kind = Fixed> + Copy>(&self, cols: &[Q]) -> ColumnMatch<Q> {
        assert!(!cols.is_empty());
        let col_set = self.collect_columns();
        cols.iter()
            .map(|q| {
                if col_set.contains(&q.column_index()) {
                    ColumnMatch::Contained
                } else {
                    ColumnMatch::Missing(vec![*q])
                }
            })
            .fold(ColumnMatch::Contained, |acc, m| match (acc, m) {
                (ColumnMatch::Contained, ColumnMatch::Contained) => ColumnMatch::Contained,
                (ColumnMatch::Contained, ColumnMatch::Missing(items)) => {
                    ColumnMatch::Missing(items)
                }
                (ColumnMatch::Missing(items), ColumnMatch::Contained) => {
                    ColumnMatch::Missing(items)
                }
                (ColumnMatch::Missing(mut acc), ColumnMatch::Missing(q)) => {
                    acc.extend(q);
                    ColumnMatch::Missing(acc)
                }
            })
    }

    fn find_upper_limit(
        &self,
        tables: &[&BTreeMap<Fill, F>],
        blanket_fill_starts: BlanketFillStarts,
    ) -> Result<usize, Error> {
        tables
            .iter()
            .map(|table| {
                table
                    .keys()
                    .rev()
                    .find(|key| {
                        matches!(blanket_fill_starts, BlanketFillStarts::Include)
                            || matches!(key, Fill::Single(_))
                    })
                    .or_else(|| table.keys().next_back())
            })
            .collect::<Option<Vec<_>>>()
            .and_then(|upper_limits| upper_limits.into_iter().max())
            .map(|f| f.row())
            .ok_or_else(|| Error::NoTableUpperLimit)
    }

    fn get_rows_impl(
        &self,
        cols: &[impl QueryInfo<Kind = Fixed> + Copy],
        blanket_fill_starts: BlanketFillStarts,
    ) -> Result<Vec<Vec<F>>, Error> {
        let tables = cols
            .iter()
            .map(|c| &self.values[&c.column_index()])
            .collect::<Vec<_>>();

        let upper_limit = self.find_upper_limit(&tables, blanket_fill_starts)?;

        tables
            .into_iter()
            .map(|table| fill_table(table, upper_limit))
            .collect()
    }

    /// Returns the rows the table has for the given columns. The columns have to have
    /// the same number of rows
    pub fn get_rows(
        &self,
        cols: &[impl QueryInfo<Kind = Fixed> + Copy],
    ) -> Option<Result<Vec<Vec<F>>, Error>> {
        self.get_rows_with_fill_starts(cols, BlanketFillStarts::NotInclude)
    }

    /// Returns rows through the last explicit assignment or blanket-fill start
    /// across the queried columns, so membership checks include filled suffixes.
    pub fn get_rows_including_blanket_fill_starts(
        &self,
        cols: &[impl QueryInfo<Kind = Fixed> + Copy],
    ) -> Option<Result<Vec<Vec<F>>, Error>> {
        self.get_rows_with_fill_starts(cols, BlanketFillStarts::Include)
    }

    fn get_rows_with_fill_starts(
        &self,
        cols: &[impl QueryInfo<Kind = Fixed> + Copy],
        blanket_fill_starts: BlanketFillStarts,
    ) -> Option<Result<Vec<Vec<F>>, Error>> {
        if matches!(self.check_columns(cols), ColumnMatch::Missing(_)) {
            return None;
        }
        Some(self.get_rows_impl(cols, blanket_fill_starts))
    }

    fn collect_columns(&self) -> HashSet<usize> {
        self.values.keys().copied().collect()
    }
}

fn fill_table<F: Default + Copy>(
    table: &BTreeMap<Fill, F>,
    upper_limit: usize,
) -> Result<Vec<F>, Error> {
    let mut dense = vec![Default::default(); upper_limit + 1];
    let mut check = vec![false; upper_limit + 1];

    let mut last = upper_limit + 1;
    for (fill, value) in table
        .iter()
        .rev()
        .filter(|(f, _)| matches!(f, Fill::Many(_)))
    {
        for idx in fill.row()..last {
            dense[idx] = *value;
            check[idx] = true;
        }
        last = fill.row();
    }
    // Singles last for overriding the blankets
    for (fill, value) in table.iter().filter(|(f, _)| matches!(f, Fill::Single(_))) {
        dense[fill.row()] = *value;
        check[fill.row()] = true;
    }

    if !check.into_iter().all(identity) {
        return Err(Error::DetectedTableGaps);
    }

    Ok(dense)
}
