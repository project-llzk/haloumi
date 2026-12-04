//! Run with Cargo's `patch.crates-io` pointing `midnight-proofs` at the injected crate
//! and `midnight-curves` at the matching release.
use std::borrow::Cow;

use haloumi_integration::{
    core::synthesis::SynthesizerLike,
    ir::stmt::IRStmt,
    ir_gen::{
        IRGenParams, IRGenerationUser,
        lookups::{
            callbacks::{LookupCallbacks, LookupResult},
            table::LookupTableGenerator,
        },
        temps::{ExprOrTemp, Temps},
    },
    synthesis::{
        CircuitSynthesis, SynthesisUser,
        error::Error,
        io::{AdviceIO, InstanceIO},
        lookups::Lookup,
        synthesizer::Synthesizer,
    },
};
use midnight_curves::Fq;
use midnight_proofs::plonk::{Advice, Column, ConstraintSystem, Expression, Fixed, Selector};
use midnight_proofs::poly::Rotation;

struct Circuit;
struct Config {
    inputs: [Column<Advice>; 4],
    table: [Column<Fixed>; 2],
    selectors: [Selector; 2],
}

impl<'s> CircuitSynthesis<'s, Fq> for Circuit {
    type Circuit = Self;
    type Config = Config;
    type CS = ConstraintSystem<Fq>;
    type Error = Error;

    fn circuit(&self) -> &Self {
        self
    }
    fn configure(cs: &mut Self::CS) -> Config {
        let inputs = std::array::from_fn(|_| cs.advice_column());
        // Exercise tables whose columns do not start at index zero.
        cs.fixed_column();
        let table = std::array::from_fn(|_| cs.fixed_column());
        let selectors = [cs.selector(), cs.selector()];
        for (selector, count) in [(Some(selectors[0]), 2), (Some(selectors[1]), 1), (None, 1)] {
            cs.batched_lookup_any("test", selector, |cells| {
                table
                    .iter()
                    .enumerate()
                    .map(|(i, col)| {
                        let tuple = (0..count)
                            .map(|j| cells.query_advice(inputs[2 * j + i], Rotation::cur()))
                            .collect();
                        (tuple, cells.query_fixed(*col, Rotation::cur()))
                    })
                    .collect()
            });
        }
        Config {
            inputs,
            table,
            selectors,
        }
    }

    fn advice_io(_: &Config) -> Result<AdviceIO, Error> {
        Ok(AdviceIO::empty())
    }
    fn instance_io(_: &Config) -> Result<InstanceIO, Error> {
        Ok(InstanceIO::empty())
    }
    fn synthesize(
        _: &Self,
        cfg: Config,
        syn: &'s mut Synthesizer<Fq>,
        _: &Self::CS,
    ) -> Result<(), Error> {
        syn.enter_region("table".into(), None, Some(0.into()));
        for (i, col) in cfg.table.into_iter().enumerate() {
            syn.on_fixed_assigned(col, 0, Fq::from(7 + i as u64));
        }
        syn.exit_region();
        syn.mark_region_as_table();
        syn.enter_region("inputs".into(), None, Some(0.into()));
        for row in 0..3 {
            for col in cfg.inputs {
                syn.on_advice_assigned(col, row);
            }
            if let Some(s) = cfg.selectors.get(row) {
                syn.enable_selector(s, row);
            }
        }
        syn.exit_region();
        Ok(())
    }
}

struct Callbacks;
impl LookupCallbacks<Fq, Expression<Fq>> for Callbacks {
    fn on_lookup<'s>(
        &self,
        lookup: &'s Lookup<Expression<Fq>>,
        table: &dyn LookupTableGenerator<Fq>,
        _: &mut Temps,
    ) -> LookupResult<'s, Expression<Fq>> {
        let queries = lookup.table_queries()?;
        let rows = table.table()?;
        assert_eq!(rows.len(), 1);
        assert_eq!(
            [rows[0][queries[0]], rows[0][queries[1]]],
            [Fq::from(7), Fq::from(8)]
        );
        let columns = lookup
            .inputs()
            .iter()
            .map(|input| match input {
                Expression::Advice(q) => q.column_index(),
                _ => panic!("expected advice query"),
            })
            .collect::<Vec<_>>();
        assert_eq!(columns, if lookup.idx() == 1 { [2, 3] } else { [0, 1] });
        Ok(IRStmt::call(
            format!("tuple_{}", lookup.idx()),
            lookup
                .inputs()
                .iter()
                .map(|e| ExprOrTemp::Expr(Cow::Borrowed(e))),
            [],
        ))
    }
}

#[test]
fn extracts_only_the_enabled_tuples_on_each_row() {
    let syn = SynthesisUser::new().synthesize(&Circuit).unwrap();
    let mut params = IRGenParams::new();
    params.lookup_callbacks(&Callbacks);
    let ir = IRGenerationUser::new()
        .generate_ir(&syn, params)
        .unwrap()
        .resolve()
        .unwrap();
    let output = ir.display().to_string();
    let tuples = output
        .lines()
        .filter(|l| l.contains("tuple_"))
        .collect::<Vec<_>>();
    let expected = [0, 1, 3, 2, 3, 3];
    assert_eq!(tuples.len(), expected.len(), "{output}");
    for (line, id) in tuples.iter().zip(expected) {
        assert!(line.contains(&format!("tuple_{id}")), "{output}");
    }
}
