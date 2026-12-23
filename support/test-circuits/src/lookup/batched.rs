use std::marker::PhantomData;

use ff::PrimeField;
use halo2::{
    circuit::{AssignedCell, Cell, Layouter, RegionIndex, Value},
    plonk::{Advice, Column, ConstraintSystem, Error, Expression, Selector, TableColumn},
    poly::Rotation,
};
use haloumi_integration::core::{
    auto_conf::AutoConfigure, groups::RegionsGroupHooks, layouter::LayoutAdaptor,
    table::RotationExt,
};
use haloumi_ir::inject::InjectedIR;

use crate::extraction::ExtractableFixture;

#[derive(Default)]
pub struct BatchedLookupCircuit<F>(PhantomData<F>);

#[derive(Clone, Debug)]
pub struct Config {
    inputs: [Column<Advice>; 6],
    table: [TableColumn; 2],
    batch: Selector,
    single: Selector,
    all_assigned: Selector,
}

impl<F: PrimeField> AutoConfigure<ConstraintSystem<F>, Config> for BatchedLookupCircuit<F> {
    fn configure(cs: &mut ConstraintSystem<F>) -> Config {
        let inputs = std::array::from_fn(|_| cs.advice_column());
        cs.enable_equality(inputs[5]);
        let table = std::array::from_fn(|_| cs.lookup_table_column());
        let batch = cs.complex_selector();
        let single = cs.complex_selector();
        cs.batched_lookup("pair", Some(batch), |v| {
            (0..2)
                .map(|i| {
                    (
                        vec![
                            v.query_advice(inputs[i], Rotation::cur()),
                            v.query_advice(inputs[i + 2], Rotation::cur()),
                        ],
                        table[i],
                    )
                })
                .collect()
        });
        cs.batched_lookup("single", Some(single), |v| {
            vec![(vec![v.query_advice(inputs[4], Rotation::cur())], table[0])]
        });
        let all_assigned = cs.complex_selector();
        cs.batched_lookup("all assigned rows", Some(all_assigned), |v| {
            vec![(vec![v.query_advice(inputs[5], Rotation::cur())], table[1])]
        });
        Config {
            inputs,
            table,
            batch,
            single,
            all_assigned,
        }
    }
}

impl<F: PrimeField> ExtractableFixture<F> for BatchedLookupCircuit<F> {
    type Input = AssignedCell<F, F>;
    type Output = ();
    type Config = Config;

    fn load_extraction(cfg: &Config, layouter: &mut impl Layouter<F>) -> Result<(), Error> {
        layouter.assign_table(
            || "two nonzero tuples",
            |mut table| {
                for (offset, values) in [[7, 11], [13, 17]].into_iter().enumerate() {
                    for (col, value) in cfg.table.into_iter().zip(values) {
                        table.assign_cell(
                            || "entry",
                            col,
                            offset,
                            || Value::known(F::from(value)),
                        )?;
                    }
                }
                Ok(())
            },
        )
    }

    fn synthesize_extraction<L>(
        &self,
        cfg: &Config,
        layouter: &mut LayoutAdaptor<L>,
        input: Self::Input,
        _: &mut InjectedIR<RegionIndex, Expression<F>>,
    ) -> Result<(), Error>
    where
        L: haloumi_integration::core::layouter::Layouter<F, Error>
            + RegionsGroupHooks<F, Cell, Error = Error>,
    {
        layouter.assign_region(
            || "lookups",
            |mut region| {
                // Batch only, single only, neither, both, then batch only again.
                for (row, (batch, single)) in [
                    (true, false),
                    (false, true),
                    (false, false),
                    (true, true),
                    (true, false),
                ]
                .into_iter()
                .enumerate()
                {
                    cfg.all_assigned.enable(&mut region, row)?;
                    if batch {
                        cfg.batch.enable(&mut region, row)?;
                    }
                    if single {
                        cfg.single.enable(&mut region, row)?;
                    }
                    for col in cfg.inputs {
                        if row == 0 && col == cfg.inputs[5] {
                            input.copy_advice(|| "input", &mut region, col, row)?;
                            continue;
                        }
                        region.assign_advice(|| "input", col, row, || Value::<F>::unknown())?;
                    }
                }
                Ok(())
            },
        )
    }
}

crate::impl_extractable_fixture!(BatchedLookupCircuit<F>);
