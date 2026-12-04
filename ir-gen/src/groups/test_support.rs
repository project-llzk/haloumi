//! Test circuit construction and the group layout used by visibility tests.
use halo2curves::bn256::Fr;
use haloumi_core::synthesis::SynthesizerLike;
use haloumi_core::{info_traits::GroupInfo, table::Cell};
use haloumi_mock_halo2::plonk::{Advice, ConstraintSystem, Instance, Selector};
use haloumi_mock_halo2::plonk::{Column, Expression};
use haloumi_synthesis::synthesizer::Synthesizer;
pub(super) type Circuit = haloumi_synthesis::SynthesizedCircuit<Fr, Expression<Fr>>;
pub(super) type CS = ConstraintSystem<Fr>;

#[derive(Clone, Copy)]
pub(super) struct Columns {
    pub left: Column<Advice>,
    pub right: Column<Advice>,
    pub nested: Column<Advice>,
    pub instance: Column<Instance>,
    pub selector: Selector,
}

impl Columns {
    pub(super) fn new(cs: &mut CS) -> Self {
        Self {
            left: cs.advice_column(),
            right: cs.advice_column(),
            nested: cs.advice_column(),
            instance: cs.instance_column(),
            selector: cs.complex_selector(),
        }
    }
}

// Each test supplies the two circuit-specific parts of CircuitSynthesis.
macro_rules! synthesize {
    (|$cs:ident, $cols:ident| $configure:block, |$syn:ident, $layout_cols:ident| $layout:block) => {
        synthesize!(instance_io = |_cols| Ok(InstanceIO::empty()), |$cs, $cols| $configure, |$syn, $layout_cols| $layout)
    };
    (instance_io = |$io_cols:ident| $io:expr, |$cs:ident, $cols:ident| $configure:block, |$syn:ident, $layout_cols:ident| $layout:block) => {{
        use haloumi_synthesis::{CircuitSynthesis, SynthesisUser, error::Error, io::{AdviceIO, InstanceIO}};
        use std::convert::Infallible;
        struct TestCircuit;
        impl<'s> CircuitSynthesis<'s, Fr> for TestCircuit {
            type Circuit = Self;
            type CS = CS;
            type Config = Columns;
            type Error = Infallible;

            fn circuit(&self) -> &Self { self }
            fn advice_io(_: &Columns) -> Result<AdviceIO, Error> { Ok(AdviceIO::empty()) }
            fn instance_io($io_cols: &Columns) -> Result<InstanceIO, Error> { $io }
            fn configure($cs: &mut CS) -> Columns {
                let $cols = Columns::new($cs);
                $configure
                $cols
            }
            fn synthesize(_: &Self, $layout_cols: Columns, $syn: &'s mut Synthesizer<Fr>, _: &CS) -> Result<(), Infallible> {
                $layout
                Ok(())
            }
        }
        SynthesisUser::new().synthesize(&TestCircuit).unwrap()
    }};
}
pub(super) use synthesize;

pub(super) fn enable_at_zero(syn: &mut Synthesizer<Fr>, selector: Selector) {
    syn.enter_region("anchor".into(), None, Some(0.into()));
    syn.enable_selector(&selector, 0);
    syn.exit_region();
}

#[derive(Default)]
pub(super) struct Interface {
    pub inputs: Vec<Cell>,
    pub outputs: Vec<Cell>,
}
impl GroupInfo for Interface {
    fn inputs(&self) -> impl Iterator<Item = Cell> + '_ {
        self.inputs.iter().copied()
    }
    fn outputs(&self) -> impl Iterator<Item = Cell> + '_ {
        self.outputs.iter().copied()
    }
}

/// Enter a group with one region and one advice assignment at absolute row one.
/// Leave the group open so its caller can add children and declare its interface.
pub(super) fn enter_group(
    syn: &mut Synthesizer<Fr>,
    name: &str,
    index: usize,
    col: Column<Advice>,
) -> Cell {
    syn.enter_group(name.into(), index as u64);
    syn.enter_region(name.into(), Some(index.into()), Some(1.into()));
    syn.on_advice_assigned(col, 1);
    syn.exit_region();
    Cell {
        column: col.into(),
        region_index: index.into(),
        row_offset: 0,
    }
}

pub(super) fn sibling_layout(syn: &mut Synthesizer<Fr>, cols: Columns) {
    let left = enter_group(syn, "left", 1, cols.left);
    syn.exit_group(Interface {
        inputs: vec![left],
        ..Default::default()
    });
    let right = enter_group(syn, "right", 2, cols.right);
    let nested = enter_group(syn, "nested", 3, cols.nested);
    syn.exit_group(Interface {
        outputs: vec![nested],
        ..Default::default()
    });
    syn.exit_group(Interface {
        outputs: vec![right],
        ..Default::default()
    });
}
