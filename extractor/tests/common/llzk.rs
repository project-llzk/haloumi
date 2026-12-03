use haloumi_driver::driver::Driver;
use haloumi_ir_gen::circuit::resolved::ResolvedIRCircuit;
use haloumi_llzk::LlzkParams;
use llzk::prelude::{LlzkContext, OperationLike as _};

pub fn llzk_params(ctx: &LlzkContext) -> LlzkParams<'_> {
    let mut params = LlzkParams::new(ctx);
    params.no_optimize().with_builtin_field("bn254");
    params
}

pub fn opt_llzk_params(ctx: &LlzkContext) -> LlzkParams<'_> {
    let mut params = LlzkParams::new(ctx);
    params.with_builtin_field("bn254");
    params
}

pub fn check_llzk(circuit: &ResolvedIRCircuit, params: LlzkParams, expected: &str) {
    let output = Driver::default().llzk(circuit, params).unwrap();
    assert!(output.module().as_operation().verify());
    mlir_testutils::assert_module_eq(output.module(), expected);
}

macro_rules! basic_llzk_test {
    ($(#[$attr:meta])* $name:ident, $circuit:expr, $expected:expr, $expected_opt:expr, $lookups:expr $(,)?) => {
        paste::paste! {
            #[cfg(feature = "llzk-backend")]
            mod [<mdnt_ $name _llzk>] {
                use super::*;
                $(#[$attr])*
                #[test]
                fn no_opt() {
                    common::setup();
                    let resolved = common::extract!($circuit, $lookups, false);
                    let ctx = llzk::context::LlzkContext::new();
                    common::llzk::check_llzk(&resolved, common::llzk::llzk_params(&ctx), $expected);
                }
                $(#[$attr])*
                #[test]
                fn opt() {
                    common::setup();
                    let resolved = common::extract!($circuit, $lookups, true);
                    let ctx = llzk::context::LlzkContext::new();
                    common::llzk::check_llzk(&resolved, common::llzk::opt_llzk_params(&ctx), $expected_opt);
                }
            }
        }
    };
}
pub(crate) use basic_llzk_test;
