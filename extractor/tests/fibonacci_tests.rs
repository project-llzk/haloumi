use common::expected_snapshot_mismatch;
use halo2curves::bn256::Fr;
use haloumi_test_circuits::fibonacci;

mod common;

expected_snapshot_mismatch!(
    fibonacci_circuit,
    fibonacci::FibonacciCircuit::<Fr>::default(),
    "fibonacci",
    "fibonacci_opt"
);
expected_snapshot_mismatch!(
    fibonacci_grouped_circuit,
    fibonacci::grouped::FibonacciCircuit::<Fr>::default(),
    "fibonacci_grouped",
    "fibonacci_grouped_opt"
);
