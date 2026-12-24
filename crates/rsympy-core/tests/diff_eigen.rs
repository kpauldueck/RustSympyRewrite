//! Differential tests against SymPy: replays `oracle/diff/core_eigen.json`
//! (eigenvalues and what is built on them; see `oracle/gen_diff_eigen.py`).

mod common;
#[path = "common/matrices.rs"]
mod matrices;

#[test]
fn eigen_matches_sympy() {
    common::run_partial("eigen", 0, |v| matrices::answer(v, &[], &[]));
}
