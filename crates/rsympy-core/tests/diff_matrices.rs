//! Differential tests against SymPy: replays
//! `oracle/diff/core_matrices.json` (explicit matrices and matrix expressions; see `oracle/gen_diff_matrices.py`).

mod common;
#[path = "common/matrices.rs"]
mod matrices;

use common::run_partial;

#[test]
fn matrices_match_sympy() {
    run_partial("matrices", 38, |v| matrices::answer(v, &[], &[]));
}
