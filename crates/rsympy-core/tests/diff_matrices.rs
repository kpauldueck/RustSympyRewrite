//! Differential tests against SymPy: replays
//! `oracle/diff/core_matrices.json` (explicit matrices and matrix expressions; see `oracle/gen_diff_matrices.py`).

use crate::common::run_partial;

#[test]
fn matrices_match_sympy() {
    run_partial("matrices", 38, |v| crate::matrices::answer(v, &[], &[]));
}
