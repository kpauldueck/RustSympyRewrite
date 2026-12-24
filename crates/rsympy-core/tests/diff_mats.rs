//! Differential tests against SymPy: replays
//! `oracle/diff/core_mats.json` (derivatives of matrix expressions, array expressions, the rarer classes and functions of `sympy.matrices`; see `oracle/gen_diff_mats.py`).

mod common;
#[path = "common/matrices.rs"]
mod matrices;

use common::run_partial;

/// `PRELUDE` in the generator.
const PRELUDE: [(&str, &str); 7] = [
    ("K", "MatrixSymbol('K', n, n)"),
    ("u", "MatrixSymbol('u', n, 1)"),
    ("w", "MatrixSymbol('w', n, 1)"),
    ("s", "Symbol('s')"),
    ("f", "Function('f')"),
    ("k", "Symbol('k', integer=True)"),
    ("l", "Symbol('l', integer=True)"),
];

#[test]
fn mats_match_sympy() {
    run_partial("mats", 54, |v| matrices::answer(v, &PRELUDE, &[]));
}
