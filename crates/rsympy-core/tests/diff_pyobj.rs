//! Differential tests against SymPy: replays `oracle/diff/core_pyobj.json`
//! (pseudoprimes, elliptic curves, relations with assumptions, attributes of
//! undefined functions, Factors, plotting's intervals and text plots; see
//! `oracle/gen_diff_pyobj.py`) through the Python evaluator.

mod common;
#[path = "common/python.rs"]
mod python;

use common::run_partial;

#[test]
fn pyobj_matches_sympy() {
    let area = std::env::var("PYOBJ_AREA").unwrap_or_else(|_| "pyobj".to_string());
    run_partial(&area, 1, python::eval);
}
