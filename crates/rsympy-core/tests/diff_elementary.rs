//! Differential tests against SymPy: replays
//! `oracle/diff/core_elementary.json` (`functions.elementary.exponential`
//! and `complexes`; see `oracle/gen_diff_elementary.py`).

use crate::common::run_partial;
use crate::elementary::dispatch;

#[test]
fn elementary_matches_sympy() {
    run_partial("elementary", 0, dispatch);
}
