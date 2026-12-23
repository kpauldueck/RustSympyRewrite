//! Differential tests against SymPy: replays
//! `oracle/diff/core_elementary.json` (`functions.elementary.exponential`
//! and `complexes`; see `oracle/gen_diff_elementary.py`).

mod common;

#[path = "common/elementary.rs"]
mod elementary;

use common::run_partial;
use elementary::dispatch;

#[test]
fn elementary_matches_sympy() {
    run_partial("elementary", 139, dispatch);
}
