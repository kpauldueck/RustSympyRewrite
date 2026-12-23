//! Differential tests against SymPy: replays `oracle/diff/core_hyper.json`
//! (`functions.elementary.hyperbolic`; see `oracle/gen_diff_hyper.py`).

mod common;
#[path = "common/elementary.rs"]
mod elementary;

use common::run_partial;
use elementary::dispatch;

#[test]
fn hyper_matches_sympy() {
    run_partial("hyper", 1939, dispatch);
}
