//! Differential tests against SymPy: replays `oracle/diff/core_hyper.json`
//! (`functions.elementary.hyperbolic`; see `oracle/gen_diff_hyper.py`).

use crate::common::run_partial;
use crate::elementary::dispatch;

#[test]
fn hyper_matches_sympy() {
    run_partial("hyper", 0, dispatch);
}
