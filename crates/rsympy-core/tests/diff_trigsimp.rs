//! Differential tests against SymPy: replays `oracle/diff/core_trigsimp.json`
//! (`trigsimp`; see `oracle/gen_diff_trigsimp.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::trigsimp::trigsimp;

fn dispatch(v: &Vector) -> Value {
    match v.op.as_str() {
        "trigsimp" => Value::Expr(trigsimp(&v.expr(0))),
        _ => v.unknown_op(),
    }
}

#[test]
fn trigsimp_matches_sympy() {
    run_partial("trigsimp", 0, dispatch);
}
