//! Differential tests against SymPy: replays
//! `oracle/diff/core_gammasimp.json` (see `oracle/gen_diff_gammasimp.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::simplify::gammasimp::{gammasimp, gammasimp_};

fn dispatch(v: &Vector) -> Value {
    Value::Expr(match v.op.as_str() {
        "gammasimp" => gammasimp(&v.expr(0)),
        "_gammasimp" => gammasimp_(&v.expr(0), v.args[1] == Value::Bool(true)),
        _ => return v.unknown_op(),
    })
}

#[test]
fn gammasimp_matches_sympy() {
    run_partial("gammasimp", 334, dispatch);
}
