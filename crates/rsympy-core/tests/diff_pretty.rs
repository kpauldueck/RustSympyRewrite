//! Differential tests against SymPy: replays `oracle/diff/core_pretty.json`
//! (`sympy.pretty`; see `oracle/gen_diff_pretty.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use rsympy_core::parsing::Obj;

fn replay(v: &Vector) -> Value {
    const PRETTY: &str = "sympy.pretty";
    match v.op.as_str() {
        "pretty" => route::call_with_settings(PRETTY, v),
        "report" => {
            let e = Obj::Expr(v.expr(0));
            let entry = |u| route::entry(PRETTY, &e, &[("use_unicode", Obj::Bool(u))]);
            Value::Tuple(vec![entry(false), entry(true)])
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn pretty_matches_sympy() {
    run_partial("pretty", 8, replay);
}
