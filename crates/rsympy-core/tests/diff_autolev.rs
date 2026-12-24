//! Differential tests of the Autolev parser against SymPy: replays
//! `oracle/diff/core_autolev.json` (see `oracle/gen_diff_autolev.py`).

mod common;

use common::{Value, Vector, run};
use rsympy_core::parsing::frontends::autolev::parse_autolev;

fn replay(v: &Vector) -> Value {
    let Value::Bool(include_numeric) = v.args[1] else {
        panic!("include_numeric is no bool");
    };
    Value::Str(parse_autolev(v.str(0), include_numeric))
}

#[test]
fn autolev_matches_sympy() {
    run("autolev", replay);
}
