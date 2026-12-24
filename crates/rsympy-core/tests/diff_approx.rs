//! Differential tests against SymPy: replays `oracle/diff/core_approx.json`
//! (evalf of Integral, Sum and Product, `nsimplify`, `is_constant`,
//! `equals`, `_random`, and the rewriting of delta and singularity
//! functions; see `oracle/gen_diff_approx.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::functions::{HintValue, Hints, complexes};
use rsympy_core::nsimplify::{
    NsimplifyOptions, RationalConversion, Tolerance, nsimplify, real_to_rational,
};
use rsympy_core::random::{self, Region};
use rsympy_core::simplify::constant::{self, Constancy, ConstantFlags};
use rsympy_core::{Expr, evalf, radsimp};

fn dispatch(v: &Vector) -> Value {
    let e = || v.expr(0);
    let rest = || (1..v.args.len()).map(|i| v.expr(i)).collect::<Vec<_>>();
    let constant = |simplify: bool| {
        let flags = ConstantFlags {
            simplify,
            failing_number: false,
        };
        match constant::is_constant_with(&e(), &rest(), flags) {
            Constancy::Known(b) => Value::fuzzy(b),
            Constancy::Number(_) => unreachable!("failing_number is not asked for"),
        }
    };
    match v.op.as_str() {
        "n" => Value::Expr(evalf::evalf(&e(), v.param_i64("n"))),
        "nsimplify" | "nsimplify_with" => {
            let get = |name: &str| v.params.get(name);
            let options = NsimplifyOptions {
                constants: rest(),
                tolerance: get("tolerance").map(|t| Tolerance::Float(t.as_f64().expect("a float"))),
                full: get("full").is_some(),
                rational: get("rational").and_then(|b| b.as_bool()),
                rational_conversion: match get("rational_conversion") {
                    Some(_) => RationalConversion::Exact,
                    None => RationalConversion::Base10,
                },
            };
            Value::Expr(nsimplify(&e(), &options))
        }
        "real_to_rational" => Value::Expr(real_to_rational(&e(), None, RationalConversion::Base10)),
        "random" => {
            let region = Region([-1, -1, 1, 1].map(Expr::integer));
            random::random_value(&e(), None, &region).map_or(Value::None, Value::Expr)
        }
        "is_constant" => constant(true),
        "is_constant_raw" => constant(false),
        "equals" => Value::fuzzy(constant::equals(&e(), &v.expr(1))),
        "rewrite" => Value::Expr(e().rewrite(v.str(1))),
        "expand_delta" => {
            let mut hints = Hints::default();
            hints.set("diracdelta", HintValue::Bool(true));
            hints.set("wrt", HintValue::Expr(v.expr(1)));
            Value::Expr(e().expand(true, &hints))
        }
        "polarify" => {
            let Value::Bool(lift) = v.args[1] else {
                panic!("lift is a bool")
            };
            Value::Expr(complexes::polarify(&e(), false, lift).0)
        }
        "collect" => Value::Expr(radsimp::collect(&e(), &[v.expr(1)], None, false)),
        _ => v.unknown_op(),
    }
}

#[test]
fn matches_sympy() {
    run_partial("approx", 63, dispatch);
}
