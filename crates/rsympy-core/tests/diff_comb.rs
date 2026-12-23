//! Differential tests against SymPy: replays `oracle/diff/core_comb.json`
//! (the combinatorial, number-theoretic, gamma, delta and Chebyshev
//! functions, and LambertW; see `oracle/gen_diff_comb.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::functions::{self, FunctionClass, HintValue, Hints, head_of};
use rsympy_core::{Expr, Fact, evalf, expand, ops, testing};

fn opt(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn dispatch(v: &Vector) -> Value {
    let e = || v.expr(0);
    let flag = |name: &str| v.params.get(name).and_then(|b| b.as_bool());
    match v.op.as_str() {
        "call" => {
            let name = v.param_str("cls");
            let cls = testing::class_by_name(name).unwrap_or_else(|| panic!("no class {name}"));
            let args = (0..v.args.len()).map(|i| v.expr(i)).collect();
            Value::Expr(functions::call_with(cls, args, flag("evaluate")))
        }
        "conjugate" => opt(functions::eval_conjugate_of(&e())),
        "as_real_imag" => {
            let (a, b) = e().as_real_imag();
            Value::Tuple(vec![Value::Expr(a), Value::Expr(b)])
        }
        "fdiff" => {
            let i = v.int(1).as_i64().expect("a small index");
            let e = e();
            Value::Expr(head_of(&e).fdiff(&e, i as usize))
        }
        "inverse" => {
            let e = e();
            match head_of(&e).inverse(&e, 1) {
                FunctionClass::Defined(c) => Value::Str(functions::head(c).name().to_string()),
                other => panic!("inverse returned {other:?}"),
            }
        }
        "pow" => Value::Expr(ops::pow(&e(), &v.expr(1))),
        "mod" => Value::Expr(functions::mod_(&e(), &v.expr(1))),
        "subs" => Value::Expr(e().subs(&v.expr(1), &v.expr(2))),
        "rewrite" => {
            let e = e();
            let target = v.param_str("target");
            let rv = functions::eval_rewrite_as_of(&e, target, e.args(), &Hints::default());
            opt(rv.unwrap_or_else(|| panic!("no _eval_rewrite_as_{target}")))
        }
        "expand_func" => Value::Expr(expand::expand_func(&e(), true)),
        "expand" => {
            let mut hints = Hints::default();
            for (k, b) in v.params.as_object().expect("settings") {
                if k != "how" && k != "deep" {
                    hints.set(k, HintValue::Bool(b.as_bool().expect("a bool")));
                }
            }
            Value::Expr(e().expand(flag("deep").unwrap_or(true), &hints))
        }
        "evalf" => Value::Expr(evalf::evalf_with(
            &e(),
            v.param_i64("n"),
            &evalf::EvalfOptions::default(),
        )),
        "is" => {
            let fact = Fact::from_name(v.str(1)).expect("a fact name");
            Value::fuzzy(e().is(fact))
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn comb_matches_sympy() {
    run_partial("comb", 603, dispatch);
}
