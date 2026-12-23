//! Differential tests against SymPy: replays `oracle/diff/core_trig.json`
//! (`functions.elementary.trigonometric`; see `oracle/gen_diff_trig.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::basic::Pattern;
use rsympy_core::functions::{self, FunctionClass, HintValue, Hints, head_of, trigonometric};
use rsympy_core::{ClassId, Expr, Fact, evalf, expand, ops, rewrite, testing};
use rsympy_num::Int;

fn opt(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn pair((a, b): (Expr, Expr)) -> Value {
    Value::Tuple(vec![Value::Expr(a), Value::Expr(b)])
}

/// A boolean setting of the vector.
fn flag(v: &Vector, name: &str) -> Option<bool> {
    v.params.get(name).and_then(|b| b.as_bool())
}

fn class(name: &str) -> ClassId {
    testing::class_by_name(name).unwrap_or_else(|| panic!("no class {name}"))
}

/// `e.expand(**hints)` or one of the `expand_*` functions.
fn expand_with(v: &Vector, e: &Expr) -> Expr {
    let deep = flag(v, "deep").unwrap_or(true);
    match v.param_str("how") {
        "expand" => {
            let mut hints = Hints::default();
            for (k, b) in v.params.as_object().expect("settings") {
                if k != "how" && k != "deep" {
                    hints.set(k, HintValue::Bool(b.as_bool().expect("a bool")));
                }
            }
            e.expand(deep, &hints)
        }
        "expand_trig" => expand::expand_trig(e, deep),
        "expand_complex" => expand::expand_complex(e, deep),
        how => panic!("no Rust dispatch for {how}"),
    }
}

fn dispatch(v: &Vector) -> Value {
    let e = || v.expr(0);
    match v.op.as_str() {
        "call" => {
            let args = (0..v.args.len()).map(|i| v.expr(i)).collect();
            let cls = class(v.param_str("cls"));
            Value::Expr(functions::call_with(cls, args, flag(v, "evaluate")))
        }
        "conjugate" => opt(functions::eval_conjugate_of(&e())),
        "transpose" => opt(functions::eval_transpose_of(&e())),
        "adjoint" => opt(functions::eval_adjoint_of(&e())),
        "as_base_exp" => pair(e().as_base_exp()),
        "as_numer_denom" => pair(e().as_numer_denom()),
        "as_real_imag" => pair(e().as_real_imag_deep(flag(v, "deep").unwrap_or(true))),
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
        "period" => {
            let symbol = (v.args.len() > 1).then(|| v.expr(1));
            Value::Expr(trigonometric::period(&e(), symbol.as_ref()))
        }
        "pow" => Value::Expr(ops::pow(&e(), &v.expr(1))),
        "subs" => Value::Expr(e().subs(&v.expr(1), &v.expr(2))),
        "evalf" => Value::Expr(evalf::evalf_with(
            &e(),
            v.int(1).as_i64().expect("small"),
            &Default::default(),
        )),
        "rewrite" => {
            let e = e();
            let target = v.param_str("target");
            let rv = functions::eval_rewrite_as_of(&e, target, e.args(), &Hints::default());
            opt(rv.unwrap_or_else(|| panic!("no _eval_rewrite_as_{target}")))
        }
        "basic_rewrite" => {
            let pattern: Vec<Pattern> = v
                .params
                .get("pattern")
                .and_then(|p| p.as_str())
                .map(|name| Pattern::Class(class(name)))
                .into_iter()
                .collect();
            let deep = flag(v, "deep").unwrap_or(true);
            let rule = v.param_str("rule");
            Value::Expr(rewrite::rewrite(
                &e(),
                &pattern,
                rule,
                deep,
                &Hints::default(),
            ))
        }
        "expand" => Value::Expr(expand_with(v, &e())),
        "count_ops" => Value::Int(Int::from(rsympy_core::simptools::count_ops(&e()))),
        "is" => {
            let fact = Fact::from_name(v.str(1)).expect("a fact name");
            Value::fuzzy(e().is(fact))
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn trig_matches_sympy() {
    run_partial("trig", 793, dispatch);
}
