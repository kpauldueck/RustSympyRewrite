//! The operations of `oracle/gen_diff_elementary.py` (`OPS`), shared by the
//! areas built on that generator.

use crate::common::{Value, Vector};
use rsympy_core::functions::{
    self, FunctionClass, HintValue, Hints, complexes, exponential, head_of, hyperbolic,
};
use rsympy_core::{ClassId, Expr, Fact, Tag, evalf, expand, ops, simplify, testing};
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

fn class(v: &Vector) -> ClassId {
    let name = v.param_str("cls");
    testing::class_by_name(name).unwrap_or_else(|| panic!("no class {name}"))
}

/// `e.expand(**hints)` or one of the `expand_*` functions.
fn expand_with(v: &Vector, e: &Expr) -> Expr {
    let on = |name: &str, default: bool| flag(v, name).unwrap_or(default);
    let deep = on("deep", true);
    let force = on("force", false);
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
        "expand_mul" => expand::expand_mul(e, deep),
        "expand_log" => expand::expand_log(e, deep, force, on("factor", false)),
        "expand_multinomial" => expand::expand_multinomial(e, deep),
        "expand_complex" => expand::expand_complex(e, deep),
        "expand_trig" => expand::expand_trig(e, deep),
        "expand_power_exp" => expand::expand_power_exp(e, deep),
        "expand_power_base" => expand::expand_power_base(e, deep, force),
        how => panic!("no Rust dispatch for {how}"),
    }
}

pub fn dispatch(v: &Vector) -> Value {
    let e = || v.expr(0);
    let on = |name: &str| flag(v, name).unwrap_or(false);
    match v.op.as_str() {
        "call" => {
            let args = (0..v.args.len()).map(|i| v.expr(i)).collect();
            Value::Expr(functions::call_with(class(v), args, flag(v, "evaluate")))
        }
        "conjugate" => opt(functions::eval_conjugate_of(&e())),
        "transpose" => opt(functions::eval_transpose_of(&e())),
        "adjoint" => opt(functions::eval_adjoint_of(&e())),
        "eval_Abs" => {
            let e = e();
            if e.is_a(Tag::Application) {
                opt(head_of(&e).eval_abs(&e))
            } else {
                Value::None
            }
        }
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
        "pow" => Value::Expr(ops::pow(&e(), &v.expr(1))),
        "subs" => Value::Expr(e().subs(&v.expr(1), &v.expr(2))),
        "rewrite" => {
            let e = e();
            let target = v.param_str("target");
            let rv = functions::eval_rewrite_as_of(&e, target, e.args(), &Hints::default());
            opt(rv.unwrap_or_else(|| panic!("no _eval_rewrite_as_{target}")))
        }
        "expand" => Value::Expr(expand_with(v, &e())),
        "match_real_imag" => match exponential::match_real_imag(&e()) {
            Some(p) => pair(p),
            None => Value::Tuple(vec![Value::None, Value::None]),
        },
        "logcombine" => Value::Expr(simplify::logcombine(&e(), on("force"))),
        "signsimp" => Value::Expr(simplify::signsimp(&e(), flag(v, "evaluate"))),
        "count_ops" => Value::Int(Int::from(rsympy_core::simptools::count_ops(&e()))),
        "polarify" => Value::Expr(complexes::polarify(&e(), false, on("lift")).0),
        "unpolarify" => Value::Expr(complexes::unpolarify(&e(), on("exponents_only"))),
        "taylor_term" => {
            let n = v.param_i64("n");
            Value::Expr(match class(v) {
                ClassId::Exp => exponential::exp_taylor_term(n, &e(), None),
                ClassId::Log => exponential::log_taylor_term(n, &e()),
                cls => {
                    let previous: Vec<Expr> = (1..v.args.len()).map(|i| v.expr(i)).collect();
                    hyperbolic::taylor_term(cls, n, &e(), &previous)
                }
            })
        }
        "evalf" => Value::Expr(evalf::evalf(&e(), v.param_i64("n"))),
        "is" => {
            let fact = Fact::from_name(v.str(1)).expect("a fact name");
            Value::fuzzy(e().is(fact))
        }
        _ => v.unknown_op(),
    }
}
