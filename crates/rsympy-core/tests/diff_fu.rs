//! Differential tests against SymPy: replays `oracle/diff/core_fu.json`
//! (the rules of `simplify.fu`, `epathtools`, `traversal.use` and
//! `numbers.comp`; see
//! `oracle/gen_diff_fu.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::epathtools::EPath;
use rsympy_core::fu::{self, PowerLimit};
use rsympy_core::numbers::float_from_f64;
use rsympy_core::random::{Comparison, comp};
use rsympy_core::traversal::use_at_level;
use rsympy_core::{Expr, ops};

fn flag(v: &Vector, key: &str) -> bool {
    v.params[key].as_bool().expect("a bool param")
}

fn limit(v: &Vector) -> PowerLimit {
    PowerLimit {
        max: v.param_i64("max"),
        pow: flag(v, "pow"),
    }
}

fn int(i: i64) -> Value {
    Value::Int(i.into())
}

fn comparison(c: Comparison) -> Value {
    match c {
        Comparison::Python(b) => Value::Bool(b),
        Comparison::Sympy(e) => Value::Expr(e),
    }
}

fn plus_one(e: &Expr) -> Expr {
    ops::add(e, &Expr::integer(1))
}

#[test]
fn fu_matches_sympy() {
    // the 12: gcd (sympy.polys) in Mod.eval
    run_partial("fu", 12, |v| {
        let e = v.expr(0);
        Value::Expr(match v.op.as_str() {
            "TR5" => fu::tr5_with(&e, limit(v)),
            "TR6" => fu::tr6_with(&e, limit(v)),
            "TR15" => fu::tr15_with(&e, limit(v)),
            "TR16" => fu::tr16_with(&e, limit(v)),
            "TR22" => fu::tr22_with(&e, limit(v)),
            "TR2i_half" => fu::tr2i_with(&e, true),
            "TR11_base" => fu::tr11_base(&e, &v.expr(1)),
            "_TR11" => fu::tr11_half(&e),
            "TRpower" => fu::tr_power(&e),
            "sincos_to_sum" => fu::sincos_to_sum(&e),
            "_osborne" => fu::osborne(&e, &v.expr(1)),
            "_osbornei" => fu::osbornei(&e, &v.expr(1)),
            "trig_split" => {
                return match fu::trig_split(&e, &v.expr(1), flag(v, "two")) {
                    None => Value::None,
                    Some(t) => Value::Tuple(vec![
                        Value::Expr(t.gcd),
                        int(t.n1),
                        int(t.n2),
                        Value::Expr(t.a),
                        Value::Expr(t.b),
                        Value::Bool(t.same),
                    ]),
                };
            }
            "as_f_sign_1" => {
                return match fu::as_f_sign_1(&e) {
                    None => Value::None,
                    Some(m) => Value::Tuple(vec![
                        Value::Expr(m.g),
                        Value::Expr(m.a),
                        if m.exact {
                            Value::Expr(Expr::integer(m.s))
                        } else {
                            int(m.s)
                        },
                    ]),
                };
            }
            "hyper" => {
                let (trig, back) = fu::hyper_as_trig(&e);
                let name = v.param_str("rule");
                match fu::FU.iter().find(|(n, _)| *n == name) {
                    Some((_, rule)) => back.apply(&rule(&trig)),
                    None => back.apply(&trig),
                }
            }
            "comp" => return comparison(comp(&e, &v.expr(1), None)),
            "comp_tol" => {
                let tol = float_from_f64(1e-3);
                return comparison(comp(&e, &v.expr(1), Some(&tol)));
            }
            "select" => {
                let parts = EPath::new(v.param_str("path")).select(&e);
                return Value::List(parts.into_iter().map(Value::Expr).collect());
            }
            "apply" => EPath::new(v.param_str("path")).apply(&e, &plus_one),
            "use" => use_at_level(&e, &plus_one, v.param_i64("level") as usize),
            name => match fu::FU.iter().find(|(n, _)| *n == name) {
                Some((_, rule)) => rule(&e),
                None => return v.unknown_op(),
            },
        })
    });
}
