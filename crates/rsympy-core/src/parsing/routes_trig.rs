//! Routes of `simplify.fu` and `simplify.trigsimp`: see [`super::routes`].

use crate::error::not_ported;
use crate::expr::Expr;
use crate::fu::{self, PowerLimit};

use super::eval::Args;
use super::pyobj::Obj;
use super::routes::{basic, expr, flag, given, small, sympified};

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.simplify.fu.") {
        return call_fu(name, args);
    }
    Err(args)
}

/// The functions of `simplify.fu`.
fn call_fu(name: &str, mut args: Args) -> Result<Obj, Args> {
    let small_int = |i: i64| Obj::Int(rsympy_num::Int::from(i));
    let limited: Option<fn(&Expr, PowerLimit) -> Expr> = match name {
        "TR5" => Some(fu::tr5_with),
        "TR6" => Some(fu::tr6_with),
        "TR15" => Some(fu::tr15_with),
        "TR16" => Some(fu::tr16_with),
        "TR22" => Some(fu::tr22_with),
        _ => None,
    };
    if let Some(f) = limited {
        let [rv, max, pow] = args.bind(["rv", "max", "pow"], 1);
        let default = PowerLimit::default();
        let limit = PowerLimit {
            max: max.map_or(default.max, |m| small(&m, "a largest exponent")),
            pow: flag(pow, default.pow),
        };
        return Ok(expr(f(&basic(rv, name), limit)));
    }
    let staged: Option<fn(&Expr, bool) -> Expr> = match name {
        "TR8" => Some(fu::tr8_with),
        "TR10" => Some(fu::tr10_with),
        "TR12" => Some(fu::tr12_with),
        "TR14" => Some(fu::tr14_with),
        _ => None,
    };
    if let Some(f) = staged {
        let [rv, first] = args.bind(["rv", "first"], 1);
        return Ok(expr(f(&basic(rv, name), flag(first, true))));
    }
    Ok(match name {
        "TR2i" => {
            let [rv, half] = args.bind(["rv", "half"], 1);
            expr(fu::tr2i_with(&basic(rv, name), flag(half, false)))
        }
        "TR11" => {
            let [rv, base] = args.bind(["rv", "base"], 1);
            let rv = basic(rv, name);
            expr(match given(base) {
                Some(base) => fu::tr11_base(&rv, &sympified(Some(base))),
                None => fu::tr11(&rv),
            })
        }
        "_TR11" => {
            let [rv] = args.bind(["rv"], 1);
            expr(fu::tr11_half(&basic(rv, name)))
        }
        "TRpower" => {
            let [rv] = args.bind(["rv"], 1);
            expr(fu::tr_power(&basic(rv, name)))
        }
        "sincos_to_sum" => {
            let [e] = args.bind(["expr"], 1);
            expr(fu::sincos_to_sum(&basic(e, name)))
        }
        "fu" => {
            let [rv, measure] = args.bind(["rv", "measure"], 1);
            if measure.is_some() {
                not_ported("fu with a measure that is a Python function");
            }
            expr(fu::fu(&sympified(rv)))
        }
        "trig_split" => {
            let [a, b, two] = args.bind(["a", "b", "two"], 2);
            let (a, b) = (sympified(a), sympified(b));
            match fu::trig_split(&a, &b, flag(two, false)) {
                None => Obj::None,
                Some(t) => Obj::tuple(vec![
                    expr(t.gcd),
                    small_int(t.n1),
                    small_int(t.n2),
                    expr(t.a),
                    expr(t.b),
                    Obj::Bool(t.same),
                ]),
            }
        }
        "as_f_sign_1" => {
            let [e] = args.bind(["e"], 1);
            match fu::as_f_sign_1(&basic(e, name)) {
                None => Obj::None,
                Some(m) => {
                    let sign = if m.exact {
                        expr(Expr::integer(m.s))
                    } else {
                        small_int(m.s)
                    };
                    Obj::tuple(vec![expr(m.g), expr(m.a), sign])
                }
            }
        }
        "_osborne" | "_osbornei" => {
            let [e, d] = args.bind(["e", "d"], 2);
            let (e, d) = (basic(e, name), basic(d, name));
            let f = if name == "_osborne" {
                fu::osborne
            } else {
                fu::osbornei
            };
            expr(f(&e, &d))
        }
        _ => {
            let Some((_, f)) = fu::FU.iter().find(|(n, _)| *n == name) else {
                return Err(args);
            };
            let [rv] = args.bind(["rv"], 1);
            expr(f(&basic(rv, name)))
        }
    })
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[];

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
