//! Routes of `series.order`, `gruntz`, `limits`, `limitseq`, `residues`, `acceleration`, `approximants` and `kauers`: see [`super::routes`].

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::limit;
use crate::order;
use crate::series::gruntz::{self, Sign};
use crate::series::meromorphic;

use super::eval::{Args, sympify_expr};
use super::pyobj::Obj;
use super::routes::{basic, expr, exprs, fuzzy, pair, sympified};

/// A `dir` argument: `"+"`, `"-"`, `"+-"` or a Symbol of that name.
fn direction(o: Option<Obj>) -> String {
    match o {
        None => "+".to_string(),
        Some(Obj::Str(d)) => d.to_string(),
        Some(Obj::Expr(d)) if d.is_Symbol() => d.to_string(),
        Some(_) => not_ported("a limit with this kind of dir"),
    }
}

/// `limit(e, z, z0, dir)`, with `e` already taken from `args`.
fn limit_of(e: &Expr, mut args: Args, names: [&str; 3]) -> Obj {
    let [z, z0, dir] = args.bind(names, 2);
    expr(limit::compute_limit(
        e,
        &sympified(z),
        &sympified(z0),
        &direction(dir),
    ))
}

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.series.limits.limit" => {
            let [e, z, z0, dir] = args.bind(["e", "z", "z0", "dir"], 3);
            let l = limit::compute_limit(
                &sympified(e),
                &sympified(z),
                &sympified(z0),
                &direction(dir),
            );
            expr(l)
        }
        "sympy.series.limits.heuristics" => {
            let [e, z, z0, dir] = args.bind(["e", "z", "z0", "dir"], 4);
            let e = basic(e, "heuristics");
            limit::heuristics(&e, &sympified(z), &sympified(z0), &direction(dir))
                .map_or(Obj::None, expr)
        }
        "sympy.series.gruntz.gruntz" => {
            let [e, z, z0, dir] = args.bind(["e", "z", "z0", "dir"], 3);
            let (e, z) = (basic(e, "gruntz"), basic(z, "gruntz"));
            expr(gruntz::gruntz(&e, &z, &sympified(z0), &direction(dir)))
        }
        "sympy.series.gruntz.compare" => {
            let [a, b, x] = args.bind(["a", "b", "x"], 3);
            let growth = gruntz::compare(&sympified(a), &sympified(b), &basic(x, "compare"));
            Obj::str(growth.symbol())
        }
        "sympy.series.gruntz.sign" => {
            let [e, x] = args.bind(["e", "x"], 2);
            match gruntz::sign(&basic(e, "sign"), &basic(x, "sign")) {
                Sign::Int(i) => Obj::Int(i.into()),
                Sign::Expr(e) => expr(e),
            }
        }
        "sympy.series.gruntz.limitinf" => {
            let [e, x] = args.bind(["e", "x"], 2);
            expr(gruntz::limitinf(
                &basic(e, "limitinf"),
                &basic(x, "limitinf"),
            ))
        }
        "sympy.series.gruntz.mrv_leadterm" => {
            let [e, x] = args.bind(["e", "x"], 2);
            let (c, ex) =
                gruntz::mrv_leadterm(&basic(e, "mrv_leadterm"), &basic(x, "mrv_leadterm"));
            pair(c, ex)
        }
        _ => return Err(args),
    })
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[
    "as_expr_variables",
    "contains",
    "extract_leading_order",
    "is_meromorphic",
    "limit",
];

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    let pairs =
        |vp: Vec<(Expr, Expr)>| Obj::tuple(vp.into_iter().map(|(v, p)| pair(v, p)).collect());
    match name {
        "limit" => limit_of(e, args, ["x", "xlim", "dir"]),
        "is_meromorphic" => {
            let [x, a] = args.bind(["x", "a"], 2);
            fuzzy(meromorphic::is_meromorphic(
                e,
                &basic(x, name),
                &sympified(a),
            ))
        }
        "contains" if e.is_Order() => {
            let [x] = args.bind(["expr"], 1);
            fuzzy(order::contains(e, &sympified(x)))
        }
        "as_expr_variables" => {
            let [symbols] = args.bind(["order_symbols"], 1);
            let given = match symbols.expect("required") {
                Obj::None => {
                    let own = e.args()[1..].iter().cloned().map(Obj::Expr);
                    return Obj::tuple(vec![expr(e.arg(0).clone()), Obj::tuple(own.collect())]);
                }
                o => super::dispatch::iterate(&o),
            };
            let symbols: Vec<(Expr, Expr)> = given
                .iter()
                .map(|vp| match super::dispatch::iterate(vp).as_slice() {
                    [v, p] => (sympify_expr(v), sympify_expr(p)),
                    _ => not_ported("as_expr_variables with these order_symbols"),
                })
                .collect();
            let (x, vp) = order::as_expr_variables(e, Some(symbols.clone()));
            // (the pairs that were given come back as they are)
            let vp = vp
                .into_iter()
                .map(|vp| match symbols.iter().position(|s| *s == vp) {
                    Some(i) => given[i].clone(),
                    None => pair(vp.0, vp.1),
                });
            Obj::tuple(vec![expr(x), Obj::tuple(vp.collect())])
        }
        "extract_leading_order" => {
            let [symbols, point] = args.bind(["symbols", "point"], 1);
            let items = |o: &Obj| -> Vec<Expr> {
                match o {
                    Obj::Expr(x) if !x.is_cls(C::Tuple) => vec![x.clone()],
                    o => super::dispatch::iterate(o)
                        .iter()
                        .map(sympify_expr)
                        .collect(),
                }
            };
            let symbols = items(&symbols.expect("required"));
            let point = super::routes::given(point).map(|p| items(&p));
            pairs(order::extract_leading_order(e, &symbols, point.as_deref()))
        }
        _ => not_ported(format!("the method {name}")),
    }
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if !e.is_Order() {
        return None;
    }
    let vp = || order::variables(e).into_iter();
    Some(match name {
        "expr" => expr(e.arg(0).clone()),
        "variables" => Obj::tuple(exprs(vp().map(|(v, _)| v).collect())),
        "point" => Obj::tuple(exprs(vp().map(|(_, p)| p).collect())),
        _ => return None,
    })
}
