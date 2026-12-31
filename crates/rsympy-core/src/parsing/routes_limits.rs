//! Routes of `series.order`, `gruntz`, `limits`, `limitseq`, `residues`, `acceleration`, `approximants` and `kauers`: see [`super::routes`].

use std::rc::Rc;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::limit;
use crate::order;
use crate::series::approximants::approximants;
use crate::series::gruntz::{self, Sign};
use crate::series::residues::residue;
use crate::series::{acceleration, kauers, limitseq, meromorphic};

use super::eval::{Args, direction, sympify_expr};
use super::pyobj::Obj;
use super::routes::{basic, expr, expr_items, exprs, flag, fuzzy, given, pair, small, sympified};

/// `limit(e, z, z0, dir)`.
fn limit_of(e: &Expr, z: Option<Obj>, z0: Option<Obj>, dir: Option<Obj>) -> Obj {
    let l = limit::new(e, &sympified(z), &sympified(z0), &direction(dir));
    expr(limit::compute(&l))
}

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.series.limits.limit" => {
            let [e, z, z0, dir] = args.bind(["e", "z", "z0", "dir"], 3);
            limit_of(&sympified(e), z, z0, dir)
        }
        "sympy.series.limits.heuristics" => {
            let [e, z, z0, dir] = args.bind(["e", "z", "z0", "dir"], 4);
            let e = basic(e, "heuristics");
            limit::heuristics(
                &e,
                &sympified(z),
                &sympified(z0),
                &direction(dir).to_string(),
            )
            .map_or(Obj::None, expr)
        }
        "sympy.series.gruntz.gruntz" => {
            let [e, z, z0, dir] = args.bind(["e", "z", "z0", "dir"], 3);
            let (e, z) = (basic(e, "gruntz"), basic(z, "gruntz"));
            expr(gruntz::gruntz(
                &e,
                &z,
                &sympified(z0),
                &direction(dir).to_string(),
            ))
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
        "sympy.series.gruntz.mrv" => {
            let [e, x] = args.bind(["e", "x"], 2);
            let (set, e) = gruntz::mrv(&basic(e, "mrv"), &basic(x, "mrv"));
            Obj::tuple(vec![Obj::SubsSet(Rc::new(set)), expr(e)])
        }
        "sympy.series.fourier.finite_check" => {
            let [f, x, l] = args.bind(["f", "x", "L"], 3);
            let (f, x, l) = (sympified(f), sympified(x), sympified(l));
            let found = crate::series::fourier::finite_check(&f, &x, &l);
            Obj::tuple(vec![Obj::Bool(found.is_some()), expr(found.unwrap_or(f))])
        }
        "sympy.series.gruntz.SubsSet" => {
            let [] = args.bind([], 0);
            Obj::SubsSet(Rc::default())
        }
        "sympy.series.gruntz.moveup" => {
            let [l, x] = args.bind(["l", "x"], 2);
            let l = super::dispatch::iterate(&l.expect("required"));
            let x = basic(x, "moveup");
            let up = |e: &Obj| expr(gruntz::moveup(&basic(Some(e.clone()), "moveup"), &x));
            Obj::list(l.iter().map(up).collect())
        }
        "sympy.series.gruntz.moveup2" => {
            let [s, x] = args.bind(["s", "x"], 2);
            let Some(Obj::SubsSet(s)) = s else {
                not_ported("moveup2 of what is no SubsSet")
            };
            Obj::SubsSet(Rc::new(gruntz::moveup2(&s, &basic(x, "moveup2"))))
        }
        "sympy.series.gruntz.rewrite" => {
            let [e, omega, x, wsym] = args.bind(["e", "Omega", "x", "wsym"], 4);
            let Some(Obj::SubsSet(omega)) = omega else {
                not_ported("rewrite with an Omega that is no SubsSet")
            };
            let (e, x) = (basic(e, "rewrite"), basic(x, "rewrite"));
            let (f, logw) = gruntz::rewrite(&e, &omega, &x, &basic(wsym, "rewrite"));
            pair(f, logw)
        }
        "sympy.series.gruntz.mrv_leadterm" => {
            let [e, x] = args.bind(["e", "x"], 2);
            let (c, ex) =
                gruntz::mrv_leadterm(&basic(e, "mrv_leadterm"), &basic(x, "mrv_leadterm"));
            pair(c, ex)
        }
        "sympy.series.residues.residue" => {
            let [e, x, x0] = args.bind(["expr", "x", "x0"], 3);
            let (e, x) = (sympified(e), basic(x, "residue"));
            // (`if x0 != 0`: a bool is a number there)
            let x0 = x0.map(|o| match o {
                Obj::Bool(b) => Obj::Int(rsympy_num::Int::from(i64::from(b))),
                o => o,
            });
            expr(residue(&e, &x, &sympified(x0)))
        }
        "sympy.series.limitseq.difference_delta" => {
            let [e, n, step] = args.bind(["expr", "n", "step"], 1);
            let n = given(n).map(|n| basic(Some(n), "difference_delta"));
            let step = step.map_or_else(crate::numbers::s::one, |s| sympified(Some(s)));
            expr(limitseq::difference_delta(&sympified(e), n.as_ref(), &step))
        }
        "sympy.series.limitseq.limit_seq" => {
            let [e, n, trials] = args.bind(["expr", "n", "trials"], 1);
            let n = given(n).map(|n| basic(Some(n), "limit_seq"));
            let trials = trials.map_or(5, |t| small(&t, "limit_seq with trials"));
            limitseq::limit_seq(&basic(e, "limit_seq"), n.as_ref(), trials.max(0) as usize)
                .map_or(Obj::None, expr)
        }
        "sympy.series.limitseq.dominant" => {
            let [e, n] = args.bind(["expr", "n"], 2);
            limitseq::dominant(&basic(e, "dominant"), &basic(n, "dominant")).map_or(Obj::None, expr)
        }
        "sympy.series.approximants.approximants" => {
            let [l, x, simplify] = args.bind(["l", "X", "simplify"], 1);
            let l = expr_items(&l.expect("required"), "approximants");
            let x = x.map_or_else(|| crate::symbol::symbol("x"), |x| sympified(Some(x)));
            Obj::iter(approximants(&l, &x, flag(simplify, false)).map(expr))
        }
        "sympy.series.kauers.finite_diff" => {
            let [e, variable, increment] = args.bind(["expression", "variable", "increment"], 2);
            let increment = increment.map_or_else(crate::numbers::s::one, |i| sympified(Some(i)));
            let (e, variable) = (basic(e, "finite_diff"), basic(variable, "finite_diff"));
            expr(kauers::finite_diff(&e, &variable, &increment))
        }
        "sympy.series.kauers.finite_diff_kauers" => {
            let [sum] = args.bind(["sum"], 1);
            expr(kauers::finite_diff_kauers(&basic(
                sum,
                "finite_diff_kauers",
            )))
        }
        "sympy.series.acceleration.richardson" => {
            let [a, k, n, terms] = args.bind(["A", "k", "n", "N"], 4);
            let count = |o: Option<Obj>| small(&o.expect("required"), "richardson with a count");
            let (a, k) = (sympified(a), sympified(k));
            expr(acceleration::richardson(&a, &k, count(n), count(terms)))
        }
        "sympy.series.acceleration.shanks" => {
            let [a, k, n, m] = args.bind(["A", "k", "n", "m"], 3);
            let count = |o: &Obj| match usize::try_from(small(o, "shanks with a count")) {
                Ok(i) => i,
                Err(_) => not_ported("shanks with a negative count"),
            };
            let (a, k) = (sympified(a), sympified(k));
            let m = m.map_or(1, |m| count(&m));
            expr(acceleration::shanks(
                &a,
                &k,
                count(&n.expect("required")),
                m,
            ))
        }
        _ => return Err(args),
    })
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[
    "_eval_is_meromorphic",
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
        "limit" => {
            let [x, xlim, dir] = args.bind(["x", "xlim", "dir"], 2);
            limit_of(e, x, xlim, dir)
        }
        "is_meromorphic" => {
            let [x, a] = args.bind(["x", "a"], 2);
            fuzzy(meromorphic::is_meromorphic(
                e,
                &basic(x, name),
                &sympified(a),
            ))
        }
        "_eval_is_meromorphic" => {
            let [x, a] = args.bind(["x", "a"], 2);
            fuzzy(meromorphic::eval_is_meromorphic(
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
            let point = given(point).map(|p| items(&p));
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
