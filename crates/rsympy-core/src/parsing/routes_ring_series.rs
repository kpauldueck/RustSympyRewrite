//! `sympy.polys.ring_series` for the evaluator.

use rsympy_poly::{El, Obj as Symbol, PolyElem};

use super::areas::Area;
use super::eval::{Args, type_name};
use super::instance::Instance;
use super::polyobj::{poly_elem, py_eq, ring_index};
use super::pyobj::Obj;
use super::routes::flag;
use super::routes_domains::items;
use super::routes_poly::small;
use crate::error::{ErrorKind, needs_set_order, not_ported, raise};
use crate::polys::ring_series as rs;

pub(super) const AREA: Area = Area {
    call,
    method,
    ..Area::NONE
};

/// The class of a series with fractional exponents, or whose ring got its
/// generators from a set. Elements of rings have integers for exponents here,
/// and an order of their generators, so only its expression is known.
const ELEMENT: &str = "sympy.polys.rings.PolyElement";

fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match o {
        Obj::Inst(i) if i.is(ELEMENT) => match name {
            "as_expr" if args.pos.is_empty() && args.kw.is_empty() => Ok(i.get("expr")),
            _ => not_ported(
                "a series with fractional exponents or generators from a set, other than \
                 its as_expr()",
            ),
        },
        _ => Err(args),
    }
}

/// `f(p, x, prec)` with two results.
type Pair = fn(&PolyElem, &Symbol, i64) -> (Option<PolyElem>, Option<PolyElem>);

fn poly(o: &Obj) -> PolyElem {
    match o {
        Obj::Elem(e) if e.0.is_poly() => e.1.as_poly().clone(),
        o => not_ported(format!("a {} for a series", type_name(o))),
    }
}

/// The symbol of `x` if it is a generator of the ring of `p`.
fn find(p: &PolyElem, x: &Obj) -> Option<Symbol> {
    let r = &p.ring;
    let i = r.gens().into_iter().position(|g| py_eq(&poly_elem(g), x))?;
    if !matches!(x, Obj::Elem(e) if matches!(&e.1, El::Poly(x) if x.ring == *r)) {
        not_ported("a series variable of another ring");
    }
    Some(r.symbols[i].clone())
}

/// `p.ring.gens.index(x)`.
fn symbol(p: &PolyElem, x: &Obj) -> Symbol {
    find(p, x).unwrap_or_else(|| raise(ErrorKind::ValueError, "tuple.index(x): x not in tuple"))
}

/// The same where the function may end before it looks for `x`.
fn known(p: &PolyElem, x: &Obj) -> Symbol {
    find(p, x).unwrap_or_else(|| not_ported("a series variable that is no generator"))
}

/// A result. Its ring must not have got its generators from a set.
fn series<T>(f: impl FnOnce() -> T, out: impl FnOnce(T) -> Obj) -> Obj {
    let (v, unordered) = rs::with_order(f);
    if unordered {
        needs_set_order("a ring with the order of a set of symbols");
    }
    out(v)
}

/// The same for one element: with generators from a set, whose order is not
/// known, only its expression is.
fn element(f: impl FnOnce() -> PolyElem) -> Obj {
    let (v, unordered) = rs::with_order(f);
    if unordered && !crate::ctx::any_set_order() {
        return only_expr(crate::polys::domains::poly_as_expr(&v, None));
    }
    poly_elem(v)
}

/// An element of which only `as_expr()` is known.
fn only_expr(e: crate::Expr) -> Obj {
    let v = vec![("expr", Obj::Expr(e))];
    Obj::Inst(Instance::new(ELEMENT, Obj::None, v))
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.polys.ring_series.") else {
        return Err(args);
    };
    let need = |o: Option<Obj>| o.expect("required");
    if let Some(f) = rs::function(name) {
        let [p, x, prec] = args.bind(["p", "x", "prec"], 3).map(need);
        let p = poly(&p);
        if name == "rs_series_inversion" && p.is_zero() {
            raise(ErrorKind::ZeroDivisionError, "");
        }
        let x = symbol(&p, &x);
        let prec = small(&prec);
        return Ok(element(|| f(&p, &x, prec)));
    }
    let pair: Option<Pair> = match name {
        "rs_cos_sin" => Some(rs::rs_cos_sin),
        "rs_cosh_sinh" => Some(rs::rs_cosh_sinh),
        _ => None,
    };
    if let Some(f) = pair {
        let [p, x, prec] = args.bind(["p", "x", "prec"], 3).map(need);
        let p = poly(&p);
        let x = symbol(&p, &x);
        let prec = small(&prec);
        return Ok(series(
            || f(&p, &x, prec),
            |(a, b)| Obj::tuple([a, b].into_iter().flatten().map(poly_elem).collect()),
        ));
    }
    Ok(match name {
        "_invert_monoms" => {
            let [p] = args.bind(["p1"], 1).map(need);
            poly_elem(rs::invert_monoms(&poly(&p)))
        }
        "_giant_steps" => {
            let [target] = args.bind(["target"], 1).map(need);
            let v = rs::giant_steps(small(&target));
            Obj::list(v.into_iter().map(|n| Obj::Int(n.into())).collect())
        }
        "rs_is_puiseux" | "_has_constant_term" => {
            let [p, x] = args.bind(["p", "x"], 2).map(need);
            let p = poly(&p);
            let x = symbol(&p, &x);
            Obj::Bool(if name == "rs_is_puiseux" {
                rs::rs_is_puiseux(&p, &x)
            } else {
                rs::has_constant_term(&p, &x)
            })
        }
        "_get_constant_term" => {
            let [p, x] = args.bind(["p", "x"], 2).map(need);
            let p = poly(&p);
            let x = symbol(&p, &x);
            match rs::constant_term(&p, &x) {
                Some(c) => poly_elem(c),
                None => Obj::Int(0.into()),
            }
        }
        "_check_series_var" => {
            let [p, x, name] = args.bind(["p", "x", "name"], 3).map(need);
            let p = poly(&p);
            let x = symbol(&p, &x);
            let Obj::Str(name) = name else {
                not_ported("a name that is no str");
            };
            let (i, m) = rs::check_series_var(&p, &x, &name);
            Obj::tuple(vec![Obj::Int((i as i64).into()), Obj::Int(m.into())])
        }
        "rs_diff" | "rs_integrate" => {
            let [p, x] = args.bind(["p", "x"], 2).map(need);
            let p = poly(&p);
            let x = symbol(&p, &x);
            poly_elem(if name == "rs_diff" {
                rs::rs_diff(&p, &x)
            } else {
                rs::rs_integrate(&p, &x)
            })
        }
        "rs_mul" => {
            let [a, b, x, prec] = args.bind(["p1", "p2", "x", "prec"], 4).map(need);
            let (a, b) = (poly(&a), poly(&b));
            if a.ring != b.ring {
                raise(ErrorKind::ValueError, "p1 and p2 must have the same ring");
            }
            let x = symbol(&a, &x);
            poly_elem(rs::rs_mul(&a, &b, &x, small(&prec)))
        }
        "rs_pow" => {
            let [p, n, x, prec] = args.bind(["p1", "n", "x", "prec"], 4).map(need);
            let p = poly(&p);
            let x = known(&p, &x);
            let prec = small(&prec);
            let (a, b) = match &n {
                Obj::Int(_) => (small(&n), 1),
                Obj::Expr(e) => match e.as_rational() {
                    Some(q) => {
                        let part = |n: &rsympy_num::Int| small(&Obj::Int(n.clone()));
                        (part(q.numer()), part(q.denom()))
                    }
                    None => not_ported("rs_pow with this exponent"),
                },
                Obj::Elem(e) if e.0.is_qq() => {
                    raise(ErrorKind::ValueError, "an MPQ is not an integer")
                }
                _ => not_ported("rs_pow with this exponent"),
            };
            element(|| rs::rs_pow_rational(&p, a, b, &x, prec))
        }
        "_nth_root1" | "rs_nth_root" => {
            let [p, n, x, prec] = args.bind(["p", "n", "x", "prec"], 4).map(need);
            let p = poly(&p);
            let x = known(&p, &x);
            let (n, prec) = (small(&n), small(&prec));
            let f = if name == "rs_nth_root" {
                rs::rs_nth_root
            } else {
                rs::nth_root1
            };
            poly_elem(f(&p, n, &x, prec))
        }
        "rs_subs" => {
            let [p, rules, x, prec] = args.bind(["p", "rules", "x", "prec"], 4).map(need);
            let p = poly(&p);
            let Obj::Dict(rules) = rules else {
                not_ported("rules that are no dict");
            };
            let rules: Vec<(usize, PolyElem)> = rules
                .borrow()
                .iter()
                .map(|(g, v)| (ring_index(&p.ring, Some(g)), poly(v)))
                .collect();
            if rules.iter().any(|(_, v)| v.ring != p.ring) {
                not_ported("rs_subs with elements of another ring");
            }
            let x = known(&p, &x);
            poly_elem(rs::rs_subs(&p, &rules, &x, small(&prec)))
        }
        "rs_series_reversion" => {
            let [p, x, n, y] = args.bind(["p", "x", "n", "y"], 4).map(need);
            let p = poly(&p);
            let (x, y) = (symbol(&p, &x), known(&p, &y));
            poly_elem(rs::rs_series_reversion(&p, &x, small(&n), &y))
        }
        "rs_series_from_list" => {
            let [p, c, x, prec, concur] = args.bind(["p", "c", "x", "prec", "concur"], 4);
            let p = poly(&need(p));
            let c = need(c);
            let c = items(&c).unwrap_or_else(|| not_ported("coefficients that are no list"));
            let x = known(&p, &need(x));
            let concur = match concur {
                Some(Obj::Int(n)) => !n.is_zero(),
                o => flag(o, true),
            };
            poly_elem(rs::rs_series_from_list(
                &p,
                &c,
                &x,
                small(&need(prec)),
                concur,
            ))
        }
        "rs_fun" => {
            args.no_more_keywords();
            let [p, f, x, prec] = &args.pos[..] else {
                not_ported("rs_fun with other arguments");
            };
            let f = match f {
                Obj::Entry(e) => e
                    .target
                    .strip_prefix("sympy.polys.ring_series.")
                    .and_then(rs::function),
                _ => None,
            };
            let Some(f) = f else {
                not_ported("rs_fun of this function");
            };
            let p = poly(p);
            let x = known(&p, x);
            let prec = small(prec);
            element(|| rs::rs_fun(&p, f, &x, prec))
        }
        "mul_xin" | "pow_xin" => {
            let [p, i, n] = args.bind(["p", "i", "n"], 3).map(need);
            let p = poly(&p);
            let i = usize::try_from(small(&i))
                .ok()
                .filter(|i| *i < p.ring.ngens())
                .unwrap_or_else(|| not_ported("this index of a generator"));
            let n = small(&n);
            poly_elem(if name == "mul_xin" {
                rs::mul_xin(&p, i, n)
            } else {
                rs::pow_xin(&p, i, n)
            })
        }
        "rs_hadamard_exp" => {
            let [p, inverse] = args.bind(["p1", "inverse"], 1);
            poly_elem(rs::rs_hadamard_exp(&poly(&need(p)), flag(inverse, false)))
        }
        "rs_compose_add" => {
            let [a, b] = args.bind(["p1", "p2"], 2).map(need);
            poly_elem(rs::rs_compose_add(&poly(&a), &poly(&b)))
        }
        "rs_series" => {
            let [e, a, prec] = args.bind(["expr", "a", "prec"], 3).map(need);
            let (Obj::Expr(e), Obj::Expr(a)) = (e, a) else {
                not_ported("rs_series of these objects");
            };
            if !a.is_Symbol() {
                not_ported("rs_series in what is no symbol");
            }
            let prec = small(&prec);
            let (rooted, _) = rs::with_order(|| rs::rs_series_in_roots(&e, &a, prec));
            if let Some(v) = rooted {
                return Ok(only_expr(v));
            }
            element(|| rs::rs_series(&e, &a, prec))
        }
        _ => return Err(args),
    })
}
