//! Names of the meijer area.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::complexes::{polarify, unpolarify, unpolarify_subs};
use crate::generated::Tag;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::pyobj::Obj;

use crate::integrals::meijerint::{self, Cond, Definite, Term};
use crate::parsing::routes::{basic, expr, flag, given, pair, sympified};
use crate::simplify::gammasimp;

use super::Method;

pub(super) const METHODS: &[Method] = &[("gammasimp", |e| e.is_a(Tag::Expr))];

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.simplify.gammasimp.gammasimp" => {
            let [e] = args.bind(["expr"], 1);
            expr(gammasimp::gammasimp(&basic(e, "gammasimp")))
        }
        "sympy.simplify.combsimp.combsimp" => {
            let [e] = args.bind(["expr"], 1);
            expr(crate::simplify::combsimp::combsimp(&basic(e, "combsimp")))
        }
        "sympy.simplify.gammasimp._gammasimp" => {
            let [e, as_comb] = args.bind(["expr", "as_comb"], 2);
            let e = basic(e, "_gammasimp");
            expr(gammasimp::gammasimp_(&e, flag(as_comb, false)))
        }
        "sympy.functions.elementary.complexes.polarify" => {
            let [e, subs, lift] = args.bind(["eq", "subs", "lift"], 1);
            let (subs, lift) = (flag(subs, true), flag(lift, false));
            match polarify(&sympified(e), subs, lift) {
                (e, None) => expr(e),
                (e, Some(reps)) => {
                    let reps = reps.into_iter().map(|(r, s)| (expr(r), expr(s))).collect();
                    Obj::tuple(vec![
                        expr(e),
                        Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(reps))),
                    ])
                }
            }
        }
        "sympy.functions.elementary.complexes.unpolarify" => {
            let [e, subs, exponents_only] = args.bind(["eq", "subs", "exponents_only"], 1);
            let e = match e {
                Some(Obj::Bool(b)) => return Ok(Obj::Bool(b)),
                e => sympified(e),
            };
            expr(match given(subs) {
                None => unpolarify(&e, flag(exponents_only, false)),
                Some(Obj::Dict(d)) => {
                    let d = d.borrow();
                    let pairs = d.iter().map(|(k, v)| (sympify_expr(k), sympify_expr(v)));
                    unpolarify_subs(&e, pairs.collect())
                }
                Some(_) => not_ported("unpolarify with subs that are no dict"),
            })
        }
        _ => {
            let Some(name) = target.strip_prefix("sympy.integrals.meijerint.") else {
                return Err(args);
            };
            return call_meijerint(name, args);
        }
    })
}

/// A condition, which may be a Python bool.
fn cond(c: Cond) -> Obj {
    match c {
        Cond::Py(b) => Obj::Bool(b),
        Cond::Expr(e) => expr(e),
    }
}

/// `[(C, s, G), ...]`.
fn terms(l: Vec<Term>) -> Obj {
    let number = |e: Expr, python: bool| match e.as_int() {
        Some(i) if python => Obj::Int(i.clone()),
        _ => expr(e),
    };
    let term = |t: Term| {
        Obj::tuple(vec![
            number(t.c, t.ints.0),
            number(t.s, t.ints.1),
            expr(t.g),
        ])
    };
    Obj::list(l.into_iter().map(term).collect())
}

fn definite(r: Option<Definite>) -> Obj {
    match r {
        Some((res, c)) => Obj::tuple(vec![expr(res), cond(c)]),
        None => Obj::None,
    }
}

fn optional(e: Option<Expr>) -> Obj {
    e.map_or(Obj::None, expr)
}

/// A function of `sympy.integrals.meijerint`.
fn call_meijerint(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "meijerint_indefinite" | "_meijerint_indefinite_1" => {
            let [f, x] = args.bind(["f", "x"], 2);
            let (f, x) = (sympified(f), basic(x, name));
            optional(match name {
                "meijerint_indefinite" => meijerint::meijerint_indefinite(&f, &x),
                _ => meijerint::meijerint_indefinite_1(&f, &x),
            })
        }
        "meijerint_definite" => {
            let [f, x, a, b] = args.bind(["f", "x", "a", "b"], 4);
            let (f, x) = (sympified(f), basic(x, name));
            let (a, b) = (sympified(a), sympified(b));
            definite(meijerint::meijerint_definite_cond(&f, &x, &a, &b))
        }
        "_meijerint_definite_2" | "_meijerint_definite_3" => {
            let [f, x] = args.bind(["f", "x"], 2);
            let (f, x) = (basic(f, name), basic(x, name));
            definite(match name {
                "_meijerint_definite_2" => meijerint::meijerint_definite_2(&f, &x),
                _ => meijerint::meijerint_definite_3(&f, &x),
            })
        }
        "_meijerint_definite_4" => {
            let [f, x, only_double] = args.bind(["f", "x", "only_double"], 2);
            let (f, x) = (basic(f, name), basic(x, name));
            definite(meijerint::meijerint_definite_4(
                &f,
                &x,
                flag(only_double, false),
            ))
        }
        "meijerint_inversion" => {
            let [f, x, t] = args.bind(["f", "x", "t"], 3);
            let (f, x, t) = (basic(f, name), basic(x, name), basic(t, name));
            optional(meijerint::meijerint_inversion(&f, &x, &t))
        }
        "_rewrite_single" => {
            let [f, x, recursive] = args.bind(["f", "x", "recursive"], 2);
            let (f, x) = (basic(f, name), basic(x, name));
            match meijerint::rewrite_single(&f, &x, flag(recursive, true)) {
                Some((l, c)) => Obj::tuple(vec![terms(l), cond(c)]),
                None => Obj::None,
            }
        }
        "_rewrite1" => {
            let [f, x, recursive] = args.bind(["f", "x", "recursive"], 2);
            let (f, x) = (basic(f, name), basic(x, name));
            match meijerint::rewrite1(&f, &x, flag(recursive, true)) {
                Some((fac, po, l, c)) => Obj::tuple(vec![expr(fac), expr(po), terms(l), cond(c)]),
                None => Obj::None,
            }
        }
        "_rewrite2" => {
            let [f, x] = args.bind(["f", "x"], 2);
            match meijerint::rewrite2(&basic(f, name), &basic(x, name)) {
                Some((fac, po, g1, g2, c)) => {
                    Obj::tuple(vec![expr(fac), expr(po), terms(g1), terms(g2), cond(c)])
                }
                None => Obj::None,
            }
        }
        "_inflate_g" => {
            let [g, n] = args.bind(["g", "n"], 2);
            let n = sympified(n);
            let Some(n) = n.as_int() else {
                not_ported("_inflate_g by something else than an int");
            };
            let (c, h) = meijerint::inflate_g(&basic(g, name), n);
            pair(c, h)
        }
        "_inflate_fox_h" => {
            let [g, a] = args.bind(["g", "a"], 2);
            let (c, h) = meijerint::inflate_fox_h(&basic(g, name), &basic(a, name));
            pair(c, h)
        }
        "_flip_g" => {
            let [g] = args.bind(["g"], 1);
            expr(meijerint::flip_g(&basic(g, name)))
        }
        "_get_coeff_exp" => {
            let [e, x] = args.bind(["expr", "x"], 2);
            let (c, m) = meijerint::get_coeff_exp(&basic(e, name), &basic(x, name));
            pair(c, m)
        }
        "_split_mul" => {
            let [f, x] = args.bind(["f", "x"], 2);
            let (fac, po, g) = meijerint::split_mul(&basic(f, name), &basic(x, name));
            Obj::tuple(vec![expr(fac), expr(po), expr(g)])
        }
        "_mul_args" => {
            let [f] = args.bind(["f"], 1);
            let l = meijerint::mul_args(&basic(f, name));
            Obj::list(l.into_iter().map(expr).collect())
        }
        "_condsimp" => {
            let [c, first] = args.bind(["cond", "first"], 1);
            if !flag(first, true) {
                return Ok(expr(meijerint::condsimp_node(&basic(c, name))));
            }
            expr(meijerint::condsimp(&basic(c, name)))
        }
        "_my_unpolarify" | "_eval_cond" => {
            let [c] = args.bind([if name == "_eval_cond" { "cond" } else { "f" }], 1);
            match c {
                Some(Obj::Bool(b)) => Obj::Bool(b),
                c if name == "_eval_cond" => expr(meijerint::eval_cond(&basic(c, name))),
                c => expr(meijerint::my_unpolarify(&basic(c, name))),
            }
        }
        "_is_analytic" => {
            let [f, x] = args.bind(["f", "x"], 2);
            Obj::Bool(meijerint::is_analytic(&basic(f, name), &basic(x, name)))
        }
        "_my_principal_branch" => {
            let [e, period, full_pb] = args.bind(["expr", "period", "full_pb"], 2);
            let (e, period) = (basic(e, name), basic(period, name));
            expr(meijerint::my_principal_branch(
                &e,
                &period,
                flag(full_pb, false),
            ))
        }
        "_int0oo_1" => {
            let [g, x] = args.bind(["g", "x"], 2);
            expr(meijerint::int0oo_1(&basic(g, name), &basic(x, name)))
        }
        "_int0oo" => {
            let [g1, g2, x] = args.bind(["g1", "g2", "x"], 3);
            let (g1, g2, x) = (basic(g1, name), basic(g2, name), basic(x, name));
            expr(meijerint::int0oo(&g1, &g2, &x))
        }
        "_int_inversion" => {
            let [g, x, t] = args.bind(["g", "x", "t"], 3);
            let (g, x, t) = (basic(g, name), basic(x, name), basic(t, name));
            expr(meijerint::int_inversion(&g, &x, &t))
        }
        "_rewrite_saxena_1" | "_rewrite_inversion" => {
            let [fac, po, g, x] = args.bind(["fac", "po", "g", "x"], 4);
            let (fac, po) = (basic(fac, name), basic(po, name));
            let (g, x) = (basic(g, name), basic(x, name));
            let (c, g) = match name {
                "_rewrite_inversion" => meijerint::rewrite_inversion(&fac, &po, &g, &x),
                _ => meijerint::rewrite_saxena_1(&fac, &po, &g, &x),
            };
            pair(c, g)
        }
        "_rewrite_saxena" => {
            let [fac, po, g1, g2, x, full_pb] =
                args.bind(["fac", "po", "g1", "g2", "x", "full_pb"], 5);
            let (fac, po) = (basic(fac, name), basic(po, name));
            let (g1, g2, x) = (basic(g1, name), basic(g2, name), basic(x, name));
            match meijerint::rewrite_saxena(&fac, &po, &g1, &g2, &x, flag(full_pb, false)) {
                Some((c, f1, f2)) => Obj::tuple(vec![expr(c), expr(f1), expr(f2)]),
                None => Obj::None,
            }
        }
        "_check_antecedents_1" => {
            let [g, x, helper] = args.bind(["g", "x", "helper"], 2);
            let (g, x) = (basic(g, name), basic(x, name));
            expr(meijerint::check_antecedents_1(&g, &x, flag(helper, false)))
        }
        "_check_antecedents" => {
            let [g1, g2, x] = args.bind(["g1", "g2", "x"], 3);
            let (g1, g2, x) = (basic(g1, name), basic(g2, name), basic(x, name));
            expr(meijerint::check_antecedents(&g1, &g2, &x))
        }
        "_check_antecedents_inversion" => {
            let [g, x] = args.bind(["g", "x"], 2);
            let (g, x) = (basic(g, name), basic(x, name));
            cond(meijerint::check_antecedents_inversion(&g, &x))
        }
        _ => return Err(args),
    })
}

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        "gammasimp" => {
            args.bind::<0>([], 0);
            expr(gammasimp::gammasimp(e))
        }
        _ => not_ported(format!("the method {name}")),
    }
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
