//! `besselsimp` of `sympy/simplify/simplify.py`.

use crate::compare::py_sort_by;
use crate::error::{ErrorKind, catch_kind};
use crate::expr::Expr;
use crate::functions::complexes::{exp_polar, unpolarify};
use crate::functions::{Hints, call, exp, mod_, re};
use crate::generated::ClassId as C;
use crate::matching::ReplaceQuery;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::factor;
use crate::symbol::dummy;
use crate::trigsimp::trigsimp;

use super::pipeline::simplify;
use super::replace_cls;

/// `e.expand(func=True)`.
fn expand_func_too(e: &Expr) -> Expr {
    e.expand(true, &Hints::flags(&[("func", true)]))
}

/// `expr.replace(bessel, replacer(bessel, to, factors))`: `to(nu, z)` for
/// each `bessel(nu, z)` whose `z` has one of the `factors`.
fn replace_factors(
    expr: &Expr,
    bessel: C,
    factors: &[Expr],
    to: &dyn Fn(&Expr, &Expr) -> Expr,
) -> Expr {
    replace_cls(expr, bessel, &|args| {
        if args[1].mul_args().iter().any(|f| factors.contains(f)) {
            to(&args[0], &args[1])
        } else {
            call(bessel, args.to_vec())
        }
    })
}

/// `expander(bessel)`: half-integer orders by trigonometric functions,
/// integer orders above 1 by lower ones. `z0` is `Dummy('z')`.
fn expand_order(bessel: C, z0: &Expr, args: &[Expr]) -> Expr {
    let (nu, z) = (&args[0], &args[1]);
    let f = |z: &Expr| call(bessel, vec![nu.clone(), z.clone()]);
    if mod_(nu, &s::one()) == s::half() {
        let spherical = f(z0).rewrite("besselj").rewrite("jn");
        let e = unpolarify(&expand_func_too(&spherical), false);
        simplify(&trigsimp(&e.subs(z0, z)))
    } else if nu.is_Integer() && ops::gt(nu, &s::one()).truthy() {
        expand_func_too(&f(z))
    } else {
        f(z)
    }
}

/// `_use_recursion(bessel, expr)`: eliminates `f(a, x)` where `f(a + 1, x)`
/// and `f(a + 2, x)` occur too.
fn use_recursion(bessel: C, expr: Expr) -> Expr {
    let mut expr = expr;
    loop {
        // (SymPy sorts a set; the order of equal orders is Python's)
        let is_bessel = |e: &Expr| e.is_cls(bessel);
        let mut bessels = expr.find(&ReplaceQuery::Callable(&is_bessel));
        // `None` when nothing is left to eliminate
        let step = || {
            py_sort_by(&mut bessels, |a, b| {
                ops::lt(&re(a.arg(0)), &re(b.arg(0))).truthy()
            });
            bessels.iter().find_map(|ba| {
                let (a, x) = (ba.arg(0), ba.arg(1));
                let bap1 = call(bessel, vec![a + 1, x.clone()]);
                let bap2 = call(bessel, vec![a + 2, x.clone()]);
                (expr.has(&bap1) && expr.has(&bap2)).then(|| {
                    let new = Expr::integer(2) * (a + 1) / x * bap1 - bap2;
                    expr.subs(ba, &new)
                })
            })
        };
        // except (ValueError, TypeError): return expr
        let step = catch_kind(ErrorKind::ValueError, || {
            catch_kind(ErrorKind::TypeError, step)
        });
        match step.flatten().flatten() {
            Some(new) => expr = new,
            None => return expr,
        }
    }
}

/// `besselsimp(expr)`: simplifies bessel-type functions (only J and I). It
/// eliminates factors of `I` and `-1` (their polar equivalents) in front of
/// the argument, then writes functions of half-integer order with
/// trigonometric functions and functions of integer order (> 1) with
/// functions of low order. If the expression changed, it is factored.
pub fn besselsimp(orig_expr: &Expr) -> Expr {
    let i = s::imaginary_unit();
    let i_pi = &i * s::pi();
    let half_turn = &i_pi / 2;

    let ifactors = [i.clone(), exp_polar(&half_turn), exp_polar(&-&half_turn)];
    let rewrite_to = |fro: C, to: &'static str| {
        move |nu: &Expr, z: &Expr| call(fro, vec![nu.clone(), z.clone()]).rewrite(to)
    };
    let mut expr = replace_factors(
        orig_expr,
        C::Besselj,
        &ifactors,
        &rewrite_to(C::Besselj, "besseli"),
    );
    expr = replace_factors(
        &expr,
        C::Besseli,
        &ifactors,
        &rewrite_to(C::Besseli, "besselj"),
    );

    let minusfactors = [s::negative_one(), exp_polar(&i_pi)];
    for bessel in [C::Besselj, C::Besseli] {
        expr = replace_factors(&expr, bessel, &minusfactors, &|nu, z| {
            exp(&(&i_pi * nu)) * call(bessel, vec![nu.clone(), exp_polar(&-&i_pi) * z])
        });
    }

    let z0 = dummy(Some("z"), &[]);
    for bessel in [C::Besselj, C::Bessely, C::Besseli, C::Besselk] {
        expr = replace_cls(&expr, bessel, &|args| expand_order(bessel, &z0, args));
    }

    for bessel in [C::Besselj, C::Bessely] {
        expr = use_recursion(bessel, expr);
    }
    if expr != *orig_expr {
        expr = factor(&expr);
    }
    expr
}
