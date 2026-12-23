//! `sympy.simplify.simplify.besselsimp`: written here because `checkodesol`
//! calls it for every equation. It goes when `rsympy-core` has its own.

use rsympy_core::basic::Pattern;
use rsympy_core::error::{ErrorKind, catch_kind};
use rsympy_core::functions::complexes::{exp_polar, unpolarify};
use rsympy_core::functions::{self, HintValue, Hints, exp};
use rsympy_core::matching::{ReplaceQuery, ReplaceValue};
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, Expr, compare, ops, s};

use crate::ode::single::decided;

fn call(cls: C, nu: &Expr, z: &Expr) -> Expr {
    functions::call(cls, vec![nu.clone(), z.clone()])
}

/// `e.replace(cls, to)` for a function of two arguments.
fn replace(e: &Expr, cls: C, to: &dyn Fn(&Expr, &Expr) -> Expr) -> Expr {
    e.replace(
        &ReplaceQuery::Type(Pattern::Class(cls)),
        &ReplaceValue::Args(&|args| Some(to(&args[0], &args[1]))),
    )
}

/// `e.expand(func=True)`
fn expand_func(e: &Expr) -> Expr {
    let mut hints = Hints::default();
    hints.set("func", HintValue::Bool(true));
    e.expand(true, &hints)
}

/// `expander(fro)(nu, z)`; `z0` is a Dummy.
fn expander(fro: C, z0: &Expr, nu: &Expr, z: &Expr) -> Expr {
    let one = s::one();
    if ops::rem(nu, &one) == s::half() {
        let e = call(fro, nu, z0).rewrite("besselj").rewrite("jn");
        let e = unpolarify(&expand_func(&e), false).subs(z0, z);
        super::simplify(&super::trigsimp(&e))
    } else if nu.is_Integer() && nu.p() > one.p() {
        expand_func(&call(fro, nu, z))
    } else {
        call(fro, nu, z)
    }
}

/// `_use_recursion(bessel, expr)`
fn use_recursion(bessel: C, mut expr: Expr) -> Expr {
    loop {
        // (a set in SymPy: only bessels of the same real part of the order
        // depend on its order)
        let found = expr.find(&ReplaceQuery::Type(Pattern::Class(bessel)));
        let mut keyed: Vec<(Expr, Expr)> = found
            .into_iter()
            .map(|b| (functions::re(b.arg(0)), b))
            .collect();
        let sorted = catch_kind(ErrorKind::TypeError, || {
            catch_kind(ErrorKind::ValueError, || {
                compare::py_sort_by(&mut keyed, |a, b| decided(&ops::lt(&a.0, &b.0)));
            })
        })
        .flatten();
        if sorted.is_none() {
            return expr;
        }
        let next = keyed.iter().find_map(|(_, ba)| {
            let (a, x) = (ba.arg(0), ba.arg(1));
            let (up1, up2) = (a + s::one(), a + Expr::integer(2));
            let bap1 = call(bessel, &up1, x);
            let bap2 = call(bessel, &up2, x);
            (expr.has(&bap1) && expr.has(&bap2))
                .then(|| expr.subs(ba, &(Expr::integer(2) * up1 / x * bap1 - bap2)))
        });
        match next {
            Some(e) => expr = e,
            None => return expr,
        }
    }
}

/// `besselsimp(expr)`
pub(crate) fn besselsimp(orig_expr: &Expr) -> Expr {
    let kinds = [C::Besselj, C::Bessely, C::Besseli, C::Besselk];
    if !kinds.iter().any(|c| orig_expr.has_cls(*c)) {
        // nothing is replaced
        return orig_expr.clone();
    }
    let i = s::imaginary_unit();
    let ipi = &i * s::pi();
    let has_factor = |z: &Expr, factors: &[Expr]| z.mul_args().iter().any(|f| factors.contains(f));

    let ifactors = [i, exp_polar(&(&ipi / 2)), exp_polar(&(-&ipi / 2))];
    let rewritten = |fro: C, to: &str, e: &Expr| {
        replace(e, fro, &|nu, z| {
            let old = call(fro, nu, z);
            if has_factor(z, &ifactors) {
                old.rewrite(to)
            } else {
                old
            }
        })
    };
    let expr = rewritten(C::Besselj, "besseli", orig_expr);
    let expr = rewritten(C::Besseli, "besselj", &expr);

    let minusfactors = [s::negative_one(), exp_polar(&ipi)];
    let to_minus = |fro: C, e: &Expr| {
        replace(e, fro, &|nu, z| {
            if has_factor(z, &minusfactors) {
                exp(&(&ipi * nu)) * call(fro, nu, &(exp_polar(&-&ipi) * z))
            } else {
                call(fro, nu, z)
            }
        })
    };
    let expr = to_minus(C::Besselj, &expr);
    let mut expr = to_minus(C::Besseli, &expr);

    let z0 = dummy(Some("z"), &[]);
    for fro in kinds {
        expr = replace(&expr, fro, &|nu, z| expander(fro, &z0, nu, z));
    }

    for bessel in [C::Besselj, C::Bessely] {
        if expr.has_cls(bessel) {
            expr = use_recursion(bessel, expr);
        }
    }
    if expr != *orig_expr {
        expr = rsympy_core::polys::polytools::factor(&expr);
    }
    expr
}
