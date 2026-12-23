//! What `sympy.stats` needs from packages that are ported elsewhere: one
//! thin wrapper each, to be connected when the port is there.

use crate::basic::{Pattern, atoms};
use crate::concrete::Limit;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::matching::{ReplaceQuery, ReplaceValue};
use crate::numbers::s;
use crate::sets::{self, boolean};
use crate::{ops, univariate};

use super::rv::Kwargs;

/// `solveset(f, symbol, domain=S.Complexes)` (`sympy.solvers.solveset`).
pub(crate) fn solveset(_f: &Expr, _symbol: &Expr, _domain: Option<&Expr>) -> Expr {
    not_ported("solvers: solveset")
}

/// `integrate(f, *limits)` (`sympy.integrals.integrals`).
pub(crate) fn integrate_limits(_f: &Expr, _limits: &[Limit]) -> Expr {
    not_ported("integrals: integrate")
}

/// `summation(f, *limits)` (`sympy.concrete.summations`).
pub(crate) fn summation_limits(_f: &Expr, _limits: &[Limit]) -> Expr {
    not_ported("sums: summation")
}

/// `list(linsolve(system, *symbols))[0]` (`sympy.solvers.solveset`) of the
/// augmented matrix `system`, whose solution is unique or has free symbols.
pub(crate) fn linsolve_augmented(_system: &[Vec<Expr>]) -> Vec<Expr> {
    not_ported("solvers: linsolve")
}

/// `beta(x, y)` (`sympy.functions.special.beta_functions`).
pub(crate) fn beta(_x: &Expr, _y: &Expr) -> Expr {
    not_ported("functions: beta")
}

/// `e.doit()`.
pub(crate) fn doit(e: &Expr) -> Expr {
    e.doit(&Hints::default())
}

/// `e.replace(old, new)` for a Symbol `old`.
pub(crate) fn replace(e: &Expr, old: &Expr, new: &Expr) -> Expr {
    e.replace(
        &ReplaceQuery::Expr(old.clone()),
        &ReplaceValue::Expr(new.clone()),
    )
}

/// `integrate(f, limit, **kwargs)`, with `limit` a tuple `(x, a, b)` or
/// `(x, set)`.
pub(crate) fn integrate(_f: &Expr, _limit: &[&Expr], _kwargs: &Kwargs) -> Expr {
    not_ported("integrals: integrate")
}

/// `summation(f, (k, a, b), **kwargs)`.
pub(crate) fn summation(_f: &Expr, _limit: [&Expr; 3], _kwargs: &Kwargs) -> Expr {
    not_ported("concrete: summation")
}

/// `reduce_rational_inequalities([[condition]], gen, relational=False)`,
/// which may raise `PolynomialError`.
///
/// Here for one relation that is linear in `gen` with Rational coefficients.
pub(crate) fn reduce_rational_inequalities(condition: &Expr, generator: &Expr) -> Expr {
    let unported = || -> ! { not_ported("solvers: reduce_rational_inequalities") };
    if !condition.is_a(Tag::Relational)
        || !atoms(condition, &[Pattern::Class(C::Float)]).is_empty()
    {
        unported();
    }
    let e = ops::sub(condition.arg(0), condition.arg(1));
    let Some(coeffs) = univariate::coeffs(&e, generator) else {
        unported()
    };
    let [b, a] = &coeffs[..] else { unported() };
    let (a, b) = (Expr::from_rational(a), Expr::from_rational(b));
    let root = ops::neg(&ops::div(&b, &a));
    let up = a.is_positive() == Some(true);
    let below = |open| sets::interval(&s::negative_infinity(), &root, &boolean(true), &boolean(open));
    let above = |open| sets::interval(&root, &s::infinity(), &boolean(open), &boolean(true));
    match condition.cls() {
        C::Equality => sets::finite_set(vec![root]),
        C::Unequality => sets::union(vec![below(true), above(true)]),
        C::StrictGreaterThan if up => above(true),
        C::StrictGreaterThan => below(true),
        C::GreaterThan if up => above(false),
        C::GreaterThan => below(false),
        C::StrictLessThan if up => below(true),
        C::StrictLessThan => above(true),
        C::LessThan if up => below(false),
        C::LessThan => above(false),
        _ => unported(),
    }
}

/// The coefficients of `poly(expr, var)`, from the constant up: `None` if
/// it raises `PolynomialError`, empty for the zero polynomial.
pub(crate) fn poly_coefficients(_expr: &Expr, _var: &Expr) -> Option<Vec<Expr>> {
    not_ported("polys: poly")
}

/// The `n` coefficients of `poly(series(f, t, 0, n).removeO(), t)`, from the
/// constant up; `None` if one of the calls raises `PolynomialError`.
pub(crate) fn series_coefficients(_f: &Expr, _t: &Expr, _n: usize) -> Option<Vec<Expr>> {
    not_ported("series: series")
}
