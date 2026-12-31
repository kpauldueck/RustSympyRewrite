//! The calls of `sympy.concrete` into polys, and those into packages that
//! are elsewhere: solvers, series, `simplify`. Each is one
//! function with SymPy's name, so connecting the real one changes one place.

use rsympy_num::Rational;

use crate::error::{ErrorKind, catch_any, catch_kind, not_ported};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::Obj;
use crate::polys::partfrac::Apart;
use crate::polys::poly::Poly;
use crate::polys::polyroots::RootsOptions;
use crate::py::PyDict;
use crate::solver_calls;

/// `e.as_poly(x)`.
pub(crate) fn as_poly(e: &Expr, x: &Expr) -> Option<Poly> {
    if !e.is_a(Tag::Expr) {
        not_ported(format!("{}.as_poly", e.class_name()));
    }
    let kinds = [ErrorKind::PolynomialError, ErrorKind::GeneratorsNeeded];
    catch_any(&kinds, || Poly::with_gens(e, std::slice::from_ref(x))).ok()
}

/// The coefficients of `p`, constant term first.
pub(crate) fn ascending(p: &Poly) -> Vec<Expr> {
    let mut c = p.all_coeffs();
    c.reverse();
    c
}

/// The coefficients of `e.as_poly(x)`, constant term first, if they are
/// rational.
pub(crate) fn as_rational_poly(e: &Expr, x: &Expr) -> Option<Vec<Rational>> {
    ascending(&as_poly(e, x)?)
        .iter()
        .map(Expr::as_rational)
        .collect()
}

/// `apart` raised `PolynomialError`.
pub(crate) struct PolynomialError;

/// `apart(f, x)`.
pub(crate) fn apart(f: &Expr, x: &Expr) -> Result<Expr, PolynomialError> {
    let apart = Apart {
        x: Some(Obj::Expr(x.clone())),
        full: false,
        options: vec![],
    };
    catch_any(&[ErrorKind::PolynomialError], || apart.apart(f)).map_err(|_| PolynomialError)
}

pub use crate::polys::polytools::factor;

/// `together(e)`.
pub(crate) fn together(e: &Expr) -> Expr {
    crate::polys::rationaltools::together(e, false, true)
}

/// `solve(eq, x)` for one Symbol `x`.
pub(crate) fn solve(eq: &Expr, x: &Expr) -> Vec<Expr> {
    solver_calls::solve_one(eq, x)
}

/// `solve(eqs, dict=True)`.
pub(crate) fn solve_dict(eqs: &[Expr]) -> Vec<Vec<(Expr, Expr)>> {
    solver_calls::solve_dicts(eqs, &[])
}

/// The one integer `s` among `solve(L.subs(i, i + m) + R, m)` for which
/// `L.subs(i, i + s) + R` is zero, if there is just one.
pub(crate) fn telescopic_shift(l: &Expr, r: &Expr, i: &Expr) -> Option<Expr> {
    let m = crate::symbol::dummy(Some("m"), &[]);
    let mut found = catch_kind(ErrorKind::NotImplementedError, || {
        solve(&(l.subs(i, &(i + &m)) + r), &m)
    })?;
    found.retain(|s_| {
        let rest = || (l.subs(i, &(i + s_)) + r).expand(true, &Hints::default());
        s_.is_Integer() && rest().is_zero() == Some(true)
    });
    let [s_] = &found[..] else {
        return None;
    };
    Some(s_.clone())
}

pub(crate) use crate::simplify::special::hypersimp;

/// `factor(hypersimp(f, k))`, of a Rational where the ratio is a Float.
pub(crate) fn factored_hypersimp(f: &Expr, k: &Expr) -> Option<Expr> {
    let mut hs = hypersimp(f, k)?;
    if hs.is_Float() {
        hs = nsimplify(&hs);
    }
    Some(factor(&hs))
}

/// `e.is_hypergeometric(k)`.
pub(crate) fn is_hypergeometric(e: &Expr, k: &Expr) -> Option<bool> {
    if e.has_cls(C::Piecewise) {
        return None;
    }
    Some(hypersimp(e, k).is_some())
}

/// `simplify(e)`.
pub(crate) fn simplify(e: &Expr) -> Expr {
    crate::simplify::simplify(e)
}

/// `simplify(e) == 0`.
pub(crate) fn simplifies_to_zero(e: &Expr) -> bool {
    simplify(e).is_cls(C::Zero)
}

/// `nsimplify(e)`.
pub(crate) fn nsimplify(e: &Expr) -> Expr {
    crate::nsimplify::nsimplify(e, &Default::default())
}

pub(crate) use crate::simplify::combsimp::combsimp;

/// `hyper(ap, bq, x)`, as `(hyperexpand(h), h.convergence_statement)`.
pub(crate) fn hyper_sum(ap: &[Expr], bq: &[Expr], x: &Expr) -> (Expr, Expr) {
    let h = crate::functions::special::hyper::hyper(ap, bq, x);
    let value = crate::simplify::hyperexpand::hyperexpand(&h, false, Some("default"), None);
    (
        value,
        crate::functions::special::hyper::convergence_statement(&h),
    )
}

/// `limit_seq(e, n)`.
pub(crate) fn limit_seq(e: &Expr, n: &Expr) -> Option<Expr> {
    crate::series::limitseq::limit_seq(e, Some(n), 5)
}

/// `is_decreasing(e, interval)`.
pub(crate) fn is_decreasing(e: &Expr, interval: &Expr) -> Option<bool> {
    crate::calculus::singularities::is_decreasing(e, interval, None)
}

/// `solveset(e, x, domain)`.
pub(crate) fn solveset(e: &Expr, x: &Expr, domain: &Expr) -> Expr {
    crate::polyhooks::solveset(e, Some(x), domain)
}

/// `residue(e, x, x0)`.
pub(crate) fn residue(e: &Expr, x: &Expr, x0: &Expr) -> Expr {
    crate::series::residues::residue(e, x, x0)
}

/// `poly.sqf_part().all_roots()`.
pub(crate) fn all_roots_of_sqf_part(p: &Poly) -> Vec<Expr> {
    p.sqf_part().all_roots(true)
}

/// `roots(poly)`.
pub(crate) fn roots(p: &Poly) -> PyDict<Expr, i64> {
    crate::polys::polyroots::roots(&p.expr(), &[], &RootsOptions::default())
}

/// `e.limit(x, x0)`.
pub(crate) fn limit(e: &Expr, x: &Expr, x0: &Expr) -> Expr {
    crate::limit::limit(e, x, x0, "+").doit(&Hints::flags(&[("deep", false)]))
}

/// The assumptions `integer=True, positive=True`.
pub(crate) const POSITIVE_INTEGER: [(Fact, bool); 2] =
    [(Fact::Integer, true), (Fact::Positive, true)];
