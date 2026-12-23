//! What `sympy.stats` needs from packages that are not ported yet. Each
//! function is one call of SymPy; to connect a port, replace its body.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::parsing::pyobj::Obj;

/// The keyword arguments a caller passes on (`**kwargs`).
pub(crate) type Kwargs<'a> = &'a [(String, Obj)];

/// `e.doit()`.
pub(crate) fn doit(e: &Expr) -> Expr {
    e.doit(&Hints::default())
}

/// `integrate(f, (x, a, b), **kwargs)`; with a set, `integrate(f, (x, a))`.
pub(crate) fn integrate(_f: &Expr, _limit: &[&Expr], _kwargs: Kwargs) -> Expr {
    not_ported("stats: integrate")
}

/// `summation(f, (k, a, b), **kwargs)`.
pub(crate) fn summation(_f: &Expr, _limit: [&Expr; 3], _kwargs: Kwargs) -> Expr {
    not_ported("stats: summation")
}

/// `solveset(f, symbol, domain)`.
pub(crate) fn solveset(_f: &Expr, _symbol: &Expr, _domain: &Expr) -> Expr {
    not_ported("stats: solveset")
}

/// `reduce_rational_inequalities([[condition]], gen, relational=False)`
/// (which may raise `PolynomialError`).
pub(crate) fn reduce_rational_inequalities(_condition: &Expr, _gen: &Expr) -> Expr {
    not_ported("stats: reduce_rational_inequalities")
}

/// The coefficients of `poly(expr, var)`, from the constant up: `None` if
/// it raises `PolynomialError`, empty for the zero polynomial.
pub(crate) fn poly_coefficients(_expr: &Expr, _var: &Expr) -> Option<Vec<Expr>> {
    not_ported("stats: poly")
}

/// The coefficients of `poly(series(f, t, 0, n).removeO(), t)` from the
/// constant up to `t**(n - 1)`; `None` if one of them raises
/// `PolynomialError`.
pub(crate) fn series_coefficients(_f: &Expr, _t: &Expr, _n: usize) -> Option<Vec<Expr>> {
    not_ported("stats: series")
}
