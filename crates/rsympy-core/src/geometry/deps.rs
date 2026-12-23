//! What `sympy.geometry` needs of packages that other teams port:
//! `simplify`, `solve`, matrices, ... One thin wrapper each, to be connected
//! when they land.

use crate::error::not_ported;
use crate::expr::Expr;

/// `simplify(e)`.
pub(crate) fn simplify(e: &Expr) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    not_ported("simplify: geometry")
}

/// `nsimplify(f, rational=True)` of a Float.
pub(crate) fn nsimplify_rational(_f: &Expr) -> Expr {
    not_ported("nsimplify: geometry")
}

/// `solve(eqs, *symbols, dict=True)`: each solution's `(symbol, value)`s.
pub(crate) fn solve_dict(_eqs: &[Expr], _symbols: &[Expr]) -> Vec<Vec<(Expr, Expr)>> {
    not_ported("solve: geometry")
}

/// `cancel(e)`.
pub(crate) fn cancel(_e: &Expr) -> Expr {
    not_ported("cancel: geometry")
}

/// `Matrix(rows).rref(simplify=True)`: the rows and the pivots.
pub(crate) fn rref(_rows: Vec<Vec<Expr>>) -> (Vec<Vec<Expr>>, Vec<usize>) {
    not_ported("Matrix.rref: geometry")
}

/// `expr.equals(other)` of two `Expr`s.
pub(crate) fn expr_equals(_a: &Expr, _b: &Expr) -> Option<bool> {
    not_ported("Expr.equals: geometry")
}

/// `trigsimp(e)`.
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    not_ported("trigsimp: geometry")
}

/// `solve(eqs, symbols, set=True)[1]`: the solutions, a value for each symbol,
/// in any order.
pub(crate) fn solve_set(_eqs: &[Expr], _symbols: &[Expr]) -> Vec<Vec<Expr>> {
    not_ported("solve: geometry")
}

/// `solve(eqs, symbols)` for two or more equations: a list of tuples.
pub(crate) fn solve_tuples(_eqs: &[Expr], _symbols: &[Expr]) -> Vec<Vec<Expr>> {
    not_ported("solve: geometry")
}

/// `solve(eq, symbol)`: the list of solutions.
pub(crate) fn solve_one(_eq: &Expr, _symbol: &Expr) -> Vec<Expr> {
    not_ported("solve: geometry")
}

/// `Poly(eq, x).real_roots()`; `None` where that raises `DomainError`,
/// `PolynomialError` or `NotImplementedError`.
pub(crate) fn real_roots(_eq: &Expr, _x: &Expr) -> Option<Vec<Expr>> {
    not_ported("Poly.real_roots: geometry")
}

/// `polyutils._nsort(roots, separated=True)[0]`: the real roots, sorted.
pub(crate) fn nsort_real(_roots: Vec<Expr>) -> Vec<Expr> {
    not_ported("_nsort: geometry")
}

/// `elliptic_e(m)`.
pub(crate) fn elliptic_e(_m: &Expr) -> Expr {
    not_ported("elliptic_e: geometry")
}

/// `integrate(f, (x, a, b))`.
pub(crate) fn integrate(_f: &Expr, _limits: &Expr) -> Expr {
    not_ported("integrate: geometry")
}
