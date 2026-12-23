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
