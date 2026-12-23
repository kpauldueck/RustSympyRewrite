//! `sympy.geometry.util`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `intersection(*entities, pairwise=pairwise)`.
pub fn intersection(_entities: &[Expr], _pairwise: bool) -> Vec<Expr> {
    not_ported("geometry.intersection")
}

/// `find(x, equation)`: the free symbol `x` (a Symbol, or a `Str` with its
/// name).
pub fn find(_x: &Expr, _equation: &Expr) -> Expr {
    not_ported("geometry.util.find")
}

/// `convex_hull(*args)`.
pub fn convex_hull(_args: &[Expr]) -> Expr {
    not_ported("convex_hull")
}

/// `convex_hull(*args, polygon=False)`: the upper and lower hulls.
pub fn convex_hull_sides(_args: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    not_ported("convex_hull")
}

/// `are_similar(e1, e2)`.
pub fn are_similar(_e1: &Expr, _e2: &Expr) -> bool {
    not_ported("are_similar")
}

/// `idiff(eq, y, x, n)`: `y` as `dep[0]`, the dependent symbols `dep`.
pub fn idiff(_eq: &Expr, _dep: &[Expr], _x: &Expr, _n: usize) -> Expr {
    not_ported("idiff")
}
