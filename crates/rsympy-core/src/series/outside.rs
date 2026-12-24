//! Calls of the series code into parts of SymPy that other modules do not
//! have yet, one function each, and small spellings of Python calls.

use crate::expr::Expr;
use crate::numbers::s;

/// `e.limit(x, x0, dir)`.
pub(crate) fn limit(e: &Expr, x: &Expr, x0: &Expr, dir: &str) -> Expr {
    crate::limit::compute_limit(e, x, x0, dir)
}

/// `e.limit(x, 0)`.
pub(crate) fn limit_at_zero(e: &Expr, x: &Expr) -> Expr {
    limit(e, x, &s::zero(), "+")
}

/// `e.trigsimp()`.
pub(crate) use crate::trigsimp::trigsimp;

/// `e.simplify()`.
pub(crate) use crate::simplify::simplify;

/// `integrate(e, *limits)`.
pub(crate) fn integrate(e: &Expr, limits: &[Expr]) -> Expr {
    limits
        .iter()
        .fold(e.clone(), |e, l| crate::polyhooks::integrate(&e, l))
}

/// `degree(f, x)`.
pub(crate) fn degree(f: &Expr, x: &Expr) -> Expr {
    crate::polys::polytools::degree(f, x)
}

/// `powdenest(eq, force=True)`.
pub(crate) fn powdenest_force(eq: &Expr) -> Expr {
    crate::powsimp::powdenest_with(eq, true, false)
}
