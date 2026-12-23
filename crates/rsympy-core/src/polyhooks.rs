//! The calls of `simplify`, `series` and `calculus` into `sympy.polys`,
//! with SymPy's defaults.

use crate::expr::Expr;
use crate::polys::{polytools, rationaltools};

/// `cancel(e)`.
pub fn cancel(e: &Expr) -> Expr {
    polytools::cancel(e)
}

/// `factor(e)`.
pub fn factor(e: &Expr) -> Expr {
    polytools::factor(e)
}

/// `together(e)`.
pub fn together(e: &Expr) -> Expr {
    rationaltools::together(e, false, true)
}
