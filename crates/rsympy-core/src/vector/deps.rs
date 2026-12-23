//! What this package calls in others that are not ported yet. Each function
//! is one SymPy function: connect it here when it lands.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::Tag;

/// `simplify(e)`.
pub fn simplify(e: &Expr) -> Expr {
    // What SymPy's `simplify` gives back before it does anything:
    // numbers (`expr.is_zero`, `collect_abs(signsimp(expr))`) and atoms.
    if e.is_a(Tag::Expr) {
        if e.is_zero() == Some(true) {
            return if e.is_Number() {
                e.clone()
            } else {
                crate::numbers::s::zero()
            };
        }
        if e.args().is_empty() {
            return e.clone();
        }
    }
    not_ported("simplify")
}

/// `trigsimp(e)`.
pub fn trigsimp(e: &Expr) -> Expr {
    crate::trigsimp::trigsimp(e)
}

/// `factor(e)`.
pub fn factor(e: &Expr) -> Expr {
    crate::polys::polytools::factor(e)
}

/// `gradient(field, doit=doit)` of `sympy.vector.operators`.
pub fn gradient(_field: &Expr, _doit: bool) -> Expr {
    not_ported("sympy.vector.operators.gradient")
}

/// `divergence(field, doit=doit)` of `sympy.vector.operators`.
pub fn divergence(_field: &Expr, _doit: bool) -> Expr {
    not_ported("sympy.vector.operators.divergence")
}

/// `curl(field, doit=doit)` of `sympy.vector.operators`.
pub fn curl(_field: &Expr, _doit: bool) -> Expr {
    not_ported("sympy.vector.operators.curl")
}
