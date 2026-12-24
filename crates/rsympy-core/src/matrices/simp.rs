//! The simplifying steps of `matrices/utilities.py`.

use std::cell::Cell;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;

/// `sympy.simplify.simplify.simplify(e)`.
pub fn simplify(e: &Expr) -> Expr {
    crate::simplify::simplify(e)
}

/// `sympy.polys.polytools.cancel(e)`.
pub fn cancel(e: &Expr) -> Expr {
    crate::polys::polytools::cancel(e)
}

/// `expand_mul(e)`.
pub fn expand_mul(e: &Expr) -> Expr {
    crate::expand::expand_mul(e, true)
}

/// `_iszero(x)`.
pub fn iszero(e: &Expr) -> Option<bool> {
    e.is_zero()
}

/// `_is_zero_after_expand_mul(x)`.
pub fn is_zero_after_expand_mul(e: &Expr) -> Option<bool> {
    Some(super::sdm::is_zero_value(&expand_mul(e)))
}

/// `dotprodsimp(expr, withsimp=True)`.
pub fn dotprodsimp_with(expr: &Expr) -> (Expr, bool) {
    crate::simplify::dotprod::dotprodsimp_with_flag(expr)
}

/// `_dotprodsimp(expr)`.
pub fn dotprodsimp(expr: &Expr) -> Expr {
    dotprodsimp_with(expr).0
}

thread_local! {
    /// `_dotprodsimp_state.state`.
    static STATE: Cell<Option<bool>> = const { Cell::new(None) };
}

/// `with dotprodsimp(x): f()`.
pub fn with_dotprodsimp<T>(x: Option<bool>, f: impl FnOnce() -> T) -> T {
    struct Restore(Option<bool>);
    impl Drop for Restore {
        fn drop(&mut self) {
            STATE.set(self.0);
        }
    }
    let _restore = Restore(STATE.replace(x));
    f()
}

/// `_get_intermediate_simp_bool(default)`.
pub fn intermediate(default: bool) -> bool {
    STATE.get().unwrap_or(default)
}

/// `_get_intermediate_simp(_dotprodsimp)(expr)`.
pub fn isimp(expr: &Expr) -> Expr {
    if intermediate(true) {
        dotprodsimp(expr)
    } else {
        expr.clone()
    }
}

/// `_get_intermediate_simp()(expr)`.
pub fn dps(expr: Expr) -> Expr {
    if intermediate(false) {
        dotprodsimp(&expr)
    } else {
        expr
    }
}

/// `_get_intermediate_simp(expand_mul, expand_mul)(expr)`.
pub fn dps_expand(expr: &Expr) -> Expr {
    if intermediate(false) {
        dotprodsimp(expr)
    } else {
        expand_mul(expr)
    }
}

/// `a.equals(b)`.
pub fn equals(a: &Expr, b: &Expr) -> Option<bool> {
    if a == b {
        return Some(true);
    }
    if a.is_Rational() && b.is_Rational() {
        return Some(false);
    }
    not_ported("Expr.equals")
}

/// `1 / x`.
pub fn invert(x: &Expr) -> Expr {
    ops::reflected::div(&s::one(), x)
}
