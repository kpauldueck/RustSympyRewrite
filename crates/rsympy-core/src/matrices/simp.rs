//! The simplifying steps of `matrices/utilities.py`.

use std::cell::Cell;

use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;

pub use crate::polyhooks::{cancel, equals};
pub use crate::simplify::dotprod::{dotprodsimp, dotprodsimp_with_flag as dotprodsimp_with};
pub use crate::simplify::simplify;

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

thread_local! {
    /// `_dotprodsimp_state.state`.
    static STATE: Cell<Option<bool>> = const { Cell::new(None) };
}

/// `_dotprodsimp_state.state`.
pub(crate) fn dotprodsimp_state() -> Option<bool> {
    STATE.get()
}

/// `_dotprodsimp_state.state = x`.
pub(crate) fn set_dotprodsimp_state(x: Option<bool>) {
    STATE.set(x);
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

/// `_dotprodsimp_state.state`.
pub fn state() -> Option<bool> {
    STATE.get()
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

/// `1 / x`.
pub fn invert(x: &Expr) -> Expr {
    ops::reflected::div(&s::one(), x)
}
