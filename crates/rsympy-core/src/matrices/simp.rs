//! The simplifying steps of `matrices/utilities.py`. What needs the
//! general `simplify` raises `NotPortedYet` here.

use std::cell::Cell;

use rsympy_num::Int;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

/// `sympy.simplify.simplify.simplify(e)`.
pub fn simplify(e: &Expr) -> Expr {
    // Atoms come back before anything is tried.
    if e.args().is_empty() {
        return e.clone();
    }
    not_ported("simplify")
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

/// `count_ops_alg(expr)` of `dotprodsimp`: the algebraic operations, and
/// whether there may be a rational function.
fn count_ops_alg(expr: &Expr) -> (i64, bool) {
    let mut ops = 0;
    let mut args = vec![expr.clone()];
    let mut ratfunc = false;
    while let Some(mut a) = args.pop() {
        if a.is_Rational() {
            if !a.is_cls(C::One) {
                ops += i64::from(a.p().is_negative()) + i64::from(a.q() != Int::ONE);
            }
        } else if a.is_Mul() {
            if a.could_extract_minus_sign() {
                ops += 1;
                a = if a.arg(0).is_cls(C::NegativeOne) {
                    crate::mul::as_two_terms(&a).1
                } else {
                    ops::neg(&a)
                };
            }
            let (n, d) = crate::exprtools::fraction(&a, false);
            if n.is_Integer() {
                ops += 1 + i64::from(n.p().is_negative());
                args.push(d);
            } else if !d.is_cls(C::One) {
                if !d.is_Integer() {
                    args.push(d);
                    ratfunc = true;
                }
                ops += 1;
                args.push(n);
            } else {
                ops += a.args().len() as i64 - 1;
                args.extend(a.args().iter().cloned());
            }
        } else if a.is_Add() {
            let n = a.args().len() as i64;
            let mut negs = 0;
            for ai in a.args() {
                if ai.could_extract_minus_sign() {
                    negs += 1;
                    args.push(ops::neg(ai));
                } else {
                    args.push(ai.clone());
                }
            }
            ops += n - i64::from(negs != n);
        } else if a.is_Pow() {
            ops += 1;
            args.push(a.arg(0).clone());
            if !ratfunc {
                ratfunc = a.arg(1).is_negative() != Some(false);
            }
        }
    }
    (ops, ratfunc)
}

/// `nonalg_subs_dummies(expr, dummies)`; `None` for the object itself.
fn nonalg_subs_dummies(expr: &Expr, dummies: &mut PyDict<Expr, Expr>) -> Option<Expr> {
    if expr.args().is_empty() {
        return None;
    }
    if expr.is_Add() || expr.is_Mul() || expr.is_Pow() {
        let new: Vec<Option<Expr>> = expr
            .args()
            .iter()
            .map(|a| nonalg_subs_dummies(a, dummies))
            .collect();
        if new.iter().all(Option::is_none) {
            return None;
        }
        let args = new
            .into_iter()
            .zip(expr.args())
            .map(|(c, a)| c.unwrap_or_else(|| a.clone()))
            .collect();
        return Some(crate::construct::rebuild(expr, args));
    }
    let new = || crate::symbol::dummy(None, &[]);
    Some(dummies.setdefault_with(expr.clone(), new).clone())
}

/// `dotprodsimp(expr, withsimp=True)`.
pub fn dotprodsimp_with(expr: &Expr) -> (Expr, bool) {
    if !(expr.is_Add() || expr.is_Mul() || expr.is_Pow()) {
        return (expr.clone(), false);
    }
    let mut hints = Hints::default();
    for (k, v) in [
        ("power_base", false),
        ("power_exp", false),
        ("mul", true),
        ("log", false),
        ("multinomial", true),
        ("basic", false),
    ] {
        hints.set(k, HintValue::Bool(v));
    }
    let expr2 = expr.expand(true, &hints);
    let mut simplified = expr2 != *expr;
    let mut expr = expr2;
    let (n, ratfunc) = count_ops_alg(&expr);
    // empirically tested cutoff for expensive simplification
    if n >= 6 {
        if ratfunc {
            // cancel, without a look into what is no algebraic operation
            let mut dummies = PyDict::new();
            let expr2 = nonalg_subs_dummies(&expr, &mut dummies);
            let again = expr2.as_ref().is_none_or(|e| count_ops_alg(e).0 >= 6);
            if again {
                let expr2 = expr2.unwrap_or_else(|| expr.clone());
                let expr3 = cancel(&expr2);
                if expr3 != expr2 {
                    let back: Vec<(Expr, Expr)> = dummies
                        .iter()
                        .map(|(e, d)| (d.clone(), e.clone()))
                        .collect();
                    expr =
                        crate::basic::subs(&expr3, crate::basic::SubsArgs::Sequence(back), false);
                    simplified = true;
                }
            }
        }
    } else if n == 5
        && expr.is_Add()
        && expr.args()[..2].iter().all(|a| {
            a.is_Mul()
                && a.args()
                    .last()
                    .is_some_and(|p| p.is_Pow() && p.arg(1).is_cls(C::NegativeOne))
        })
    {
        // very special case: x/(x-1) - 1/(x-1) -> 1
        let expr2 = crate::polys::rationaltools::together(&expr, false, true);
        if count_ops_alg(&expr2).0 < n {
            expr = expr2;
            simplified = true;
        }
    } else {
        simplified = true;
    }
    (expr, simplified)
}

/// `_dotprodsimp(expr)`.
pub fn dotprodsimp(expr: &Expr) -> Expr {
    dotprodsimp_with(expr).0
}

thread_local! {
    /// `_dotprodsimp_state.state`.
    static STATE: Cell<Option<bool>> = const { Cell::new(None) };
}

/// `_dotprodsimp_state.state`.
pub(crate) fn dotprodsimp_state() -> Option<bool> {
    STATE.get()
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

/// `a.equals(b)`.
pub fn equals(a: &Expr, b: &Expr) -> Option<bool> {
    crate::rounding::expr_equals(a, b)
}

/// `1 / x`.
pub fn invert(x: &Expr) -> Expr {
    ops::reflected::div(&s::one(), x)
}
