//! `sympy.assumptions.handlers.calculus`: `Q.finite` and `Q.infinite`.

use super::Handled;
use super::common::{ask_not, askq, base_exp, yes};
use crate::assumptions::assume::eval_ask;
use crate::assumptions::{P, q};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::logic::boolalg::conjuncts;
use crate::numbers::s;
use crate::ops;

// FinitePredicate

pub fn finite_symbol(expr: &Expr, a: &Expr) -> Handled {
    if let Some(v) = expr.is_finite() {
        return Ok(Some(v));
    }
    if conjuncts(a).contains(&q(P::Finite, expr)) {
        return Ok(Some(true));
    }
    Ok(None)
}

/// True if the sum is bounded, False if not and None if unknown: all terms
/// bounded, or unbounded ones that all have the same known sign.
pub fn finite_add(expr: &Expr, a: &Expr) -> Handled {
    // the sign of the unknown or infinite terms; None: -1, no such term yet
    let mut sign: Option<Option<bool>> = None;
    let mut result = Some(true);
    for arg in expr.args() {
        let bounded = askq(P::Finite, arg, a);
        if bounded == Some(true) {
            continue;
        }
        let s = askq(P::ExtendedPositive, arg, a);
        // if there has been more than one sign or if the sign of this arg
        // is None and Bounded is None or there was already
        // an unknown sign, return None
        if sign.is_some_and(|sign| s != sign)
            || s.is_none() && (bounded.is_none() || sign == Some(None))
        {
            return Ok(None);
        }
        sign = Some(s);
        // once False, do not change
        if result != Some(false) {
            result = bounded;
        }
    }
    Ok(result)
}

pub fn finite_mul(expr: &Expr, a: &Expr) -> Handled {
    let mut result = Some(true);
    let mut possible_zero = false;
    for arg in expr.args() {
        match askq(P::Finite, arg, a) {
            Some(true) => {
                if askq(P::Zero, arg, a) != Some(false) {
                    if result == Some(false) {
                        return Ok(None);
                    }
                    possible_zero = true;
                }
            }
            None => {
                if result.is_none() {
                    return Ok(None);
                }
                if askq(P::ExtendedNonzero, arg, a).is_none() {
                    return Ok(None);
                }
                if result != Some(false) {
                    result = None;
                }
            }
            Some(false) => {
                if possible_zero {
                    return Ok(None);
                }
                result = Some(false);
            }
        }
    }
    Ok(result)
}

/// - Unbounded ** NonZero -> Unbounded
/// - Bounded ** Bounded -> Bounded
/// - Abs()<=1 ** Positive -> Bounded
/// - Abs()>=1 ** Negative -> Bounded
/// - Otherwise unknown
pub fn finite_pow(expr: &Expr, a: &Expr) -> Handled {
    let (base, exp) = base_exp(expr);
    if *base == s::exp1() {
        return Ok(askq(P::Finite, exp, a));
    }
    let base_bounded = askq(P::Finite, base, a);
    let exp_bounded = askq(P::Finite, exp, a);
    if base_bounded.is_none() && exp_bounded.is_none() {
        // Common Case
        return Ok(None);
    }
    if base_bounded == Some(false) && yes(P::ExtendedNonzero, exp, a) {
        return Ok(Some(false));
    }
    if base_bounded == Some(true) && exp_bounded == Some(true) {
        let is_base_zero = askq(P::Zero, base, a);
        let is_exp_negative = askq(P::Negative, exp, a);
        if is_base_zero == Some(true) && is_exp_negative == Some(true) {
            return Ok(Some(false));
        }
        if is_base_zero != Some(false) && is_exp_negative != Some(false) {
            return Ok(None);
        }
        return Ok(Some(true));
    }
    // (abs(expr.base) <= 1) == True
    let le_one = || ops::le(&ops::abs(base), &s::one()).is_cls(C::BooleanTrue);
    let ge_one = || ops::ge(&ops::abs(base), &s::one()).is_cls(C::BooleanTrue);
    if le_one() && yes(P::ExtendedPositive, exp, a) {
        return Ok(Some(true));
    }
    if ge_one() && yes(P::ExtendedNegative, exp, a) {
        return Ok(Some(true));
    }
    if ge_one() && exp_bounded == Some(false) {
        return Ok(Some(false));
    }
    Ok(None)
}

pub fn finite_exp(expr: &Expr, a: &Expr) -> Handled {
    Ok(askq(P::Finite, expr.arg(0), a))
}

pub fn finite_log(expr: &Expr, a: &Expr) -> Handled {
    // After complex -> finite fact is registered to new assumption system,
    // querying Q.infinite may be removed.
    if yes(P::Infinite, expr.arg(0), a) {
        return Ok(Some(false));
    }
    Ok(ask_not(P::Zero, expr.arg(0), a))
}

// InfinitePredicate

pub fn infinite_expr(expr: &Expr, a: &Expr) -> Handled {
    let is_finite = eval_ask(&q(P::Finite, expr), a).known();
    Ok(is_finite.map(|v| !v))
}
