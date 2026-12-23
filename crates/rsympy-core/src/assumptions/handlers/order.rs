//! `sympy.assumptions.handlers.order`: `Q.positive`, `Q.negative`,
//! `Q.zero` and what is made of them.

use super::common::{askq, base_exp, prec, yes};
use super::{Handled, Unhandled};
use crate::assume::{fuzzy_and, fuzzy_not, fuzzy_or};
use crate::assumptions::{P, ask, q};
use crate::evalf::evalf;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::logic::boolalg::{and, or};
use crate::numbers::{py_eq, s};
use crate::ops;

/// `ask(Q.<p1>(expr) | Q.<p2>(expr) | ..., assumptions)`.
pub fn ask_or(ps: &[P], expr: &Expr, a: &Expr) -> Handled {
    // (p | q | r is Or(Or(p, q), r))
    let mut query = q(ps[0], expr);
    for p in &ps[1..] {
        query = or(vec![query, q(*p, expr)]);
    }
    Ok(ask(&query, a))
}

fn less(r: &Expr) -> bool {
    ops::lt(r, &s::zero()).truthy()
}

fn greater(r: &Expr) -> bool {
    ops::gt(r, &s::zero()).truthy()
}

/// What `_NegativePredicate_number` and `_PositivePredicate_number` share.
///
/// If the imaginary part can symbolically be shown to be zero then
/// we just evaluate the real part; otherwise we evaluate the imaginary
/// part to see if it actually evaluates to zero and if it does then
/// we make the comparison between the real part and zero.
fn sign_of_number(r: &Expr, i: &Expr, compare: fn(&Expr) -> bool) -> Option<bool> {
    if i.truthy() {
        let i = evalf(i, 2);
        if prec(&i) == 1 {
            return None;
        }
        if !py_eq(&i, &s::zero()) {
            return Some(false);
        }
    }
    let r = evalf(r, 2);
    (prec(&r) != 1).then(|| compare(&r))
}

/// `_NegativePredicate_number(expr, assumptions)`.
fn negative_number(expr: &Expr) -> Option<bool> {
    let (r, i) = expr.as_real_imag();
    if r.is_cls(C::NaN) || i.is_cls(C::NaN) {
        return None;
    }
    sign_of_number(&r, &i, less)
}

/// `_PositivePredicate_number(expr, assumptions)`.
fn positive_number(expr: &Expr) -> Option<bool> {
    let (r, i) = expr.as_real_imag();
    sign_of_number(&r, &i, greater)
}

// NegativePredicate

pub fn negative_basic(expr: &Expr) -> Handled {
    if expr.is_number() {
        return Ok(negative_number(expr));
    }
    Ok(None)
}

/// What the sum handlers of `Q.negative` and `Q.positive` share: whether all
/// terms have the sign `p`, but for some that are zero at most.
fn sign_of_sum(expr: &Expr, a: &Expr, p: P, opposite: P) -> Handled {
    let r = askq(P::Real, expr, a);
    if r != Some(true) {
        return Ok(r);
    }
    let mut others = 0;
    for arg in expr.args() {
        if askq(p, arg, a) != Some(true) {
            if askq(opposite, arg, a) == Some(false) {
                others += 1;
            } else {
                return Ok(None);
            }
        }
    }
    Ok((others < expr.args().len()).then_some(true))
}

/// - Positive + Positive -> Positive,
/// - Negative + Negative -> Negative
pub fn negative_add(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return Ok(negative_number(expr));
    }
    sign_of_sum(expr, a, P::Negative, P::Positive)
}

pub fn negative_mul(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return Ok(negative_number(expr));
    }
    let mut result = None;
    for arg in expr.args() {
        let r = result.unwrap_or(false);
        result = Some(r);
        if yes(P::Negative, arg, a) {
            result = Some(!r);
        } else if yes(P::Positive, arg, a) {
        } else {
            return Ok(None);
        }
    }
    Ok(result)
}

/// - Real ** Even -> NonNegative
/// - Real ** Odd  -> same_as_base
/// - NonNegative ** Positive -> NonNegative
pub fn negative_pow(expr: &Expr, a: &Expr) -> Handled {
    let (base, exp) = base_exp(expr);
    if *base == s::exp1() {
        // Exponential is always positive:
        return Ok(yes(P::Real, exp, a).then_some(false));
    }
    if expr.is_number() {
        return Ok(negative_number(expr));
    }
    if yes(P::Real, base, a) {
        if yes(P::Positive, base, a) && yes(P::Real, exp, a) {
            return Ok(Some(false));
        }
        if yes(P::Even, exp, a) {
            return Ok(Some(false));
        }
        if yes(P::Odd, exp, a) {
            return Ok(askq(P::Negative, base, a));
        }
    }
    Ok(None)
}

pub fn negative_exp(expr: &Expr, a: &Expr) -> Handled {
    if yes(P::Real, expr.arg(0), a) {
        return Ok(Some(false));
    }
    Err(Unhandled)
}

// NonNegativePredicate

pub fn nonnegative_basic(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        let notnegative = fuzzy_not(negative_number(expr));
        if notnegative == Some(true) {
            return Ok(askq(P::Real, expr, a));
        }
        return Ok(notnegative);
    }
    Ok(None)
}

// NonZeroPredicate

pub fn nonzero_basic(expr: &Expr) -> Handled {
    if askq(P::Real, expr, &s::true_()) == Some(false) {
        return Ok(Some(false));
    }
    if expr.is_number() {
        // if there are no symbols just evalf
        let (re, im) = evalf(expr, 2).as_real_imag();
        return Ok(fuzzy_or(
            [re, im]
                .iter()
                .map(|i| (prec(i) != 1).then(|| !py_eq(i, &s::zero()))),
        ));
    }
    Ok(None)
}

pub fn nonzero_add(expr: &Expr, a: &Expr) -> Handled {
    let all = |p| expr.args().iter().all(|x| yes(p, x, a));
    Ok((all(P::Positive) || all(P::Negative)).then_some(true))
}

pub fn nonzero_mul(expr: &Expr, a: &Expr) -> Handled {
    for arg in expr.args() {
        let result = askq(P::Nonzero, arg, a);
        if result != Some(true) {
            return Ok(result);
        }
    }
    Ok(Some(true))
}

/// `Pow` (its base) and `Abs`.
pub fn nonzero_arg(expr: &Expr, a: &Expr) -> Handled {
    Ok(askq(P::Nonzero, expr.arg(0), a))
}

// ZeroPredicate

pub fn zero_basic(expr: &Expr, a: &Expr) -> Handled {
    Ok(fuzzy_and([
        fuzzy_not(askq(P::Nonzero, expr, a)),
        askq(P::Real, expr, a),
    ]))
}

pub fn zero_mul(expr: &Expr, a: &Expr) -> Handled {
    Ok(fuzzy_or(
        expr.args().iter().map(|arg| askq(P::Zero, arg, a)),
    ))
}

// NonPositivePredicate

pub fn nonpositive_basic(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        let notpositive = fuzzy_not(positive_number(expr));
        if notpositive == Some(true) {
            return Ok(askq(P::Real, expr, a));
        }
        return Ok(notpositive);
    }
    Ok(None)
}

// PositivePredicate

pub fn positive_basic(expr: &Expr) -> Handled {
    if expr.is_number() {
        return Ok(positive_number(expr));
    }
    Ok(None)
}

pub fn positive_mul(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return Ok(positive_number(expr));
    }
    let mut result = true;
    for arg in expr.args() {
        if yes(P::Positive, arg, a) {
            continue;
        } else if yes(P::Negative, arg, a) {
            result = !result;
        } else {
            return Ok(None);
        }
    }
    Ok(Some(result))
}

pub fn positive_add(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return Ok(positive_number(expr));
    }
    sign_of_sum(expr, a, P::Positive, P::Negative)
}

/// The value of `exp(x)`.
pub fn positive_exponential(x: &Expr, a: &Expr) -> Handled {
    if yes(P::Real, x, a) {
        return Ok(Some(true));
    }
    if yes(P::Imaginary, x, a) {
        let ipi = ops::mul(&s::imaginary_unit(), &s::pi());
        return Ok(askq(P::Even, &ops::div(x, &ipi), a));
    }
    Ok(None)
}

pub fn positive_pow(expr: &Expr, a: &Expr) -> Handled {
    let (base, exp) = base_exp(expr);
    if *base == s::exp1() {
        return positive_exponential(exp, a);
    }
    if expr.is_number() {
        return Ok(positive_number(expr));
    }
    if yes(P::Positive, base, a) && yes(P::Real, exp, a) {
        return Ok(Some(true));
    }
    if yes(P::Negative, base, a) {
        if yes(P::Even, exp, a) {
            return Ok(Some(true));
        }
        if yes(P::Odd, exp, a) {
            return Ok(Some(false));
        }
    }
    Ok(None)
}

pub fn positive_log(expr: &Expr, a: &Expr) -> Handled {
    let x = expr.arg(0);
    let r = askq(P::Real, x, a);
    if r != Some(true) {
        return Ok(r);
    }
    if yes(P::Positive, &ops::sub(x, &s::one()), a) {
        return Ok(Some(true));
    }
    if yes(P::Negative, &ops::sub(x, &s::one()), a) {
        return Ok(Some(false));
    }
    Ok(None)
}

pub fn positive_factorial(expr: &Expr, a: &Expr) -> Handled {
    let x = expr.arg(0);
    let query = and(vec![q(P::Integer, x), q(P::Positive, x)]);
    Ok((ask(&query, a) == Some(true)).then_some(true))
}

/// `Trace` and `Determinant`.
pub fn positive_trace(expr: &Expr, a: &Expr) -> Handled {
    Ok(yes(P::PositiveDefinite, expr.arg(0), a).then_some(true))
}

pub fn positive_matrix_element(expr: &Expr, a: &Expr) -> Handled {
    let (parent, i, j) = (expr.arg(0), expr.arg(1), expr.arg(2));
    Ok((i == j && yes(P::PositiveDefinite, parent, a)).then_some(true))
}

pub fn positive_asin(expr: &Expr, a: &Expr) -> Handled {
    let x = expr.arg(0);
    let (below, above) = (ops::sub(x, &s::one()), ops::add(x, &s::one()));
    let query = and(vec![q(P::Positive, x), q(P::Nonpositive, &below)]);
    if ask(&query, a) == Some(true) {
        return Ok(Some(true));
    }
    let query = and(vec![q(P::Negative, x), q(P::Nonnegative, &above)]);
    if ask(&query, a) == Some(true) {
        return Ok(Some(false));
    }
    Ok(None)
}

pub fn positive_acos(expr: &Expr, a: &Expr) -> Handled {
    let x = expr.arg(0);
    let (below, above) = (ops::sub(x, &s::one()), ops::add(x, &s::one()));
    let query = and(vec![q(P::Nonpositive, &below), q(P::Nonnegative, &above)]);
    Ok((ask(&query, a) == Some(true)).then_some(true))
}
