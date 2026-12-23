//! `sympy.assumptions.handlers.ntheory`: `Q.prime`, `Q.composite`, `Q.even`
//! and `Q.odd`.

use rsympy_num::Int;

use super::Handled;
use super::common::{askq, base_exp, yes};
use crate::assumptions::{P, ask, q, q2};
use crate::error::{ErrorKind, catch_kind};
use crate::expr::Expr;
use crate::logic::boolalg::{and, not};
use crate::numbers::{int_valued, s};
use crate::ops;
use crate::rounding::{expr_equals, expr_int, round};

/// `int(expr.round())`.
pub fn rounded(expr: &Expr) -> Int {
    expr_int(&round(expr, None))
}

/// `(expr - i).equals(0)`.
pub fn differs(expr: &Expr, i: &Int) -> Option<bool> {
    expr_equals(&ops::sub(expr, &Expr::integer(i.clone())), &s::zero())
}

// PrimePredicate

/// `_PrimePredicate_number(expr, assumptions)`.
pub fn prime_number(expr: &Expr) -> Handled {
    let exact = expr.atoms_where(Expr::is_Float).is_empty();
    let i = catch_kind(ErrorKind::TypeError, || {
        let i = rounded(expr);
        (differs(expr, &i) != Some(false)).then_some(i)
    })
    .flatten();
    let Some(i) = i else {
        return Ok(Some(false));
    };
    // when not exact, we won't give a True or False
    // since the number represents an approximate value
    Ok(exact.then(|| rsympy_ntheory::isprime(&i)))
}

pub fn prime_basic(expr: &Expr) -> Handled {
    if expr.is_number() {
        return prime_number(expr);
    }
    Ok(None)
}

pub fn prime_mul(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return prime_number(expr);
    }
    for arg in expr.args() {
        if !yes(P::Integer, arg, a) {
            return Ok(None);
        }
    }
    for arg in expr.args() {
        if arg.is_number() && arg.is_composite() == Some(true) {
            return Ok(Some(false));
        }
    }
    Ok(None)
}

/// Integer**Integer     -> !Prime
pub fn prime_pow(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return prime_number(expr);
    }
    let (base, exp) = base_exp(expr);
    if yes(P::Integer, exp, a) && yes(P::Integer, base, a) {
        let prime_base = askq(P::Prime, base, a);
        if prime_base == Some(false) {
            return Ok(Some(false));
        }
        let is_exp_one = ask(&q2(P::Eq, exp, &s::one()), a);
        if is_exp_one == Some(false) {
            return Ok(Some(false));
        }
        if prime_base == Some(true) && is_exp_one == Some(true) {
            return Ok(Some(true));
        }
    }
    Ok(None)
}

pub fn prime_integer(expr: &Expr) -> Handled {
    Ok(Some(rsympy_ntheory::isprime(&expr.p())))
}

// CompositePredicate

pub fn composite_basic(expr: &Expr, a: &Expr) -> Handled {
    let positive = askq(P::Positive, expr, a);
    if positive != Some(true) {
        return Ok(positive);
    }
    let integer = askq(P::Integer, expr, a);
    if integer != Some(true) {
        return Ok(integer);
    }
    let Some(prime) = askq(P::Prime, expr, a) else {
        return Ok(None);
    };
    // Positive integer which is not prime is not
    // necessarily composite
    Ok(match ask(&q2(P::Eq, expr, &s::one()), a) {
        Some(true) => Some(false),
        None => None,
        Some(false) => Some(!prime),
    })
}

// EvenPredicate

/// `_EvenPredicate_number(expr, assumptions)`.
pub fn even_number(expr: &Expr) -> Handled {
    if expr.is_Float() {
        if int_valued(expr) {
            return Ok(None);
        }
        return Ok(Some(false));
    }
    let Some(i) = catch_kind(ErrorKind::TypeError, || rounded(expr)) else {
        return Ok(Some(false));
    };
    if differs(expr, &i) != Some(true) {
        return Ok(Some(false));
    }
    Ok(Some(i.is_even()))
}

pub fn even_basic(expr: &Expr) -> Handled {
    if expr.is_number() {
        return even_number(expr);
    }
    Ok(None)
}

/// - Even * Integer    -> Even
/// - Even * Odd        -> Even
/// - Integer * Odd     -> ?
/// - Odd * Odd         -> Odd
/// - Even * Even       -> Even
/// - Integer * Integer -> Even if Integer + Integer = Odd
/// - otherwise         -> ?
pub fn even_mul(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return even_number(expr);
    }
    let (mut even, mut odd, mut irrational, mut acc) = (false, 0, false, s::one());
    for arg in expr.args() {
        // check for all integers and at least one even
        if yes(P::Integer, arg, a) {
            if yes(P::Even, arg, a) {
                even = true;
            } else if yes(P::Odd, arg, a) {
                odd += 1;
            } else if !even
                && !crate::numbers::py_eq(&acc, &s::one())
                && yes(P::Odd, &ops::add(&acc, arg), a)
            {
                even = true;
            }
        } else if yes(P::Irrational, arg, a) {
            // one irrational makes the result False
            // two makes it undefined
            if irrational {
                return Ok(None);
            }
            irrational = true;
        } else {
            return Ok(None);
        }
        acc = arg.clone();
    }
    if irrational {
        return Ok(Some(false));
    }
    if even {
        return Ok(Some(true));
    }
    if odd == expr.args().len() {
        return Ok(Some(false));
    }
    Ok(None)
}

/// - Even + Odd  -> Odd
/// - Even + Even -> Even
/// - Odd  + Odd  -> Even
pub fn even_add(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return even_number(expr);
    }
    let mut result = true;
    for arg in expr.args() {
        if yes(P::Even, arg, a) {
        } else if yes(P::Odd, arg, a) {
            result = !result;
        } else {
            return Ok(None);
        }
    }
    Ok(Some(result))
}

pub fn even_pow(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return even_number(expr);
    }
    let (base, exp) = base_exp(expr);
    if yes(P::Integer, exp, a) {
        if yes(P::Positive, exp, a) {
            return Ok(askq(P::Even, base, a));
        } else if ask(&and(vec![not(&q(P::Negative, exp)), q(P::Odd, base)]), a) == Some(true) {
            return Ok(Some(false));
        } else if *base == s::negative_one() {
            return Ok(Some(false));
        }
    }
    Ok(None)
}

/// `Abs` and `re`.
pub fn even_abs(expr: &Expr, a: &Expr) -> Handled {
    if yes(P::Real, expr.arg(0), a) {
        return Ok(askq(P::Even, expr.arg(0), a));
    }
    Ok(None)
}

pub fn even_im(expr: &Expr, a: &Expr) -> Handled {
    Ok(yes(P::Real, expr.arg(0), a).then_some(true))
}

// OddPredicate

pub fn odd_basic(expr: &Expr, a: &Expr) -> Handled {
    let integer = askq(P::Integer, expr, a);
    if integer == Some(true) {
        return Ok(askq(P::Even, expr, a).map(|even| !even));
    }
    Ok(integer)
}
