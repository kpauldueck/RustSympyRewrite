//! `taylor_term(n, x, *previous_terms)` of the trigonometric functions and
//! their inverses.

use rsympy_num::Int;

use super::int;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::combnumbers::bernoulli;
use crate::functions::{call, log};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// `factorial(n)`.
fn factorial(n: i64) -> Expr {
    Expr::integer((1..=n).fold(Int::ONE, |f, k| &f * &Int::from(k)))
}

/// `RisingFactorial(S.Half, k)`.
fn rising_half(k: i64) -> Expr {
    (0..k).fold(s::one(), |r, j| r * Expr::rational(2 * j + 1, 2))
}

/// `S.NegativeOne**k`.
fn sign(k: i64) -> Expr {
    int(1 - 2 * (k % 2))
}

/// `cls.taylor_term(n, x, *previous)` for the class `cls` of this module.
pub fn taylor_term(cls: C, n: i64, x: &Expr, previous: &[Expr]) -> Expr {
    let power = || ops::pow(x, &int(n));
    let x2 = || ops::pow(x, &int(2));
    let two_to = |k: i64| ops::pow(&int(2), &int(k));
    // previous_terms[-2], when there are at least `least` terms
    let before =
        |least: usize| (previous.len() >= least).then(|| previous[previous.len() - 2].clone());
    let half_pi = || ops::div(&s::pi(), &int(2));
    let i = s::imaginary_unit;

    // the term of order 0, and the parity of the other nonzero terms
    let (zeroth, odd_terms) = match cls {
        C::Sin | C::Tan | C::Asin | C::Atan => (None, true),
        C::Cos | C::Sec => (None, false),
        C::Cot | C::Csc => (Some(ops::div(&int(1), x)), true),
        C::Acos | C::Acot => (Some(half_pi()), true),
        C::Asec => (Some(i() * log(&ops::div(&int(2), x))), false),
        C::Acsc => (Some(half_pi() - i() * log(&int(2)) + i() * log(x)), false),
        _ => not_ported(format!("{cls:?}.taylor_term")),
    };
    if n == 0
        && let Some(t) = zeroth
    {
        return t;
    }
    if n < 0 || (n % 2 != 0) != odd_terms {
        return s::zero();
    }
    match cls {
        C::Sin | C::Cos => match before(3) {
            Some(p) => -p * x2() / int(n * (n - 1)),
            None => sign(n / 2) * power() / factorial(n),
        },
        C::Tan => {
            let b = two_to(n + 1);
            let bern = bernoulli(&int(n + 1), None);
            sign((n - 1) / 2) * &b * (&b - 1) * bern / factorial(n + 1) * power()
        }
        C::Cot => {
            let bern = bernoulli(&int(n + 1), None);
            sign((n + 1) / 2) * two_to(n + 1) * bern / factorial(n + 1) * power()
        }
        C::Sec => sign(n / 2) * call(C::Euler, vec![int(n)]) / factorial(n) * power(),
        C::Csc => {
            let k = n / 2 + 1;
            let bern = bernoulli(&int(2 * k), None);
            sign(k - 1) * int(2) * (two_to(2 * k - 1) - 1) * bern * power() / factorial(2 * k)
        }
        C::Asin | C::Acos => {
            if n > 2
                && let Some(p) = before(2)
            {
                return p * int((n - 2) * (n - 2)) / int(n * (n - 1)) * x2();
            }
            let k = (n - 1) / 2;
            let t = rising_half(k) / factorial(k) * power() / n;
            if cls == C::Asin { t } else { -t }
        }
        C::Atan => sign((n - 1) / 2) * power() / n,
        C::Acot => sign((n + 1) / 2) * power() / n,
        // asec and acsc
        _ => {
            let k = n / 2;
            if n > 2
                && let Some(p) = before(3)
            {
                return p * int((n - 1) * (n - 2)) * x2() / int(4 * k * k);
            }
            let r = rising_half(k) * n;
            // factorial(k) * n // 2 * n // 2
            let half = |f: Expr| crate::functions::floor(&(f * n / 2));
            let f = half(half(factorial(k)));
            let t = i() * r / f * power() / 4;
            if cls == C::Asec { -t } else { t }
        }
    }
}
