//! `taylor_term(n, x, *previous_terms)` of the hyperbolic functions and
//! their inverses.

use rsympy_num::Int;

use super::{half_i_pi, int};
use crate::expr::Expr;
use crate::functions::call;
use crate::functions::combnumbers::bernoulli;
use crate::functions::log;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// `factorial(n)`.
fn factorial(n: i64) -> Int {
    (1..=n).fold(Int::ONE, |f, k| &f * &Int::from(k))
}

/// `RisingFactorial(S.Half, k)`.
fn rising_half(k: i64) -> Expr {
    (0..k).fold(s::one(), |r, j| r * Expr::rational(2 * j + 1, 2))
}

/// `cls.taylor_term(n, x, *previous)` for the class `cls` of this module.
pub fn taylor_term(cls: C, n: i64, x: &Expr, previous: &[Expr]) -> Expr {
    let power = || ops::pow(x, &int(n));
    let x2 = || ops::pow(x, &int(2));
    // previous_terms[-2], when there are at least `least` terms
    let before =
        |least: usize| (previous.len() >= least).then(|| previous[previous.len() - 2].clone());
    let odd = n % 2 != 0;

    // the term of order 0, and the parity of the other nonzero terms
    let (zeroth, odd_terms) = match cls {
        C::Sinh | C::Tanh | C::Asinh | C::Atanh => (None, true),
        C::Cosh | C::Sech => (None, false),
        C::Coth | C::Csch => (Some(int(1) / x), true),
        C::Acosh => (Some(half_i_pi()), true),
        C::Acoth => (Some(-half_i_pi()), true),
        C::Asech | C::Acsch => (Some(log(&(int(2) / x))), false),
        _ => unreachable!("not a hyperbolic function"),
    };
    if n == 0
        && let Some(t) = zeroth
    {
        return t;
    }
    if n < 0 || odd != odd_terms {
        return s::zero();
    }
    match cls {
        C::Sinh | C::Cosh => match before(3) {
            Some(p) => p * x2() / int(n * (n - 1)),
            None => power() / Expr::integer(factorial(n)),
        },
        C::Atanh | C::Acoth => power() / n,
        C::Asinh | C::Acosh => {
            if n > 2
                && let Some(p) = before(2)
            {
                let p = if cls == C::Asinh { -p } else { p };
                return p * int((n - 2) * (n - 2)) / int(n * (n - 1)) * x2();
            }
            let k = (n - 1) / 2;
            let (r, f) = (rising_half(k), Expr::integer(factorial(k)));
            if cls == C::Asinh {
                int(1 - 2 * (k % 2)) * r / f * power() / n
            } else {
                -r / f * s::imaginary_unit() * power() / n
            }
        }
        C::Asech | C::Acsch => {
            let k = n / 2;
            if n > 2
                && let Some(p) = before(3)
            {
                let p = if cls == C::Acsch { -p } else { p };
                return p * int((n - 1) * (n - 2)) * x2() / int(4 * k * k);
            }
            let r = rising_half(k) * n;
            // factorial(k) * n // 2 * n // 2
            let half_n_times = |f: Int| {
                let f = (&f * &Int::from(n)).floor_div(&Int::from(2));
                f.expect("2 is not 0")
            };
            let f = half_n_times(half_n_times(factorial(k)));
            let sign = if cls == C::Asech { -1 } else { 2 * (k % 2) - 1 };
            int(sign) * r / Expr::integer(f) * power() / 4
        }
        C::Sech => call(C::Euler, vec![int(n)]) / Expr::integer(factorial(n)) * power(),
        _ => {
            let b = bernoulli(&int(n + 1), None);
            let f = Expr::integer(factorial(n + 1));
            let a = ops::pow(&int(2), &int(n + 1));
            match cls {
                C::Tanh => &a * (&a - 1) * b / f * power(),
                C::Coth => a * b / f * power(),
                _ => int(2) * (int(1) - ops::pow(&int(2), &int(n))) * b / f * power(),
            }
        }
    }
}
