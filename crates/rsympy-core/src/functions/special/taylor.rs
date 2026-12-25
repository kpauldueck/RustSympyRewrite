//! `taylor_term(n, x, *previous_terms)` of the error functions, the
//! Fresnel integrals and the Airy functions.

use super::*;
use crate::error::not_ported;
use crate::functions::{cos, sin};
use crate::numbers::float_from_f64;

/// The classes with a `taylor_term` here.
pub(crate) const CLASSES: &[C] = &[
    C::Erf,
    C::Erfc,
    C::Erfi,
    C::Fresnels,
    C::Fresnelc,
    C::Airyai,
    C::Airybi,
];

fn factorial(n: &Expr) -> Expr {
    crate::functions::factorials::factorial(n)
}

fn rat(p: i64, q: i64) -> Expr {
    Expr::rational(p, q)
}

/// `cls.taylor_term(n, x, *previous)` for a class of [`CLASSES`] and a
/// Python int `n`.
pub fn taylor_term(cls: C, n: i64, x: &Expr, previous: &[Expr]) -> Expr {
    if n.unsigned_abs() > 1 << 20 {
        not_ported("taylor_term of this order");
    }
    if matches!(cls, C::Erf | C::Erfc | C::Erfi) {
        return erf_term(cls, n, x, previous);
    }
    if n < 0 {
        return s::zero();
    }
    let last = if previous.len() > 1 {
        previous.last()
    } else {
        None
    };
    let pi = s::pi;
    match (cls, last) {
        (C::Fresnels, Some(p)) => {
            -pow(&pi(), &int(2)) * pow(x, &int(4)) * int(4 * n - 1)
                / (int(8 * n) * int(2 * n + 1) * int(4 * n + 3))
                * p
        }
        (C::Fresnels, None) => {
            let k = 2 * n + 1;
            pow(x, &int(3))
                * pow(&-pow(x, &int(4)), &int(n))
                * (pow(&int(2), &int(-k)) * pow(&pi(), &int(k)))
                / (int(4 * n + 3) * factorial(&int(k)))
        }
        (C::Fresnelc, Some(p)) => {
            -pow(&pi(), &int(2)) * pow(x, &int(4)) * int(4 * n - 3)
                / (int(8 * n) * int(2 * n - 1) * int(4 * n + 1))
                * p
        }
        (C::Fresnelc, None) => {
            let k = 2 * n;
            x * pow(&-pow(x, &int(4)), &int(n)) * (pow(&int(2), &int(-k)) * pow(&pi(), &int(k)))
                / (int(4 * n + 1) * factorial(&int(k)))
        }
        (C::Airyai, Some(p)) => {
            let cx = root(&int(3), 3) * x;
            // n/3 is a Python float
            #[allow(clippy::cast_precision_loss)]
            let third = float_from_f64(n as f64 / 3.0);
            let angle = |c: i64| sin(&(pi() * (int(n) * rat(2, 3) + rat(c, 3))));
            pow(&cx, &int(-n))
                * pow(&cx, &int(n + 1))
                * angle(4)
                * factorial(&int(n))
                * gamma(&(&third + rat(2, 3)))
                / (angle(2) * factorial(&int(n + 1)) * gamma(&(&third + rat(1, 3))))
                * p
        }
        (C::Airyai, None) => {
            s::one() / (pow(&int(3), &rat(2, 3)) * pi())
                * gamma(&rat(n + 1, 3))
                * sin(&(rat(2, 3) * pi() * int(n + 1)))
                / factorial(&int(n))
                * pow(&(root(&int(3), 3) * x), &int(n))
        }
        (C::Airybi, Some(p)) => {
            let abs = |e: Expr| call(C::Abs, vec![e]);
            root(&int(3), 3)
                * x
                * abs(sin(&(rat(2, 3) * pi() * int(n + 1))))
                * factorial(&rat(n - 1, 3))
                / (int(n + 1)
                    * abs(cos(&(rat(2, 3) * pi() * (int(n) + s::half()))))
                    * factorial(&rat(n - 2, 3)))
                * p
        }
        (C::Airybi, None) => {
            s::one() / (root(&int(3), 6) * pi())
                * gamma(&rat(n + 1, 3))
                * call(C::Abs, vec![sin(&(rat(2, 3) * pi() * int(n + 1)))])
                / factorial(&int(n))
                * pow(&(root(&int(3), 3) * x), &int(n))
        }
        _ => not_ported("this taylor_term"),
    }
}

/// `erf.taylor_term`, `erfc.taylor_term` and `erfi.taylor_term`.
fn erf_term(cls: C, n: i64, x: &Expr, previous: &[Expr]) -> Expr {
    if n == 0 && cls == C::Erfc {
        return s::one();
    }
    if n < 0 || n % 2 == 0 {
        return s::zero();
    }
    let k = (n - 1) / 2;
    if previous.len() > 2 {
        let p = &previous[previous.len() - 2];
        let p = if cls == C::Erfi { p.clone() } else { -p };
        return p * pow(x, &int(2)) * int(n - 2) / int(n * k);
    }
    let sign = match cls {
        C::Erf => int(2) * pow(&int(-1), &int(k)),
        C::Erfc => int(-2) * pow(&int(-1), &int(k)),
        _ => int(2),
    };
    sign * pow(x, &int(n)) / (int(n) * factorial(&int(k)) * sqrt(&s::pi()))
}
