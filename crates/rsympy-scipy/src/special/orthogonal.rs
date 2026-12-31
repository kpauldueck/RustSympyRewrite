//! `eval_jacobi`, `eval_legendre`, ... (`orthogonal_eval.pxd`).

use std::f64::consts::SQRT_2;

use super::exact::{hyp1f1, hyp2f1};
use super::{NAN, beta, binom, gamma};

/// The order of a polynomial. scipy has a recurrence for Python's ints, and
/// hypergeometric functions for floats.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Order {
    Int(i64),
    Real(f64),
}

impl Order {
    fn real(self) -> f64 {
        match self {
            Order::Int(n) => n as f64,
            Order::Real(n) => n,
        }
    }
}

/// `d -> d'`, `p += d'` for `k = 1, ..., n - 1`.
fn recurrence(n: i64, mut d: f64, mut p: f64, step: impl Fn(f64, f64, f64) -> f64) -> f64 {
    for k in 1..n {
        rsympy_num::limit::tick();
        d = step(k as f64, d, p);
        p += d;
    }
    p
}

pub fn jacobi(n: Order, alpha: f64, beta: f64, x: f64) -> f64 {
    let n = match n {
        Order::Int(n) if n >= 0 => n,
        n => return jacobi_real(n.real(), alpha, beta, x),
    };
    let fn_ = n as f64;
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return 0.5 * (2.0 * (alpha + 1.0) + (alpha + beta + 2.0) * (x - 1.0));
    }
    if alpha == -1.0 && beta.abs() == 1.0 {
        return ((fn_ + beta) / (2.0 * fn_)) * (x - 1.0) * jacobi_real(fn_ - 1.0, 1.0, beta, x);
    }
    let d = (alpha + beta + 2.0) * (x - 1.0) / (2.0 * (alpha + 1.0));
    let p = recurrence(n, d, d + 1.0, |k, d, p| {
        let t = 2.0 * k + alpha + beta;
        ((t * (t + 1.0) * (t + 2.0)) * (x - 1.0) * p + 2.0 * k * (k + beta) * (t + 2.0) * d)
            / (2.0 * (k + alpha + 1.0) * (k + alpha + beta + 1.0) * t)
    });
    binom(fn_ + alpha, fn_) * p
}

fn jacobi_real(n: f64, alpha: f64, beta: f64, x: f64) -> f64 {
    if alpha == -1.0 && beta.abs() == 1.0 {
        if n == 0.0 {
            return 1.0;
        } else if n == 1.0 {
            return 0.5 * (1.0 + beta) * (x - 1.0);
        } else if n > 1.0 {
            return ((n + beta) / (2.0 * n)) * (x - 1.0) * jacobi_real(n - 1.0, 1.0, beta, x);
        }
    }
    let d = binom(n + alpha, n);
    d * hyp2f1(-n, n + alpha + beta + 1.0, alpha + 1.0, 0.5 * (1.0 - x))
}

pub fn gegenbauer(n: Order, alpha: f64, x: f64) -> f64 {
    let n = match n {
        Order::Int(n) => n,
        Order::Real(n) if (0.0..1e10).contains(&n) && n == n.trunc() => n as i64,
        Order::Real(n) => {
            let d = gamma(n + 2.0 * alpha) / gamma(1.0 + n) / gamma(2.0 * alpha);
            return d * hyp2f1(-n, n + 2.0 * alpha, alpha + 0.5, (1.0 - x) / 2.0);
        }
    };
    if alpha.is_nan() || x.is_nan() {
        return NAN;
    }
    if alpha == 0.0 || n < 0 {
        return 0.0;
    }
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return 2.0 * alpha * x;
    }
    let sign = if x < 0.0 && n % 2 != 0 { -1.0 } else { 1.0 };
    let x = x.abs();
    let fn_ = n as f64;
    if x < 1e-5 {
        let a = n / 2;
        let mut d = if a % 2 == 0 { 1.0 } else { -1.0 };
        d /= beta(alpha, (1 + a) as f64);
        if n == 2 * a {
            d /= a as f64 + alpha;
        } else {
            d *= 2.0 * x;
        }
        let p = near_zero(a, d, |k| {
            -4.0 * x.powi(2) * (a - k) as f64 * (-(a as f64) + alpha + k as f64 + fn_)
                / ((n + 1 - 2 * a + 2 * k) * (n + 2 - 2 * a + 2 * k)) as f64
        });
        return sign * p;
    }
    let p = recurrence(n, x - 1.0, x, |k, d, p| {
        (2.0 * (k + alpha) / (k + 2.0 * alpha)) * (x - 1.0) * p + (k / (k + 2.0 * alpha)) * d
    });
    if (alpha / fn_).abs() < 1e-8 {
        sign * 2.0 * alpha / fn_ * p
    } else {
        sign * binom(fn_ + 2.0 * alpha - 1.0, fn_) * p
    }
}

/// The power series that is used near 0.
fn near_zero(a: i64, mut d: f64, factor: impl Fn(i64) -> f64) -> f64 {
    let mut p = 0.0;
    for k in 0..=a {
        rsympy_num::limit::tick();
        p += d;
        d *= factor(k);
        if d.abs() < 1e-20 * f64::abs(p) {
            break;
        }
    }
    p
}

/// `(b0, b2)` of both kinds of Chebyshev polynomials.
fn chebyshev(k: i64, x: f64) -> (f64, f64) {
    let (mut b2, mut b1, mut b0) = (0.0, -1.0, 0.0);
    let x = 2.0 * x;
    for _ in 0..=k {
        rsympy_num::limit::tick();
        b2 = b1;
        b1 = b0;
        b0 = x * b1 - b2;
    }
    (b0, b2)
}

pub fn chebyt(n: Order, x: f64) -> f64 {
    match n {
        Order::Int(k) => {
            let (b0, b2) = chebyshev(k.abs(), x);
            (b0 - b2) / 2.0
        }
        Order::Real(n) => hyp2f1(-n, n, 0.5, 0.5 * (1.0 - x)),
    }
}

pub fn chebyu(n: Order, x: f64) -> f64 {
    match n {
        Order::Int(-1) => 0.0,
        Order::Int(k) if k < -1 => -chebyshev(-k - 2, x).0,
        // (`b0 * sign`)
        Order::Int(k) => chebyshev(k, x).0,
        Order::Real(n) => (n + 1.0) * hyp2f1(-n, n + 2.0, 1.5, 0.5 * (1.0 - x)),
    }
}

pub fn legendre(n: Order, x: f64) -> f64 {
    let n = match n {
        Order::Int(n) if n < 0 => -n - 1,
        Order::Int(n) => n,
        Order::Real(n) => return hyp2f1(-n, n + 1.0, 1.0, 0.5 * (1.0 - x)),
    };
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return x;
    }
    if x.abs() < 1e-5 {
        let a = n / 2;
        let mut d = if a % 2 == 0 { 1.0 } else { -1.0 };
        if n == 2 * a {
            d *= -2.0 / beta((a + 1) as f64, -0.5);
        } else {
            d *= 2.0 * x / beta((a + 1) as f64, 0.5);
        }
        return near_zero(a, d, |k| {
            -2.0 * x.powi(2) * (a - k) as f64 * (2 * n + 1 - 2 * a + 2 * k) as f64
                / ((n + 1 - 2 * a + 2 * k) * (n + 2 - 2 * a + 2 * k)) as f64
        });
    }
    recurrence(n, x - 1.0, x, |k, d, p| {
        ((2.0 * k + 1.0) / (k + 1.0)) * (x - 1.0) * p + (k / (k + 1.0)) * d
    })
}

pub fn genlaguerre(n: Order, alpha: f64, x: f64) -> f64 {
    if alpha <= -1.0 {
        return NAN;
    }
    let n = match n {
        Order::Int(n) => n,
        Order::Real(n) => return binom(n + alpha, n) * hyp1f1(-n, alpha + 1.0, x),
    };
    if alpha.is_nan() || x.is_nan() {
        return NAN;
    }
    if n < 0 {
        return 0.0;
    }
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return -x + alpha + 1.0;
    }
    let d = -x / (alpha + 1.0);
    let p = recurrence(n, d, d + 1.0, |k, d, p| {
        -x / (k + alpha + 1.0) * p + (k / (k + alpha + 1.0)) * d
    });
    binom(n as f64 + alpha, n as f64) * p
}

pub fn laguerre(n: Order, x: f64) -> f64 {
    genlaguerre(n, 0.0, x)
}

pub fn hermitenorm(n: i64, x: f64) -> f64 {
    if x.is_nan() {
        return x;
    }
    if n < 0 {
        return NAN;
    }
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return x;
    }
    let (mut y3, mut y2) = (0.0, 1.0);
    for k in (2..=n).rev() {
        rsympy_num::limit::tick();
        let y1 = x * y2 - k as f64 * y3;
        y3 = y2;
        y2 = y1;
    }
    x * y2 - y3
}

pub fn hermite(n: i64, x: f64) -> f64 {
    if n < 0 {
        return NAN;
    }
    hermitenorm(n, SQRT_2 * x) * 2f64.powf(n as f64 / 2.0)
}
