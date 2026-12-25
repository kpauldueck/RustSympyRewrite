//! Functions near 1 and 0 (cephes `unity.h`).

use std::f64::consts::{FRAC_1_SQRT_2, FRAC_PI_4, SQRT_2};

use super::gamma::gammaln;
use super::tables as t;
use super::zeta::hurwitz;
use super::{EULER, INF, MACHEP, NAN, exact, p1evl, polevl};

pub fn log1p(x: f64) -> f64 {
    let z = 1.0 + x;
    if !(FRAC_1_SQRT_2..=SQRT_2).contains(&z) {
        return z.ln();
    }
    let z = x * x;
    x + (-0.5 * z + x * (z * polevl(x, &t::UNITY_LP) / p1evl(x, &t::UNITY_LQ)))
}

/// `log(1 + x) - x`.
pub(super) fn log1pmx(x: f64) -> f64 {
    if x.abs() >= 0.5 {
        return log1p(x) - x;
    }
    let (mut xfac, mut res) = (x, 0.0);
    for n in 2..500 {
        xfac *= -x;
        let term = xfac / f64::from(n);
        res += term;
        if f64::abs(term) < MACHEP * f64::abs(res) {
            break;
        }
    }
    res
}

pub fn expm1(x: f64) -> f64 {
    if !x.is_finite() {
        return if x < 0.0 { -1.0 } else { x };
    }
    if x.abs() > 0.5 {
        return x.exp() - 1.0;
    }
    let xx = x * x;
    let r = x * polevl(xx, &t::UNITY_EP);
    let r = r / (polevl(xx, &t::UNITY_EQ) - r);
    r + r
}

pub fn cosm1(x: f64) -> f64 {
    if x.abs() > FRAC_PI_4 {
        return x.cos() - 1.0;
    }
    let xx = x * x;
    -0.5 * xx + xx * xx * polevl(xx, &t::UNITY_COSCOF)
}

fn lgam1p_taylor(x: f64) -> f64 {
    if x == 0.0 {
        return 0.0;
    }
    let (mut res, mut xfac) = (-EULER * x, -x);
    for n in 2..42 {
        let n = f64::from(n);
        xfac *= -x;
        let term = hurwitz(n, 1.0) * xfac / n;
        res += term;
        if f64::abs(term) < MACHEP * f64::abs(res) {
            break;
        }
    }
    res
}

/// `log(gamma(x + 1))`.
pub(super) fn lgam1p(x: f64) -> f64 {
    if x.abs() <= 0.5 {
        lgam1p_taylor(x)
    } else if (x - 1.0).abs() < 0.5 {
        x.ln() + lgam1p_taylor(x - 1.0)
    } else {
        gammaln(x + 1.0)
    }
}

/// `x**y - 1` (`powm1_wrap`; the value is Boost's there).
pub fn powm1(x: f64, y: f64) -> f64 {
    if y == 0.0 || x == 1.0 {
        return 0.0;
    }
    if x == 0.0 {
        return if y < 0.0 {
            INF
        } else if y > 0.0 {
            -1.0
        } else {
            NAN
        };
    }
    if x < 0.0 && y.trunc() != y {
        return NAN;
    }
    exact::powm1(x, y)
}
