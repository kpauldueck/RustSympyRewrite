//! `erf`, `expi`, `sici` and `fresnel` (cephes `ndtr.h`, `sici.h`,
//! `fresnl.h`; `expint.h`).

use std::f64::consts::{FRAC_PI_2, PI};

use super::tables as t;
use super::{EULER, INF, MAXLOG, NAN, cospi, p1evl, polevl, sinpi};

pub fn erf(x: f64) -> f64 {
    if x.is_nan() {
        return NAN;
    }
    if x < 0.0 {
        return -erf(-x);
    }
    if x > 1.0 {
        return 1.0 - erfc(x);
    }
    let z = x * x;
    x * polevl(z, &t::NDTR_T) / p1evl(z, &t::NDTR_U)
}

pub fn erfc(a: f64) -> f64 {
    if a.is_nan() {
        return NAN;
    }
    let x = a.abs();
    if x < 1.0 {
        return 1.0 - erf(a);
    }
    let z = -a * a;
    if z >= -MAXLOG {
        let z = z.exp();
        let (p, q) = if x < 8.0 {
            (polevl(x, &t::NDTR_P), p1evl(x, &t::NDTR_Q))
        } else {
            (polevl(x, &t::NDTR_R), p1evl(x, &t::NDTR_S))
        };
        let mut y = (z * p) / q;
        if a < 0.0 {
            y = 2.0 - y;
        }
        if y != 0.0 {
            return y;
        }
    }
    if a < 0.0 { 2.0 } else { 0.0 }
}

pub fn exp1(x: f64) -> f64 {
    if x == 0.0 {
        return INF;
    }
    if x <= 1.0 {
        let (mut e1, mut r) = (1.0, 1.0);
        for k in 1..26 {
            let k = f64::from(k);
            r = -r * k * x / ((k + 1.0) * (k + 1.0));
            e1 += r;
            if f64::abs(r) <= f64::abs(e1) * 1e-15 {
                break;
            }
        }
        return -EULER - x.ln() + x * e1;
    }
    let m = 20 + (80.0 / x) as i32;
    let mut t0 = 0.0;
    for k in (1..=m).rev() {
        let k = f64::from(k);
        t0 = k / (1.0 + k / (x + t0));
    }
    (-x).exp() * (1.0 / (x + t0))
}

pub fn expi(x: f64) -> f64 {
    if x == 0.0 {
        return -INF;
    }
    if x < 0.0 {
        return -exp1(-x);
    }
    let (mut ei, mut r) = (1.0, 1.0);
    if x <= 40.0 {
        for k in 1..=100 {
            let k = f64::from(k);
            r = r * k * x / ((k + 1.0) * (k + 1.0));
            ei += r;
            if f64::abs(r / ei) <= 1e-15 {
                break;
            }
        }
        return EULER + x.ln() + x * ei;
    }
    if x.is_infinite() {
        return INF;
    }
    for k in 1..=20 {
        r = r * f64::from(k) / x;
        ei += r;
    }
    x.exp() / x * ei
}

/// The sine and the cosine integral.
pub fn sici(x: f64) -> (f64, f64) {
    let negative = x < 0.0;
    let x = x.abs();
    let signed = |s: f64| if negative { -s } else { s };
    if x == 0.0 {
        return (0.0, -INF);
    }
    if x.is_infinite() {
        return if negative {
            (-FRAC_PI_2, NAN)
        } else {
            (FRAC_PI_2, 0.0)
        };
    }
    // (what it does above 1e9 is overwritten there too)
    if x > 4.0 {
        let (s, c) = (x.sin(), x.cos());
        let z = 1.0 / (x * x);
        let (f, g) = if x < 8.0 {
            (
                polevl(z, &t::SICI_FN4) / (x * p1evl(z, &t::SICI_FD4)),
                z * polevl(z, &t::SICI_GN4) / p1evl(z, &t::SICI_GD4),
            )
        } else {
            (
                polevl(z, &t::SICI_FN8) / (x * p1evl(z, &t::SICI_FD8)),
                z * polevl(z, &t::SICI_GN8) / p1evl(z, &t::SICI_GD8),
            )
        };
        return (signed(FRAC_PI_2 - f * c - g * s), f * s - g * c);
    }
    let z = x * x;
    let s = x * polevl(z, &t::SICI_SN) / polevl(z, &t::SICI_SD);
    let c = z * polevl(z, &t::SICI_CN) / polevl(z, &t::SICI_CD);
    (signed(s), EULER + x.ln() + c)
}

/// The Fresnel integrals `S(x)` and `C(x)`.
pub fn fresnel(xxa: f64) -> (f64, f64) {
    let x = xxa.abs();
    let x2 = x * x;
    let (ss, cc) = if x.is_infinite() {
        (0.5, 0.5)
    } else if x2 < 2.5625 {
        let t = x2 * x2;
        (
            x * x2 * polevl(t, &t::FRESNL_SN) / p1evl(t, &t::FRESNL_SD),
            x * polevl(t, &t::FRESNL_CN) / polevl(t, &t::FRESNL_CD),
        )
    } else if x > 36974.0 {
        (
            0.5 - 1.0 / (PI * x) * cospi(x * x / 2.0),
            0.5 + 1.0 / (PI * x) * sinpi(x * x / 2.0),
        )
    } else {
        let t = PI * x2;
        let u = 1.0 / (t * t);
        let t = 1.0 / t;
        let f = 1.0 - u * polevl(u, &t::FRESNL_FN) / p1evl(u, &t::FRESNL_FD);
        let g = t * polevl(u, &t::FRESNL_GN) / p1evl(u, &t::FRESNL_GD);
        let (c, s) = (cospi(x2 / 2.0), sinpi(x2 / 2.0));
        let t = PI * x;
        (0.5 - (f * c + g * s) / t, 0.5 + (f * s - g * c) / t)
    };
    if xxa < 0.0 { (-ss, -cc) } else { (ss, cc) }
}
