//! `lambertw` (`lambertw.h`).

use std::f64::consts::{E, PI};

use rsympy_numpy::cmath::{C, cexp, clog, csqrt, mul};

use super::{INF, NAN};

const EXPN1: f64 = 0.367_879_441_171_442_33;
const OMEGA: f64 = 0.567_143_290_409_783_9;

fn add(a: C, b: C) -> C {
    (a.0 + b.0, a.1 + b.1)
}
fn sub(a: C, b: C) -> C {
    (a.0 - b.0, a.1 - b.1)
}
fn scale(k: f64, a: C) -> C {
    (k * a.0, k * a.1)
}
fn abs(a: C) -> f64 {
    a.0.hypot(a.1)
}
/// The quotient, by the C compiler's formula for numbers of common size.
fn div((a, b): C, (c, d): C) -> C {
    let den = c * c + d * d;
    ((a * c + b * d) / den, (b * c - a * d) / den)
}

/// `cevalpoly` for three coefficients.
fn poly(c: [f64; 3], z: C) -> C {
    let r = 2.0 * z.0;
    let s = z.0 * z.0 + z.1 * z.1;
    let b = (-s).mul_add(c[0], c[2]);
    let a = r.mul_add(c[0], c[1]);
    add(scale(a, z), (b, 0.0))
}

fn asymptotic(z: C, k: i64) -> C {
    let w = add(clog(z), (0.0, 2.0 * PI * k as f64));
    sub(w, clog(w))
}

/// `lambertw(z, k)` with scipy's usual tolerance of 1e-8.
pub fn lambertw(z: C, k: i64) -> C {
    const TOL: f64 = 1e-8;
    let turn = 2.0 * PI * k as f64;
    if z.0.is_nan() || z.1.is_nan() {
        return z;
    }
    if z.0 == INF {
        return (z.0, z.1 + turn);
    }
    if z.0 == -INF {
        return (-z.0, -z.1 + (turn + PI));
    }
    if z == (0.0, 0.0) {
        return if k == 0 { z } else { (-INF, 0.0) };
    }
    if z == (1.0, 0.0) && k == 0 {
        return (OMEGA, 0.0);
    }
    let mut w = if k == 0 {
        if abs((z.0 + EXPN1, z.1)) < 0.3 {
            let p = csqrt(scale(2.0, (E * z.0 + 1.0, E * z.1)));
            poly([-1.0 / 3.0, 1.0, -1.0], p)
        } else if -1.0 < z.0 && z.0 < 1.5 && z.1.abs() < 1.0 && -2.5 * z.1.abs() - 0.2 < z.0 {
            let num = [12.851_063_829_787_234, 12.340_425_531_914_894, 1.0];
            let denom = [32.531_914_893_617_02, 14.340_425_531_914_894, 1.0];
            div(mul(z, poly(num, z)), poly(denom, z))
        } else {
            asymptotic(z, k)
        }
    } else if k == -1 && abs(z) <= EXPN1 && z.1 == 0.0 && z.0 < 0.0 {
        ((-z.0).ln(), 0.0)
    } else {
        asymptotic(z, k)
    };
    let right = w.0 >= 0.0;
    for _ in 0..100 {
        // ((w + 2) * wewz / (2 * w + 2))
        let half = |wewz: C| {
            div(
                mul(add(w, (2.0, 0.0)), wewz),
                add(scale(2.0, w), (2.0, 0.0)),
            )
        };
        // Halley's step, by the terms that do not overflow
        let step = if right {
            let wewz = sub(w, mul(z, cexp((-w.0, -w.1))));
            let den = sub(add(w, (1.0, 0.0)), half(wewz));
            div(wewz, den)
        } else {
            let ew = cexp(w);
            let wew = mul(w, ew);
            let wewz = sub(wew, z);
            div(wewz, sub(add(wew, ew), half(wewz)))
        };
        let wn = sub(w, step);
        if abs(sub(wn, w)) <= TOL * abs(wn) {
            return wn;
        }
        w = wn;
    }
    (NAN, NAN)
}
