//! Bessel and Airy functions (`bessel.h`, `sph_bessel.h`, `airy.h`; cephes
//! `airy.h`).

use std::f64::consts::{FRAC_PI_2, PI};

use super::tables as t;
use super::{INF, MACHEP, NAN, exact, p1evl, polevl};

/// `jv(v, x)`.
pub fn jv(v: f64, x: f64) -> f64 {
    if v.is_nan() || x.is_nan() || v != v.trunc() && x < 0.0 {
        return NAN;
    }
    exact::besselj(v, x)
}

/// `yv(v, x)`.
pub fn yv(v: f64, x: f64) -> f64 {
    if v.is_nan() || x.is_nan() || x < 0.0 {
        return NAN;
    }
    if x == 0.0 {
        return -INF;
    }
    exact::bessely(v, x)
}

/// `iv(v, x)`.
pub fn iv(v: f64, x: f64) -> f64 {
    if v.is_nan() || x.is_nan() {
        return NAN;
    }
    let whole = v == v.floor();
    if x < 0.0 && !whole {
        return NAN;
    }
    if x == 0.0 {
        return if v == 0.0 {
            1.0
        } else if v < 0.0 && !whole {
            INF
        } else {
            0.0
        };
    }
    exact::besseli(v, x)
}

/// `kv(v, x)`.
pub fn kv(v: f64, x: f64) -> f64 {
    if v.is_nan() || x.is_nan() || x < 0.0 {
        return NAN;
    }
    if x == 0.0 {
        return INF;
    }
    // (`kv` stops where the value is too small)
    if x > 710.0 * (1.0 + v.abs()) {
        return 0.0;
    }
    exact::besselk(v, x)
}

/// `spherical_jn(n, x)`.
pub fn spherical_jn(n: i64, x: f64) -> f64 {
    if x.is_nan() {
        return x;
    }
    if n < 0 {
        return NAN;
    }
    if x.is_infinite() {
        return 0.0;
    }
    if x == 0.0 {
        return if n == 0 { 1.0 } else { 0.0 };
    }
    if n > 0 && n as f64 >= x {
        return (FRAC_PI_2 / x).sqrt() * jv(n as f64 + 0.5, x);
    }
    let mut s0 = x.sin() / x;
    if n == 0 {
        return s0;
    }
    let mut s1 = (s0 - x.cos()) / x;
    for i in 0..n - 1 {
        rsympy_num::limit::tick();
        let sn = (2 * i + 3) as f64 * s1 / x - s0;
        s0 = s1;
        s1 = sn;
        if sn.is_infinite() {
            return sn;
        }
    }
    s1
}

/// `spherical_yn(n, x)`.
pub fn spherical_yn(n: i64, x: f64) -> f64 {
    if x.is_nan() {
        return x;
    }
    if n < 0 {
        return NAN;
    }
    if x < 0.0 {
        let sign = if n % 2 == 0 { -1.0 } else { 1.0 };
        return sign * spherical_yn(n, -x);
    }
    if x == INF {
        return 0.0;
    }
    if x == 0.0 {
        return -INF;
    }
    let mut s0 = -x.cos() / x;
    if n == 0 {
        return s0;
    }
    let mut s1 = (s0 - x.sin()) / x;
    for i in 0..n - 1 {
        rsympy_num::limit::tick();
        let sn = (2 * i + 3) as f64 * s1 / x - s0;
        s0 = s1;
        s1 = sn;
        if sn.is_infinite() {
            return sn;
        }
    }
    s1
}

/// `Ai(x)`, `Ai'(x)`, `Bi(x)`, `Bi'(x)`.
pub fn airy(x: f64) -> (f64, f64, f64, f64) {
    const SQRT1OPI: f64 = 5.641_895_835_477_563e-1;
    const SQRT3: f64 = 1.732_050_807_568_877_2;
    const C1: f64 = 0.355_028_053_887_817_2;
    const C2: f64 = 0.258_819_403_792_806_8;
    if !(-10.0..=10.0).contains(&x) {
        // AMOS's limits: where it has no digits left, and where the
        // exponential function in its values has none
        if x.is_nan() || x.abs() > 1_048_576.0 {
            return (NAN, NAN, NAN, NAN);
        }
        if x > 0.0 && 2.0 / 3.0 * x * x.sqrt() + 0.25 * x.ln() > 700.92 {
            return (0.0, 0.0, NAN, NAN);
        }
        return (
            exact::airyai(x, false),
            exact::airyai(x, true),
            exact::airybi(x, false),
            exact::airybi(x, true),
        );
    }
    if x < -2.09 {
        let t = (-x).sqrt();
        let zeta = -2.0 * x * t / 3.0;
        let t = t.sqrt();
        let k = SQRT1OPI / t;
        let z = 1.0 / zeta;
        let zz = z * z;
        let uf = 1.0 + zz * polevl(zz, &t::AIRY_AFN) / p1evl(zz, &t::AIRY_AFD);
        let ug = z * polevl(zz, &t::AIRY_AGN) / p1evl(zz, &t::AIRY_AGD);
        let theta = zeta + 0.25 * PI;
        let (f, g) = (theta.sin(), theta.cos());
        let ai = k * (f * uf - g * ug);
        let bi = k * (g * uf + f * ug);
        let uf = 1.0 + zz * polevl(zz, &t::AIRY_APFN) / p1evl(zz, &t::AIRY_APFD);
        let ug = z * polevl(zz, &t::AIRY_APGN) / p1evl(zz, &t::AIRY_APGD);
        let k = SQRT1OPI * t;
        return (ai, -k * (g * uf + f * ug), bi, k * (f * uf - g * ug));
    }
    let mut decaying = None;
    if x >= 2.09 {
        let t = x.sqrt();
        let zeta = 2.0 * x * t / 3.0;
        let g = zeta.exp();
        let t = t.sqrt();
        let k = 2.0 * t * g;
        let z = 1.0 / zeta;
        let f = polevl(z, &t::AIRY_AN) / polevl(z, &t::AIRY_AD);
        let ai = SQRT1OPI * f / k;
        let k = -0.5 * SQRT1OPI * t / g;
        let f = polevl(z, &t::AIRY_APN) / polevl(z, &t::AIRY_APD);
        let aip = f * k;
        if x > 8.3203353 {
            let f = z * polevl(z, &t::AIRY_BN16) / p1evl(z, &t::AIRY_BD16);
            let k = SQRT1OPI * g;
            let bi = k * (1.0 + f) / t;
            let f = z * polevl(z, &t::AIRY_BPPN) / p1evl(z, &t::AIRY_BPPD);
            return (ai, aip, bi, k * t * (1.0 + f));
        }
        decaying = Some((ai, aip));
    }
    let z = x * x * x;
    let (mut f, mut g, mut t) = (1.0, x, 1.0);
    let (mut uf, mut ug, mut k) = (1.0, x, 1.0);
    while t > MACHEP {
        rsympy_num::limit::tick();
        uf *= z;
        k += 1.0;
        uf /= k;
        ug *= z;
        k += 1.0;
        ug /= k;
        uf /= k;
        f += uf;
        k += 1.0;
        ug /= k;
        g += ug;
        t = f64::abs(uf / f);
    }
    let (uf, ug) = (C1 * f, C2 * g);
    let (ai, bi) = (uf - ug, SQRT3 * (uf + ug));
    k = 4.0;
    let mut uf = x * x / 2.0;
    let mut ug = z / 3.0;
    f = uf;
    g = 1.0 + ug;
    uf /= 3.0;
    t = 1.0;
    while t > MACHEP {
        rsympy_num::limit::tick();
        uf *= z;
        ug /= k;
        k += 1.0;
        ug *= z;
        uf /= k;
        f += uf;
        k += 1.0;
        ug /= k;
        uf /= k;
        g += ug;
        k += 1.0;
        t = f64::abs(ug / g);
    }
    let (uf, ug) = (C1 * f, C2 * g);
    let (aip, bip) = (uf - ug, SQRT3 * (uf + ug));
    let (ai, aip) = decaying.unwrap_or((ai, aip));
    (ai, aip, bi, bip)
}
