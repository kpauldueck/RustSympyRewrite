//! `zeta`, `psi` and `polygamma` (cephes `zeta.h`, `zetac.h`, `psi.h`;
//! `digamma.h`).

use std::f64::consts::{E, PI};

use super::gamma::{LANCZOS_G, gamma, lanczos_sum_expg_scaled};
use super::tables as t;
use super::{EULER, INF, MACHEP, NAN, p1evl, polevl};

/// `zeta(x, q)`.
pub fn hurwitz(x: f64, q: f64) -> f64 {
    if x == 1.0 {
        return INF;
    }
    if x < 1.0 {
        return NAN;
    }
    if q <= 0.0 {
        if q == q.floor() {
            return INF;
        }
        if x != x.floor() {
            return NAN;
        }
    }
    if q > 1e8 {
        return (1.0 / (x - 1.0) + 1.0 / (2.0 * q)) * q.powf(1.0 - x);
    }
    let mut s = q.powf(-x);
    let (mut a, mut i, mut b) = (q, 0, 0.0);
    while i < 9 || a <= 9.0 {
        rsympy_num::limit::tick();
        i += 1;
        a += 1.0;
        b = f64::powf(a, -x);
        s += b;
        if (b / s).abs() < MACHEP {
            return s;
        }
    }
    let w = a;
    s += b * w / (x - 1.0);
    s -= 0.5 * b;
    let (mut a, mut k) = (1.0, 0.0);
    for c in t::ZETA_A {
        a *= x + k;
        b /= w;
        let t = a * b / c;
        s += t;
        if (t / s).abs() < MACHEP {
            return s;
        }
        k += 1.0;
        a *= x + k;
        b /= w;
        k += 1.0;
    }
    s
}

/// `zeta(x) - 1` for `x >= 0`.
fn zetac_positive(x: f64) -> f64 {
    if x == 1.0 {
        return INF;
    }
    if x >= 127.0 {
        return 0.0;
    }
    if x.floor() == x && x < 31.0 {
        return t::AZETAC[x as usize];
    }
    if x < 1.0 {
        let w = 1.0 - x;
        return polevl(x, &t::ZETAC_R) / (w * p1evl(x, &t::ZETAC_S));
    }
    if x <= 10.0 {
        let b = 2f64.powf(x) * (x - 1.0);
        let w = 1.0 / x;
        return (x * polevl(w, &t::ZETAC_P)) / (b * p1evl(w, &t::ZETAC_Q));
    }
    if x <= 50.0 {
        let b = 2f64.powf(-x);
        let w = polevl(x, &t::ZETAC_A) / p1evl(x, &t::ZETAC_B);
        return w.exp() + b;
    }
    let (mut s, mut a) = (0.0, 1.0);
    loop {
        rsympy_num::limit::tick();
        a += 2.0;
        let b = f64::powf(a, -x);
        s += b;
        if b / s <= MACHEP {
            break;
        }
    }
    let b = 2f64.powf(-x);
    (s + b) / (1.0 - b)
}

fn zeta_reflection(x: f64) -> f64 {
    const SQRT2OPI: f64 = 7.978_845_608_028_654e-1;
    let hx = x / 2.0;
    if hx == hx.floor() {
        return 0.0;
    }
    let mut small = -SQRT2OPI * (0.5 * PI * (x % 4.0)).sin();
    small *= lanczos_sum_expg_scaled(x + 1.0) * hurwitz(x + 1.0, 1.0);
    let base = (x + LANCZOS_G + 0.5) / (2.0 * PI * E);
    let large = base.powf(x + 0.5);
    if large.is_finite() {
        return large * small;
    }
    let large = base.powf(0.5 * x + 0.25);
    (large * small) * large
}

pub fn riemann_zeta(x: f64) -> f64 {
    if x.is_nan() {
        x
    } else if x == -INF {
        NAN
    } else if x < 0.0 && x > -0.01 {
        1.0 + polevl(x, &t::ZETAC_TAYLOR0)
    } else if x < 0.0 {
        zeta_reflection(-x)
    } else {
        1.0 + zetac_positive(x)
    }
}

/// `digamma_zeta_series`: around a root.
fn digamma_zeta_series(z: f64, root: f64, rootval: f64) -> f64 {
    let (mut res, mut coeff, z) = (rootval, -1.0, z - root);
    for n in 1..100 {
        coeff *= -z;
        let term = coeff * hurwitz(f64::from(n + 1), root);
        res += term;
        if f64::abs(term) < f64::EPSILON * f64::abs(res) {
            break;
        }
    }
    res
}

/// `digamma(x)`.
pub fn psi(x: f64) -> f64 {
    const NEGROOT: f64 = -0.504_083_008_264_455_4;
    if (x - NEGROOT).abs() < 0.3 {
        return digamma_zeta_series(x, NEGROOT, 7.289_763_902_976_895e-17);
    }
    let (mut x, mut y) = (x, 0.0);
    if x.is_nan() || x == INF {
        return x;
    }
    if x == -INF {
        return NAN;
    }
    if x == 0.0 {
        return INF.copysign(-x);
    }
    if x < 0.0 {
        let r = x.fract();
        if r == 0.0 {
            return NAN;
        }
        y = -PI / (PI * r).tan();
        x = 1.0 - x;
    }
    if x <= 10.0 && x == x.floor() {
        for i in 1..x as i32 {
            y += 1.0 / f64::from(i);
        }
        return y - EULER;
    }
    if x < 1.0 {
        y -= 1.0 / x;
        x += 1.0;
    } else if x < 10.0 {
        while x > 2.0 {
            rsympy_num::limit::tick();
            x -= 1.0;
            y += 1.0 / x;
        }
    }
    if (1.0..=2.0).contains(&x) {
        const ROOT1: f64 = 1_569_415_565.0 / 1_073_741_824.0;
        const ROOT2: f64 = (381_566_830.0 / 1_073_741_824.0) / 1_073_741_824.0;
        const ROOT3: f64 = 0.901_631_209_325_869_6e-19;
        const Y: f64 = 0.995_581_63_f32 as f64;
        let g = x - ROOT1 - ROOT2 - ROOT3;
        let r = polevl(x - 1.0, &t::PSI_P) / polevl(x - 1.0, &t::PSI_Q);
        return y + (g * Y + g * r);
    }
    let z = if x < 1e17 {
        let z = 1.0 / (x * x);
        z * polevl(z, &t::PSI_A)
    } else {
        0.0
    };
    y + (x.ln() - (0.5 / x) - z)
}

/// `polygamma(n, x)`.
pub fn polygamma(n: f64, x: f64) -> f64 {
    if n == 0.0 {
        return psi(x);
    }
    (-1f64).powf(n + 1.0) * gamma(n + 1.0) * hurwitz(n + 1.0, x)
}
