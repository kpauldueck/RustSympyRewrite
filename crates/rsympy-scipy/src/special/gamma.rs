//! `gamma`, `gammaln` and what is made of them (cephes `gamma.h`, `beta.h`,
//! `rgamma.h`, `poch.h`, `igam.h`; `binom.h`).

use std::f64::consts::PI;

use super::tables as t;
use super::unity::{expm1, lgam1p, log1pmx};
use super::{INF, MACHEP, MAXLOG, NAN, chbevl, erfc, p1evl, polevl, ratevl, sinpi};

const MAXGAM: f64 = 171.624_376_956_302_72;
const MAXSTIR: f64 = 143.01608;
const SQRT2PI: f64 = 2.506_628_274_631_000_7;
const LS2PI: f64 = 0.918_938_533_204_672_8;
const LOGPI: f64 = 1.144_729_885_849_400_2;
const MAXLGM: f64 = 2.556348e305;
pub(super) const LANCZOS_G: f64 = 6.024_680_040_776_729_583_740_234_375;

/// Stirling's formula.
fn stirf(x: f64) -> f64 {
    if x >= MAXGAM {
        return INF;
    }
    let w = 1.0 / x;
    let w = 1.0 + w * polevl(w, &t::GAMMA_STIR);
    let y = x.exp();
    let y = if x > MAXSTIR {
        let v = x.powf(0.5 * x - 0.25);
        v * (v / y)
    } else {
        x.powf(x - 0.5) / y
    };
    SQRT2PI * y * w
}

/// The sign of `gamma` left of zero, where `p` is the floor of `-x`.
fn sign_left(p: f64) -> f64 {
    if (p as i32) & 1 == 0 { -1.0 } else { 1.0 }
}

pub fn gamma(x: f64) -> f64 {
    if !x.is_finite() {
        return if x > 0.0 { x } else { NAN };
    }
    if x == 0.0 {
        return INF.copysign(x);
    }
    let q = x.abs();
    if q > 33.0 {
        if x > 0.0 {
            return stirf(x);
        }
        let mut p = q.floor();
        if p == q {
            return NAN;
        }
        let sign = sign_left(p);
        let mut z = q - p;
        if z > 0.5 {
            p += 1.0;
            z = q - p;
        }
        z = q * sinpi(z);
        if z == 0.0 {
            return sign * INF;
        }
        return sign * (PI / (z.abs() * stirf(q)));
    }
    let small = |x: f64, z: f64| {
        if x == 0.0 {
            NAN
        } else {
            z / ((1.0 + super::EULER * x) * x)
        }
    };
    let (mut x, mut z) = (x, 1.0);
    while x >= 3.0 {
        x -= 1.0;
        z *= x;
    }
    while x < 0.0 {
        if x > -1e-9 {
            return small(x, z);
        }
        z /= x;
        x += 1.0;
    }
    while x < 2.0 {
        if x < 1e-9 {
            return small(x, z);
        }
        z /= x;
        x += 1.0;
    }
    if x == 2.0 {
        return z;
    }
    x -= 2.0;
    z * polevl(x, &t::GAMMA_P) / polevl(x, &t::GAMMA_Q)
}

/// `log(abs(gamma(x)))` and the sign of `gamma(x)`.
pub(super) fn lgam_sgn(x: f64) -> (f64, f64) {
    if !x.is_finite() {
        return (x, 1.0);
    }
    if x < -34.0 {
        let q = -x;
        let (w, _) = lgam_sgn(q);
        let mut p = q.floor();
        if p == q {
            return (INF, 1.0);
        }
        let sign = sign_left(p);
        let mut z = q - p;
        if z > 0.5 {
            p += 1.0;
            z = p - q;
        }
        z = q * sinpi(z);
        if z == 0.0 {
            return (INF, sign);
        }
        return (LOGPI - z.ln() - w, sign);
    }
    if x < 13.0 {
        let (mut z, mut p, mut u) = (1.0, 0.0, x);
        while u >= 3.0 {
            p -= 1.0;
            u = x + p;
            z *= u;
        }
        while u < 2.0 {
            if u == 0.0 {
                return (INF, 1.0);
            }
            z /= u;
            p += 1.0;
            u = x + p;
        }
        let sign = if z < 0.0 { -1.0 } else { 1.0 };
        z = f64::abs(z);
        if u == 2.0 {
            return (z.ln(), sign);
        }
        p -= 2.0;
        let x = x + p;
        let p = x * polevl(x, &t::GAMMA_B) / p1evl(x, &t::GAMMA_C);
        return (z.ln() + p, sign);
    }
    if x > MAXLGM {
        return (INF, 1.0);
    }
    let q = (x - 0.5) * x.ln() - x + LS2PI;
    if x > 1e8 {
        return (q, 1.0);
    }
    let p = 1.0 / (x * x);
    if x >= 1000.0 {
        let p = ((7.936_507_936_507_937e-4 * p - 2.777_777_777_777_777_8e-3) * p
            + 0.083_333_333_333_333_33)
            / x;
        return (q + p, 1.0);
    }
    (q + polevl(p, &t::GAMMA_A) / x, 1.0)
}

pub fn gammaln(x: f64) -> f64 {
    lgam_sgn(x).0
}

fn gammasgn(x: f64) -> f64 {
    if x.is_nan() {
        return x;
    }
    if x > 0.0 {
        return 1.0;
    }
    if x == 0.0 {
        return 1f64.copysign(x);
    }
    let fx = x.floor();
    if x.is_infinite() || x == fx {
        return NAN;
    }
    if (fx as i32) % 2 != 0 { -1.0 } else { 1.0 }
}

/// `1/gamma(x)`.
pub fn rgamma(x: f64) -> f64 {
    if x == 0.0 {
        return x;
    }
    if x < 0.0 && x == x.floor() {
        return 0.0;
    }
    if x.abs() > 4.0 {
        return 1.0 / gamma(x);
    }
    let (mut z, mut w) = (1.0, x);
    while w > 1.0 {
        w -= 1.0;
        z *= w;
    }
    while w < 0.0 {
        z /= w;
        w += 1.0;
    }
    if w == 0.0 {
        return 0.0;
    }
    if w == 1.0 {
        return 1.0 / z;
    }
    w * (1.0 + chbevl(4.0 * w - 2.0, &t::RGAMMA_R)) / z
}

const FAR: f64 = 1e6;

fn lbeta_asymp(a: f64, b: f64) -> (f64, f64) {
    let (mut r, sign) = lgam_sgn(b);
    r -= b * a.ln();
    r += b * (1.0 - b) / (2.0 * a);
    r += b * (1.0 - b) * (1.0 - 2.0 * b) / (12.0 * a * a);
    r += -b * b * (1.0 - b) * (1.0 - b) / (12.0 * a * a * a);
    (r, sign)
}

/// `x == (int) x`.
fn is_int(x: f64) -> bool {
    x == f64::from(x as i32)
}

/// What `beta` and `lbeta` come to: the value, or its logarithm and its sign.
enum Beta {
    Value(f64),
    Log(f64, f64),
    Overflow,
}

fn beta_parts(a: f64, b: f64) -> Beta {
    let (a, b) = if a.abs() < b.abs() { (b, a) } else { (a, b) };
    if a.abs() > FAR * b.abs() && a > FAR {
        let (y, sign) = lbeta_asymp(a, b);
        return Beta::Log(y, sign);
    }
    let y = a + b;
    if y.abs() > MAXGAM || a.abs() > MAXGAM || b.abs() > MAXGAM {
        let (y, s) = lgam_sgn(y);
        let (u, sb) = lgam_sgn(b);
        let y = u - y;
        let (u, sa) = lgam_sgn(a);
        return Beta::Log(u + y, s * sb * sa);
    }
    let y = rgamma(y);
    let (a, b) = (gamma(a), gamma(b));
    if y.is_infinite() {
        return Beta::Overflow;
    }
    Beta::Value(
        if ((a * y).abs() - 1.0).abs() > ((b * y).abs() - 1.0).abs() {
            b * y * a
        } else {
            a * y * b
        },
    )
}

/// The first argument that is a whole number and not positive, and the other.
fn negative_int(a: f64, b: f64) -> Option<(f64, f64)> {
    let whole = |x: f64| x <= 0.0 && x == x.floor();
    if whole(a) {
        Some((a, b))
    } else if whole(b) {
        Some((b, a))
    } else {
        None
    }
}

pub fn beta(a: f64, b: f64) -> f64 {
    if let Some((a, b)) = negative_int(a, b) {
        if is_int(b) && 1.0 - a - b > 0.0 {
            let sign = if (b as i32) % 2 == 0 { 1.0 } else { -1.0 };
            return sign * beta(1.0 - a - b, b);
        }
        return INF;
    }
    match beta_parts(a, b) {
        Beta::Overflow => INF,
        Beta::Value(y) => y,
        Beta::Log(y, sign) if y > MAXLOG => sign * INF,
        Beta::Log(y, sign) => sign * y.exp(),
    }
}

/// `log(abs(beta(a, b)))`.
pub fn lbeta(a: f64, b: f64) -> f64 {
    if let Some((a, b)) = negative_int(a, b) {
        if is_int(b) && 1.0 - a - b > 0.0 {
            return lbeta(1.0 - a - b, b);
        }
        return INF;
    }
    match beta_parts(a, b) {
        Beta::Overflow => INF,
        Beta::Value(y) => y.abs().ln(),
        Beta::Log(y, _) => y,
    }
}

/// `gamma(a + m)/gamma(a)`.
pub fn poch(a: f64, m: f64) -> f64 {
    let nonpos_int = |x: f64| x <= 0.0 && x == x.ceil() && x.abs() < 1e13;
    let done = |r: f64| !r.is_finite() || r == 0.0;
    let (mut r, mut m) = (1.0, m);
    while m >= 1.0 {
        if a + m == 1.0 {
            break;
        }
        m -= 1.0;
        r *= a + m;
        if done(r) {
            break;
        }
    }
    while m <= -1.0 {
        if a + m == 0.0 {
            break;
        }
        r /= a + m;
        m += 1.0;
        if done(r) {
            break;
        }
    }
    if m == 0.0 {
        return r;
    }
    if a > 1e4 && m.abs() <= 1.0 {
        return r
            * a.powf(m)
            * (1.0
                + m * (m - 1.0) / (2.0 * a)
                + m * (m - 1.0) * (m - 2.0) * (3.0 * m - 1.0) / (24.0 * a * a)
                + m * m * (m - 1.0) * (m - 1.0) * (m - 2.0) * (m - 3.0) / (48.0 * a * a * a));
    }
    if nonpos_int(a + m) && !nonpos_int(a) && a + m != m {
        return INF;
    }
    if !nonpos_int(a + m) && nonpos_int(a) {
        return 0.0;
    }
    r * (gammaln(a + m) - gammaln(a)).exp() * gammasgn(a + m) * gammasgn(a)
}

/// The binomial coefficient.
pub fn binom(n: f64, k: f64) -> f64 {
    if n < 0.0 && n == n.floor() {
        return NAN;
    }
    let mut kx = k.floor();
    if k == kx && (n.abs() > 1e-8 || n == 0.0) {
        let nx = n.floor();
        if nx == n && kx > nx / 2.0 && nx > 0.0 {
            kx = nx - kx;
        }
        if (0.0..20.0).contains(&kx) {
            let (mut num, mut den) = (1.0, 1.0);
            for i in 1..=kx as i32 {
                let i = f64::from(i);
                num *= i + n - kx;
                den *= i;
                if f64::abs(num) > 1e50 {
                    num /= den;
                    den = 1.0;
                }
            }
            return num / den;
        }
    }
    if n >= 1e10 * k && k > 0.0 {
        return (-lbeta(1.0 + n - k, 1.0 + k) - (n + 1.0).ln()).exp();
    }
    if k > 1e8 * n.abs() {
        let g = gamma(1.0 + n);
        let mut num = g / k.abs() + g * n / (2.0 * k * k);
        num /= PI * k.abs().powf(n);
        let kx = k.floor();
        let small = is_int(kx);
        if k > 0.0 {
            let (dk, sign) = match small {
                true if (kx as i32) % 2 == 0 => (k - kx, 1.0),
                true => (k - kx, -1.0),
                false => (k, 1.0),
            };
            return num * ((dk - n) * PI).sin() * sign;
        }
        return if small { 0.0 } else { num * (k * PI).sin() };
    }
    1.0 / (n + 1.0) / beta(1.0 + n - k, 1.0 + k)
}

const MAXITER: usize = 2000;

pub(super) fn lanczos_sum_expg_scaled(x: f64) -> f64 {
    ratevl(
        x,
        &t::LANCZOS_SUM_EXPG_SCALED_NUM,
        &t::LANCZOS_SUM_EXPG_SCALED_DENOM,
    )
}

/// `x**a * exp(-x) / gamma(a)`.
fn igam_fac(a: f64, x: f64) -> f64 {
    if (a - x).abs() > 0.4 * a.abs() {
        let ax = a * x.ln() - x - gammaln(a);
        return if ax < -MAXLOG { 0.0 } else { ax.exp() };
    }
    let fac = a + LANCZOS_G - 0.5;
    let res = (fac / 1f64.exp()).sqrt() / lanczos_sum_expg_scaled(a);
    if a < 200.0 && x < 200.0 {
        res * ((a - x).exp() * (x / fac).powf(a))
    } else {
        let num = x - a - LANCZOS_G + 0.5;
        res * (a * log1pmx(num / fac) + x * (0.5 - LANCZOS_G) / fac).exp()
    }
}

fn igamc_continued_fraction(a: f64, x: f64) -> f64 {
    const BIG: f64 = 4.503_599_627_370_496e15;
    const BIGINV: f64 = 2.220_446_049_250_313e-16;
    let ax = igam_fac(a, x);
    if ax == 0.0 {
        return 0.0;
    }
    let mut y = 1.0 - a;
    let mut z = x + y + 1.0;
    let mut c = 0.0;
    let (mut pkm2, mut qkm2) = (1.0, x);
    let (mut pkm1, mut qkm1) = (x + 1.0, z * x);
    let mut ans = pkm1 / qkm1;
    for _ in 0..MAXITER {
        c += 1.0;
        y += 1.0;
        z += 2.0;
        let yc = y * c;
        let pk = pkm1 * z - pkm2 * yc;
        let qk = qkm1 * z - qkm2 * yc;
        let mut t = 1.0;
        if qk != 0.0 {
            let r = pk / qk;
            t = f64::abs((ans - r) / r);
            ans = r;
        }
        (pkm2, pkm1, qkm2, qkm1) = (pkm1, pk, qkm1, qk);
        if f64::abs(pk) > BIG {
            for v in [&mut pkm2, &mut pkm1, &mut qkm2, &mut qkm1] {
                *v *= BIGINV;
            }
        }
        if t <= MACHEP {
            break;
        }
    }
    ans * ax
}

fn igam_series(a: f64, x: f64) -> f64 {
    let ax = igam_fac(a, x);
    if ax == 0.0 {
        return 0.0;
    }
    let (mut r, mut c, mut ans) = (a, 1.0, 1.0);
    for _ in 0..MAXITER {
        r += 1.0;
        c *= x / r;
        ans += c;
        if c <= MACHEP * ans {
            break;
        }
    }
    ans * ax / a
}

fn igamc_series(a: f64, x: f64) -> f64 {
    let (mut fac, mut sum) = (1.0, 0.0);
    for n in 1..MAXITER {
        let n = n as f64;
        fac *= -x / n;
        let term = fac / (a + n);
        sum += term;
        if f64::abs(term) <= MACHEP * f64::abs(sum) {
            break;
        }
    }
    let logx = x.ln();
    let term = -expm1(a * logx - lgam1p(a));
    term - (a * logx - gammaln(a)).exp() * sum
}

/// Temme's expansion; `sign` is -1 for `gammainc` and 1 for `gammaincc`.
fn asymptotic_series(a: f64, x: f64, sign: f64) -> f64 {
    let lambda = x / a;
    let sigma = (x - a) / a;
    let eta = if lambda > 1.0 {
        (-2.0 * log1pmx(sigma)).sqrt()
    } else if lambda < 1.0 {
        -(-2.0 * log1pmx(sigma)).sqrt()
    } else {
        0.0
    };
    let mut res = 0.5 * erfc(sign * eta * (a / 2.0).sqrt());
    let mut powers = vec![1.0];
    let (mut old, mut sum, mut afac) = (INF, 0.0, 1.0);
    for d in &t::IGAM_ASYMP_COEFF_D {
        let mut ck = d[0];
        for (n, d) in d.iter().enumerate().skip(1) {
            if n >= powers.len() {
                powers.push(eta * powers[n - 1]);
            }
            let term = d * powers[n];
            ck += term;
            if f64::abs(term) < MACHEP * f64::abs(ck) {
                break;
            }
        }
        let term = ck * afac;
        if f64::abs(term) > old {
            break;
        }
        sum += term;
        if f64::abs(term) < MACHEP * f64::abs(sum) {
            break;
        }
        old = f64::abs(term);
        afac /= a;
    }
    res += sign * (-0.5 * a * eta * eta).exp() * sum / (2.0 * PI * a).sqrt();
    res
}

/// Whether Temme's expansion is used.
fn near(a: f64, x: f64) -> bool {
    let far = (x - a).abs() / a;
    a > 20.0 && a < 200.0 && far < 0.3 || a > 200.0 && far < 4.5 / a.sqrt()
}

/// `gammainc` at the ends of its domain; `gammaincc` is 1 minus these.
fn at_the_ends(a: f64, x: f64) -> Option<f64> {
    Some(if a.is_nan() || x.is_nan() || x < 0.0 || a < 0.0 {
        NAN
    } else if a == 0.0 {
        if x > 0.0 { 1.0 } else { NAN }
    } else if x == 0.0 {
        0.0
    } else if a.is_infinite() {
        if x.is_infinite() { NAN } else { 0.0 }
    } else if x.is_infinite() {
        1.0
    } else {
        return None;
    })
}

/// The regularized lower incomplete gamma function.
pub fn gammainc(a: f64, x: f64) -> f64 {
    if let Some(v) = at_the_ends(a, x) {
        return v;
    }
    if near(a, x) {
        return asymptotic_series(a, x, -1.0);
    }
    if x > 1.0 && x > a {
        return 1.0 - gammaincc(a, x);
    }
    igam_series(a, x)
}

/// The regularized upper incomplete gamma function.
pub fn gammaincc(a: f64, x: f64) -> f64 {
    if let Some(v) = at_the_ends(a, x) {
        return 1.0 - v;
    }
    if near(a, x) {
        return asymptotic_series(a, x, 1.0);
    }
    if x > 1.1 {
        if x < a {
            1.0 - igam_series(a, x)
        } else {
            igamc_continued_fraction(a, x)
        }
    } else if x <= 0.5 && -0.4 / x.ln() < a || x > 0.5 && x * 1.1 < a {
        1.0 - igam_series(a, x)
    } else {
        igamc_series(a, x)
    }
}
