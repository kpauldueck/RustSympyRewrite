//! `mpmath.libmp.libhyper`, the special functions: the error functions,
//! exponential, sine and cosine integrals, `expint` of integer order,
//! Bessel J of integer order, and the complete elliptic integrals. (The
//! hypergeometric summator and the AGM are in `hyper.rs`.)

use rsympy_num::Int;

use crate::constants::*;
use crate::ctx::{CtxError, CtxResult};
use crate::elefun::*;
use crate::gammazeta::mpf_gamma_int;
use crate::hyper::{mpc_agm1, mpf_agm1};
use crate::intmath::{bitcount, ifac, sqrt_fixed};
use crate::mpc::*;
use crate::mpf::*;

const RF: Rnd = ROUND_FAST;

fn big(n: i64) -> Int {
    Int::from(n)
}

/// `a // b` for a nonzero `b`.
fn fdiv(a: &Int, b: &Int) -> Int {
    a.floor_div(b).expect("a nonzero divisor")
}

fn fdivi(a: &Int, b: i64) -> Int {
    fdiv(a, &Int::from(b))
}

/// `a >> n`, `n >= 0`.
fn sh(a: &Int, n: i64) -> Int {
    a >> n as u64
}

/// `(a*b) >> n`, `n >= 0`.
fn mul_sh(a: &Int, b: &Int, n: i64) -> Int {
    a.mul_shr(b, n as u64)
}

/// `a << n`, `n >= 0`.
fn shl(a: &Int, n: i64) -> Int {
    a << n as u64
}

/// `MPZ_ONE << n`.
fn unit(n: i64) -> Int {
    shl(&Int::ONE, n)
}

/// `from_man_exp(s, -wp)`, exactly.
fn fixed(s: &Int, wp: i64) -> Mpf {
    from_man_exp(s, -wp, 0, RF)
}

fn mul0(a: &Mpf, b: &Mpf) -> Mpf {
    mpf_mul(a, b, 0, RF)
}

fn neg0(a: &Mpf) -> Mpf {
    mpf_neg(a, 0, RF)
}

fn fzc(x: Mpf) -> Mpc {
    (x, FZERO)
}

/// `to_int(x)` of a finite value, which must be small.
fn small_int(x: &Mpf) -> MpfResult<i64> {
    to_int(x, None)?
        .as_i64()
        .ok_or_else(|| MpfError::Value("an argument past 64 bits".into()))
}

/// `sqrt_fixed(pi_fixed(wp), wp)`.
fn sqrtpi(wp: i64) -> Int {
    sqrt_fixed(&pi_fixed(wp), wp)
}

// ---------------------------------------------------------------------
// erf and erfc

/// `mpf_erf(x, prec, rnd)`.
pub fn mpf_erf(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    if x.man.is_zero() {
        return Ok(if *x == FZERO {
            FZERO
        } else if *x == FINF {
            FONE
        } else if *x == FNINF {
            FNONE
        } else {
            FNAN
        });
    }
    let size = x.mag();
    if size > 3 && 2.0 * (size - 1) as f64 + 0.528766 > (prec as f64).ln() / 2f64.ln() {
        return Ok(if x.sign == 1 {
            mpf_perturb(&FNONE, 0, prec, rnd)
        } else {
            mpf_perturb(&FONE, 1, prec, rnd)
        });
    }
    if size < -prec {
        let x = mpf_shift(x, 1);
        let c = mpf_sqrt(&mpf_pi(prec + 20, RF), prec + 20, RF)?;
        return mpf_div(&x, &c, prec, rnd);
    }
    let wp = prec + size.abs() + 25;
    let mut t = to_fixed(x, wp).abs();
    let t2 = mul_sh(&t, &t, wp);
    let mut s = t.clone();
    let mut term = big(12345);
    let mut k = 1;
    while !term.is_zero() {
        t = fdivi(&mul_sh(&t, &t2, wp), k);
        term = fdivi(&t, 2 * k + 1);
        s = if k & 1 == 1 { &s - &term } else { &s + &term };
        k += 1;
    }
    s = fdiv(&shl(&s, wp + 1), &sqrtpi(wp));
    if x.sign == 1 {
        s = -s;
    }
    Ok(from_man_exp(&s, -wp, prec, rnd))
}

/// `mpf_erfc(x, prec, rnd)`.
pub fn mpf_erfc(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    if x.man.is_zero() {
        return Ok(if *x == FZERO {
            FONE
        } else if *x == FINF {
            FZERO
        } else if *x == FNINF {
            FTWO
        } else {
            FNAN
        });
    }
    let mut wp = prec + 20;
    let mag = x.mag();
    // Preserve full accuracy when exponent grows huge
    wp += (2 * mag).max(0);
    let regular_erf = x.sign == 1 || mag < 2;
    let check_series = || -> MpfResult<bool> {
        let n = to_int(x, None)?;
        let sq = (&n * &n).to_f64().unwrap_or(f64::INFINITY);
        Ok(sq * 1.44 > wp as f64)
    };
    if regular_erf || !check_series()? {
        if regular_erf {
            let e = mpf_erf(x, prec + 10, rnd.negative())?;
            return Ok(mpf_sub(&FONE, &e, prec, rnd));
        }
        // 1-erf(x) ~ exp(-x^2), increase prec to deal with cancellation
        let n = small_int(x)? + 1;
        let extra = ((n * n) as f64 * 1.44) as i64;
        let e = mpf_erf(x, prec + extra + 10, RF)?;
        return Ok(mpf_sub(&FONE, &e, prec, rnd));
    }
    let mut s = unit(wp);
    let mut term = s.clone();
    let mut term_prev = Int::ZERO;
    let xf = to_fixed(x, wp);
    let t = sh(&(&(&xf * &xf) * &big(2)), wp);
    let mut k = 1;
    loop {
        term = fdiv(&shl(&(&term * &big(2 * k - 1)), wp), &t);
        if (k > 4 && term > term_prev) || term.is_zero() {
            break;
        }
        s = if k & 1 == 1 { &s - &term } else { &s + &term };
        term_prev = term.clone();
        k += 1;
    }
    s = fdiv(&shl(&s, wp), &sqrtpi(wp));
    let s = from_man_exp(&s, -wp, wp, RF);
    let z = mpf_exp(&mpf_neg(&mpf_mul(x, x, wp, RF), wp, RF), wp, RF);
    mpf_div(&mpf_mul(&z, &s, wp, RF), x, prec, rnd)
}

// ---------------------------------------------------------------------
// Ei and E1

fn ei_taylor(x: &Int, prec: i64) -> Int {
    let (mut s, mut t) = (x.clone(), x.clone());
    let mut k = 2;
    while !t.is_zero() {
        t = fdivi(&mul_sh(&t, &x, prec), k);
        s = &s + &fdivi(&t, k);
        k += 1;
    }
    s
}

fn complex_ei_taylor(zre: &Int, zim: &Int, prec: i64) -> (Int, Int) {
    let (mut sre, mut tre) = (zre.clone(), zre.clone());
    let (mut sim, mut tim) = (zim.clone(), zim.clone());
    let five = big(5);
    let mut k = 2;
    while &tre.abs() + &tim.abs() > five {
        let re = sh(&fdivi(&(&(&tre * zre) - &(&tim * zim)), k), prec);
        let im = sh(&fdivi(&(&(&tre * zim) + &(&tim * zre)), k), prec);
        (tre, tim) = (re, im);
        sre = &sre + &fdivi(&tre, k);
        sim = &sim + &fdivi(&tim, k);
        k += 1;
    }
    (sre, sim)
}

fn ei_asymptotic(x: &Int, prec: i64) -> Int {
    let one = unit(prec);
    let x = fdiv(&shl(&one, prec), x);
    let mut t = x.clone();
    let mut s = &one + &x;
    let mut k = 2;
    while !t.is_zero() {
        t = sh(&(&(&big(k) * &t) * &x), prec);
        s = &s + &t;
        k += 1;
    }
    s
}

/// `None` for `raise NoConvergence`.
fn complex_ei_asymptotic(zre: &Int, zim: &Int, prec: i64) -> Option<(Int, Int)> {
    let one = unit(prec);
    let m = sh(&(&(zim * zim) + &(zre * zre)), prec);
    // 1 / z
    let xre = fdiv(&shl(zre, prec), &m);
    let xim = fdiv(&shl(&-zim, prec), &m);
    let (mut tre, mut tim) = (xre.clone(), xim.clone());
    let mut sre = &one + &xre;
    let mut sim = xim.clone();
    let lim = big(1000);
    let mut k = 2;
    while &tre.abs() + &tim.abs() > lim {
        let kk = big(k);
        let re = sh(&(&(&(&tre * &xre) - &(&tim * &xim)) * &kk), prec);
        let im = sh(&(&(&(&tre * &xim) + &(&tim * &xre)) * &kk), prec);
        (tre, tim) = (re, im);
        sre = &sre + &tre;
        sim = &sim + &tim;
        k += 1;
        if k > prec {
            return None;
        }
    }
    Some((sre, sim))
}

/// `mpf_ei(x, prec, rnd, e1)`.
fn mpf_ei_(x: &Mpf, prec: i64, rnd: Rnd, e1: bool) -> MpfResult<Mpf> {
    let x = &if e1 { neg0(x) } else { x.clone() };
    if e1 && x.sign == 0 {
        if *x == FZERO {
            return Ok(FINF);
        }
        return Err(MpfError::ComplexResult("E1(x) for x < 0"));
    }
    let v = if !x.man.is_zero() {
        let xabs = mpf_abs(x, 0, RF);
        let xmag = x.mag();
        let mut wp = prec + 20;
        let mut can_use_asymp = xmag > wp;
        if !can_use_asymp {
            let xabsint = if x.exp >= 0 {
                shl(&x.man, x.e())
            } else {
                sh(&x.man, -x.e())
            };
            can_use_asymp = xabsint > big((wp as f64 * 0.693) as i64 + 10);
        }
        if can_use_asymp {
            let v = if xmag > wp {
                FONE
            } else {
                fixed(&ei_asymptotic(&to_fixed(x, wp), wp), wp)
            };
            let v = mpf_mul(&v, &mpf_exp(x, wp, RF), wp, RF);
            mpf_div(&v, x, prec, rnd)?
        } else {
            wp += 2 * small_int(&xabs)?;
            let u = to_fixed(x, wp);
            let v = &ei_taylor(&u, wp) + &euler_fixed(wp);
            let t1 = fixed(&v, wp);
            let t2 = mpf_log(&xabs, wp, RF)?;
            mpf_add(&t1, &t2, prec, rnd)
        }
    } else if *x == FZERO {
        FNINF
    } else if *x == FINF {
        FINF
    } else if *x == FNINF {
        FZERO
    } else {
        FNAN
    };
    Ok(if e1 { neg0(&v) } else { v })
}

/// `mpf_ei(x, prec, rnd)`.
pub fn mpf_ei(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    mpf_ei_(x, prec, rnd, false)
}

/// `mpf_e1(x, prec, rnd)`.
pub fn mpf_e1(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    mpf_ei_(x, prec, rnd, true)
}

/// `mpc_ei(z, prec, rnd, e1)`.
fn mpc_ei_(z: &Mpc, prec: i64, rnd: Rnd, e1: bool) -> MpfResult<Mpc> {
    let z = &if e1 { mpc_neg(z, 0, RF) } else { z.clone() };
    let (a, b) = z;
    if *b == FZERO {
        if e1 {
            let x = neg0(&mpf_ei(a, prec, rnd)?);
            let y = if a.sign == 0 {
                neg0(&mpf_pi(prec, rnd))
            } else {
                FZERO
            };
            return Ok((x, y));
        }
        return Ok(fzc(mpf_ei(a, prec, rnd)?));
    }
    if *a != FZERO && (a.man.is_zero() || b.man.is_zero()) {
        return Ok((FNAN, FNAN));
    }
    let mut wp = prec + 40;
    let zmag = a.mag().max(b.mag());
    let mut can_use_asymp = zmag > wp;
    if !can_use_asymp {
        let zabsint = &to_int(a, None)?.abs() + &to_int(b, None)?.abs();
        can_use_asymp = zabsint > big((wp as f64 * 0.693) as i64 + 20);
    }
    if can_use_asymp {
        let v = if zmag > wp {
            Some((FONE, FZERO))
        } else {
            complex_ei_asymptotic(&to_fixed(a, wp), &to_fixed(b, wp), wp)
                .map(|(re, im)| (fixed(&re, wp), fixed(&im, wp)))
        };
        // (NoConvergence: go on with the Taylor series)
        if let Some(v) = v {
            let v = mpc_mul(&v, &mpc_exp(z, wp, RF), wp, RF);
            let v = mpc_div(&v, z, wp, RF)?;
            if e1 {
                return Ok(mpc_neg(&v, prec, rnd));
            }
            let (x, y) = v;
            let pi = mpf_pi(wp, RF);
            let y = if b.sign == 1 {
                mpf_sub(&y, &pi, prec, rnd)
            } else {
                mpf_add(&y, &pi, prec, rnd)
            };
            return Ok((mpf_pos(&x, prec, rnd), y));
        }
    }
    wp += 2 * small_int(&mpc_abs(z, 5, RF))?;
    let (vre, vim) = complex_ei_taylor(&to_fixed(a, wp), &to_fixed(b, wp), wp);
    let vre = &vre + &euler_fixed(wp);
    let v = (fixed(&vre, wp), fixed(&vim, wp));
    let u = if e1 {
        mpc_log(&mpc_neg(z, 0, RF), wp, RF)
    } else {
        mpc_log(z, wp, RF)
    };
    let v = mpc_add(&v, &u, prec, rnd);
    Ok(if e1 { mpc_neg(&v, 0, RF) } else { v })
}

/// `mpc_ei(z, prec, rnd)`.
pub fn mpc_ei(z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    mpc_ei_(z, prec, rnd, false)
}

/// `mpc_e1(z, prec, rnd)`.
pub fn mpc_e1(z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    mpc_ei_(z, prec, rnd, true)
}

/// `mpf_expint(n, x, prec, rnd, gamma)`: `E_n(x)`, or the upper incomplete
/// gamma function `Gamma(n, x)` for an integer `n`, as a real part and
/// (`None` for a real value) an imaginary part.
pub fn mpf_expint(
    n: i64,
    x: &Mpf,
    prec: i64,
    rnd: Rnd,
    gamma: bool,
) -> MpfResult<(Mpf, Option<Mpf>)> {
    if x.man.is_zero() {
        if gamma {
            if *x == FZERO {
                // Actually gamma function pole
                if n <= 0 {
                    return Ok((FINF, None));
                }
                return Ok((mpf_gamma_int(n, prec, rnd)?, None));
            }
        } else if *x == FZERO {
            if n > 1 {
                let v = from_rational(&Int::ONE, &big(n - 1), prec, rnd)?;
                return Ok((v, None));
            }
            return Ok((FINF, None));
        }
        if *x == FINF {
            return Ok((FZERO, None));
        }
        // TODO: could return finite imaginary value at -inf
        return Ok((FNAN, Some(FNAN)));
    }
    let n_orig = n;
    let n = if gamma { 1 - n } else { n };
    let wp = prec + 20;
    let xmag = x.mag();
    // Beware of near-poles
    if xmag < -10 {
        return Err(MpfError::NotImplemented);
    }
    let nmag = bitcount(&big(n.abs()));
    let have_imag = n > 0 && x.sign == 1;
    let negx = neg0(x);
    let re;
    // Skip series if direct convergence
    if n == 0 || 2 * nmag - xmag < -wp {
        let v = mpf_exp(&negx, wp, RF);
        re = if gamma {
            mpf_mul(&v, &mpf_pow_int(x, &big(n_orig - 1), wp, RF)?, prec, rnd)
        } else {
            mpf_div(&v, x, prec, rnd)?
        };
    } else {
        // Finite number of terms, or...
        let mut can_use_asymptotic_series = -3 * wp < n && n <= 0;
        // ...large enough?
        if !can_use_asymptotic_series {
            let xi = to_int(x, None)?.abs();
            let m = (&xi - n).max(Int::ONE).min(big(2 * wp));
            let m = m.as_i64().expect("at most 2*wp");
            let siz = -n * nmag + (m + n) * bitcount(&big((m + n).abs()))
                - m * xmag
                - (144 * m).div_euclid(100);
            can_use_asymptotic_series = siz < -wp - 10;
        }
        if can_use_asymptotic_series {
            let r = fdiv(&-&unit(wp + wp), &to_fixed(x, wp));
            let mut m = n;
            let mut t = &r * &big(m);
            let mut s = unit(wp);
            while m != 0 && !t.is_zero() {
                s = &s + &t;
                m += 1;
                t = sh(&(&(&big(m) * &r) * &t), wp);
            }
            let v = mpf_exp(&negx, wp, RF);
            let v = if gamma {
                // ~ exp(-x) * x^(n-1) * (1 + ...)
                mpf_mul(&v, &mpf_pow_int(x, &big(n_orig - 1), wp, RF)?, wp, RF)
            } else {
                // ~ exp(-x)/x * (1 + ...)
                mpf_div(&v, x, wp, RF)?
            };
            re = mpf_mul(&v, &fixed(&s, wp), prec, rnd);
        } else if n == 1 {
            re = neg0(&mpf_ei(&negx, prec, rnd)?);
        } else if n > 0 && n < 3 * wp {
            let mut t1 = neg0(&mpf_ei(&negx, wp, RF)?);
            if gamma {
                if n_orig & 1 == 1 {
                    t1 = neg0(&t1);
                }
            } else {
                t1 = mpf_mul(&t1, &mpf_pow_int(&negx, &big(n - 1), wp, RF)?, wp, RF);
            }
            let r = to_fixed(x, wp);
            let mut t = r.clone();
            let mut facs = vec![Int::ONE; (n - 1) as usize];
            for k in 1..(n - 1) as usize {
                facs[k] = &facs[k - 1] * &big(k as i64);
            }
            facs.reverse();
            let mut s = shl(&facs[0], wp);
            for (k, f) in facs.iter().enumerate().skip(1) {
                let d = f * &t;
                s = if k & 1 == 1 { &s - &d } else { &s + &d };
                t = mul_sh(&t, &r, wp);
            }
            let mut t2 = from_man_exp(&s, -wp, wp, RF);
            t2 = mul0(&t2, &mpf_exp(&negx, wp, RF));
            if gamma {
                t2 = mpf_mul(&t2, &mpf_pow_int(x, &big(n_orig), wp, RF)?, wp, RF);
            }
            let r = mpf_add(&t1, &t2, 0, RF);
            let f = from_int(&ifac((n - 1) as u64), 0, RF);
            re = mpf_div(&r, &f, prec, rnd)?;
        } else {
            return Err(MpfError::NotImplemented);
        }
    }
    if !have_imag {
        return Ok((re, None));
    }
    let m = from_int(&-ifac((n - 1) as u64), 0, RF);
    let pi = mpf_pi(wp, RF);
    let im = if gamma {
        let im = mpf_div(&pi, &m, prec, rnd)?;
        if n_orig & 1 == 1 { neg0(&im) } else { im }
    } else {
        let p = mpf_pow_int(&negx, &big(n_orig - 1), wp, RF)?;
        mpf_div(&mpf_mul(&pi, &p, wp, RF), &m, prec, rnd)?
    };
    Ok((re, Some(im)))
}

// ---------------------------------------------------------------------
// Ci and Si

/// `mpf_ci_si_taylor(x, wp, which)`: the series of Ci(x) - (euler+log(x))
/// (`which` 0) or Si(x) (1).
fn mpf_ci_si_taylor(x: &Mpf, wp: i64, which: u8) -> Mpf {
    let x = to_fixed(x, wp);
    let x2 = sh(&-(&x * &x), wp);
    let (mut s, mut t, mut k) = if which == 0 {
        (Int::ZERO, unit(wp), 2)
    } else {
        (x.clone(), x, 3)
    };
    while !t.is_zero() {
        t = sh(&fdivi(&(&t * &x2), k * (k - 1)), wp);
        s = &s + &fdivi(&t, k);
        k += 2;
    }
    fixed(&s, wp)
}

fn mpc_ci_si_taylor(re: &Mpf, im: &Mpf, wp: i64, which: u8) -> MpfResult<Mpc> {
    // The following code is only designed for small arguments,
    // and not too small arguments (for relative accuracy)
    if re.man.is_zero() && im.man.is_zero() {
        return Err(MpfError::UnboundLocal("mag")); // (oo*I)
    }
    let mut mag = if !re.man.is_zero() {
        re.mag()
    } else {
        im.mag()
    };
    if !im.man.is_zero() {
        mag = mag.max(im.mag());
    }
    if mag > 2 || mag < -wp {
        return Err(MpfError::NotImplemented);
    }
    let wp = wp + 2 - mag;
    let zre = to_fixed(re, wp);
    let zim = to_fixed(im, wp);
    let z2re = sh(&(&(&zim * &zim) - &(&zre * &zre)), wp);
    let z2im = sh(&(&(&big(-2) * &zre) * &zim), wp);
    let (mut sre, mut sim, mut tre, mut tim, mut k) = if which == 0 {
        (Int::ZERO, Int::ZERO, unit(wp), Int::ZERO, 2)
    } else {
        (zre.clone(), zim.clone(), zre, zim, 3)
    };
    let two = big(2);
    while tre.abs().max(tim.abs()) > two {
        let f = k * (k - 1);
        let r = sh(&fdivi(&(&(&tre * &z2re) - &(&tim * &z2im)), f), wp);
        let i = sh(&fdivi(&(&(&tre * &z2im) + &(&tim * &z2re)), f), wp);
        (tre, tim) = (r, i);
        sre = &sre + &fdivi(&tre, k);
        sim = &sim + &fdivi(&tim, k);
        k += 2;
    }
    Ok((fixed(&sre, wp), fixed(&sim, wp)))
}

/// `mpf_ci_si(x, prec, rnd, which)`: `which` 0 computes Ci, 1 Si (the
/// other one is `None`).
fn mpf_ci_si(x: &Mpf, prec: i64, rnd: Rnd, which: u8) -> MpfResult<Mpf> {
    let ci = which == 0;
    let mut wp = prec + 20;
    let sign = x.sign == 1;
    let half_pi = |p: i64, r: Rnd| mpf_shift(&mpf_pi(p, r), -1);
    if x.man.is_zero() {
        if *x == FZERO {
            return Ok(if ci { FNINF } else { FZERO });
        }
        if *x == FNAN {
            return Ok(x.clone());
        }
        return Ok(if ci {
            FZERO
        } else if *x == FINF {
            half_pi(prec, rnd)
        } else {
            neg0(&half_pi(prec, rnd.negative()))
        });
    }
    // For small x: Ci(x) ~ euler + log(x), Si(x) ~ x
    let mag = x.mag();
    if mag < -wp {
        if !ci {
            return Ok(mpf_perturb(x, 1 - x.sign, prec, rnd));
        }
        let y = mpf_euler(wp, RF);
        let xabs = mpf_abs(x, 0, RF);
        return Ok(mpf_add(&y, &mpf_log(&xabs, wp, RF)?, prec, rnd));
    }
    // For huge x: Ci(x) ~ sin(x)/x, Si(x) ~ pi/2
    if mag > wp {
        if !ci {
            return Ok(if sign {
                mpf_shift(&neg0(&mpf_pi(prec, rnd.negative())), -1)
            } else {
                half_pi(prec, rnd)
            });
        }
        return mpf_div(&mpf_sin(x, wp, RF), x, prec, rnd);
    }
    wp += mag.abs();
    // Use an asymptotic series? The smallest value of n!/x^n
    // occurs for n ~ x, where the magnitude is ~ exp(-x).
    let asymptotic = (mag - 1) as f64 > (wp as f64).ln() / 2f64.ln();
    // Case 1: convergent series near 0
    if !asymptotic {
        if !ci {
            return Ok(mpf_pos(&mpf_ci_si_taylor(x, wp, 1), prec, rnd));
        }
        let c = mpf_ci_si_taylor(x, wp, 0);
        let c = mpf_add(&c, &mpf_euler(wp, RF), wp, RF);
        let l = mpf_log(&mpf_abs(x, 0, RF), wp, RF)?;
        return Ok(mpf_add(&c, &l, prec, rnd));
    }
    let x = &mpf_abs(x, 0, RF);
    // Case 2: asymptotic series for x >> 1
    let xf = to_fixed(x, wp);
    let xr = fdiv(&unit(2 * wp), &xf);
    let mut s1 = unit(wp);
    let mut s2 = xr.clone();
    let mut t = xr.clone();
    let mut k = 2;
    while !t.is_zero() {
        t = -t;
        t = sh(&(&(&t * &xr) * &big(k)), wp);
        k += 1;
        s1 = &s1 + &t;
        t = sh(&(&(&t * &xr) * &big(k)), wp);
        k += 1;
        s2 = &s2 + &t;
    }
    let s1 = mpf_div(&fixed(&s1, wp), x, wp, RF)?;
    let s2 = mpf_div(&fixed(&s2, wp), x, wp, RF)?;
    let (cos, sin) = mpf_cos_sin(x, wp, RF);
    // Ci(x) = sin(x)*s1-cos(x)*s2
    // Si(x) = pi/2-cos(x)*s1-sin(x)*s2
    if !ci {
        let si = mpf_add(&mul0(&cos, &s1), &mul0(&sin, &s2), wp, RF);
        let mut si = mpf_sub(&half_pi(wp, RF), &si, wp, RF);
        if sign {
            si = neg0(&si);
        }
        return Ok(mpf_pos(&si, prec, rnd));
    }
    Ok(mpf_sub(&mul0(&sin, &s1), &mul0(&cos, &s2), prec, rnd))
}

/// `mpf_ci(x, prec, rnd)`.
pub fn mpf_ci(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    if mpf_sign(x) < 0 {
        return Err(MpfError::ComplexResult(""));
    }
    mpf_ci_si(x, prec, rnd, 0)
}

/// `mpf_si(x, prec, rnd)`.
pub fn mpf_si(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    mpf_ci_si(x, prec, rnd, 1)
}

/// `mpc_ci(z, prec, rnd)`.
pub fn mpc_ci(z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    let (re, im) = z;
    if *im == FZERO {
        let ci = mpf_ci_si(re, prec, rnd, 0)?;
        if mpf_sign(re) < 0 {
            return Ok((ci, mpf_pi(prec, rnd)));
        }
        return Ok(fzc(ci));
    }
    let wp = prec + 20;
    let (cre, cim) = mpc_ci_si_taylor(re, im, wp, 0)?;
    let cre = mpf_add(&cre, &mpf_euler(wp, RF), wp, RF);
    Ok(mpc_add(&(cre, cim), &mpc_log(z, wp, RF), prec, rnd))
}

/// `mpc_si(z, prec, rnd)`.
pub fn mpc_si(z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    let (re, im) = z;
    if *im == FZERO {
        return Ok(fzc(mpf_ci_si(re, prec, rnd, 1)?));
    }
    let z = mpc_ci_si_taylor(re, im, prec + 20, 1)?;
    Ok(mpc_pos(&z, prec, rnd))
}

// ---------------------------------------------------------------------
// Bessel J of integer order

/// `mpf_besseljn(n, x, prec, rnd)`.
pub fn mpf_besseljn(n: i64, x: &Mpf, prec: i64, rnd: Rnd) -> Mpf {
    let prec = prec + 50;
    let negate = n < 0 && n & 1 == 1;
    let mag = x.mag();
    let n = n.abs();
    let mut wp = prec + 20 + n * bitcount(&big(n));
    if mag < 0 {
        wp -= n * mag;
    }
    let x = to_fixed(x, wp);
    let x2 = mul_sh(&x, &x, wp);
    let mut s = if n == 0 {
        unit(wp)
    } else {
        sh(&fdiv(&x.pow(n as u64), &ifac(n as u64)), (n - 1) * wp + n)
    };
    let mut t = s.clone();
    let mut k = 1;
    while !t.is_zero() {
        t = sh(&fdivi(&(&t * &x2), -4 * k * (k + n)), wp);
        s = &s + &t;
        k += 1;
    }
    if negate {
        s = -s;
    }
    from_man_exp(&s, -wp, prec, rnd)
}

/// `mpc_besseljn(n, z, prec, rnd)`.
pub fn mpc_besseljn(n: i64, z: &Mpc, prec: i64, rnd: Rnd) -> Mpc {
    let negate = n < 0 && n & 1 == 1;
    let n = n.abs();
    let origprec = prec;
    let mag = z.0.mag().max(z.1.mag());
    let mut prec = prec + 20 + n * bitcount(&big(n)) + mag.abs();
    if mag < 0 {
        prec -= n * mag;
    }
    let zre = to_fixed(&z.0, prec);
    let zim = to_fixed(&z.1, prec);
    let z2re = sh(&(&(&zre * &zre) - &(&zim * &zim)), prec);
    let z2im = sh(&(&zre * &zim), prec - 1);
    let (mut sre, mut sim) = if n == 0 {
        (unit(prec), Int::ZERO)
    } else {
        let (re, im) = complex_int_pow(&zre, &zim, &big(n));
        let f = ifac(n as u64);
        let k = (n - 1) * prec + n;
        (sh(&fdiv(&re, &f), k), sh(&fdiv(&im, &f), k))
    };
    let (mut tre, mut tim) = (sre.clone(), sim.clone());
    let three = big(3);
    let mut k = 1;
    while &tre.abs() + &tim.abs() > three {
        let p = -4 * k * (k + n);
        let re = &(&tre * &z2re) - &(&tim * &z2im);
        let im = &(&tim * &z2re) + &(&tre * &z2im);
        tre = sh(&fdivi(&re, p), prec);
        tim = sh(&fdivi(&im, p), prec);
        sre = &sre + &tre;
        sim = &sim + &tim;
        k += 1;
    }
    if negate {
        sre = -sre;
        sim = -sim;
    }
    (
        from_man_exp(&sre, -prec, origprec, rnd),
        from_man_exp(&sim, -prec, origprec, rnd),
    )
}

// ---------------------------------------------------------------------
// complete elliptic integrals

/// `mpf_ellipk(x, prec, rnd)`.
pub fn mpf_ellipk(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    if x.man.is_zero() {
        if *x == FZERO {
            return Ok(mpf_shift(&mpf_pi(prec, rnd), -1));
        }
        if *x == FNINF {
            return Ok(FZERO);
        }
        if *x == FNAN {
            return Ok(x.clone());
        }
    }
    if *x == FONE {
        return Ok(FINF);
    }
    // TODO: for |x| << 1/2, one could use fall back to
    // pi/2 * hyp2f1_rat((1,2),(1,2),(1,1), x)
    let wp = prec + 15;
    // Use K(x) = pi/2/agm(1,a) where a = sqrt(1-x)
    // The sqrt raises ComplexResult if x > 0
    let a = mpf_sqrt(&mpf_sub(&FONE, x, wp, RF), wp, RF)?;
    let v = mpf_agm1(&a, wp, RF)?;
    let r = mpf_div(&mpf_pi(wp, RF), &v, prec, rnd)?;
    Ok(mpf_shift(&r, -1))
}

/// `mpc_ellipk(z, prec, rnd)`.
pub fn mpc_ellipk(z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    let (re, im) = z;
    if *im == FZERO {
        if *re == FINF {
            return Ok((FZERO, FZERO));
        }
        if mpf_le(re, &FONE) {
            return Ok(fzc(mpf_ellipk(re, prec, rnd)?));
        }
    }
    let wp = prec + 15;
    let a = mpc_sqrt(&mpc_sub(&(FONE, FZERO), z, wp, RF), wp, RF);
    let v = mpc_agm1(&a, wp, RF)?;
    let r = mpc_mpf_div(&mpf_pi(wp, RF), &v, prec, rnd)?;
    Ok(mpc_shift(&r, -1))
}

/// `mpf_ellipe(x, prec, rnd)`.
pub fn mpf_ellipe(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    if x.man.is_zero() {
        if *x == FZERO {
            return Ok(mpf_shift(&mpf_pi(prec, rnd), -1));
        }
        if *x == FNINF {
            return Ok(FINF);
        }
        if *x == FNAN {
            return Ok(x.clone());
        }
        return Err(MpfError::ComplexResult(""));
    }
    if *x == FONE {
        return Ok(FONE);
    }
    let wp = prec + 20;
    let mag = x.mag();
    if mag < -wp {
        return Ok(mpf_shift(&mpf_pi(prec, rnd), -1));
    }
    // Compute a finite difference for K'
    let p = mag.max(0) - wp;
    let h = mpf_shift(&FONE, p);
    let k = mpf_ellipk(x, 2 * wp, RF)?;
    let kh = mpf_ellipk(&mpf_sub(x, &h, 0, RF), 2 * wp, RF)?;
    let kdiff = mpf_shift(&mpf_sub(&k, &kh, 0, RF), -p);
    let t = mpf_sub(&FONE, x, 0, RF);
    let b = mpf_mul(&kdiff, &mpf_shift(x, 1), wp, RF);
    Ok(mpf_mul(&t, &mpf_add(&k, &b, 0, RF), prec, rnd))
}

/// `mpc_ellipe(z, prec, rnd)`.
pub fn mpc_ellipe(z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    let (re, im) = z;
    if *im == FZERO {
        if *re == FINF {
            return Ok((FZERO, FINF));
        }
        if mpf_le(re, &FONE) {
            return Ok(fzc(mpf_ellipe(re, prec, rnd)?));
        }
    }
    let wp = prec + 15;
    let mag = mpc_abs(z, 1, RF);
    let p = mag.mag().max(0) - wp;
    let h = mpf_shift(&FONE, p);
    let k = mpc_ellipk(z, 2 * wp, RF)?;
    let kh = mpc_ellipk(&mpc_add_mpf(z, &h, 2 * wp, RF), 2 * wp, RF)?;
    let kdiff = mpc_shift(&mpc_sub(&kh, &k, wp, RF), -p);
    let t = mpc_sub(&(FONE, FZERO), z, wp, RF);
    let b = mpc_mul(&kdiff, &mpc_shift(z, 1), wp, RF);
    Ok(mpc_mul(&t, &mpc_add(&k, &b, wp, RF), prec, rnd))
}

/// `ctx._gamma_upper_int(n, z)` and `ctx._expint_int(n, z)` for a real `z`.
pub(crate) fn expint_value(n: i64, x: &Mpf, gamma: bool) -> CtxResult<crate::ctx::Value> {
    let (prec, rnd) = crate::ctx::prec_rounding();
    let (re, im) = mpf_expint(n, x, prec, rnd, gamma).map_err(CtxError::Mpf)?;
    Ok(match im {
        None => crate::ctx::Value::Mpf(re),
        Some(im) => crate::ctx::Value::Mpc((re, im)),
    })
}
