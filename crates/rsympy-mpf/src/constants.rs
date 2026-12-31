//! Port of the mathematical constants in `mpmath.libmp.libelefun`: pi
//! (Chudnovsky), e, ln 2, ln 10, the golden ratio, the degree, sqrt(pi)
//! and ln(sqrt(2*pi)); and of Euler's and Catalan's constants from
//! `mpmath.libmp.gammazeta`.
//!
//! mpmath memoizes each constant's fixed-point value at the highest
//! precision asked for so far (`constant_memo`) and serves lower precisions
//! by shifting that value. That makes the last bits depend on history, so
//! the memo is reproduced here: one per thread, as mpmath has one per
//! process.

use std::cell::RefCell;

use rsympy_num::Int;

use crate::elefun::mpf_log;
use crate::intmath::{bitcount, isqrt_fast, sqrt_fixed};
use crate::mpf::{Mpf, ROUND_FAST, Rnd, mpf_shift, normalize, to_fixed};

#[derive(Clone, Copy)]
enum Constant {
    Pi,
    E,
    Ln2,
    Ln10,
    Phi,
    SqrtPi,
    LnSqrt2Pi,
    Euler,
    Catalan,
}

const NCONST: usize = 9;

type Memo = RefCell<[Option<(i64, Int)>; NCONST]>;

thread_local! {
    static MEMO: Memo = const { RefCell::new([const { None }; NCONST]) };
}

/// `constant_memo(f)(prec)`.
fn memoized(c: Constant, prec: i64, f: fn(i64) -> Int) -> Int {
    let idx = c as usize;
    if let Some(v) = MEMO.with(|m| {
        m.borrow()[idx]
            .as_ref()
            .filter(|(mp, _)| prec <= *mp)
            .map(|(mp, val)| val >> (mp - prec) as u64)
    }) {
        return v;
    }
    let newprec = (prec as f64 * 1.05 + 10.0) as i64;
    let val = f(newprec);
    let out = &val >> (newprec - prec) as u64;
    MEMO.with(|m| m.borrow_mut()[idx] = Some((newprec, val)));
    out
}

/// Forgets every memoized constant, as a fresh Python process would have,
/// together with the libelefun caches that can change later results
/// (`atan_taylor_cache`, whose filling moves the pi memo, and
/// `log_int_cache`) and those of `gammazeta`.
pub fn clear_constant_cache() {
    MEMO.with(|m| *m.borrow_mut() = [const { None }; NCONST]);
    crate::elefun::clear_history_caches();
    crate::gammazeta::clear_history_caches();
}

fn bsp_acot(q: &Int, a: i64, b: i64, hyperbolic: bool) -> (Int, Int, Int) {
    if b - a == 1 {
        let a1 = Int::from(2 * a + 3);
        let p = if hyperbolic || a & 1 == 1 {
            Int::ONE
        } else {
            Int::NEG_ONE
        };
        return (p, &a1 * &(q * q), a1);
    }
    let m = (a + b).div_euclid(2);
    let (p1, q1, r1) = bsp_acot(q, a, m, hyperbolic);
    let (p2, q2, r2) = bsp_acot(q, m, b, hyperbolic);
    (&(&q2 * &p1) + &(&r1 * &p2), &q1 * &q2, &r1 * &r2)
}

/// `acot_fixed(a, prec, hyperbolic)`.
fn acot_fixed(a: i64, prec: i64, hyperbolic: bool) -> Int {
    let n = (0.35 * prec as f64 / (a as f64).ln() + 20.0) as i64;
    let a_int = Int::from(a);
    let (p, q, _r) = bsp_acot(&a_int, 0, n, hyperbolic);
    (&(&p + &q) << prec as u64)
        .floor_div(&(&q * &a_int))
        .expect("q > 0")
}

/// `machin(coefs, prec, hyperbolic)`.
fn machin(coefs: &[(i64, i64)], prec: i64, hyperbolic: bool) -> Int {
    let extraprec = 10;
    let mut s = Int::ZERO;
    for &(a, b) in coefs {
        s = &s + &(&Int::from(a) * &acot_fixed(b, prec + extraprec, hyperbolic));
    }
    &s >> extraprec as u64
}

fn ln2_raw(prec: i64) -> Int {
    machin(&[(18, 26), (-2, 4801), (8, 8749)], prec, true)
}

fn ln10_raw(prec: i64) -> Int {
    machin(&[(46, 31), (34, 49), (20, 161)], prec, true)
}

/// `ln2_fixed(prec)`: floor(ln(2) * 2**prec), memoized.
pub fn ln2_fixed(prec: i64) -> Int {
    memoized(Constant::Ln2, prec, ln2_raw)
}

/// `ln10_fixed(prec)`.
pub fn ln10_fixed(prec: i64) -> Int {
    memoized(Constant::Ln10, prec, ln10_raw)
}

const CHUD_A: i64 = 13_591_409;
const CHUD_B: i64 = 545_140_134;
const CHUD_C: i64 = 640_320;
const CHUD_D: i64 = 12;

fn bs_chudnovsky(a: i64, b: i64) -> (Int, Int, Int) {
    if b - a == 1 {
        let bi = Int::from(b);
        let g = &(&Int::from(6 * b - 5) * &Int::from(2 * b - 1)) * &Int::from(6 * b - 1);
        let p = (&bi.pow(3) * &Int::from(CHUD_C).pow(3))
            .floor_div(&Int::from(24))
            .expect("24 > 0");
        let mut q = &g * &(&Int::from(CHUD_A) + &(&Int::from(CHUD_B) * &bi));
        if b & 1 == 1 {
            q = -q;
        }
        return (g, p, q);
    }
    let mid = (a + b).div_euclid(2);
    let (g1, p1, q1) = bs_chudnovsky(a, mid);
    let (g2, p2, q2) = bs_chudnovsky(mid, b);
    let p = &p1 * &p2;
    let g = &g1 * &g2;
    let q = &(&q1 * &p2) + &(&q2 * &g1);
    (g, p, q)
}

// mpmath's own truncated log2(10), not `LOG2_10`: it decides the term count.
#[allow(clippy::approx_constant)]
pub(crate) fn pi_raw(prec: i64) -> Int {
    let n = (prec as f64 / 3.321_928_094_8 / 14.181_647_462 + 2.0) as i64;
    let (_g, p, q) = bs_chudnovsky(0, n);
    let c = Int::from(CHUD_C);
    let sqrt_c = isqrt_fast(&(&c << (2 * prec) as u64));
    let num = &(&p * &c) * &sqrt_c;
    let den = &(&q + &(&Int::from(CHUD_A) * &p)) * &Int::from(CHUD_D);
    num.floor_div(&den).expect("den != 0")
}

/// `pi_fixed(prec)`: floor(pi * 2**prec), memoized.
pub fn pi_fixed(prec: i64) -> Int {
    memoized(Constant::Pi, prec, pi_raw)
}

/// Leaves the memo of pi as `pi_fixed(prec)` does.
pub(crate) fn pi_ready(prec: i64) {
    let known = |m: &Memo| {
        m.borrow()[Constant::Pi as usize]
            .as_ref()
            .map(|(mp, _)| *mp)
    };
    if MEMO.with(known).is_none_or(|mp| prec > mp) {
        pi_fixed(prec);
    }
}

/// `degree_fixed(prec)`: pi/180 (not memoized itself).
pub fn degree_fixed(prec: i64) -> Int {
    pi_fixed(prec).floor_div(&Int::from(180)).expect("180 > 0")
}

fn bspe(a: i64, b: i64) -> (Int, Int) {
    if b - a == 1 {
        return (Int::ONE, Int::from(b));
    }
    let m = (a + b).div_euclid(2);
    let (p1, q1) = bspe(a, m);
    let (p2, q2) = bspe(m, b);
    (&(&p1 * &q2) + &p2, &q1 * &q2)
}

fn e_raw(prec: i64) -> Int {
    let n = (1.1 * prec as f64 / (prec as f64).ln() + 20.0) as i64;
    let (p, q) = bspe(0, n);
    (&(&p + &q) << prec as u64).floor_div(&q).expect("q > 0")
}

/// `e_fixed(prec)`.
pub fn e_fixed(prec: i64) -> Int {
    memoized(Constant::E, prec, e_raw)
}

fn phi_raw(prec: i64) -> Int {
    let prec = prec + 10;
    let a = &isqrt_fast(&(&Int::from(5) << (2 * prec) as u64)) + &(&Int::ONE << prec as u64);
    &a >> 11
}

/// `phi_fixed(prec)`.
pub fn phi_fixed(prec: i64) -> Int {
    memoized(Constant::Phi, prec, phi_raw)
}

/// `def_mpf_constant(fixed)(prec, rnd)`.
fn mpf_constant(fixed: fn(i64) -> Int, prec: i64, rnd: Rnd) -> Mpf {
    let wp = prec + 20;
    let mut v = fixed(wp);
    if matches!(rnd, Rnd::Up | Rnd::Ceiling) {
        v = &v + 1;
    }
    let bc = bitcount(&v);
    normalize(0, v, -wp, bc, prec, rnd)
}

pub fn mpf_pi(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(pi_fixed, prec, rnd)
}

pub fn mpf_e(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(e_fixed, prec, rnd)
}

pub fn mpf_ln2(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(ln2_fixed, prec, rnd)
}

pub fn mpf_ln10(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(ln10_fixed, prec, rnd)
}

pub fn mpf_phi(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(phi_fixed, prec, rnd)
}

fn euler_raw(prec: i64) -> Int {
    let extra = 30;
    let prec = prec + extra;
    // choose p such that exp(-4*(2**p)) < 2**-n
    let ln2 = std::f64::consts::LN_2;
    let p = ((prec as f64 / 4.0 * ln2).ln() / ln2) as i64 + 1;
    let n2 = &Int::ONE << (2 * p) as u64;
    let mut a = &Int::from(-p) * &ln2_fixed(prec);
    let mut b = &Int::ONE << prec as u64;
    let (mut u, mut v) = (a.clone(), b.clone());
    let div = |x: &Int, y: &Int| x.floor_div(y).expect("k > 0");
    let limit = Int::from(100);
    let mut k = Int::ONE;
    loop {
        b = div(&(&b * &n2), &(&k * &k));
        a = div(&(&div(&(&a * &n2), &k) + &b), &k);
        u = &u + &a;
        v = &v + &b;
        if a.abs() < limit && b.abs() < limit {
            break;
        }
        k = &k + 1;
    }
    div(&(&u << (prec - extra) as u64), &v)
}

/// `euler_fixed(prec)`: the Euler-Mascheroni constant.
pub fn euler_fixed(prec: i64) -> Int {
    memoized(Constant::Euler, prec, euler_raw)
}

fn catalan_raw(prec: i64) -> Int {
    let prec = prec + 20;
    let mut a = &Int::ONE << prec as u64;
    let (mut s, mut n) = (Int::ZERO, 1i64);
    loop {
        let odd = Int::from(2 * n - 1);
        let n3 = Int::from(n).pow(3);
        a = &(&a * &(&Int::from(32) * &n3)) * &odd;
        let d = Int::from(3 - 16 * n + 16 * n * n);
        a = a.floor_div(&(&d * &d)).expect("d > 0");
        let mut num = &a * &Int::from(40 * n * n - 24 * n + 3);
        if n % 2 == 0 {
            num = -num;
        }
        let t = num.floor_div(&(&n3 * &odd)).expect("n > 0");
        s = &s + &t;
        n += 1;
        if t.is_zero() {
            break;
        }
    }
    &s >> (20 + 6)
}

/// `catalan_fixed(prec)`: Catalan's constant.
pub fn catalan_fixed(prec: i64) -> Int {
    memoized(Constant::Catalan, prec, catalan_raw)
}

pub fn mpf_euler(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(euler_fixed, prec, rnd)
}

pub fn mpf_catalan(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(catalan_fixed, prec, rnd)
}

pub fn mpf_degree(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(degree_fixed, prec, rnd)
}

fn ln_sqrt2pi_raw(prec: i64) -> Int {
    let wp = prec + 10;
    // ln(sqrt(2*pi)) = ln(2*pi)/2
    let two_pi = mpf_shift(&mpf_pi(wp, ROUND_FAST), 1);
    let l = mpf_log(&two_pi, wp, ROUND_FAST).expect("2*pi > 0");
    to_fixed(&l, prec - 1)
}

/// `ln_sqrt2pi_fixed(prec)`.
pub fn ln_sqrt2pi_fixed(prec: i64) -> Int {
    memoized(Constant::LnSqrt2Pi, prec, ln_sqrt2pi_raw)
}

fn sqrtpi_raw(prec: i64) -> Int {
    sqrt_fixed(&pi_fixed(prec), prec)
}

/// `sqrtpi_fixed(prec)`.
pub fn sqrtpi_fixed(prec: i64) -> Int {
    memoized(Constant::SqrtPi, prec, sqrtpi_raw)
}

pub fn mpf_sqrtpi(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(sqrtpi_fixed, prec, rnd)
}

pub fn mpf_ln_sqrt2pi(prec: i64, rnd: Rnd) -> Mpf {
    mpf_constant(ln_sqrt2pi_fixed, prec, rnd)
}
