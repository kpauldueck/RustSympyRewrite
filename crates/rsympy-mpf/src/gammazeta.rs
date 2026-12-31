//! Port of the gamma-function part of `mpmath.libmp.gammazeta`: Bernoulli
//! numbers, `gamma` (with `factorial`, `rgamma` and `loggamma`), harmonic
//! numbers, the polygamma functions and `zeta(s)`, operation for operation.
//!
//! mpmath's caches of Bernoulli numbers, zeta values and Taylor
//! coefficients can change the last guard bits of later results, so
//! `clear_constant_cache` clears them with the constant memos.

use rsympy_num::HashMap;
use rsympy_num::limbs::sum_mul_shr;
use std::cell::RefCell;
use std::collections::BTreeMap;

use rsympy_num::Int;

use crate::constants::*;
use crate::elefun::*;
use crate::intmath::{bitcount, ifac, isqrt_fast, lshift, rshift};
use crate::mpc::*;
use crate::mpf::*;

/// `round_fast`, the default rounding of libmp.
const D: Rnd = ROUND_FAST;

const MAX_BERNOULLI_CACHE: i64 = 3000;
const MAX_GAMMA_TAYLOR_PREC: i64 = 5000;
const GAMMA_STIRLING_BETA: f64 = 0.2;
const SMALL_FACTORIAL_CACHE_SIZE: i64 = 150;

/// `bernoulli_cache[wp]`: the numbers so far and `[m, bin, bin1]`.
type BernoulliCache = (HashMap<i64, Mpf>, (i64, Int, Int));

#[derive(Default)]
struct Caches {
    bernoulli: HashMap<i64, BernoulliCache>,
    zeta_int: HashMap<i64, (i64, Mpf)>,
    /// `gamma_taylor_cache`, with its insertion order.
    taylor: Vec<(i64, Vec<Int>)>,
}

thread_local! {
    static CACHES: RefCell<Caches> = RefCell::new(Caches::default());
    /// `gamma_stirling_cache` (exact values, so never cleared).
    static STIRLING: RefCell<BTreeMap<i64, (Int, Int, i64)>> = const { RefCell::new(BTreeMap::new()) };
}

/// Clears the caches whose contents change later results.
pub(crate) fn clear_history_caches() {
    CACHES.with(|c| *c.borrow_mut() = Caches::default());
}

fn int(n: i64) -> Mpf {
    from_i64(n)
}

/// `a // b` for a nonzero `b`.
fn fdiv(a: &Int, b: &Int) -> Int {
    a.floor_div(b).expect("a nonzero divisor")
}

fn fdiv_i(a: &Int, b: i64) -> Int {
    fdiv(a, &Int::from(b))
}

/// `(a*b) >> n`.
fn mulshift(a: &Int, b: &Int, n: i64) -> Int {
    rshift(&(a * b), n)
}

fn one_fixed(wp: i64) -> Int {
    &Int::ONE << wp as u64
}

fn pole(what: &str) -> MpfError {
    MpfError::Value(format!("{what} pole"))
}

/// `list_primes(n)`: the primes up to `n`.
fn list_primes(n: i64) -> Vec<i64> {
    let n = n.max(1) as usize;
    rsympy_num::limit::room(n);
    let mut sieve = vec![true; n + 1];
    let mut out = Vec::new();
    for p in 2..=n {
        if sieve[p] {
            rsympy_num::limit::steps(n / p);
            out.push(p as i64);
            for k in (p * p..=n).step_by(p) {
                sieve[k] = false;
            }
        }
    }
    out
}

/// Python's `math.log(n, 2)`.
fn log2(n: i64) -> f64 {
    (n as f64).ln() / 2f64.ln()
}

// ---------------------------------------------------------------------
// Bernoulli numbers
// ---------------------------------------------------------------------

fn bernoulli_size(n: i64) -> i64 {
    let lgn = log2(n);
    (2.326 + 0.5 * lgn + n as f64 * (lgn - 4.094)) as i64
}

/// `mpf_bernoulli(n, prec, rnd)`; `None` for the default rounding, which
/// returns a cached number with all its bits.
pub fn mpf_bernoulli(n: i64, prec: i64, rnd: Option<Rnd>) -> MpfResult<Mpf> {
    if n < 2 {
        return match n {
            0 => Ok(FONE),
            1 => Ok(mpf_neg(&FHALF, 0, D)),
            _ => Err(MpfError::Value(
                "Bernoulli numbers only defined for n >= 0".into(),
            )),
        };
    }
    // For odd n > 1, the Bernoulli numbers are zero
    if n & 1 == 1 {
        return Ok(FZERO);
    }
    if prec > bernoulli_size(MAX_BERNOULLI_CACHE)
        && prec as f64 > bernoulli_size(n) as f64 * 1.1 + 1000.0
    {
        let (p, q) = bernfrac(n);
        return from_rational(&p, &q, prec, rnd.unwrap_or(Rnd::Floor));
    }
    if n > MAX_BERNOULLI_CACHE {
        return mpf_bernoulli_huge(n, prec, rnd);
    }
    let mut wp = prec + 30;
    // Reuse nearby precisions
    wp += 32 - (prec & 31);
    let huge = CACHES.with(|c| match c.borrow().bernoulli.get(&wp) {
        Some((numbers, state)) => !numbers.contains_key(&n) && n - state.0 > 10,
        None => n > 10,
    });
    if huge {
        return mpf_bernoulli_huge(n, prec, rnd);
    }
    CACHES.with(|c| {
        let mut c = c.borrow_mut();
        let (numbers, state) = c.bernoulli.entry(wp).or_insert_with(|| {
            (
                HashMap::from_iter([(0, FONE)]),
                (2, Int::from(10), Int::ONE),
            )
        });
        if let Some(b) = numbers.get(&n) {
            return Ok(match rnd {
                None => b.clone(),
                Some(r) => mpf_pos(b, prec, r),
            });
        }
        let (mut m, mut bin, mut bin1) = state.clone();
        while m <= n {
            let case = m % 6;
            let sexp = bernoulli_size(m).max(0) - wp;
            let mut s = Int::ZERO;
            let mut a = if m < 6 { Int::ZERO } else { bin1.clone() };
            for j in 1..=m / 6 {
                let u = &numbers[&(m - 6 * j)];
                let uman = if u.sign == 1 { -&u.man } else { u.man.clone() };
                s = &s + &lshift(&(&a * &uman), u.e() - sexp);
                // Update inner binomial coefficient
                let j6 = 6 * j;
                for k in 0..6 {
                    a = &a * &Int::from(m - 5 - j6 + k);
                }
                let d = (4..=9).fold(Int::ONE, |d, k| &d * &Int::from(k + j6));
                a = fdiv(&a, &d);
            }
            let b = if case == 4 {
                mpf_rdiv_int(&Int::from(-m - 3), &int(6), wp, D)?
            } else {
                mpf_rdiv_int(&Int::from(m + 3), &int(3), wp, D)?
            };
            let s = from_man_exp(&s, sexp, wp, D);
            let b = mpf_div(&mpf_sub(&b, &s, wp, D), &from_int(&bin, 0, D), wp, D)?;
            numbers.insert(m, b);
            m += 2;
            // Update outer binomial coefficient
            bin = fdiv(
                &(&bin * &(&Int::from(m + 2) * &Int::from(m + 3))),
                &(&Int::from(m) * &Int::from(m - 1)),
            );
            if m > 6 {
                bin1 = fdiv(
                    &(&bin1 * &(&Int::from(2 + m) * &Int::from(3 + m))),
                    &(&Int::from(m - 7) * &Int::from(m - 6)),
                );
            }
            *state = (m, bin.clone(), bin1.clone());
        }
        Ok(numbers[&n].clone())
    })
}

/// `mpf_bernoulli_huge(n, prec, rnd)`.
fn mpf_bernoulli_huge(n: i64, prec: i64, rnd: Option<Rnd>) -> MpfResult<Mpf> {
    let wp = prec + 10;
    let piprec = wp + log2(n) as i64;
    let mut v = mpf_gamma_int(n + 1, wp, D)?;
    v = mpf_mul(&v, &mpf_zeta_int(n, wp, D)?, wp, D);
    let p = mpf_pow_int(&mpf_pi(piprec, D), &Int::from(-n), wp, D)?;
    v = mpf_shift(&mpf_mul(&v, &p, 0, D), 1 - n);
    if n & 3 == 0 {
        v = mpf_neg(&v, 0, D);
    }
    Ok(mpf_pos(&v, prec, rnd.unwrap_or(D)))
}

/// `bernfrac(n)`: `B_n` exactly, for `n >= 0`.
pub fn bernfrac(n: i64) -> (Int, Int) {
    if n < 3 {
        let (p, q) = [(1, 1), (-1, 2), (1, 6)][n as usize];
        return (Int::from(p), Int::from(q));
    }
    if n & 1 == 1 {
        return (Int::ZERO, Int::ONE);
    }
    let q = list_primes(n + 1)
        .into_iter()
        .filter(|k| n % (k - 1) == 0)
        .fold(Int::ONE, |q, k| &q * &Int::from(k));
    let prec = bernoulli_size(n) + bitcount(&q) + 20;
    let b = mpf_bernoulli(n, prec, None).expect("n > 2");
    let p = mpf_mul(&b, &from_int(&q, 0, D), 0, D);
    let p = to_int(&p, Some(Rnd::Nearest)).expect("a finite number");
    (p, q)
}

// ---------------------------------------------------------------------
// Harmonic numbers and the polygamma functions
// ---------------------------------------------------------------------

/// `mpf_harmonic(x, prec, rnd)`.
pub fn mpf_harmonic(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    if [FZERO, FNAN, FINF].contains(x) {
        return Ok(x.clone());
    }
    let a = mpf_psi0(&mpf_add(&FONE, x, prec + 5, D), prec, D)?;
    Ok(mpf_add(&a, &mpf_euler(prec + 5, rnd), prec, rnd))
}

/// `mpc_harmonic(z, prec, rnd)`.
pub fn mpc_harmonic(z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    if z.1 == FZERO {
        return Ok((mpf_harmonic(&z.0, prec, rnd)?, FZERO));
    }
    let a = mpc_psi0(&mpc_add_mpf(z, &FONE, prec + 5, D), prec, D)?;
    Ok(mpc_add_mpf(&a, &mpf_euler(prec + 5, rnd), prec, rnd))
}

/// `mpf_psi0(x, prec, rnd)`: the digamma function.
pub fn mpf_psi0(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    let negative = x.sign == 1;
    let wp = prec + 10;
    if x.man.is_zero() {
        if *x == FINF {
            return Ok(x.clone());
        }
        if *x == FNINF || x.is_nan() {
            return Ok(FNAN);
        }
    }
    if *x == FZERO || (x.exp >= 0 && negative) {
        return Err(pole("polygamma"));
    }
    // Near 0 -- fixed-point arithmetic becomes bad
    if x.mag() < -5 {
        let v = mpf_psi0(&mpf_add(x, &FONE, prec, rnd), prec, rnd)?;
        return Ok(mpf_sub(&v, &mpf_div(&FONE, x, wp, rnd)?, prec, rnd));
    }
    // Reflection formula
    if negative && x.mag() > 3 {
        let (c, s) = mpf_cos_sin_pi(x, wp, D);
        let q = mpf_mul(&mpf_div(&c, &s, wp, D)?, &mpf_pi(wp, D), wp, D);
        let p = mpf_psi0(&mpf_sub(&FONE, x, wp, D), wp, D)?;
        return Ok(mpf_sub(&p, &q, prec, rnd));
    }
    // The logarithmic term is accurate enough
    if !negative && x.mag() > wp {
        return mpf_log(&mpf_sub(x, &FONE, wp, D), prec, rnd);
    }
    // Initial recurrence to obtain a large enough x
    let m = to_int(x, None)?;
    let n = (0.11 * wp as f64) as i64 + 2;
    let mut s = Int::ZERO;
    let mut x = to_fixed(x, wp);
    let one = one_fixed(wp);
    let one2 = &one << wp as u64;
    if m < n {
        for _ in m.as_i64().expect("m < n")..n {
            s = &s - &fdiv(&one2, &x);
            x = &x + &one;
        }
    }
    x = &x - &one;
    // Logarithmic term
    let l = mpf_log(&from_man_exp(&x, -wp, wp, D), wp, D)?;
    s = &s + &to_fixed(&l, wp);
    // Endpoint term in Euler-Maclaurin expansion
    s = &s + &fdiv(&one2, &(&x << 1u64));
    // Euler-Maclaurin remainder sum
    let x2 = mulshift(&x, &x, wp);
    let mut t = one;
    let mut prev = Int::ZERO;
    let mut k = 1;
    loop {
        t = mulshift(&t, &x2, wp);
        let b = mpf_bernoulli(2 * k, wp, None)?;
        // (the mantissa, without its sign: the terms alternate through k)
        let term = fdiv(&lshift(&b.man, b.e() + 2 * wp), &(&t * &Int::from(2 * k)));
        s = if k & 1 == 1 { &s - &term } else { &s + &term };
        if k > 2 && term >= prev {
            break;
        }
        prev = term;
        k += 1;
    }
    Ok(from_man_exp(&s, -wp, wp, rnd))
}

/// `mpc_psi0(z, prec, rnd)`.
pub fn mpc_psi0(z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    let re = &z.0;
    // Fall back to the real case
    if z.1 == FZERO {
        return Ok((mpf_psi0(re, prec, rnd)?, FZERO));
    }
    let wp = prec + 20;
    let negative = re.sign == 1;
    // Reflection formula
    if negative && re.mag() > 3 {
        let c = mpc_cos_pi(z, wp, D);
        let s = mpc_sin_pi(z, wp, D);
        let q = mpc_mul_mpf(&mpc_div(&c, &s, wp, D)?, &mpf_pi(wp, D), wp, D);
        let p = mpc_psi0(&mpc_sub(&MPC_ONE, z, wp, D), wp, D)?;
        return Ok(mpc_sub(&p, &q, prec, rnd));
    }
    // Just the logarithmic term
    if !negative && re.mag() > wp {
        return Ok(mpc_log(&mpc_sub(z, &MPC_ONE, wp, D), prec, rnd));
    }
    // Initial recurrence to obtain a large enough z
    let w = to_int(re, None)?;
    let n = (0.11 * wp as f64) as i64 + 2;
    let mut s = (FZERO, FZERO);
    let mut z = z.clone();
    if w < n {
        for _ in w.as_i64().expect("w < n")..n {
            s = mpc_sub(&s, &mpc_reciprocal(&z, wp, D)?, wp, D);
            z = mpc_add_mpf(&z, &FONE, wp, D);
        }
    }
    z = mpc_sub(&z, &MPC_ONE, wp, D);
    // Logarithmic and endpoint term
    s = mpc_add(&s, &mpc_log(&z, wp, D), wp, D);
    s = mpc_add(&s, &mpc_div(&(FHALF, FZERO), &z, wp, D)?, wp, D);
    // Euler-Maclaurin remainder sum
    let z2 = mpc_square(&z, wp, D);
    let mut t = MPC_ONE;
    let mut szprev = FZERO;
    let mut k = 1;
    let eps = mpf_shift(&FONE, -wp + 2);
    loop {
        t = mpc_mul(&t, &z2, wp, D);
        let bern = mpf_bernoulli(2 * k, wp, None)?;
        let term = mpc_mpf_div(&bern, &mpc_mul_int(&t, &Int::from(2 * k), wp, D), wp, D)?;
        s = mpc_sub(&s, &term, wp, D);
        let szterm = mpc_abs(&term, 10, D);
        if k > 2 && (mpf_le(&szterm, &eps) || mpf_le(&szprev, &szterm)) {
            break;
        }
        szprev = szterm;
        k += 1;
    }
    Ok(s)
}

/// `mpf_psi(m, x, prec, rnd)`: the polygamma function of order `m >= 0`.
pub fn mpf_psi(m: i64, x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    if m == 0 {
        return mpf_psi0(x, prec, D);
    }
    Ok(mpc_psi(m, &(x.clone(), FZERO), prec, rnd)?.0)
}

/// `mpc_psi(m, z, prec, rnd)`.
pub fn mpc_psi(m: i64, z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    if m == 0 {
        return mpc_psi0(z, prec, rnd);
    }
    let (re, im) = z;
    let wp = prec + 20;
    if im.man.is_zero() && (im.is_nan() || *im == FINF || *im == FNINF) {
        return Ok((FNAN, FNAN));
    }
    if re.man.is_zero() {
        if *re == FINF && *im == FZERO {
            return Ok((FZERO, FZERO));
        }
        if re.is_nan() {
            return Ok((FNAN, FNAN));
        }
    }
    // Recurrence
    let w = to_int(re, None)?;
    let n = (0.4 * wp as f64 + (4 * m) as f64) as i64;
    let mut s = (FZERO, FZERO);
    let mut z = z.clone();
    if w < n {
        for _ in w.as_i64().expect("w < n")..n {
            let t = mpc_pow_int(&z, &Int::from(-m - 1), wp, D)?;
            s = mpc_add(&s, &t, wp, D);
            z = mpc_add_mpf(&z, &FONE, wp, D);
        }
    }
    let mut zm = mpc_pow_int(&z, &Int::from(-m), wp, D)?;
    let z2 = mpc_pow_int(&z, &Int::from(-2), wp, D)?;
    // 1/m*(z+N)^m
    s = mpc_add(&s, &mpc_div_mpf(&zm, &int(m), wp, D)?, wp, D);
    // 1/2*(z+N)^(-(m+1))
    let t = mpc_mul_mpf(&mpc_div(&zm, &z, wp, D)?, &FHALF, wp, D);
    s = mpc_add(&s, &t, wp, D);
    let mut a = Int::from(m + 1);
    let mut b = Int::from(2);
    let mut k = 1;
    // sum up to the *relative* error
    let magn = mpc_abs(&s, 10, D);
    let eps = mpf_shift(&FONE, magn.mag() - wp + 2);
    loop {
        zm = mpc_mul(&zm, &z2, wp, D);
        let bern = mpf_bernoulli(2 * k, wp, None)?;
        let scal = mpf_mul_int(&bern, &a, wp, D);
        let scal = mpf_div(&scal, &from_int(&b, 0, D), wp, D)?;
        let term = mpc_mul_mpf(&zm, &scal, wp, D);
        s = mpc_add(&s, &term, wp, D);
        let szterm = mpc_abs(&term, 10, D);
        if k > 2 && mpf_le(&szterm, &eps) {
            break;
        }
        a = &a * &(&Int::from(m + 2 * k) * &Int::from(m + 2 * k + 1));
        b = &b * &(&Int::from(2 * k + 1) * &Int::from(2 * k + 2));
        k += 1;
    }
    // Scale and sign factor
    let g = mpf_gamma(&int(m + 1), wp, D, GammaType::Gamma)?;
    let v = mpc_mul_mpf(&s, &g, prec, rnd);
    Ok(if m & 1 == 0 {
        (mpf_neg(&v.0, 0, D), mpf_neg(&v.1, 0, D))
    } else {
        v
    })
}

// ---------------------------------------------------------------------
// zeta(n)
// ---------------------------------------------------------------------

/// `borwein_coefficients(n)`.
fn borwein_coefficients(n: i64) -> Vec<Int> {
    let mut d = Int::ONE;
    let mut s = Int::ONE;
    let mut ds = vec![Int::ONE];
    for i in 1..=n {
        d = &d * &Int::from(4 * (n + i - 1) * (n - i + 1));
        d = fdiv_i(&d, 2 * i * (2 * i - 1));
        s = &s + &d;
        ds.push(s.clone());
    }
    ds
}

/// `mpf_zeta_int(s, prec, rnd)`.
pub fn mpf_zeta_int(s: i64, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    let wp = prec + 20;
    let cached = CACHES.with(|c| {
        let c = c.borrow();
        c.zeta_int
            .get(&s)
            .filter(|(p, _)| *p >= wp)
            .map(|(_, v)| mpf_pos(v, prec, rnd))
    });
    if let Some(v) = cached {
        return Ok(v);
    }
    if s < 2 {
        return match s {
            1 => Err(pole("zeta(1)")),
            0 => Ok(mpf_neg(&FHALF, 0, D)),
            _ => mpf_div(&mpf_bernoulli(1 - s, wp, None)?, &int(s - 1), prec, rnd),
        };
    }
    // 2^-s term vanishes?
    if s >= wp {
        return Ok(mpf_perturb(&FONE, 0, prec, rnd));
    }
    // 5^-s term vanishes?
    if s as f64 >= wp as f64 * 0.431 {
        let one = one_fixed(wp);
        let mut t = &one + &one_fixed(wp - s);
        t = &t + &fdiv(&one, &Int::from(3).pow(s as u64));
        t = &t + &one_fixed((wp - s * 2).max(0));
        return Ok(from_man_exp(&t, -wp, prec, rnd));
    }
    // Fast enough to sum directly?
    // Even better, we use the Euler product (idea stolen from pari)
    let m = wp as f64 / (s - 1) as f64 + 1.0;
    if m < 30.0 {
        let needed_terms = (2f64.powf(m) + 1.0) as i64;
        if (needed_terms as f64) < ((wp as f64 / 2.54 + 5.0) as i64) as f64 / 10.0 {
            let mut t = FONE;
            for k in list_primes(needed_terms) {
                let powprec = (wp as f64 - s as f64 * log2(k)) as i64;
                if powprec < 2 {
                    break;
                }
                let p = mpf_pow_int(&int(k), &Int::from(-s), powprec, D)?;
                t = mpf_mul(&t, &mpf_sub(&FONE, &p, wp, D), wp, D);
            }
            return mpf_div(&FONE, &t, wp, D);
        }
    }
    // Use Borwein's algorithm
    let n = (wp as f64 / 2.54 + 5.0) as i64;
    let d = borwein_coefficients(n);
    let dn = &d[n as usize];
    let mut t = Int::ZERO;
    for k in 0..n {
        let c = &d[k as usize] - dn;
        let c = if k & 1 == 1 { -c } else { c };
        t = &t + &fdiv(&(&c << wp as u64), &Int::from(k + 1).pow(s as u64));
    }
    t = fdiv(&(&t << wp as u64), &-dn);
    t = fdiv(
        &(&t << wp as u64),
        &(&one_fixed(wp) - &one_fixed(wp + 1 - s)),
    );
    CACHES.with(|c| {
        c.borrow_mut()
            .zeta_int
            .insert(s, (wp, from_man_exp(&t, -wp - wp, 0, D)))
    });
    Ok(from_man_exp(&t, -wp - wp, prec, rnd))
}

// ---------------------------------------------------------------------
// The gamma function
// ---------------------------------------------------------------------

/// Which function `mpf_gamma` and `mpc_gamma` compute (their `type`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GammaType {
    /// `G(x)`.
    Gamma,
    /// `G(x+1) = x!`.
    Factorial,
    /// `1/G(x)`.
    Reciprocal,
    /// `log(|G(x)|)`.
    Log,
}
use GammaType::{Factorial, Gamma, Log, Reciprocal};

/// `zeta_array(N, prec)`.
fn zeta_array(n_max: i64, prec: i64) -> MpfResult<Vec<Int>> {
    let extra = 30;
    let wp = prec + extra;
    let mut z = vec![Int::ZERO; n_max as usize + 2];
    let pi = pi_fixed(wp);
    let one = one_fixed(wp);
    z[0] = fdiv_i(&-&one, 2);
    let f_2pi = mpf_shift(&mpf_pi(wp, D), 1);
    let exp_2pi = mpf_exp(&f_2pi, wp, D);
    let mut exp_2pi_k = exp_2pi.clone();
    // Compute exponential series
    let mut exps3 = Vec::new();
    let mut k = 1;
    loop {
        let tp = wp - 9 * k;
        if tp < 1 {
            break;
        }
        // 1/(exp(2*pi*k-1)
        let q1 = mpf_div(&FONE, &mpf_sub(&exp_2pi_k, &FONE, tp, D), tp, D)?;
        // pi*k*exp(2*pi*k)/(exp(2*pi*k)-1)**2
        let q2 = mpf_mul(&exp_2pi_k, &mpf_mul(&q1, &q1, tp, D), tp, D);
        let q2 = mulshift(&(&Int::from(k) * &to_fixed(&q2, wp)), &pi, wp);
        exps3.push((to_fixed(&q1, wp), q2));
        // Multiply for next round
        exp_2pi_k = mpf_mul(&exp_2pi_k, &exp_2pi, wp, D);
        k += 1;
    }
    // Exponential sum
    for n in (3..=n_max).step_by(2) {
        let mut s = Int::ZERO;
        for (k, (e1, e2)) in (1i64..).zip(&exps3) {
            let kn = Int::from(k).pow(n as u64);
            let t = if n % 4 == 3 {
                fdiv(e1, &kn)
            } else {
                fdiv(&(e1 + &fdiv_i(e2, (n - 1) / 4)), &kn)
            };
            if t.is_zero() {
                break;
            }
            s = &s + &t;
        }
        z[n as usize] = &Int::from(-2) * &s;
    }
    // Even zeta values
    let b = (0..n_max + 2)
        .map(|k| Ok(mpf_abs(&mpf_bernoulli(k, wp, None)?, 0, D)))
        .collect::<MpfResult<Vec<Mpf>>>()?;
    let fpi = mpf_pow_int(&mpf_shift(&mpf_pi(wp, D), 1), &Int::from(2), wp, D)?;
    let mut pi_pow = mpf_div(&fpi, &int(4), wp, D)?;
    for n in (2..n_max + 2).step_by(2) {
        z[n as usize] = to_fixed(&mpf_mul(&b[n as usize], &pi_pow, wp, D), wp);
        pi_pow = mpf_mul(&pi_pow, &fpi, wp, D);
        pi_pow = mpf_div(&pi_pow, &int((n + 1) * (n + 2)), wp, D)?;
    }
    // Zeta sum
    let reciprocal_pi = fdiv(&(&one << wp as u64), &pi);
    for n in (3..=n_max).step_by(4) {
        let u = (n - 3) / 4;
        let at = |i: i64| &z[i as usize];
        let mut s = fdiv_i(&(at(4 * u + 4) * &Int::from(4 * u + 7)), 4);
        let terms = (1..=u).map(|k| (at(4 * k), at(4 * u + 4 - 4 * k), false));
        s = &s - &sum_mul_shr(terms, wp as u64);
        let t = mulshift(&(&s << 1u64), &reciprocal_pi, wp);
        z[n as usize] = &z[n as usize] + &t;
    }
    // 2*k*zeta(2*k)
    let even: Vec<Int> = (0..=n_max / 2)
        .map(|k| &Int::from(2 * k) * &z[2 * k as usize])
        .collect();
    for n in (5..=n_max).step_by(4) {
        let u = (n - 1) / 4;
        let at = |i: i64| &z[i as usize];
        let mut s = at(4 * u + 2) * &Int::from(2 * u + 1);
        let terms = (1..=2 * u).map(|k| (&even[k as usize], at(4 * u + 2 - 2 * k), k & 1 == 1));
        s = &s + &sum_mul_shr(terms, wp as u64);
        let t = fdiv_i(&mulshift(&s, &reciprocal_pi, wp), 2 * u);
        z[n as usize] = &z[n as usize] + &t;
    }
    Ok(z.iter().map(|x| rshift(x, extra)).collect())
}

/// `gamma_taylor_coefficients(inprec)`.
fn gamma_taylor_coefficients(inprec: i64) -> MpfResult<(Vec<Int>, i64)> {
    // Reuse nearby cache values (small case)
    let mut prec = if inprec < 400 {
        inprec + (10 - inprec % 10)
    } else if inprec < 1000 {
        inprec + (30 - inprec % 30)
    } else {
        inprec
    };
    // Experimentally determined bounds
    let n = if prec < 1000 {
        ((prec as f64).powf(0.76) + 2.0) as i64
    } else {
        ((prec as f64).powf(0.787) + 2.0) as i64
    };
    let hit = CACHES.with(|c| {
        let mut c = c.borrow_mut();
        if let Some((_, a)) = c.taylor.iter().find(|(p, _)| *p == prec) {
            return Some(a.clone());
        }
        // Reuse higher precision values
        let (cprec, a) = c.taylor.iter().find(|(p, _)| *p > prec)?;
        let skip = a.len().saturating_sub(n as usize);
        let coeffs: Vec<Int> = a[skip..].iter().map(|x| rshift(x, cprec - prec)).collect();
        if inprec < 1000 {
            c.taylor.push((prec, coeffs.clone()));
        }
        Some(coeffs)
    });
    if let Some(a) = hit {
        return Ok((a, prec));
    }
    // Cache at a higher precision (large case)
    if prec > 1000 {
        prec = (prec as f64 * 1.2) as i64;
    }
    let wp = prec + 20;
    let mut a = vec![Int::ZERO; n as usize];
    a[1] = one_fixed(wp);
    a[2] = euler_fixed(wp);
    let zeta = zeta_array(n, wp)?;
    for k in 3..n as usize {
        let first = (&a[2], &a[k - 1], true);
        let terms = (2..k).map(|j| (&zeta[j], &a[k - j], j & 1 == 1));
        let t = sum_mul_shr([first].into_iter().chain(terms), wp as u64);
        a[k] = fdiv_i(&t, 1 - k as i64);
    }
    let coeffs = a[1..].iter().rev().map(|x| rshift(x, 20)).collect();
    CACHES.with(|c| c.borrow_mut().taylor.push((prec, coeffs)));
    gamma_taylor_coefficients(inprec)
}

/// `gamma_fixed_taylor(xmpf, x, wp, prec, rnd, type)`.
fn gamma_fixed_taylor(
    xmpf: &Mpf,
    x: &Int,
    wp: i64,
    prec: i64,
    rnd: Rnd,
    typ: GammaType,
) -> MpfResult<Mpf> {
    // Determine nearest multiple of N/2
    let nearest = rshift(&(&rshift(x, wp - 1) + 1), 1)
        .as_i64()
        .expect("a small number");
    let one = one_fixed(wp);
    let (coeffs, cwp) = gamma_taylor_coefficients(wp)?;
    let mut x = x.clone();
    let mut r = one.clone();
    let taylor = |x: &Int| {
        let p = coeffs
            .iter()
            .fold(Int::ZERO, |p, c| c + &mulshift(x, &p, wp));
        rshift(&p, cwp - wp)
    };
    if nearest > 0 {
        for _ in 0..nearest - 1 {
            x = &x - &one;
            r = mulshift(&r, &x, wp);
        }
        x = &x - &one;
        let p = taylor(&x);
        let rwp = &r << wp as u64;
        return match typ {
            Gamma => Ok(from_man_exp(&fdiv(&rwp, &p), -wp, prec, rnd)),
            Reciprocal => Ok(mpf_shift(&from_rational(&p, &rwp, prec, rnd)?, wp)),
            _ => mpf_log(
                &mpf_abs(&from_man_exp(&fdiv(&rwp, &p), -wp, 0, D), 0, D),
                prec,
                rnd,
            ),
        };
    }
    for _ in 0..-nearest {
        r = mulshift(&r, &x, wp);
        x = &x + &one;
    }
    let p = taylor(&x);
    if wp - bitcount(&x.abs()) > 10 {
        // pass very close to 0, so do floating-point multiply
        let g = mpf_add(xmpf, &int(-nearest), 0, D); // exact
        let r = mpf_mul(&from_man_exp(&(&p * &r), -wp - wp, 0, D), &g, wp, D);
        match typ {
            Gamma => mpf_div(&FONE, &r, prec, rnd),
            Reciprocal => Ok(mpf_pos(&r, prec, rnd)),
            _ => mpf_log(&mpf_abs(&mpf_div(&FONE, &r, wp, D)?, 0, D), prec, rnd),
        }
    } else {
        let r = from_man_exp(&(&(&x * &p) * &r), -3 * wp, 0, D);
        match typ {
            Gamma => mpf_div(&FONE, &r, prec, rnd),
            Reciprocal => Ok(mpf_pos(&r, prec, rnd)),
            _ => Ok(mpf_neg(&mpf_log(&mpf_abs(&r, 0, D), prec, rnd)?, 0, D)),
        }
    }
}

/// `stirling_coefficient(n)`: `(p, q, bitcount(p))`.
fn stirling_coefficient(n: i64) -> (Int, Int, i64) {
    if let Some(c) = STIRLING.with(|s| s.borrow().get(&n).cloned()) {
        return c;
    }
    let (p, q) = bernfrac(n);
    let q = &q * &Int::from(n * (n - 1));
    let pb = bitcount(&p.abs());
    let v = (p, q, pb);
    STIRLING.with(|s| s.borrow_mut().insert(n, v.clone()));
    v
}

/// The first terms `(p, q)` of Stirling's series, `s += p*t//q` or, for a
/// negative `p`, `s -= -p*t//q`; `true` where the loop may end.
const STIRLING_TERMS: [(i64, i64, bool); 10] = [
    (1, 12, false),
    (-1, 360, false),
    (1, 1260, false),
    (-1, 1680, true),
    (1, 1188, false),
    (-691, 360360, false),
    (1, 156, true),
    (-3617, 122400, false),
    (43867, 244188, false),
    (-174611, 125400, true),
];

/// `s += p*t//q` with the sign of `p` outside the division.
fn stirling_step(s: &Int, t: &Int, p: i64, q: i64) -> Int {
    let v = fdiv_i(&(&Int::from(p.abs()) * t), q);
    if p < 0 { s - &v } else { s + &v }
}

/// `real_stirling_series(x, prec)`.
fn real_stirling_series(x: &Int, prec: i64) -> Int {
    let mut t = fdiv(&one_fixed(prec + prec), x); // t = 1/x
    let u = mulshift(&t, &t, prec); // u = 1/x**2
    let mut s = &ln_sqrt2pi_fixed(prec) - x;
    // Add initial terms of Stirling's series
    for (p, q, check) in STIRLING_TERMS {
        s = stirling_step(&s, &t, p, q);
        t = mulshift(&t, &u, prec);
        if check && t.is_zero() {
            return s;
        }
    }
    let mut k = 22;
    // From here on, the coefficients are growing, so we
    // have to keep t at a roughly constant size
    let usize_ = bitcount(&u.abs());
    let tsize = bitcount(&t.abs());
    let mut texp = 0;
    loop {
        let (mut p, q, pb) = stirling_coefficient(k);
        let term_mag = tsize + pb + texp;
        let mut shift = -texp;
        let m = pb - term_mag;
        if m > 0 && shift < m {
            p = rshift(&p, m);
            shift -= m;
        }
        let m = tsize - term_mag;
        if m > 0 && shift < m {
            // (mpmath computes `w = t >> m` and then does not use it)
            shift -= m;
        }
        let term = rshift(&fdiv(&(&t * &p), &q), shift);
        if term.is_zero() {
            break;
        }
        s = &s + &term;
        t = mulshift(&t, &u, usize_);
        texp -= prec - usize_;
        k += 2;
    }
    s
}

/// `complex_stirling_series(x, y, prec)`.
fn complex_stirling_series(x: &Int, y: &Int, prec: i64) -> (Int, Int) {
    // t = 1/z
    let m = rshift(&(&(x * x) + &(y * y)), prec);
    let mut tre = fdiv(&(x << prec as u64), &m);
    let mut tim = fdiv(&(&-y << prec as u64), &m);
    // u = 1/z**2
    let ure = rshift(&(&(&tre * &tre) - &(&tim * &tim)), prec);
    let uim = mulshift(&tim, &tre, prec - 1);
    // s = log(sqrt(2*pi)) - z
    let mut sre = &ln_sqrt2pi_fixed(prec) - x;
    let mut sim = -y;
    let step = |tre: &Int, tim: &Int, n: i64| {
        (
            rshift(&(&(tre * &ure) - &(tim * &uim)), n),
            rshift(&(&(tre * &uim) + &(tim * &ure)), n),
        )
    };
    // Add initial terms of Stirling's series
    for (p, q, check) in STIRLING_TERMS {
        sre = stirling_step(&sre, &tre, p, q);
        sim = stirling_step(&sim, &tim, p, q);
        (tre, tim) = step(&tre, &tim, prec);
        if check && &tre.abs() + &tim.abs() < 5 {
            return (sre, sim);
        }
    }
    let mut k = 22;
    let usize_ = bitcount(&ure.abs().max(uim.abs()));
    let tsize = bitcount(&tre.abs().max(tim.abs()));
    let mut texp = 0;
    loop {
        let (mut p, q, pb) = stirling_coefficient(k);
        let term_mag = tsize + pb + texp;
        let mut shift = -texp;
        let m = pb - term_mag;
        if m > 0 && shift < m {
            p = rshift(&p, m);
            shift -= m;
        }
        let m = tsize - term_mag;
        if m > 0 && shift < m {
            // (mpmath computes `wre, wim = tre >> m, tim >> m` and then
            // does not use them)
            shift -= m;
        }
        let termre = rshift(&fdiv(&(&tre * &p), &q), shift);
        let termim = rshift(&fdiv(&(&tim * &p), &q), shift);
        if &termre.abs() + &termim.abs() < 5 {
            break;
        }
        sre = &sre + &termre;
        sim = &sim + &termim;
        (tre, tim) = step(&tre, &tim, usize_);
        texp -= prec - usize_;
        k += 2;
    }
    (sre, sim)
}

/// `ifac2(n)`: `n!!`.
fn ifac2(n: i64) -> Int {
    let mut p = Int::ONE;
    let mut k = 2 - (n & 1);
    while k <= n {
        p = &p * &Int::from(k);
        k += 2;
    }
    p
}

/// `mpf_gamma_int(n, prec, rnd)`.
pub(crate) fn mpf_gamma_int(n: i64, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    if n < SMALL_FACTORIAL_CACHE_SIZE {
        return Ok(from_int(&ifac(n as u64 - 1), prec, rnd));
    }
    mpf_gamma(&int(n), prec, rnd, Gamma)
}

/// `mpf_gamma(x, prec, rnd, type)`.
pub fn mpf_gamma(x: &Mpf, prec: i64, rnd: Rnd, typ: GammaType) -> MpfResult<Mpf> {
    let negative = x.sign == 1;
    let (man, exp, bc) = (&x.man, x.e(), x.bc);
    // Special values
    if man.is_zero() {
        if *x == FZERO {
            return match typ {
                Factorial => Ok(FONE),
                Reciprocal => Ok(FZERO),
                _ => Err(pole("gamma function")),
            };
        }
        if *x == FINF {
            return Ok(if typ == Reciprocal { FZERO } else { FINF });
        }
        return Ok(FNAN);
    }
    // First of all, for log gamma, numbers can be well beyond the fixed-point
    // range, so we must take care of huge numbers
    if typ == Log {
        let wp = prec + 20;
        if exp + bc > wp && !negative {
            let l = mpf_mul(x, &mpf_log(x, wp, D)?, wp, D);
            return Ok(mpf_sub(&l, x, prec, rnd));
        }
    }
    // We strongly want to special-case small integers
    let is_integer = exp >= 0;
    let n: Int;
    if is_integer {
        // Poles
        if negative {
            if typ == Reciprocal {
                return Ok(FZERO);
            }
            return Err(pole("gamma function"));
        }
        n = lshift(man, exp);
        if n < SMALL_FACTORIAL_CACHE_SIZE {
            let n = n.as_i64().expect("small") as u64;
            return match typ {
                Gamma => Ok(from_int(&ifac(n - 1), prec, rnd)),
                Factorial => Ok(from_int(&ifac(n), prec, rnd)),
                Reciprocal => mpf_div(&FONE, &from_int(&ifac(n - 1), 0, D), prec, rnd),
                Log => mpf_log(&from_int(&ifac(n - 1), 0, D), prec, rnd),
            };
        }
    } else {
        // floor(abs(x))
        n = rshift(man, -exp);
    }
    // Estimate size and precision
    // Estimate log(gamma(|x|),2) as x*log(x,2)
    let mag = exp + bc;
    let gamma_size = &n * &Int::from(mag);
    let mut wp = if typ == Log {
        prec + 20
    } else {
        prec + bitcount(&gamma_size) + 20
    };
    // Very close to 0, pole
    if mag < -wp {
        return match typ {
            Gamma => Ok(mpf_sub(
                &mpf_div(&FONE, x, wp, D)?,
                &mpf_shift(&FONE, -wp),
                prec,
                rnd,
            )),
            Factorial => Ok(mpf_sub(&FONE, x, prec, rnd)),
            Reciprocal => Ok(mpf_add(x, &mpf_shift(&FONE, mag - wp), prec, rnd)),
            Log => Ok(mpf_neg(&mpf_log(&mpf_abs(x, 0, D), prec, rnd)?, 0, D)),
        };
    }
    // From now on, we assume having a gamma function
    if typ == Factorial {
        return mpf_gamma(&mpf_add(x, &FONE, 0, D), prec, rnd, Gamma);
    }
    // Special case integers (those not small enough to be caught above,
    // but still small enough for an exact factorial to be faster
    // than an approximate algorithm), and half-integers
    let exact = gamma_size < 10 * wp;
    if exp >= -1 {
        if is_integer && exact {
            let f = ifac(n.as_i64().expect("small") as u64 - 1);
            return match typ {
                Gamma => Ok(from_int(&f, prec, rnd)),
                Reciprocal => from_rational(&Int::ONE, &f, prec, rnd),
                _ => mpf_log(&from_int(&f, 0, D), prec, rnd),
            };
        }
        // half-integer
        // (for large integers with n >= 100 `exact` is false here)
        if n < 100 || exact {
            let n = n.as_i64().expect("small");
            if negative {
                let w = sqrtpi_fixed(wp);
                let f = ifac2(2 * n + 1);
                let f = if n % 2 != 0 { f } else { -f };
                return match typ {
                    Gamma => Ok(mpf_shift(&from_rational(&w, &f, prec, rnd)?, -wp + n + 1)),
                    Reciprocal => Ok(mpf_shift(&from_rational(&f, &w, prec, rnd)?, wp - n - 1)),
                    _ => mpf_log(
                        &mpf_shift(&from_rational(&w, &f.abs(), prec, rnd)?, -wp + n + 1),
                        prec,
                        rnd,
                    ),
                };
            } else if n == 0 {
                return match typ {
                    Gamma => Ok(mpf_sqrtpi(prec, rnd)),
                    Reciprocal => mpf_div(&FONE, &mpf_sqrtpi(wp, D), prec, rnd),
                    _ => mpf_log(&mpf_sqrtpi(wp, D), prec, rnd),
                };
            }
            let w = from_man_exp(&(&sqrtpi_fixed(wp) * &ifac2(2 * n - 1)), -wp - n, 0, D);
            return match typ {
                Gamma => Ok(mpf_pos(&w, prec, rnd)),
                Reciprocal => mpf_div(&FONE, &w, prec, rnd),
                _ => mpf_log(&mpf_abs(&w, 0, D), prec, rnd),
            };
        }
    }
    // Convert to fixed point
    let mut absxman = lshift(man, exp + wp);
    // For log gamma, provide accurate evaluation for x = 1+eps and 2+eps
    if typ == Log && !negative {
        let one = one_fixed(wp);
        let one_dist = (&absxman - &one).abs();
        let two_dist = (&absxman - &(&one << 1u64)).abs();
        let cancellation = wp - bitcount(&one_dist.min(two_dist));
        if cancellation > 10 {
            let two = int(2);
            let xsub1 = mpf_sub(&FONE, x, 0, D);
            let xsub2 = mpf_sub(&two, x, 0, D);
            let xsub1mag = xsub1.mag();
            let xsub2mag = xsub2.mag();
            if xsub1mag < -wp {
                return Ok(mpf_mul(&mpf_euler(wp, D), &xsub1, prec, rnd));
            }
            if xsub2mag < -wp {
                return Ok(mpf_mul(
                    &mpf_sub(&FONE, &mpf_euler(wp, D), 0, D),
                    &mpf_sub(x, &two, 0, D),
                    prec,
                    rnd,
                ));
            }
            // Proceed but increase precision
            wp += (-xsub1mag).max(-xsub2mag);
            absxman = lshift(man, exp + wp);
        }
    }
    // Use Taylor series if appropriate
    let n_for_stirling = (GAMMA_STIRLING_BETA * wp as f64) as i64;
    if n < n_for_stirling.max(100) && wp < MAX_GAMMA_TAYLOR_PREC {
        if negative {
            absxman = -absxman;
        }
        return gamma_fixed_taylor(x, &absxman, wp, prec, rnd, typ);
    }
    // Use Stirling's series
    // First ensure that |x| is large enough for rapid convergence
    let xorig = x;
    // Argument reduction
    let mut r = Int::ZERO;
    let xabs = if n < n_for_stirling {
        let one = one_fixed(wp);
        r = one.clone();
        for _ in 0..n_for_stirling - n.as_i64().expect("small") {
            r = mulshift(&r, &absxman, wp);
            absxman = &absxman + &one;
        }
        from_man_exp(&absxman, -wp, 0, D)
    } else {
        mpf_abs(x, 0, D)
    };
    let rf = (!r.is_zero()).then(|| from_man_exp(&r, -wp, 0, D));
    // Asymptotic series
    let mut y = real_stirling_series(&absxman, wp);
    let u = to_fixed(&mpf_log(&xabs, wp, D)?, wp);
    y = &y + &mulshift(&(&absxman - &one_fixed(wp - 1)), &u, wp);
    let w = from_man_exp(&y, -wp, 0, D);
    // Compute final value
    if negative {
        // Reflection formula
        let mut a = mpf_mul(&mpf_sin_pi(xorig, wp, D), xorig, wp, D);
        let mut b = mpf_neg(&mpf_pi(wp, D), 0, D);
        if let Some(r) = &rf {
            b = mpf_mul(&b, r, wp, D);
        }
        if typ == Log {
            a = mpf_add(&mpf_log(&mpf_abs(&a, 0, D), wp, D)?, &w, wp, D);
            return Ok(mpf_sub(&mpf_log(&mpf_abs(&b, 0, D), wp, D)?, &a, prec, rnd));
        }
        a = mpf_mul(&a, &mpf_exp(&w, wp, D), 0, D);
        return if typ == Gamma {
            mpf_div(&b, &a, prec, rnd)
        } else {
            mpf_div(&a, &b, prec, rnd)
        };
    }
    match (typ, &rf) {
        (Gamma, Some(r)) => mpf_div(&mpf_exp(&w, wp, D), r, prec, rnd),
        (Gamma, None) => Ok(mpf_exp(&w, prec, rnd)),
        (Reciprocal, Some(r)) => mpf_div(r, &mpf_exp(&w, wp, D), prec, rnd),
        (Reciprocal, None) => Ok(mpf_exp(&mpf_neg(&w, 0, D), prec, rnd)),
        (_, Some(r)) => Ok(mpf_sub(&w, &mpf_log(r, wp, D)?, prec, rnd)),
        (_, None) => Ok(mpf_pos(&w, prec, rnd)),
    }
}

/// `mpc_gamma` and `mpc_loggamma` on the negative real axis: the imaginary
/// part of log-gamma is a multiple of pi.
fn log_negative_axis(a: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    let re = mpf_gamma(a, prec, rnd, Log)?;
    let n = rshift(&-&a.man, -a.e());
    let im = mpf_mul_int(&mpf_pi(prec + 10, D), &n, prec, rnd);
    Ok((re, im))
}

/// `mpc_gamma(z, prec, rnd, type)`.
pub fn mpc_gamma(z: &Mpc, prec: i64, rnd: Rnd, typ: GammaType) -> MpfResult<Mpc> {
    let (a, b) = z;
    if *b == FZERO {
        // Imaginary part on negative half-axis for log-gamma function
        if typ == Log && a.sign == 1 {
            return log_negative_axis(a, prec, rnd);
        }
        return Ok((mpf_gamma(a, prec, rnd, typ)?, FZERO));
    }
    // Some kind of complex inf/nan
    if a.is_special() && *a != FZERO || b.is_special() {
        return Ok((FNAN, FNAN));
    }
    // Initial working precision
    let mut wp = prec + 20;
    let amag = a.mag();
    let bmag = b.mag();
    let mag = if a.man.is_zero() {
        bmag
    } else {
        amag.max(bmag)
    };
    // Close to 0
    if mag < -8 {
        if mag < -wp {
            // 1/gamma(z) = z + euler*z^2 + O(z^3)
            let zz = mpc_mul_mpf(&mpc_mul(z, z, wp, D), &mpf_euler(wp, D), wp, D);
            let v = mpc_add(z, &zz, wp, D);
            return match typ {
                Gamma => mpc_reciprocal(&v, prec, rnd),
                Factorial => mpc_div(z, &v, prec, rnd),
                Reciprocal => Ok(mpc_pos(&v, prec, rnd)),
                Log => Ok(mpc_log(&mpc_reciprocal(&v, prec, D)?, prec, rnd)),
            };
        } else if typ != Factorial {
            wp += -mag;
        }
    }
    let negative = a.sign == 1;
    // Handle huge log-gamma values
    if typ == Log && mag > wp && (!negative || bmag >= amag) {
        let l = mpc_mul(z, &mpc_log(z, wp, D), wp, D);
        return Ok(mpc_sub(&l, z, prec, rnd));
    }
    // From now on, we assume having a gamma function
    if typ == Factorial {
        return mpc_gamma(&(mpf_add(a, &FONE, 0, D), b.clone()), prec, rnd, Gamma);
    }
    let an = to_int(a, None)?.abs();
    let bn = to_int(b, None)?.abs();
    let absn = an.clone().max(bn.clone());
    if typ != Log {
        wp += bitcount(&(&absn * &Int::from(mag)));
    }
    // Reflect to the right half-plane.
    let need_reflection = negative;
    let zorig = z;
    let mut z = if need_reflection {
        mpc_neg(z, 0, D)
    } else {
        z.clone()
    };
    let (a, b) = z.clone();
    // Imaginary part very small compared to real one?
    let mut yfinal: Option<Mpc> = None;
    let mut balance_prec = 0;
    if bmag < -10 {
        // Check z ~= 1 and z ~= 2 for loggamma
        if typ == Log {
            let cancel = |w: &Mpc| {
                if w.0 == FZERO {
                    -bmag
                } else {
                    -w.0.mag().max(bmag)
                }
            };
            let zsub1 = mpc_sub_mpf(&z, &FONE, 0, D);
            let cancel1 = cancel(&zsub1);
            if cancel1 > wp {
                let x = mpc_mul_mpf(&zsub1, &mpf_pi(wp, D), wp, D);
                let x = mpc_mul(&x, &x, wp, D);
                let x = mpc_div_mpf(&x, &int(12), wp, D)?;
                let e = mpf_neg(&mpf_euler(wp, D), 0, D);
                let y = mpc_mul_mpf(&zsub1, &e, wp, D);
                let v = mpc_add(&x, &y, wp, D);
                if !need_reflection {
                    return Ok(mpc_pos(&v, prec, rnd));
                }
                yfinal = Some(v);
            } else if cancel1 > 0 {
                wp += cancel1;
            }
            let zsub2 = mpc_sub_mpf(&z, &int(2), 0, D);
            let cancel2 = cancel(&zsub2);
            if cancel2 > wp {
                let pi = mpf_pi(wp, D);
                let t = mpf_sub(&mpf_mul(&pi, &pi, 0, D), &int(6), 0, D);
                let x = mpc_mul_mpf(&mpc_mul(&zsub2, &zsub2, wp, D), &t, wp, D);
                let x = mpc_div_mpf(&x, &int(12), wp, D)?;
                let e = mpf_sub(&FONE, &mpf_euler(wp, D), 0, D);
                let y = mpc_mul_mpf(&zsub2, &e, wp, D);
                let v = mpc_add(&x, &y, wp, D);
                if !need_reflection {
                    return Ok(mpc_pos(&v, prec, rnd));
                }
                yfinal = Some(v);
            } else if cancel2 > 0 {
                wp += cancel2;
            }
        }
        if bmag < -wp {
            // Compute directly from the real gamma function.
            let pp = 2 * (wp + 10);
            let aabs = mpf_abs(&a, 0, D);
            let eps = mpf_shift(&FONE, amag - wp);
            let x1 = mpf_gamma(&aabs, pp, D, typ)?;
            let x2 = mpf_gamma(&mpf_add(&aabs, &eps, 0, D), pp, D, typ)?;
            let xprime = mpf_div(&mpf_sub(&x2, &x1, pp, D), &eps, pp, D)?;
            let v = (x1, mpf_mul(&b, &xprime, prec, rnd));
            // Note: we still need to use the reflection formula for
            // near-poles, and the correct branch of the log-gamma function
            if !need_reflection {
                return Ok(mpc_pos(&v, prec, rnd));
            }
            yfinal = Some(v);
        } else {
            balance_prec += -bmag;
        }
    }
    wp += balance_prec;
    let n_for_stirling = (GAMMA_STIRLING_BETA * wp as f64) as i64;
    let mut afix = to_fixed(&a, wp);
    let bfix = to_fixed(&b, wp);
    let mut r: Option<Mpc> = None;
    let mut y = (FZERO, FZERO);
    if yfinal.is_none() {
        let zprered = z.clone();
        // Argument reduction
        if absn < n_for_stirling {
            let (an, bn) = (
                an.as_i64().expect("small") as f64,
                bn.as_i64().expect("small") as f64,
            );
            let nn = (1 + n_for_stirling * n_for_stirling) as f64;
            let d = ((nn - bn * bn).powf(0.5) - an) as i64;
            let one = one_fixed(wp);
            let (mut rre, mut rim) = (one.clone(), Int::ZERO);
            for _ in 0..d {
                (rre, rim) = (
                    rshift(&(&(&afix * &rre) - &(&bfix * &rim)), wp),
                    rshift(&(&(&afix * &rim) + &(&bfix * &rre)), wp),
                );
                afix = &afix + &one;
            }
            r = Some((from_man_exp(&rre, -wp, 0, D), from_man_exp(&rim, -wp, 0, D)));
            z = (from_man_exp(&afix, -wp, 0, D), b.clone());
        }
        let (yre, yim) = complex_stirling_series(&afix, &bfix, wp);
        // (z-1/2)*log(z) + S
        let (lre, lim) = mpc_log(&z, wp, D);
        let lre = to_fixed(&lre, wp);
        let lim = to_fixed(&lim, wp);
        let re = rshift(&(&(&lre * &afix) - &(&lim * &bfix)), wp);
        let im = rshift(&(&(&lre * &bfix) + &(&lim * &afix)), wp);
        let yre = &(&re - &rshift(&lre, 1)) + &yre;
        let yim = &(&im - &rshift(&lim, 1)) + &yim;
        y = (from_man_exp(&yre, -wp, 0, D), from_man_exp(&yim, -wp, 0, D));
        if let (Some(r), Log) = (&r, typ) {
            // If re(z) > 0 and abs(z) <= 4, the branches of loggamma(z)
            // and log(gamma(z)) coincide. Otherwise, use the zeroth order
            // Stirling expansion to compute the correct imaginary part.
            y = mpc_sub(&y, &mpc_log(r, wp, D), wp, D);
            let float = |x: &Mpf| to_float(x, false, D).expect("not strict");
            let zfa = float(&zprered.0);
            let zfb = float(&zprered.1);
            let zfabs = zfa.hypot(zfb);
            let yfb = float(&y.1);
            let u = zfb.atan2(zfa);
            // (mpmath's own digits, not EGAMMA)
            #[allow(clippy::approx_constant)]
            let gi = if zfabs <= 0.5 {
                0.577216 * zfb - u
            } else {
                -zfb - 0.5 * u + zfa * u + zfb * zfabs.ln()
            };
            let n = ((gi - yfb) / (2.0 * std::f64::consts::PI) + 0.5).floor() as i64;
            let t = mpf_mul_int(&mpf_pi(wp, D), &Int::from(2 * n), wp, D);
            y.1 = mpf_add(&y.1, &t, wp, D);
        }
    }
    if need_reflection {
        if typ == Log {
            // Reflection formula for the log-gamma function with correct branch
            // http://functions.wolfram.com/GammaBetaErf/LogGamma/16/01/01/0006/
            let mut s1 = mpc_neg(yfinal.as_ref().unwrap_or(&y), 0, D);
            // s -= log(-z)
            let l = mpc_log(&mpc_neg(zorig, 0, D), wp, D);
            s1 = mpc_sub(&s1, &l, wp, D);
            // floor(re(z))
            let rezfloor = mpf_floor(&zorig.0, 0, D);
            let imzsign = mpf_sign(&zorig.1);
            let pi = mpf_pi(wp, D);
            let t = mpf_mul(&pi, &rezfloor, 0, D);
            let t = mpf_mul_int(&t, &Int::from(i64::from(imzsign)), wp, D);
            s1.1 = mpf_add(&s1.1, &t, wp, D);
            s1 = mpc_add_mpf(&s1, &mpf_log(&pi, wp, D)?, wp, D);
            let t = mpc_sin_pi(&mpc_sub_mpf(zorig, &rezfloor, 0, D), wp, D);
            s1 = mpc_sub(&s1, &mpc_log(&t, wp, D), wp, D);
            // (imzsign is not 0: the imaginary part is not zero here)
            return Ok(mpc_pos(&s1, prec, rnd));
        }
        let mut num = mpc_mul(&mpc_sin_pi(zorig, wp, D), zorig, wp, D);
        let mut den = (mpf_neg(&mpf_pi(wp, D), 0, D), FZERO);
        num = match &yfinal {
            Some(v) if typ == Reciprocal => mpc_div(&num, v, wp, D)?,
            Some(v) => mpc_mul(&num, v, wp, D),
            None => mpc_mul(&num, &mpc_exp(&y, wp, D), wp, D),
        };
        if let Some(r) = &r {
            den = mpc_mul(&den, r, wp, D);
        }
        return if typ == Gamma {
            mpc_div(&den, &num, prec, rnd)
        } else {
            mpc_div(&num, &den, prec, rnd)
        };
    }
    match (typ, &r) {
        (Gamma, Some(r)) => mpc_div(&mpc_exp(&y, wp, D), r, prec, rnd),
        (Gamma, None) => Ok(mpc_exp(&y, prec, rnd)),
        (Reciprocal, Some(r)) => mpc_div(r, &mpc_exp(&y, wp, D), prec, rnd),
        (Reciprocal, None) => Ok(mpc_exp(&mpc_neg(&y, 0, D), prec, rnd)),
        _ => Ok(mpc_pos(&y, prec, rnd)),
    }
}

/// `mpf_loggamma(x, prec, rnd)`.
pub fn mpf_loggamma(x: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    if x.sign == 1 {
        return Err(MpfError::ComplexResult("loggamma of a negative number"));
    }
    mpf_gamma(x, prec, rnd, Log)
}

/// `mpc_loggamma(z, prec, rnd)`.
pub fn mpc_loggamma(z: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    if z.1 == FZERO && z.0.sign == 1 {
        return log_negative_axis(&z.0, prec, rnd);
    }
    mpc_gamma(z, prec, rnd, Log)
}

// ---------------------------------------------------------------------
// zeta(s)
// ---------------------------------------------------------------------

/// `1 - 2**(1-s)` for a real `s`.
fn eta_factor(s: &Mpf, wp: i64) -> MpfResult<Mpf> {
    let p = mpf_pow(&FTWO, &mpf_sub(&FONE, s, wp, D), wp, D)?;
    Ok(mpf_sub(&FONE, &p, wp, D))
}

/// `mpf_zeta(s, prec, rnd)`.
pub fn mpf_zeta(s: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    mpf_zeta_alt(s, prec, rnd, false)
}

/// `mpf_altzeta(s, prec, rnd)`.
pub fn mpf_altzeta(s: &Mpf, prec: i64, rnd: Rnd) -> MpfResult<Mpf> {
    mpf_zeta_alt(s, prec, rnd, true)
}

/// `mpf_zeta(s, prec, rnd, alt)`.
fn mpf_zeta_alt(s: &Mpf, prec: i64, rnd: Rnd, alt: bool) -> MpfResult<Mpf> {
    let negative = s.sign == 1;
    if s.man.is_zero() {
        return Ok(if *s == FZERO {
            if alt { FHALF } else { mpf_neg(&FHALF, 0, D) }
        } else if *s == FINF {
            FONE
        } else {
            FNAN
        });
    }
    let mut wp = prec + 20;
    // First term vanishes?
    if !negative && s.mag() as f64 > log2(wp) + 2.0 {
        return Ok(mpf_perturb(&FONE, u8::from(alt), prec, rnd));
    }
    // Optimize for integer arguments
    if s.exp >= 0 {
        let n = to_int(s, None)?
            .as_i64()
            .ok_or_else(|| MpfError::Value("zeta at a huge integer".into()))?;
        if alt {
            if n == 1 {
                return Ok(mpf_ln2(prec, rnd));
            }
            let z = mpf_zeta_int(n, wp, rnd.negative())?;
            return Ok(mpf_mul(&z, &eta_factor(s, wp)?, prec, rnd));
        }
        return mpf_zeta_int(n, prec, rnd);
    }
    // Negative: use the reflection formula
    if negative {
        if alt {
            let q = eta_factor(s, wp)?;
            return Ok(mpf_mul(&mpf_zeta(s, wp, D)?, &q, prec, rnd));
        }
        let y = mpf_sub(&FONE, s, 10 * wp, D);
        let a = mpf_gamma(&y, wp, D, Gamma)?;
        let b = mpf_zeta(&y, wp, D)?;
        let c = mpf_sin_pi(&mpf_shift(s, -1), wp, D);
        let wp2 = wp + s.mag().max(0);
        let pi = mpf_pi(wp + wp2, D);
        let d = mpf_div(&mpf_pow(&mpf_shift(&pi, 1), s, wp2, D)?, &pi, wp2, D)?;
        let cd = mpf_mul(&c, &d, wp, D);
        return Ok(mpf_mul(&a, &mpf_mul(&b, &cd, wp, D), prec, rnd));
    }
    // Near pole
    let r = mpf_sub(&FONE, s, wp, D);
    let pole_dist = -2 * r.mag();
    if pole_dist > wp {
        if alt {
            return Ok(mpf_ln2(prec, rnd));
        }
        let q = mpf_neg(&mpf_div(&FONE, &r, wp, D)?, 0, D);
        return Ok(mpf_add(&q, &mpf_euler(wp, D), prec, rnd));
    }
    wp += pole_dist.max(0);
    // Use Borwein's algorithm
    let n = (wp as f64 / 2.54 + 5.0) as i64;
    let d = borwein_coefficients(n);
    let dn = &d[n as usize];
    let sf = to_fixed(s, wp);
    let ln2 = ln2_fixed(wp);
    let mut t = Int::ZERO;
    for k in 0..n {
        let l = log_int_fixed(&Int::from(k + 1), wp, Some(&ln2));
        let u = mulshift(&-&sf, &l, wp);
        let w = &(&d[k as usize] - dn) * &exp_fixed(&u, wp, Some(&ln2));
        t = if k & 1 == 1 { &t - &w } else { &t + &w };
    }
    let t = from_man_exp(&fdiv(&t, &-dn), -wp, wp, D);
    if alt {
        return Ok(mpf_pos(&t, prec, rnd));
    }
    mpf_div(&t, &eta_factor(s, wp)?, prec, rnd)
}

/// `mpc_zeta(s, prec, rnd)`; `NotImplemented` for a large `s`, where the
/// context switches to the Riemann-Siegel formula.
pub fn mpc_zeta(s: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    mpc_zeta_alt(s, prec, rnd, false)
}

/// `mpc_altzeta(s, prec, rnd)`.
pub fn mpc_altzeta(s: &Mpc, prec: i64, rnd: Rnd) -> MpfResult<Mpc> {
    mpc_zeta_alt(s, prec, rnd, true)
}

/// `mpc_zeta(s, prec, rnd, alt)`.
fn mpc_zeta_alt(s: &Mpc, prec: i64, rnd: Rnd, alt: bool) -> MpfResult<Mpc> {
    let (re, im) = s;
    if *im == FZERO {
        return Ok((mpf_zeta_alt(re, prec, rnd, alt)?, FZERO));
    }
    // slow for large s
    if mpf_gt(&mpc_abs(s, 10, D), &int(prec)) {
        return Err(MpfError::NotImplemented);
    }
    let mut wp = prec + 20;
    // Near pole
    let r = mpc_sub(&MPC_ONE, s, wp, D);
    let dist = mpc_abs(&r, 10, D);
    let pole_dist = -2 * dist.mag();
    if pole_dist > wp {
        if alt {
            let q = mpf_ln2(wp, D);
            let y = mpf_mul(&q, &mpf_euler(wp, D), wp, D);
            let g = mpf_shift(&mpf_mul(&q, &q, wp, D), -1);
            let g = mpf_sub(&y, &g, 0, D);
            let z = mpc_mul_mpf(&r, &mpf_neg(&g, 0, D), wp, D);
            return Ok(mpc_pos(&mpc_add_mpf(&z, &q, wp, D), prec, rnd));
        }
        let q = mpc_neg(&mpc_div(&MPC_ONE, &r, wp, D)?, 0, D);
        let q = mpc_add_mpf(&q, &mpf_euler(wp, D), wp, D);
        return Ok(mpc_pos(&q, prec, rnd));
    }
    wp += pole_dist.max(0);
    // Reflection formula
    if mpf_lt(re, &FZERO) {
        if alt {
            let p = mpc_pow(&MPC_TWO, &mpc_sub(&MPC_ONE, s, wp, D), wp, D)?;
            let q = mpc_sub(&MPC_ONE, &p, wp, D);
            return Ok(mpc_mul(&mpc_zeta(s, wp, D)?, &q, prec, rnd));
        }
        let y = mpc_sub(&MPC_ONE, s, 10 * wp, D);
        let a = mpc_gamma(&y, wp, D, Gamma)?;
        let b = mpc_zeta(&y, wp, D)?;
        let c = mpc_sin_pi(&mpc_shift(s, -1), wp, D);
        let mag = re.mag().max(im.mag());
        let wp2 = wp + mag.max(0);
        let pi = mpf_pi(wp + wp2, D);
        let pi2 = (mpf_shift(&pi, 1), FZERO);
        let d = mpc_div_mpf(&mpc_pow(&pi2, s, wp2, D)?, &pi, wp2, D)?;
        let cd = mpc_mul(&c, &d, wp, D);
        return Ok(mpc_mul(&a, &mpc_mul(&b, &cd, wp, D), prec, rnd));
    }
    let mut n = (wp as f64 / 2.54 + 5.0) as i64;
    let height = to_int(im, None)?.abs().as_i64().expect("at most prec");
    n += (0.9 * height as f64) as i64;
    let d = borwein_coefficients(n);
    let dn = &d[n as usize];
    let sre = to_fixed(re, wp);
    let sim = to_fixed(im, wp);
    let (mut tre, mut tim) = (Int::ZERO, Int::ZERO);
    let one_2wp = one_fixed(2 * wp);
    let critical_line = *re == FHALF;
    let ln2 = ln2_fixed(wp);
    let pi2 = pi_fixed(wp - 1);
    for k in 0..n {
        let k1 = Int::from(k + 1);
        let l = log_int_fixed(&k1, wp, Some(&ln2));
        // A square root is much cheaper than an exp
        let w = if critical_line {
            fdiv(&one_2wp, &isqrt_fast(&(&k1 << (2 * wp) as u64)))
        } else {
            exp_fixed(&mulshift(&-&sre, &l, wp), wp, None)
        };
        let c = &d[k as usize] - dn;
        let w = &w * &if k & 1 == 1 { -c } else { c };
        let (wre, wim) = cos_sin_fixed(&mulshift(&-&sim, &l, wp), wp, Some(&pi2));
        tre = &tre + &mulshift(&w, &wre, wp);
        tim = &tim + &mulshift(&w, &wim, wp);
    }
    let t = (
        from_man_exp(&fdiv(&tre, &-dn), -wp, wp, D),
        from_man_exp(&fdiv(&tim, &-dn), -wp, wp, D),
    );
    if alt {
        return Ok(mpc_pos(&t, prec, rnd));
    }
    // (mpmath uses `r`, which is 1 - s at the first precision)
    let q = mpc_sub(&MPC_ONE, &mpc_pow(&MPC_TWO, &r, wp, D)?, wp, D);
    mpc_div(&t, &q, prec, rnd)
}

// ---------------------------------------------------------------------
// sums of k**(-s)
// ---------------------------------------------------------------------

/// `primesieve(n)`: for each `k <= n` its largest prime factor and that
/// factor's multiplicity, and the primes.
fn primesieve(n: i64) -> (Vec<i64>, Vec<i64>, Vec<usize>) {
    let len = (n + 1) as usize;
    let mut sieve = vec![0; len];
    let mut mult = vec![0; len];
    let primes = list_primes(n);
    for &p in &primes {
        for k in (p..=n).step_by(p as usize) {
            sieve[k as usize] = p;
        }
    }
    for i in 2..len {
        let p = sieve[i];
        let mut m = 1;
        let mut n = i as i64 / p;
        while n % p == 0 {
            n /= p;
            m += 1;
        }
        mult[i] = m;
    }
    (sieve, primes, mult)
}

/// `(a*c - b*d, b*c + a*d) >> wp`.
fn fixed_complex_mul(x: &(Int, Int), t: &(Int, Int), wp: i64) -> (Int, Int) {
    let w = wp as u64;
    (
        &(&(&x.0 * &t.0) - &(&x.1 * &t.1)) >> w,
        &(&(&x.1 * &t.0) + &(&x.0 * &t.1)) >> w,
    )
}

/// `mpc_zetasum(s, a, n, [d], False, prec)[0][0]`: the `d`th derivative of
/// the sum of `k**(-s)` for `a <= k <= a + n`.
pub fn mpc_zetasum(s: &Mpc, a: i64, n: i64, d: i64, prec: i64) -> Mpc {
    let wp = prec + 10;
    let critical_line = s.0 == FHALF;
    let sre = to_fixed(&s.0, wp);
    let sim = to_fixed(&s.1, wp);
    let ln2 = ln2_fixed(wp);
    let pi2 = pi_fixed(wp - 1);
    let one_2wp = one_fixed(2 * wp);
    // k**(-s), and log(k)
    let power = |k: i64| {
        let k = Int::from(k);
        let log = log_int_fixed(&k, wp, Some(&ln2));
        let (cos, sin) = cos_sin_fixed(&mulshift(&-&sim, &log, wp), wp, Some(&pi2));
        let u = if critical_line {
            fdiv(&one_2wp, &isqrt_fast(&(&k << (2 * wp) as u64)))
        } else {
            exp_fixed(&mulshift(&-&sre, &log, wp), wp, None)
        };
        ((mulshift(&u, &cos, wp), mulshift(&u, &sin, wp)), log)
    };
    let (mut xre, mut xim) = (Int::ZERO, Int::ZERO);
    if a > 0 && n > 10 && d == 0 {
        // zetasum_sieved
        let (sieve, primes, mult) = primesieve(a + n);
        let mut basic_powers = rsympy_num::HashMap::default();
        for p in primes {
            if p * 2 > a + n {
                break;
            }
            let (pre, _) = power(p);
            let mut t = pre.clone();
            let mut powers = vec![pre.clone()];
            let m = (((a + n) as f64).ln() / (p as f64).ln() + 0.01) as i64;
            for _ in 1..=m {
                t = fixed_complex_mul(&pre, &t, wp);
                powers.push(t.clone());
            }
            basic_powers.insert(p, powers);
        }
        if a == 1 {
            xre = one_fixed(wp);
        }
        for k in a.max(2)..=a + n {
            let mut p = sieve[k as usize];
            let t = if let Some(powers) = basic_powers.get(&p) {
                let mut k = k;
                let mut m = mult[k as usize];
                let mut t = powers[m - 1].clone();
                loop {
                    k /= p.pow(m as u32);
                    if k == 1 {
                        break;
                    }
                    p = sieve[k as usize];
                    m = mult[k as usize];
                    t = fixed_complex_mul(&basic_powers[&p][m - 1], &t, wp);
                }
                t
            } else {
                power(k).0
            };
            xre = &xre + &t.0;
            xim = &xim + &t.1;
        }
    } else {
        for w in a..=a + n {
            let ((mut re, mut im), log) = power(w);
            if d != 0 {
                let log = pow_fixed(&log, d, wp);
                re = mulshift(&re, &log, wp);
                im = mulshift(&im, &log, wp);
            }
            xre = &xre + &re;
            xim = &xim + &im;
        }
        if d % 2 != 0 {
            xre = -xre;
            xim = -xim;
        }
    }
    (
        from_man_exp(&xre, -wp, prec, Rnd::Nearest),
        from_man_exp(&xim, -wp, prec, Rnd::Nearest),
    )
}

/// `pow_fixed(x, n, wp)`.
fn pow_fixed(x: &Int, mut n: i64, wp: i64) -> Int {
    if n == 1 {
        return x.clone();
    }
    let mut y = one_fixed(wp);
    let mut x = x.clone();
    while n != 0 {
        if n & 1 == 1 {
            y = mulshift(&y, &x, wp);
        }
        x = mulshift(&x, &x, wp);
        n /= 2;
    }
    y
}
