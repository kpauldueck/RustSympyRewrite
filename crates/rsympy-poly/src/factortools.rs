//! `sympy.polys.factortools`: factorization of dense polynomials.

use std::cmp::Ordering;
use std::sync::Arc;

use rsympy_ntheory::{factorint, isprime, nextprime, with_nt};
use rsympy_num::Int;

use crate::config::query;
use crate::densearith::*;
use crate::densebasic::*;
use crate::densetools::*;
use crate::domain::{AlgField, Dom, cmp_nested};
use crate::el::{Dmp, Dup, El};
use crate::error::{Kind, catch, raise};
use crate::euclidtools::*;
use crate::galoistools as gf;
use crate::hensel;
use crate::sqfreetools::*;
use crate::zp::{self, Zp, Zpoly};

fn int(n: i64) -> Int {
    Int::from(n)
}

fn fdiv(a: &Int, b: &Int) -> Int {
    a.floor_div(b)
        .unwrap_or_else(|_| crate::error::zero_division())
}

fn divisible(a: &Int, b: &Int) -> bool {
    a.py_mod(b)
        .unwrap_or_else(|_| crate::error::zero_division())
        .is_zero()
}

/// `n = m * 2**e` with `0.5 <= m < 1`, m rounded to a float.
fn frexp(n: &Int) -> (f64, u64) {
    let bits = n.bit_length();
    let shift = bits.saturating_sub(64);
    let unit = int(2).pow(shift);
    let (mut top, low) = n.div_mod(&unit).expect("a power of two");
    if !low.is_zero() && top.is_even() {
        top = top + Int::ONE; // sticky
    }
    let m = top.to_f64().expect("64 bits") / 2f64.powi((bits - shift) as i32);
    (m, bits)
}

/// `math.log2(n)` / `math.log(n)` of a positive integer of any size.
fn log_of(n: &Int, f: impl Fn(f64) -> f64) -> f64 {
    match n.to_f64().filter(|x| x.is_finite()) {
        Some(x) => f(x),
        None => {
            let (m, e) = frexp(n);
            f(m) + f(2.0) * e as f64
        }
    }
}

/// `_sort_factors(factors)`: by length, multiplicity and coefficients.
pub fn sort_factors(factors: &mut FactorList, k: &Dom) {
    factors.sort_by(|(f, n), (g, m)| {
        (f.len(), n)
            .cmp(&(g.len(), m))
            .then_with(|| cmp_nested(k, f, g))
    });
}

/// `_sort_factors(factors, multiple=False)`.
pub fn sort_polys(factors: &mut [Dmp], k: &Dom) {
    factors.sort_by(|f, g| f.len().cmp(&g.len()).then_with(|| cmp_nested(k, f, g)));
}

/// `dmp_trial_division(f, factors, u, K)`.
pub fn dmp_trial_division(f: &[El], factors: &[Dmp], u: usize, k: &Dom) -> FactorList {
    let mut f = f.to_vec();
    let mut result = vec![];
    for g in factors {
        let mut n = 0;
        loop {
            let (q, r) = dmp_div(&f, g, u, k);
            if !dmp_zero_p(&r, u) {
                break;
            }
            f = q;
            n += 1;
        }
        if n == 0 {
            raise(Kind::RuntimeError, "trial division failed");
        }
        result.push((g.clone(), n));
    }
    sort_factors(&mut result, k);
    result
}

pub fn dup_trial_division(f: &[El], factors: &[Dup], k: &Dom) -> FactorList {
    dmp_trial_division(f, factors, 0, k)
}

fn binomial(n: i64, r: i64) -> Int {
    if r < 0 || r > n {
        // (also what SymPy gives for n = -1 here, but for r = 0 and -1)
        return if n == -1 && r == 0 {
            Int::ONE
        } else {
            Int::ZERO
        };
    }
    (0..r).fold(Int::ONE, |b, i| fdiv(&(b * int(n - i)), &int(i + 1)))
}

/// `dup_zz_mignotte_bound(f, K)`: the Knuth-Cohen bound.
pub fn dup_zz_mignotte_bound(f: &[El]) -> Int {
    let k = &Dom::ZZ;
    let d = f.len() as i64 - 1;
    let delta = (d + 1).div_euclid(2);
    let delta2 = (delta + 1).div_euclid(2);
    let norm = isqrt(dmp_l2_norm_squared(f, 0, k).as_int());
    let lc = dup_lc(f, k).as_int().abs();
    let bound = binomial(delta - 1, delta2) * norm
        + binomial(delta - 1, delta2 - 1) * lc
        + dup_max_norm(f, k).as_int();
    fdiv(&(bound + Int::ONE), &int(2)) * int(2)
}

pub fn dmp_zz_mignotte_bound(f: &[El], u: usize) -> Int {
    let k = &Dom::ZZ;
    let n: i64 = dmp_degree_list(f, u).iter().sum();
    isqrt(&int(n + 1))
        * int(2).pow(n as u64)
        * dmp_max_norm(f, u, k).as_int()
        * dmp_ground_lc(f, u, k).as_int().abs()
}

/// `dup_zz_hensel_step(m, f, g, h, s, t, K)`.
pub fn dup_zz_hensel_step(
    m: &Int,
    f: &[El],
    g: &[El],
    h: &[El],
    s: &[El],
    t: &[El],
) -> (Dup, Dup, Dup, Dup) {
    let k = &Dom::ZZ;
    let mm = El::Int(m * m);
    let tr = |f: &[El]| dup_trunc(f, &mm, k);
    let mul = |a: &[El], b: &[El]| dup_mul(a, b, k);
    let e = tr(&dmp_sub_mul(f, g, h, 0, k));
    let (q, r) = dup_div(&mul(s, &e), h, k);
    let (q, r) = (tr(&q), tr(&r));
    let u = dup_add(&mul(t, &e), &mul(&q, g), k);
    let (gg, hh) = (tr(&dup_add(g, &u, k)), tr(&dup_add(h, &r, k)));
    let u = dup_add(&mul(s, &gg), &mul(t, &hh), k);
    let b = tr(&dup_sub(&u, &[k.one()], k));
    let (c, d) = dup_div(&mul(s, &b), &hh, k);
    let (c, d) = (tr(&c), tr(&d));
    let u = dup_add(&mul(t, &b), &mul(&c, &gg), k);
    let (ss, tt) = (tr(&dup_sub(s, &d, k)), tr(&dup_sub(t, &u, k)));
    (gg, hh, ss, tt)
}

fn els(f: &[Int]) -> Dup {
    f.iter().cloned().map(El::Int).collect()
}

fn ints(f: &[El]) -> Vec<Int> {
    f.iter().map(|c| c.as_int().clone()).collect()
}

/// `gf_from_int_poly(f, p)`.
fn mod_p(f: &[El], p: &Int) -> Vec<Int> {
    gf::gf_trunc(&ints(f), p)
}

/// `gf_to_int_poly(f, p)`.
fn from_p(f: &[Int], p: &Int) -> Dup {
    els(&gf::gf_to_int_poly(f, p))
}

/// `dup_zz_hensel_lift(p, f, f_list, l, K)`.
pub fn dup_zz_hensel_lift(p: &Int, f: &[El], f_list: &[Dup], l: u64) -> Vec<Dup> {
    if let Some(z) = Zp::new(p) {
        let monic: Vec<Zpoly> = f_list.iter().map(|f| z.trunc(&ints(f))).collect();
        let usual = |g: &Zpoly| g.first() == Some(&1);
        if l > 0 && !divisible(dup_lc(f, &Dom::ZZ).as_int(), p) && monic.iter().all(usual) {
            let pl = p.pow(l);
            let lifted = hensel::lift(&z, &ints(f), &monic, l);
            return lifted.iter().map(|g| from_p(g, &pl)).collect();
        }
    }
    let k = &Dom::ZZ;
    let r = f_list.len();
    let lc = dup_lc(f, k);
    if r == 1 {
        let pl = El::Int(p.pow(l));
        let g = dup_mul_ground(f, &k.gcdex(&lc, &pl).0, k);
        return vec![dup_trunc(&g, &pl, k)];
    }
    let half = r / 2;
    let steps = (l as f64).log2().ceil() as i64;
    let product = |start: Vec<Int>, fs: &[Dup]| {
        fs.iter()
            .fold(start, |g, f| gf::gf_mul(&g, &mod_p(f, p), p))
    };
    let g = product(mod_p(&[lc], p), &f_list[..half]);
    let h = product(mod_p(&f_list[half], p), &f_list[half + 1..]);
    let (s, t, _) = gf::gf_gcdex(&g, &h, p);
    let (mut g, mut h) = (from_p(&g, p), from_p(&h, p));
    let (mut s, mut t) = (from_p(&s, p), from_p(&t, p));
    let mut m = p.clone();
    for _ in 0..steps {
        (g, h, s, t) = dup_zz_hensel_step(&m, f, &g, &h, &s, &t);
        m = &m * &m;
    }
    let mut out = dup_zz_hensel_lift(p, &g, &f_list[..half], l);
    out.extend(dup_zz_hensel_lift(p, &h, &f_list[half..], l));
    out
}

/// Whether the degrees of the factors of `f` modulo a few primes, `p` with
/// the factors `known` and the next ones, leave no degree for a factor over
/// the integers. SymPy doesn't ask this; it saves the lift to a power of `p`
/// and gives what the lift would.
fn irreducible_by_degrees(f: &[El], lc: &Int, p: &Int, known: &[Vec<Int>]) -> bool {
    let n = f.len() - 1;
    if n >= 128 {
        return false;
    }
    // (bit i: whether some of the factors have the degree i together)
    let sums = |degrees: &mut dyn Iterator<Item = usize>| degrees.fold(1u128, |s, d| s | s << d);
    let only_all = 1u128 | 1 << n;
    let f = ints(f);
    let mut left = sums(&mut known.iter().map(|g| g.len() - 1));
    let mut q = p.clone();
    for _ in 0..8 {
        if left == only_all {
            return true;
        }
        q = loop {
            q = &q + &int(2);
            if isprime(&q) && !divisible(lc, &q) {
                break q;
            }
        };
        let z = Zp::new(&q).expect("a small prime");
        let g = z.monic(z.trunc(&f));
        if !z.sqf_p(&g) {
            continue;
        }
        let parts = z.ddf_zassenhaus(&g);
        let degrees = |(h, d): &(Zpoly, i64)| {
            let d = *d as usize;
            std::iter::repeat_n(d, (h.len() - 1) / d)
        };
        left &= sums(&mut parts.iter().flat_map(degrees));
    }
    left == only_all
}

/// `dup_zz_zassenhaus(f, K)`: factors of a primitive square-free f.
pub fn dup_zz_zassenhaus(f: &[El]) -> Vec<Dup> {
    let k = &Dom::ZZ;
    let n = f.len() as u64 - 1;
    if n == 1 {
        return vec![f.to_vec()];
    }
    let a = dup_max_norm(f, k).as_int().clone();
    let b = dup_lc(f, k).as_int().clone();
    let c = Int::from(n + 1).pow(2 * n) * a.pow(2 * n - 1);
    let gamma = (2.0 * log_of(&c, f64::log2)).ceil();
    let bound = (2.0 * gamma * gamma.ln()) as i64;
    let words = ints(f);
    let mut best: Option<(Int, Vec<Vec<Int>>)> = None;
    let mut tried = 0;
    for px in 3..=bound {
        let p = int(px);
        if !isprime(&p) || divisible(&b, &p) {
            continue;
        }
        let z = Zp::new(&p).expect("a small prime");
        let g = z.trunc(&words);
        if !z.sqf_p(&g) {
            continue;
        }
        let factors = gf::gf_factor_sqf(&zp::ints(&g), &p, None).1;
        let count = factors.len();
        if best.as_ref().is_none_or(|(_, f)| count < f.len()) {
            best = Some((p, factors));
        }
        tried += 1;
        if count < 15 || tried > 4 {
            break;
        }
    }
    let Some((p, fsqf)) = best else {
        raise(Kind::ValueError, "min() iterable argument is empty");
    };
    let z = Zp::new(&p).expect("a small prime");
    let modular: Vec<Zpoly> = fsqf.iter().map(|g| z.trunc(g)).collect();
    hensel::factors(f, &z, &modular, || irreducible_by_degrees(f, &b, &p, &fsqf))
}

fn factor_int(n: &Int) -> Vec<(Int, u64)> {
    let f = with_nt(|nt| factorint(nt, n, &Default::default()));
    f.iter().map(|(p, e)| (p.clone(), e)).collect()
}

/// `dup_zz_irreducible_p(f, K)`: Eisenstein's criterion.
pub fn dup_zz_irreducible_p(f: &[El]) -> bool {
    let k = &Dom::ZZ;
    let (lc, tc) = (dup_lc(f, k), dup_tc(f, k));
    let e = dup_content(&f[1..], k);
    e.truthy()
        && factor_int(e.as_int())
            .iter()
            .any(|(p, _)| !divisible(lc.as_int(), p) && !divisible(tc.as_int(), &(p * p)))
}

/// `dup_cyclotomic_p(f, K, irreducible)`.
pub fn dup_cyclotomic_p(f: &[El], k: &Dom, irreducible: bool) -> bool {
    let zz = &Dom::ZZ;
    let f = if k.is_qq() {
        match catch(&[Kind::CoercionFailed], || dup_convert(f, k, zz)) {
            Ok(f) => f,
            Err(_) => return false,
        }
    } else if k.is_zz() {
        f.to_vec()
    } else {
        return false;
    };
    let (lc, tc) = (dup_lc(&f, zz), dup_tc(&f, zz));
    if !lc.as_int().is_one() || !tc.as_int().abs().is_one() {
        return false;
    }
    if !irreducible {
        let (c, factors) = dup_factor_list(&f, zz);
        if c != zz.one() || factors != [(f.clone(), 1)] {
            return false;
        }
    }
    let half = |skip: usize| -> Dup {
        let mut g: Dup = f.iter().rev().skip(skip).step_by(2).cloned().collect();
        g.reverse();
        dup_sqr(&dup_strip(g), zz)
    };
    // the coefficients of the even and odd steps down from the leading one
    let n = f.len() - 1;
    let (g, h) = (half(n % 2), half((n + 1) % 2));
    let abs = |f: Dup| {
        if zz.is_negative(&dup_lc(&f, zz)) {
            dup_neg(&f, zz)
        } else {
            f
        }
    };
    let ff = abs(dup_sub(&g, &dup_lshift(&h, 1, zz), zz));
    if ff == f {
        return true;
    }
    let g = abs(dup_mirror(&f, zz));
    if ff == g && dup_cyclotomic_p(&g, zz, false) {
        return true;
    }
    let g = dup_sqf_part(&ff, zz);
    dup_sqr(&g, zz) == ff && dup_cyclotomic_p(&g, zz, false)
}

/// `dup_zz_cyclotomic_poly(n, K)`.
pub fn dup_zz_cyclotomic_poly(n: &Int, k: &Dom) -> Dup {
    let mut h = vec![k.one(), k.neg(&k.one())];
    for (p, e) in factor_int(n) {
        let p = p.as_i64().expect("a small n");
        h = dup_quo(&dup_inflate(&h, p, k), &h, k);
        h = dup_inflate(&h, p.pow(e as u32 - 1), k);
    }
    h
}

fn cyclotomic_decompose(n: i64, k: &Dom) -> Vec<Dup> {
    let mut all = vec![vec![k.one(), k.neg(&k.one())]];
    for (p, e) in factor_int(&int(n)) {
        let p = p.as_i64().expect("a small n");
        let mut q: Vec<Dup> = all
            .iter()
            .map(|h| dup_quo(&dup_inflate(h, p, k), h, k))
            .collect();
        all.extend(q.iter().cloned());
        for _ in 1..e {
            q = q.iter().map(|q| dup_inflate(q, p, k)).collect();
            all.extend(q.iter().cloned());
        }
    }
    all
}

/// `dup_zz_cyclotomic_factor(f, K)`: the factors of `x**n - 1` or
/// `x**n + 1`.
pub fn dup_zz_cyclotomic_factor(f: &[El]) -> Option<Vec<Dup>> {
    let k = &Dom::ZZ;
    let n = f.len() as i64 - 1;
    if n <= 0 || !f[0].as_int().is_one() {
        return None;
    }
    let tc = f[n as usize].as_int();
    if !tc.abs().is_one() || f[1..n as usize].iter().any(El::truthy) {
        return None;
    }
    let first = cyclotomic_decompose(n, k);
    if !tc.is_one() {
        return Some(first);
    }
    let mut all = cyclotomic_decompose(2 * n, k);
    all.retain(|h| !first.contains(h));
    Some(all)
}

fn positive_primitive(f: &[El], u: usize) -> (El, Dmp) {
    let k = &Dom::ZZ;
    let (c, g) = dmp_ground_primitive(f, u, k);
    if k.is_negative(&dmp_ground_lc(&g, u, k)) {
        (k.neg(&c), dmp_neg(&g, u, k))
    } else {
        (c, g)
    }
}

fn split_sqf(g: &[El]) -> Vec<Dup> {
    let cyclotomic = query(|c| c.use_cyclotomic_factor)
        .then(|| dup_zz_cyclotomic_factor(g))
        .flatten();
    cyclotomic.unwrap_or_else(|| dup_zz_zassenhaus(g))
}

/// `dup_zz_factor_sqf(f, K)`.
pub fn dup_zz_factor_sqf(f: &[El]) -> (El, Vec<Dup>) {
    let (cont, g) = positive_primitive(f, 0);
    match g.len() {
        0 | 1 => return (cont, vec![]),
        2 => return (cont, vec![g]),
        _ => {}
    }
    if query(|c| c.use_irreducible_in_factor) && dup_zz_irreducible_p(&g) {
        return (cont, vec![g]);
    }
    let mut factors = split_sqf(&g);
    sort_polys(&mut factors, &Dom::ZZ);
    (cont, factors)
}

/// `dup_zz_factor(f, K)`.
pub fn dup_zz_factor(f: &[El]) -> (El, FactorList) {
    let k = &Dom::ZZ;
    let (cont, g) = positive_primitive(f, 0);
    match g.len() {
        0 | 1 => return (cont, vec![]),
        2 => return (cont, vec![(g, 1)]),
        _ => {}
    }
    if query(|c| c.use_irreducible_in_factor) && dup_zz_irreducible_p(&g) {
        return (cont, vec![(g, 1)]);
    }
    let h = split_sqf(&dup_sqf_part(&g, k));
    let factors = dup_trial_division(f, &h, k);
    check_degrees(f, 0, &factors);
    (cont, factors)
}

/// `dmp_zz_wang_non_divisors(E, cs, ct, K)`.
pub fn dmp_zz_wang_non_divisors(e: &[El], cs: &El, ct: &El) -> Option<Vec<Int>> {
    let mut result = vec![cs.as_int() * ct.as_int()];
    for q in e {
        let mut q = q.as_int().abs();
        for r in result.iter().rev() {
            let mut r = r.clone();
            while !r.is_one() {
                r = r.gcd(&q);
                q = fdiv(&q, &r);
            }
            if q.is_one() {
                return None;
            }
        }
        result.push(q);
    }
    result.remove(0);
    Some(result)
}

/// `dmp_zz_wang_test_points(f, T, ct, A, u, K)`.
pub fn dmp_zz_wang_test_points(
    f: &[El],
    t: &[(Dmp, i64)],
    ct: &El,
    a: &[El],
    u: usize,
) -> (El, Dup, Vec<El>) {
    test_points(f, t, ct, a, u).unwrap_or_else(|| raise(Kind::EvaluationFailed, "no luck"))
}

fn test_points(
    f: &[El],
    t: &[(Dmp, i64)],
    ct: &El,
    a: &[El],
    u: usize,
) -> Option<(El, Dup, Vec<El>)> {
    let k = &Dom::ZZ;
    let g = dmp_eval_tail(f, a, u, k).into_list();
    // (the leading coefficient is not 0 there)
    if g.len() != f.len() || !dup_sqf_p(&g, k) {
        return None;
    }
    let (c, h) = positive_primitive(&g, 0);
    let e: Vec<El> = t
        .iter()
        .map(|(t, _)| dmp_eval_tail(t, a, u - 1, k))
        .collect();
    dmp_zz_wang_non_divisors(&e, &c, ct)?;
    Some((c, h, e))
}

fn extraneous() -> ! {
    raise(Kind::ExtraneousFactors, "")
}

/// `dmp_zz_wang_lead_coeffs(f, T, cs, E, H, A, u, K)`.
#[allow(clippy::too_many_arguments)] // SymPy's
pub fn dmp_zz_wang_lead_coeffs(
    f: &[El],
    t: &[(Dmp, i64)],
    cs: &El,
    e: &[El],
    h: &[Dup],
    a: &[El],
    u: usize,
) -> (Dmp, Vec<Dup>, Vec<Dmp>) {
    let (k, v) = (&Dom::ZZ, u - 1);
    let mut used = vec![false; e.len()];
    let mut cs = cs.as_int().clone();
    let mut c = vec![];
    for h in h {
        let mut p = dmp_one(v, k);
        let mut d = h[0].as_int() * &cs;
        for i in (0..e.len()).rev() {
            let (mut n, ei) = (0, e[i].as_int());
            while divisible(&d, ei) {
                d = fdiv(&d, ei);
                n += 1;
            }
            if n != 0 {
                p = dmp_mul(&p, &dmp_pow(&t[i].0, n, v, k), v, k);
                used[i] = true;
            }
        }
        c.push(p);
    }
    if used.contains(&false) {
        extraneous();
    }
    let (mut cc, mut hh) = (vec![], vec![]);
    for (c, h) in c.iter().zip(h) {
        let d = dmp_eval_tail(c, a, v, k).as_int().clone();
        let lc = h[0].as_int();
        let mut h = h.clone();
        let factor = if cs.is_one() {
            fdiv(lc, &d)
        } else {
            let g = lc.gcd(&d);
            let (d, factor) = (fdiv(&d, &g), fdiv(lc, &g));
            h = dup_mul_ground(&h, &El::Int(d.clone()), k);
            cs = fdiv(&cs, &d);
            factor
        };
        cc.push(dmp_mul_ground(c, &El::Int(factor), v, k));
        hh.push(h);
    }
    if cs.is_one() {
        return (f.to_vec(), hh, cc);
    }
    let s = El::Int(cs.clone());
    let cc = cc.iter().map(|c| dmp_mul_ground(c, &s, v, k)).collect();
    let hh = hh.iter().map(|h| dup_mul_ground(h, &s, k)).collect();
    let f = dmp_mul_ground(f, &El::Int(cs.pow(h.len() as u64 - 1)), u, k);
    (f, hh, cc)
}

/// `dup_zz_diophantine(F, m, p, K)`.
pub fn dup_zz_diophantine(f: &[Dup], m: usize, p: &Int) -> Vec<Dup> {
    let k = &Dom::ZZ;
    if let [a, b] = f {
        let (f, g) = (mod_p(a, p), mod_p(b, p));
        let (s, t, _) = gf::gf_gcdex(&g, &f, p);
        let (q, s) = gf::gf_div(&gf::gf_lshift(&s, m), &f, p);
        let t = gf::gf_add_mul(&gf::gf_lshift(&t, m), &q, &g, p);
        return vec![from_p(&s, p), from_p(&t, p)];
    }
    let n = f.len();
    let mut g = vec![f[n - 1].clone()];
    for h in f[1..n - 1].iter().rev() {
        g.insert(0, dup_mul(h, &g[0], k));
    }
    let (mut s, mut t) = (vec![], vec![k.one()]);
    for (f, g) in f.iter().zip(&g) {
        let mut st = dmp_zz_diophantine(&[g.clone(), f.clone()], &t, &[], 0, p, 1);
        s.push(st.pop().expect("two polynomials"));
        t = st.pop().expect("two polynomials");
    }
    s.push(t);
    s.iter()
        .zip(f)
        .map(|(s, f)| {
            let s = gf::gf_lshift(&mod_p(s, p), m);
            from_p(&gf::gf_rem(&s, &mod_p(f, p), p), p)
        })
        .collect()
}

fn factorial(n: i64) -> Int {
    (2..=n).fold(Int::ONE, |r, i| r * int(i))
}

/// `dmp_zz_diophantine(F, c, A, d, p, u, K)`; for an empty A, F and c are
/// univariate.
pub fn dmp_zz_diophantine(f: &[Dmp], c: &[El], a: &[El], d: i64, p: &Int, u: usize) -> Vec<Dmp> {
    Diophantine::new(f, a, p, u).solve(c, d)
}

/// The equations of `dmp_zz_diophantine` for given polynomials F, without
/// their right side: what all solutions share is made only once.
enum Diophantine {
    /// In one variable: the solutions for 1, modulo p.
    One {
        p: Int,
        words: Option<(Zp, Vec<[Zpoly; 2]>)>,
        ints: Vec<[gf::Gf; 2]>,
    },
    More {
        pe: El,
        u: usize,
        /// The value of the last variable, and `x - at` there.
        at: El,
        m: Dmp,
        /// The products of all F but one.
        b: Vec<Dmp>,
        /// The same modulo p, if p fits in a word.
        words: Option<Vec<crate::modmul::Terms>>,
        inner: Box<Diophantine>,
    },
}

impl Diophantine {
    fn new(f: &[Dmp], a: &[El], p: &Int, u: usize) -> Diophantine {
        let k = &Dom::ZZ;
        let Some((at, head)) = a.split_last() else {
            let ints: Vec<[gf::Gf; 2]> = dup_zz_diophantine(f, 0, p)
                .iter()
                .zip(f)
                .map(|(s, f)| [mod_p(f, p), mod_p(s, p)])
                .collect();
            let words = Zp::new(p).map(|z| {
                let pair = |[f, s]: &[gf::Gf; 2]| [z.trunc(f), z.trunc(s)];
                (z, ints.iter().map(pair).collect())
            });
            return Diophantine::One {
                p: p.clone(),
                words,
                ints,
            };
        };
        let n = a.len();
        let e = dmp_expand(f, u, k);
        let g: Vec<Dmp> = f
            .iter()
            .map(|f| dmp_eval_in(f, at, n, u, k).into_list())
            .collect();
        let b: Vec<Dmp> = f.iter().map(|f| dmp_quo(&e, f, u, k)).collect();
        let words = (p.as_u64().is_some_and(|m| m > 1 && m < 1 << 62)).then(|| {
            let m = p.as_u64().expect("just seen");
            b.iter()
                .map(|b| crate::modmul::Terms::new(b, u, m))
                .collect()
        });
        Diophantine::More {
            pe: El::Int(p.clone()),
            u,
            at: at.clone(),
            m: dmp_nest(El::List(vec![k.one(), k.neg(at)]), n),
            b,
            words,
            inner: Box::new(Diophantine::new(&g, head, p, u - 1)),
        }
    }

    /// The number of variables less the first one.
    fn values(&self) -> usize {
        match self {
            Diophantine::One { .. } => 0,
            Diophantine::More { inner, .. } => 1 + inner.values(),
        }
    }

    fn solve(&self, c: &[El], d: i64) -> Vec<Dmp> {
        let k = &Dom::ZZ;
        let (pe, u, at, m, b, inner) = match self {
            Diophantine::One { p, words, ints } => return one_variable(c, p, words, ints),
            Diophantine::More {
                pe,
                u,
                at,
                m,
                b,
                words,
                inner,
            } => (pe, *u, at, m, (b, words), inner),
        };
        let (b, words) = b;
        let (n, v) = (self.values(), u - 1);
        let up = |s: Vec<Dmp>| -> Vec<Dmp> { s.iter().map(|s| dmp_raise(s, 1, v)).collect() };
        let mut s = up(inner.solve(&dmp_eval_in(c, at, n, u, k).into_list(), d));
        let mut c = c.to_vec();
        let reduce = |c: &mut Dmp, s: &[Dmp]| {
            if let Some(words) = words {
                let pairs: Vec<(&[El], &crate::modmul::Terms)> =
                    s.iter().map(|s| &s[..]).zip(words).collect();
                if let Some(r) = crate::modmul::sub_mul_trunc(c, &pairs, u, pe.as_int()) {
                    *c = r;
                    return;
                }
            }
            for (s, b) in s.iter().zip(b) {
                *c = dmp_sub_mul(c, s, b, u, k);
            }
            *c = dmp_ground_trunc(c, pe, u, k);
        };
        reduce(&mut c, &s);
        let mut mm = dmp_one(n, k);
        for i in 0..d {
            if dmp_zero_p(&c, u) {
                break;
            }
            mm = dmp_mul(&mm, m, u, k);
            let cc = dmp_diff_eval_in(&c, i + 1, at, n, u, k).into_list();
            if !dmp_zero_p(&cc, v) {
                let cc = dmp_quo_ground(&cc, &El::Int(factorial(i + 1)), v, k);
                let t: Vec<Dmp> = up(inner.solve(&cc, d))
                    .iter()
                    .map(|t| dmp_mul(t, &mm, u, k))
                    .collect();
                for (s, t) in s.iter_mut().zip(&t) {
                    *s = dmp_add(s, t, u, k);
                }
                reduce(&mut c, &t);
            }
        }
        s.iter().map(|s| dmp_ground_trunc(s, pe, u, k)).collect()
    }
}

/// The solutions for `c` from those for 1. (SymPy adds up those for the
/// terms of `c`; that is the same modulo p.)
fn one_variable(
    c: &[El],
    p: &Int,
    words: &Option<(Zp, Vec<[Zpoly; 2]>)>,
    all: &[[gf::Gf; 2]],
) -> Vec<Dup> {
    if let Some((z, all)) = words {
        let c = z.trunc(&ints(c));
        let out = |f: &[u64]| from_p(&zp::ints(f), p);
        if let [[f, s], [g, t]] = &all[..] {
            let (q, s) = z.div(&z.mul(s, &c), f);
            let t = z.add(&z.mul(t, &c), &z.mul(&zp::strip(q), g));
            return vec![out(&s), out(&t)];
        }
        let one = |[f, s]: &[Zpoly; 2]| out(&z.rem(&z.mul(s, &c), f));
        return all.iter().map(one).collect();
    }
    let c = mod_p(c, p);
    if let [[f, s], [g, t]] = all {
        let (q, s) = gf::gf_div(&gf::gf_mul(s, &c, p), f, p);
        let t = gf::gf_add_mul(&gf::gf_mul(t, &c, p), &q, g, p);
        return vec![from_p(&s, p), from_p(&t, p)];
    }
    let one = |[f, s]: &[gf::Gf; 2]| from_p(&gf::gf_rem(&gf::gf_mul(s, &c, p), f, p), p);
    all.iter().map(one).collect()
}

/// `dmp_zz_wang_hensel_lifting(f, H, LC, A, p, u, K)`.
pub fn dmp_zz_wang_hensel_lifting(
    f: &[El],
    h: &[Dup],
    lc: &[Dmp],
    a: &[El],
    p: &Int,
    u: usize,
) -> Vec<Dmp> {
    let (k, n, v) = (&Dom::ZZ, a.len(), u - 1);
    let pe = El::Int(p.clone());
    let mut s = vec![f.to_vec()];
    for (i, a) in a[1..].iter().rev().enumerate() {
        let e = dmp_eval_in(&s[0], a, n - i, u - i, k).into_list();
        s.insert(0, dmp_ground_trunc(&e, &pe, v - i, k));
    }
    let d = *dmp_degree_list(f, u)[1..].iter().max().expect("u > 0");
    let mut h = h.to_vec();
    for w in 1..=n {
        let (s, at) = (&s[w - 1], &a[w - 1]);
        let g = h.clone();
        let (before, after) = (&a[..w - 1], &a[w..]);
        for (h, lc) in h.iter_mut().zip(lc) {
            let lc = dmp_eval_tail(lc, after, v, k).into_list();
            let mut new = vec![El::List(dmp_ground_trunc(&lc, &pe, w - 1, k))];
            new.extend(dmp_raise(&h[1..], 1, w - 1));
            *h = new;
        }
        let m = dmp_nest(El::List(vec![k.one(), k.neg(at)]), w);
        let mut mm = dmp_one(w, k);
        let mut equations = None;
        let mut c = dmp_sub(s, &dmp_expand(&h, w, k), w, k);
        for i in 0..dmp_degree_in(s, w as i64, w) {
            if dmp_zero_p(&c, w) {
                break;
            }
            mm = dmp_mul(&mm, &m, w, k);
            let cc = dmp_diff_eval_in(&c, i + 1, at, w, w, k).into_list();
            if !dmp_zero_p(&cc, w - 1) {
                let cc = dmp_quo_ground(&cc, &El::Int(factorial(i + 1)), w - 1, k);
                let equations =
                    equations.get_or_insert_with(|| Diophantine::new(&g, before, p, w - 1));
                let t = equations.solve(&cc, d);
                for (h, t) in h.iter_mut().zip(&t) {
                    let g = dmp_add_mul(h, &dmp_raise(t, 1, w - 1), &mm, w, k);
                    *h = dmp_ground_trunc(&g, &pe, w, k);
                }
                let r = dmp_sub(s, &dmp_expand(&h, w, k), w, k);
                c = dmp_ground_trunc(&r, &pe, w, k);
            }
        }
    }
    if dmp_expand(&h, u, k) != f {
        extraneous();
    }
    h
}

/// `dmp_zz_wang(f, u, K, mod)`: factors of a primitive square-free f in two
/// or more variables, by the EEZ algorithm.
pub fn dmp_zz_wang(f: &[El], u: usize, modulus: Option<i64>) -> Vec<Dmp> {
    dmp_zz_wang_seeded(f, u, modulus, None)
}

/// The same with the "random" numbers to take (`seed`, a list).
pub fn dmp_zz_wang_seeded(
    f: &[El],
    u: usize,
    modulus: Option<i64>,
    seed: Option<&[Int]>,
) -> Vec<Dmp> {
    struct Config {
        s: Dup,
        cs: El,
        e: Vec<El>,
        h: Vec<Dup>,
        a: Vec<El>,
    }
    let k = &Dom::ZZ;
    let (ct, t) = dmp_zz_factor(f[0].list(), u - 1);
    let p = nextprime(&dmp_zz_mignotte_bound(f, u));
    let mut modulus = modulus.unwrap_or(if u == 1 { 2 } else { 1 });
    let test = |a: &[El]| test_points(f, &t, &ct, a, u);
    let mut configs: Vec<Config> = vec![];
    let mut history: Vec<Vec<El>> = vec![];
    let mut r = None;
    let a = vec![k.zero(); u];
    if let Some((cs, s, e)) = test(&a) {
        let h = dup_zz_factor_sqf(&s).1;
        if h.len() == 1 {
            return vec![f.to_vec()];
        }
        r = Some(h.len());
        configs.push(Config { s, cs, e, h, a });
    }
    let (wanted, tries, step) = query(|c| {
        (
            c.eez_number_of_configs,
            c.eez_number_of_tries,
            c.eez_modulus_step,
        )
    });
    let mut seed = seed.map(|v| v.iter());
    while configs.len() < wanted {
        let mut full = false;
        for _ in 0..tries {
            let a: Vec<El> = with_nt(|nt| {
                let (low, high) = (int(-modulus), int(modulus));
                let mut draw =
                    || match &mut seed {
                        None => (nt.rng.randint(&low, &high))
                            .unwrap_or_else(|_| unreachable!("-m <= m")),
                        // (numbers out of the range are left out)
                        Some(v) => (v.find(|x| (&low..=&high).contains(x)).cloned())
                            .unwrap_or_else(|| {
                                raise(Kind::ValueError, "_randint sequence was too short")
                            }),
                    };
                (0..u).map(|_| El::Int(draw())).collect()
            });
            if history.contains(&a) {
                continue;
            }
            history.push(a.clone());
            let Some((cs, s, e)) = test(&a) else { continue };
            let h = dup_zz_factor_sqf(&s).1;
            let rr = h.len();
            match r {
                Some(r0) if rr > r0 => continue,
                Some(r0) if rr < r0 => {
                    configs.clear();
                    r = Some(rr);
                }
                Some(_) => {}
                None => r = Some(rr),
            }
            if rr == 1 {
                return vec![f.to_vec()];
            }
            configs.push(Config { s, cs, e, h, a });
            if configs.len() == wanted {
                full = true;
                break;
            }
        }
        if !full {
            modulus += step;
        }
    }
    let norm = |c: &Config| dup_max_norm(&c.s, k).as_int().clone();
    let best = configs
        .iter()
        .min_by(|a, b| norm(a).cmp(&norm(b)))
        .expect("at least one configuration");
    let lifted = catch(&[Kind::ExtraneousFactors], || {
        // (SymPy finds this out at the end of a lifting that can take minutes)
        if irreducible_at_sight(f, u) {
            raise(Kind::ExtraneousFactors, "the factors of an irreducible f");
        }
        let (g, h, lc) = dmp_zz_wang_lead_coeffs(f, &t, &best.cs, &best.e, &best.h, &best.a, u);
        dmp_zz_wang_hensel_lifting(&g, &h, &lc, &best.a, &p, u)
    });
    let factors = match lifted {
        Ok(factors) => factors,
        Err(_) if query(|c| c.eez_restart_if_needed) => {
            return dmp_zz_wang(f, u, Some(modulus + 1));
        }
        Err(_) => raise(
            Kind::ExtraneousFactors,
            "we need to restart algorithm with better parameters",
        ),
    };
    factors.iter().map(|f| positive_primitive(f, u).1).collect()
}

/// Whether a primitive `f` is plainly irreducible: `c*m*v + r`, where the
/// variable `v` is neither in the monomial `m` nor in `r`, and no variable
/// of `m` divides `r`.
fn irreducible_at_sight(f: &[El], u: usize) -> bool {
    let terms = dmp_to_dict(f, u);
    (0..=u).any(|v| {
        let mut with = terms.iter().filter(|(m, _)| m[v] != 0);
        let (Some((m, _)), None) = (with.next(), with.next()) else {
            return false;
        };
        m[v] == 1
            && terms.len() > 1
            && (0..=u).all(|w| w == v || m[w] == 0 || terms.iter().any(|(t, _)| t[w] == 0))
    })
}

/// `dmp_zz_factor(f, u, K)`.
pub fn dmp_zz_factor(f: &[El], u: usize) -> (El, FactorList) {
    let k = &Dom::ZZ;
    if u == 0 {
        return dup_zz_factor(f);
    }
    if dmp_zero_p(f, u) {
        return (k.zero(), vec![]);
    }
    let (cont, g) = positive_primitive(f, u);
    if dmp_degree_list(&g, u).iter().all(|d| *d <= 0) {
        return (cont, vec![]);
    }
    let (gg, g) = dmp_primitive(&g, u, k);
    let mut factors = vec![];
    if dmp_degree(&g, u) > 0 {
        let h = dmp_zz_wang(&dmp_sqf_part(&g, u, k), u, None);
        factors = dmp_trial_division(f, &h, u, k);
    }
    for (g, n) in dmp_zz_factor(&gg, u - 1).1 {
        factors.insert(0, (vec![El::List(g)], n));
    }
    check_degrees(f, u, &factors);
    sort_factors(&mut factors, k);
    (cont, factors)
}

/// QQ_I as the algebraic field `QQ<I>`, for factoring.
struct GaussOps;

impl crate::domain::ExOps for GaussOps {
    fn algebraic_field(&self, _: &[crate::Obj]) -> Dom {
        no_expr()
    }

    fn integer(&self, _: &Int) -> crate::Obj {
        no_expr()
    }
    fn binary(&self, _: bool, _: crate::ExBin, _: &crate::Obj, _: &crate::Obj) -> crate::Obj {
        no_expr()
    }
    fn neg(&self, _: bool, _: &crate::Obj) -> crate::Obj {
        no_expr()
    }
    fn abs(&self, _: bool, _: &crate::Obj) -> crate::Obj {
        no_expr()
    }
    fn pow(&self, _: bool, _: &crate::Obj, _: i64) -> crate::Obj {
        no_expr()
    }
    fn sign(&self, _: bool, _: crate::Sign, _: &crate::Obj) -> bool {
        no_expr()
    }
    fn numer_denom(&self, _: &crate::Obj) -> (crate::Obj, crate::Obj) {
        no_expr()
    }
    fn cmp(&self, _: bool, _: &crate::Obj, _: &crate::Obj) -> Ordering {
        no_expr()
    }
    fn to_sympy(&self, _: &Dom, _: &El) -> crate::Obj {
        no_expr()
    }
    fn from_sympy(&self, _: &Dom, _: &crate::Obj) -> El {
        no_expr()
    }
}

fn no_expr() -> ! {
    crate::error::not_ported("expressions in the field QQ<I> of the factorization")
}

fn gauss_field() -> Dom {
    number_field(alg_modulus(&Dom::QQI))
}

/// A field with this modulus for its own use: it makes no expressions.
pub(crate) fn number_field(modulus: Dup) -> Dom {
    let i = crate::Obj::new(crate::el::Name("I".into()));
    Dom::Alg(Arc::new(AlgField {
        ops: &GaussOps,
        orig_ext: vec![i.clone()],
        ext: i,
        alias: None,
        modulus,
        given: None,
        powers: Default::default(),
    }))
}

fn gauss_to_alg(c: &El) -> El {
    match c {
        El::GaussQ(z) => El::Alg(dup_strip(vec![El::Rat(z.1.clone()), El::Rat(z.0.clone())])),
        _ => unreachable!("an element of QQ_I"),
    }
}

fn alg_to_gauss(c: &El) -> El {
    let El::Alg(a) = c else {
        unreachable!("an element of QQ<I>")
    };
    let at = |i: usize| match a.iter().rev().nth(i) {
        Some(El::Rat(q)) => q.clone(),
        _ => rsympy_num::Rational::from_int(Int::ZERO),
    };
    El::GaussQ(Box::new((at(0), at(1))))
}

/// `dmp_qq_i_factor(f, u, K0)`.
pub fn dmp_qq_i_factor(f: &[El], u: usize) -> (El, FactorList) {
    // (the numbers that Wang's algorithm takes from a seeded generator must
    // be those that it takes in SymPy)
    if dmp_ground_p(f, None, u) || with_nt(|nt| nt.seeded) {
        return by_norm(f, u);
    }
    let over = |f: &[El], h: &dyn Fn(&El) -> El| dmp_map(f, u, &h);
    let mut factors: FactorList = (crate::gauss_factor::factors(f, u).iter())
        .map(|(f, i)| (over(f, &gauss_to_alg), *i))
        .collect();
    sort_factors(&mut factors, &gauss_field());
    for (f, _) in &mut factors {
        *f = over(f, &alg_to_gauss);
    }
    (dmp_ground_lc(f, u, &Dom::QQI), factors)
}

/// The same with the norm, as SymPy does it.
pub(crate) fn by_norm(f: &[El], u: usize) -> (El, FactorList) {
    let k1 = gauss_field();
    let (c, factors) = dmp_factor_list(&dmp_map(f, u, &gauss_to_alg), u, &k1);
    let back = |(f, i): (Dmp, i64)| (dmp_map(&f, u, &alg_to_gauss), i);
    (alg_to_gauss(&c), factors.into_iter().map(back).collect())
}

/// `dmp_zz_i_factor(f, u, K0)`.
pub fn dmp_zz_i_factor(f: &[El], u: usize) -> (El, FactorList) {
    let (k0, k1) = (&Dom::ZZI, &Dom::QQI);
    let (mut coeff, factors) = dmp_qq_i_factor(&dmp_convert(f, u, k0, k1), u);
    let mut out = vec![];
    for (g, i) in factors {
        let (denom, num) = dmp_clear_denoms(&g, u, k1, None, false);
        let (content, prim) = dmp_ground_primitive(&dmp_convert(&num, u, k1, k0), u, k0);
        let up = |c: &El| k1.convert_from(&k0.pow(c, i), k0);
        coeff = k1.truediv(&k1.mul(&coeff, &up(&content)), &up(&denom));
        out.push((prim, i));
    }
    (k0.convert(&coeff, k1), out)
}

/// `dmp_ext_factor(f, u, K)`: over an algebraic field, by its norm.
pub fn dmp_ext_factor(f: &[El], u: usize, k: &Dom) -> (El, FactorList) {
    let lc = dmp_ground_lc(f, u, k);
    let ff = dmp_ground_monic(f, u, k);
    if dmp_degree_list(&ff, u).iter().all(|d| *d <= 0) {
        return (lc, vec![]);
    }
    if u == 0 && ff.len() == 2 {
        return (lc, vec![(ff, 1)]);
    }
    let f = dmp_sqf_part(&ff, u, k);
    let dom = k.dom();
    let (s, mut g, r) = dmp_sqf_norm(&f, u, k);
    let norm_factors = dmp_factor_list_include(&r, u, &dom);
    let factors = if norm_factors.len() == 1 {
        if u == 0 {
            let n = dup_degree(&ff) / dup_degree(&f);
            return (lc, vec![(f, n)]);
        }
        vec![f]
    } else {
        let unit = alg_unit(k);
        let a: Vec<El> = s.iter().map(|s| k.mul(&unit, &k.from_i64(*s))).collect();
        let mut out = vec![];
        for (h, _) in &norm_factors {
            let (h, _, rest) = dmp_inner_gcd(&dmp_convert(h, u, &dom, k), &g, u, k);
            g = rest;
            out.push(dmp_shift(&h, &a, u, k));
        }
        out
    };
    let result = dmp_trial_division(&ff, &factors, u, k);
    check_degrees(&ff, u, &result);
    (lc, result)
}

/// `dup_gf_factor(f, K)`.
pub fn dup_gf_factor(f: &[El], k: &Dom) -> (El, FactorList) {
    let (c, factors) = gf::gf_factor(&to_gf(f, k), &k.characteristic());
    let back = |(f, i): &(Vec<Int>, i64)| (from_gf(f, k), *i);
    (k.from_int(&c), factors.iter().map(back).collect())
}

/// The factors of f over a domain with a factorization of its own.
fn factor_over_ring(f: &[El], u: usize, k: &Dom, given: &Dom) -> (El, FactorList) {
    if k.is_zz() {
        if u == 0 {
            return dup_zz_factor(f);
        }
        let (levels, g, v) = dmp_exclude(f, u, k);
        let (c, factors) = dmp_zz_factor(&g, v);
        let back = |(f, i): (Dmp, i64)| (dmp_include(&f, &levels, v, k), i);
        return (c, factors.into_iter().map(back).collect());
    }
    if k.is_poly() {
        let (g, v) = dmp_inject(f, u, k, false);
        let (c, factors) = dmp_factor_list(&g, v, &k.dom());
        let back = |(f, i): (Dmp, i64)| (dmp_eject(&f, v, k, false), i);
        let c = k.convert(&c, &k.dom());
        return (c, factors.into_iter().map(back).collect());
    }
    raise(
        Kind::DomainError,
        format!("factorization not supported over {given:?}"),
    )
}

/// `dmp_factor_list(f, u, K0)`.
pub fn dmp_factor_list(f: &[El], u: usize, k0: &Dom) -> (El, FactorList) {
    crate::factor_memo::factors(f, u, k0, || factor_list(f, u, k0))
}

fn factor_list(f: &[El], u: usize, k0: &Dom) -> (El, FactorList) {
    let (j, f) = if u == 0 {
        let (j, f) = dup_terms_gcd(f);
        (vec![j], f)
    } else {
        dmp_terms_gcd(f, u, k0)
    };
    let (cont, f) = dmp_ground_primitive(&f, u, k0);
    let (coeff, mut factors) = if k0.is_ff() {
        if u > 0 {
            no_multivariate_ff();
        }
        dup_gf_factor(&f, k0)
    } else if k0.is_alg() {
        dmp_ext_factor(&f, u, k0)
    } else if *k0 == Dom::ZZI {
        dmp_zz_i_factor(&f, u)
    } else if *k0 == Dom::QQI {
        dmp_qq_i_factor(&f, u)
    } else {
        let (k, f) = if k0.is_exact() {
            (k0.clone(), f)
        } else {
            let k = k0.get_exact();
            let f = dmp_convert(&f, u, k0, &k);
            (k, f)
        };
        if k.is_field() {
            let r = k.get_ring();
            let (denom, g) = dmp_clear_denoms(&f, u, &k, Some(&r), true);
            let (c, factors) = factor_over_ring(&g, u, &r, &k);
            let mut factors: FactorList = factors
                .into_iter()
                .map(|(f, i)| (dmp_convert(&f, u, &r, &k), i))
                .collect();
            let mut c = k.quo(&k.convert(&c, &r), &k.convert(&denom, &r));
            if !k0.is_exact() {
                for (f, i) in &mut factors {
                    let norm = dmp_max_norm(f, u, &k);
                    *f = dmp_convert(&dmp_quo_ground(f, &norm, u, &k), u, &k, k0);
                    c = k.mul(&c, &k.pow(&norm, *i));
                }
                c = k0.convert(&c, &k);
            }
            (c, factors)
        } else {
            let r = factor_over_ring(&f, u, &k, &k);
            if !k0.is_exact() && cont.truthy() {
                // `coeff*cont`: an element of QQ[x] times one of RR[x]
                raise(
                    Kind::TypeError,
                    "unsupported operand type(s) for *: 'PolyElement' and 'PolyElement'",
                );
            }
            r
        }
    };
    if u == 0 {
        if j[0] != 0 {
            factors.insert(0, (vec![k0.one(), k0.zero()], j[0]));
        }
    } else {
        for (i, j) in j.iter().rev().enumerate() {
            if *j == 0 {
                continue;
            }
            let mut m = vec![0; u + 1];
            m[u - i] = 1;
            let term: Terms = [(m, k0.one())].into_iter().collect();
            factors.insert(0, (dmp_from_dict(&term, u, k0), *j));
        }
    }
    sort_factors(&mut factors, k0);
    (k0.mul(&coeff, &cont), factors)
}

pub fn dup_factor_list(f: &[El], k: &Dom) -> (El, FactorList) {
    dmp_factor_list(f, 0, k)
}

/// `dmp_factor_list_include(f, u, K)`.
pub fn dmp_factor_list_include(f: &[El], u: usize, k: &Dom) -> FactorList {
    let (coeff, mut factors) = dmp_factor_list(f, u, k);
    match factors.first_mut() {
        None => return vec![(dmp_ground(coeff, u), 1)],
        Some((g, _)) => *g = dmp_mul_ground(g, &coeff, u, k),
    }
    factors
}

pub fn dmp_irreducible_p(f: &[El], u: usize, k: &Dom) -> bool {
    match &dmp_factor_list(f, u, k).1[..] {
        [] => true,
        [(_, n)] => *n == 1,
        _ => false,
    }
}
