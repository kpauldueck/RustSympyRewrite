//! `sympy.polys.galoistools`: dense univariate polynomials over GF(p), as
//! lists of integers from 0 to p - 1.

use rsympy_ntheory::{factorint, with_nt};
use rsympy_num::Int;

use crate::config::query;
use crate::domain::zz_invert;
use crate::error::{Kind, raise, zero_division};
use crate::zp::{Zp, Zpoly, ints};

/// A polynomial over GF(p).
pub type Gf = Vec<Int>;
/// Factors with their multiplicities.
pub type GfFactors = Vec<(Gf, i64)>;

/// Runs `f` in machine words, if the modulus and the coefficients allow it.
fn in_words<const N: usize, T>(
    polys: [&[Int]; N],
    p: &Int,
    f: impl FnOnce(Zp, [Zpoly; N]) -> T,
) -> Option<T> {
    #[cfg(test)]
    if tests::PLAIN.get() {
        return None;
    }
    let z = Zp::new(p)?;
    let mut words = polys.map(|_| vec![]);
    for (w, f) in words.iter_mut().zip(polys) {
        *w = z.words(f)?;
    }
    Some(f(z, words))
}

fn lists(factors: Vec<(Zpoly, i64)>) -> GfFactors {
    let list = |(f, n): (Zpoly, i64)| (ints(&f), n);
    factors.into_iter().map(list).collect()
}

fn md(a: &Int, p: &Int) -> Int {
    a.py_mod(p).unwrap_or_else(|_| zero_division())
}

fn int(n: i64) -> Int {
    Int::from(n)
}

fn one() -> Gf {
    vec![Int::ONE]
}

fn x() -> Gf {
    vec![Int::ONE, Int::ZERO]
}

fn is_one(f: &[Int]) -> bool {
    f.len() == 1 && f[0].is_one()
}

/// `gf_crt(U, M, K)`: the Chinese remainder theorem.
pub fn gf_crt(u: &[Int], m: &[Int]) -> Int {
    let (p, e, s) = gf_crt1(m);
    gf_crt2(u, m, &p, &e, &s)
}

pub fn gf_crt1(m: &[Int]) -> (Int, Vec<Int>, Vec<Int>) {
    let p = m.iter().fold(Int::ONE, |p, m| p * m);
    let e: Vec<Int> = m
        .iter()
        .map(|m| p.floor_div(m).unwrap_or_else(|_| zero_division()))
        .collect();
    let s = e
        .iter()
        .zip(m)
        .map(|(e, m)| md(&rsympy_ntheory::gcdext(e, m).1, m))
        .collect();
    (p, e, s)
}

pub fn gf_crt2(u: &[Int], m: &[Int], p: &Int, e: &[Int], s: &[Int]) -> Int {
    let mut v = Int::ZERO;
    for i in 0..u.len() {
        v = v + &e[i] * &md(&(&u[i] * &s[i]), &m[i]);
    }
    md(&v, p)
}

/// `gf_int(a, p)`: the symmetric representative.
pub fn gf_int(a: &Int, p: &Int) -> Int {
    if *a <= p.floor_div(&int(2)).expect("2") {
        a.clone()
    } else {
        a - p
    }
}

/// `gf_degree(f)`: -1 for zero.
pub fn gf_degree(f: &[Int]) -> i64 {
    f.len() as i64 - 1
}

pub fn gf_strip(f: Gf) -> Gf {
    match f.iter().position(|c| !c.is_zero()) {
        Some(0) => f,
        Some(i) => f[i..].to_vec(),
        None => vec![],
    }
}

pub fn gf_trunc(f: &[Int], p: &Int) -> Gf {
    gf_strip(f.iter().map(|a| md(a, p)).collect())
}

pub fn gf_to_int_poly(f: &[Int], p: &Int) -> Gf {
    f.iter().map(|c| gf_int(c, p)).collect()
}

pub fn gf_neg(f: &[Int], p: &Int) -> Gf {
    f.iter().map(|c| md(&-c, p)).collect()
}

pub fn gf_add_ground(f: &[Int], a: &Int, p: &Int) -> Gf {
    let last = f.last().cloned().unwrap_or(Int::ZERO);
    let a = md(&(last + a), p);
    if f.len() > 1 {
        let mut g = f.to_vec();
        g[f.len() - 1] = a;
        return g;
    }
    if a.is_zero() { vec![] } else { vec![a] }
}

pub fn gf_sub_ground(f: &[Int], a: &Int, p: &Int) -> Gf {
    gf_add_ground(f, &-a, p)
}

pub fn gf_mul_ground(f: &[Int], a: &Int, p: &Int) -> Gf {
    if a.is_zero() {
        return vec![];
    }
    f.iter().map(|b| md(&(a * b), p)).collect()
}

pub fn gf_quo_ground(f: &[Int], a: &Int, p: &Int) -> Gf {
    gf_mul_ground(f, &zz_invert(a, p), p)
}

pub fn gf_add(f: &[Int], g: &[Int], p: &Int) -> Gf {
    if f.is_empty() {
        return g.to_vec();
    }
    if g.is_empty() {
        return f.to_vec();
    }
    let k = f.len().abs_diff(g.len());
    let (long, short) = if f.len() > g.len() { (f, g) } else { (g, f) };
    let mut h = long[..k].to_vec();
    h.extend(long[k..].iter().zip(short).map(|(a, b)| md(&(a + b), p)));
    if k == 0 { gf_strip(h) } else { h }
}

pub fn gf_sub(f: &[Int], g: &[Int], p: &Int) -> Gf {
    if g.is_empty() {
        return f.to_vec();
    }
    if f.is_empty() {
        return gf_neg(g, p);
    }
    let k = f.len().abs_diff(g.len());
    let (mut h, f, g) = if f.len() > g.len() {
        (f[..k].to_vec(), &f[k..], g)
    } else {
        (gf_neg(&g[..k], p), f, &g[k..])
    };
    h.extend(f.iter().zip(g).map(|(a, b)| md(&(a - b), p)));
    if k == 0 { gf_strip(h) } else { h }
}

pub fn gf_mul(f: &[Int], g: &[Int], p: &Int) -> Gf {
    rsympy_num::limit::tick();
    if f.is_empty() || g.is_empty() {
        return vec![];
    }
    if let Some(h) = in_words([f, g], p, |z, [f, g]| ints(&z.mul(&f, &g))) {
        return h;
    }
    let (df, dg) = (f.len() - 1, g.len() - 1);
    let span = |i: usize| i.saturating_sub(dg)..=i.min(df);
    let h = (0..=df + dg).map(|i| {
        let mut s = Int::ZERO;
        for j in span(i) {
            s = s + &f[j] * &g[i - j];
        }
        md(&s, p)
    });
    gf_strip(h.collect())
}

pub fn gf_sqr(f: &[Int], p: &Int) -> Gf {
    gf_mul(f, f, p)
}

pub fn gf_sub_mul(f: &[Int], g: &[Int], h: &[Int], p: &Int) -> Gf {
    gf_sub(f, &gf_mul(g, h, p), p)
}

pub fn gf_add_mul(f: &[Int], g: &[Int], h: &[Int], p: &Int) -> Gf {
    gf_add(f, &gf_mul(g, h, p), p)
}

/// `gf_expand((lc, F), p, K)`.
pub fn gf_expand(lc: &Int, factors: &[(Gf, i64)], p: &Int) -> Gf {
    factors.iter().fold(vec![lc.clone()], |g, (f, k)| {
        gf_mul(&g, &gf_pow(f, *k, p), p)
    })
}

pub fn gf_div(f: &[Int], g: &[Int], p: &Int) -> (Gf, Gf) {
    rsympy_num::limit::tick();
    if g.is_empty() {
        zero_division();
    }
    if f.len() < g.len() {
        return (vec![], f.to_vec());
    }
    let words = in_words([f, g], p, |z, [f, g]| z.div(&f, &g));
    if let Some((q, r)) = words {
        return (ints(&q), ints(&r));
    }
    let inv = zz_invert(&g[0], p);
    let (df, dg) = (f.len() - 1, g.len() - 1);
    let dq = df - dg;
    let mut h = f.to_vec();
    for i in 0..=df {
        let mut c = h[i].clone();
        for j in dg.saturating_sub(i)..(df - i + 1).min(dg) {
            c = c - &h[i + j - dg] * &g[dg - j];
        }
        if i <= dq {
            c = c * &inv;
        }
        h[i] = md(&c, p);
    }
    let r = h.split_off(dq + 1);
    (h, gf_strip(r))
}

pub fn gf_rem(f: &[Int], g: &[Int], p: &Int) -> Gf {
    rsympy_num::limit::tick();
    gf_div(f, g, p).1
}

pub fn gf_quo(f: &[Int], g: &[Int], p: &Int) -> Gf {
    gf_div(f, g, p).0
}

pub fn gf_exquo(f: &[Int], g: &[Int], p: &Int) -> Gf {
    let (q, r) = gf_div(f, g, p);
    if !r.is_empty() {
        crate::densearith::exact_failed();
    }
    q
}

pub fn gf_lshift(f: &[Int], n: usize) -> Gf {
    let mut f = f.to_vec();
    if !f.is_empty() {
        f.extend(std::iter::repeat_n(Int::ZERO, n));
    }
    f
}

/// `gf_rshift(f, n, K)`.
pub fn gf_rshift(f: &[Int], n: usize) -> (Gf, Gf) {
    let cut = f.len().saturating_sub(n);
    (f[..cut].to_vec(), f[cut..].to_vec())
}

pub fn gf_pow(f: &[Int], n: i64, p: &Int) -> Gf {
    if n == 0 {
        return one();
    }
    let (mut f, mut n, mut h) = (f.to_vec(), n, one());
    if n == 1 {
        return f;
    }
    loop {
        if n & 1 == 1 {
            h = gf_mul(&h, &f, p);
        }
        n >>= 1;
        if n == 0 {
            return h;
        }
        f = gf_sqr(&f, p);
    }
}

/// `gf_pow_mod(f, n, g, p, K)`: `f**n` modulo g.
pub fn gf_pow_mod(f: &[Int], n: &Int, g: &[Int], p: &Int) -> Gf {
    if !g.is_empty()
        && !n.is_negative()
        && let Some(h) = in_words([f, g], p, |z, [f, g]| ints(&z.pow_mod(&f, n, &g)))
    {
        return h;
    }
    if n.is_zero() {
        return one();
    }
    if n.is_one() {
        return gf_rem(f, g, p);
    }
    let (mut f, mut h) = (f.to_vec(), one());
    let bits = n.bit_length();
    for i in 0..bits {
        if n.bit(i) {
            h = gf_rem(&gf_mul(&h, &f, p), g, p);
        }
        if i + 1 < bits {
            f = gf_rem(&gf_sqr(&f, p), g, p);
        }
    }
    h
}

/// `gf_frobenius_monomial_base(g, p, K)`: `x**(i*p)` modulo g.
pub fn gf_frobenius_monomial_base(g: &[Int], p: &Int) -> Vec<Gf> {
    let n = g.len().saturating_sub(1);
    if n == 0 {
        return vec![];
    }
    let mut b = vec![one()];
    if *p < int(n as i64) {
        let Some(shift) = p.as_usize() else {
            crate::error::not_ported("gf_frobenius_monomial_base with a negative p")
        };
        for i in 1..n {
            b.push(gf_rem(&gf_lshift(&b[i - 1], shift), g, p));
        }
    } else if n > 1 {
        b.push(gf_pow_mod(&x(), p, g, p));
        for i in 2..n {
            b.push(gf_rem(&gf_mul(&b[i - 1], &b[1], p), g, p));
        }
    }
    b
}

pub fn gf_frobenius_map(f: &[Int], g: &[Int], b: &[Gf], p: &Int) -> Gf {
    let f = if f.len() >= g.len() {
        gf_rem(f, g, p)
    } else {
        f.to_vec()
    };
    let Some(last) = f.last() else {
        return vec![];
    };
    let mut sf = vec![last.clone()];
    for i in 1..f.len() {
        let v = gf_mul_ground(&b[i], &f[f.len() - 1 - i], p);
        sf = gf_add(&sf, &v, p);
    }
    // (a constant term 0 stays: gf_add strips only what it adds)
    sf
}

fn gf_pow_pnm1d2(f: &[Int], n: i64, g: &[Int], b: &[Gf], p: &Int) -> Gf {
    let f = gf_rem(f, g, p);
    let (mut h, mut r) = (f.clone(), f);
    for _ in 1..n {
        h = gf_frobenius_map(&h, g, b, p);
        r = gf_rem(&gf_mul(&r, &h, p), g, p);
    }
    let e = (p - &Int::ONE).floor_div(&int(2)).expect("2");
    gf_pow_mod(&r, &e, g, p)
}

pub fn gf_gcd(f: &[Int], g: &[Int], p: &Int) -> Gf {
    if let Some(h) = in_words([f, g], p, |z, [f, g]| ints(&z.gcd(&f, &g))) {
        return h;
    }
    let (mut f, mut g) = (f.to_vec(), g.to_vec());
    while !g.is_empty() {
        let r = gf_rem(&f, &g, p);
        (f, g) = (g, r);
    }
    gf_monic(&f, p).1
}

pub fn gf_lcm(f: &[Int], g: &[Int], p: &Int) -> Gf {
    if f.is_empty() || g.is_empty() {
        return vec![];
    }
    let h = gf_quo(&gf_mul(f, g, p), &gf_gcd(f, g, p), p);
    gf_monic(&h, p).1
}

pub fn gf_cofactors(f: &[Int], g: &[Int], p: &Int) -> (Gf, Gf, Gf) {
    if f.is_empty() && g.is_empty() {
        return (vec![], vec![], vec![]);
    }
    let h = gf_gcd(f, g, p);
    let (cf, cg) = (gf_quo(f, &h, p), gf_quo(g, &h, p));
    (h, cf, cg)
}

/// `gf_gcdex(f, g, p, K)`: `(s, t, h)` with `s*f + t*g = h`.
pub fn gf_gcdex(f: &[Int], g: &[Int], p: &Int) -> (Gf, Gf, Gf) {
    if f.is_empty() && g.is_empty() {
        return (one(), vec![], vec![]);
    }
    if !f.is_empty()
        && !g.is_empty()
        && let Some(h) = in_words([f, g], p, |z, [f, g]| {
            let (s, t, h) = z.gcdex(&f, &g);
            (ints(&s), ints(&t), ints(&h))
        })
    {
        return h;
    }
    let ((p0, mut r0), (p1, mut r1)) = (gf_monic(f, p), gf_monic(g, p));
    if f.is_empty() {
        return (vec![], vec![zz_invert(&p1, p)], r1);
    }
    if g.is_empty() {
        return (vec![zz_invert(&p0, p)], vec![], r0);
    }
    let (mut s0, mut s1) = (vec![zz_invert(&p0, p)], vec![]);
    let (mut t0, mut t1) = (vec![], vec![zz_invert(&p1, p)]);
    loop {
        let (q, r) = gf_div(&r0, &r1, p);
        if r.is_empty() {
            return (s1, t1, r1);
        }
        let (lc, m) = gf_monic(&r, p);
        (r0, r1) = (r1, m);
        let inv = zz_invert(&lc, p);
        let s = gf_mul_ground(&gf_sub_mul(&s0, &s1, &q, p), &inv, p);
        let t = gf_mul_ground(&gf_sub_mul(&t0, &t1, &q, p), &inv, p);
        (s0, s1) = (s1, s);
        (t0, t1) = (t1, t);
    }
}

pub fn gf_monic(f: &[Int], p: &Int) -> (Int, Gf) {
    match f.first() {
        None => (Int::ZERO, vec![]),
        Some(lc) if lc.is_one() => (Int::ONE, f.to_vec()),
        Some(lc) => (lc.clone(), gf_quo_ground(f, lc, p)),
    }
}

pub fn gf_diff(f: &[Int], p: &Int) -> Gf {
    let n = f.len().saturating_sub(1);
    let h = (0..n).map(|i| md(&(&f[i] * &int((n - i) as i64)), p));
    gf_strip(h.collect())
}

pub fn gf_eval(f: &[Int], a: &Int, p: &Int) -> Int {
    f.iter().fold(Int::ZERO, |r, c| md(&(r * a + c), p))
}

pub fn gf_compose(f: &[Int], g: &[Int], p: &Int) -> Gf {
    if g.len() <= 1 {
        let a = g.first().cloned().unwrap_or(Int::ZERO);
        return gf_strip(vec![gf_eval(f, &a, p)]);
    }
    let Some((first, rest)) = f.split_first() else {
        return vec![];
    };
    rest.iter().fold(vec![first.clone()], |h, c| {
        gf_add_ground(&gf_mul(&h, g, p), c, p)
    })
}

/// `gf_compose_mod(g, h, f, p, K)`: `g(h)` modulo f.
pub fn gf_compose_mod(g: &[Int], h: &[Int], f: &[Int], p: &Int) -> Gf {
    let Some((first, rest)) = g.split_first() else {
        return vec![];
    };
    rest.iter().fold(vec![first.clone()], |comp, a| {
        gf_rem(&gf_add_ground(&gf_mul(&comp, h, p), a, p), f, p)
    })
}

/// `gf_trace_map(a, b, c, n, f, p, K)`.
pub fn gf_trace_map(a: &[Int], b: &[Int], c: &[Int], mut n: i64, f: &[Int], p: &Int) -> (Gf, Gf) {
    let mut u = gf_compose_mod(a, b, f, p);
    let mut v = b.to_vec();
    let (mut big_u, mut big_v) = if n & 1 == 1 {
        (gf_add(a, &u, p), b.to_vec())
    } else {
        (a.to_vec(), c.to_vec())
    };
    n >>= 1;
    while n > 0 {
        u = gf_add(&u, &gf_compose_mod(&u, &v, f, p), p);
        v = gf_compose_mod(&v, &v, f, p);
        if n & 1 == 1 {
            big_u = gf_add(&big_u, &gf_compose_mod(&u, &big_v, f, p), p);
            big_v = gf_compose_mod(&v, &big_v, f, p);
        }
        n >>= 1;
    }
    (gf_compose_mod(a, &big_v, f, p), big_u)
}

fn gf_trace_map_frobenius(f: &[Int], n: i64, g: &[Int], b: &[Gf], p: &Int) -> Gf {
    let f = gf_rem(f, g, p);
    let (mut h, mut r) = (f.clone(), f);
    for _ in 1..n {
        h = gf_frobenius_map(&h, g, b, p);
        r = gf_rem(&gf_add(&r, &h, p), g, p);
    }
    r
}

/// `gf_random(n, p, K)`: from `sympy.core.random.uniform(0, p)`.
pub fn gf_random(n: i64, p: &Int) -> Gf {
    let width = p
        .to_f64()
        .unwrap_or_else(|| raise(Kind::OverflowError, "int too large to convert to float"));
    let mut f = one();
    with_nt(|nt| {
        for _ in 0..n {
            let u = 0.0 + width * nt.rng.random();
            f.push(Int::from_f64_trunc(u).expect("a finite number"));
        }
    });
    f
}

pub fn gf_irreducible(n: i64, p: &Int) -> Gf {
    loop {
        let f = gf_random(n, p);
        if gf_irreducible_p(&f, p) {
            return f;
        }
    }
}

pub fn gf_irred_p_ben_or(f: &[Int], p: &Int) -> bool {
    let n = gf_degree(f);
    if n <= 1 {
        return true;
    }
    let f = gf_monic(f, p).1;
    let b = if n < 5 {
        vec![]
    } else {
        gf_frobenius_monomial_base(&f, p)
    };
    let first = if n < 5 {
        gf_pow_mod(&x(), p, &f, p)
    } else {
        gf_frobenius_map(&x(), &f, &b, p)
    };
    let mut h = first.clone();
    for _ in 0..n / 2 {
        if !is_one(&gf_gcd(&f, &gf_sub(&h, &x(), p), p)) {
            return false;
        }
        h = if n < 5 {
            gf_compose_mod(&h, &first, &f, p)
        } else {
            gf_frobenius_map(&h, &f, &b, p)
        };
    }
    true
}

pub fn gf_irred_p_rabin(f: &[Int], p: &Int) -> bool {
    let n = gf_degree(f);
    if n <= 1 {
        return true;
    }
    let f = gf_monic(f, p).1;
    let primes = with_nt(|nt| factorint(nt, &int(n), &Default::default()));
    let indices: Vec<i64> = primes
        .keys()
        .map(|d| n / d.as_i64().expect("a divisor of n"))
        .collect();
    let b = gf_frobenius_monomial_base(&f, p);
    let mut h = b[1].clone();
    for i in 1..n {
        if indices.contains(&i) && !is_one(&gf_gcd(&f, &gf_sub(&h, &x(), p), p)) {
            return false;
        }
        h = gf_frobenius_map(&h, &f, &b, p);
    }
    h == x()
}

pub fn gf_irreducible_p(f: &[Int], p: &Int) -> bool {
    let method = query(|c| c.gf_irred_method.to_string());
    match method.as_str() {
        "ben-or" => gf_irred_p_ben_or(f, p),
        "rabin" => gf_irred_p_rabin(f, p),
        // _irred_methods[method]
        other => raise(Kind::KeyError, format!("'{other}'")),
    }
}

pub fn gf_sqf_p(f: &[Int], p: &Int) -> bool {
    if let Some(h) = in_words([f], p, |z, [f]| z.sqf_p(&f)) {
        return h;
    }
    let f = gf_monic(f, p).1;
    f.is_empty() || is_one(&gf_gcd(&f, &gf_diff(&f, p), p))
}

pub fn gf_sqf_part(f: &[Int], p: &Int) -> Gf {
    let factors = gf_sqf_list(f, p, false).1;
    factors.iter().fold(one(), |g, (f, _)| gf_mul(&g, f, p))
}

/// `gf_sqf_list(f, p, K, all)`.
pub fn gf_sqf_list(f: &[Int], p: &Int, all: bool) -> (Int, GfFactors) {
    let (lc, mut f) = gf_monic(f, p);
    let mut factors = vec![];
    if gf_degree(&f) < 1 {
        return (lc, factors);
    }
    if !all && let Some(found) = in_words([&f], p, |z, [f]| lists(z.sqf_list(&f))) {
        return (lc, found);
    }
    let mut n = 1;
    loop {
        let df = gf_diff(&f, p);
        if !df.is_empty() {
            let mut g = gf_gcd(&f, &df, p);
            let mut h = gf_quo(&f, &g, p);
            let mut i = 1;
            while !is_one(&h) {
                let gg = gf_gcd(&g, &h, p);
                let hh = gf_quo(&h, &gg, p);
                if gf_degree(&hh) > 0 {
                    factors.push((hh, i * n));
                }
                g = gf_quo(&g, &gg, p);
                h = gg;
                i += 1;
            }
            if is_one(&g) {
                break;
            }
            f = g;
        }
        let r = p.as_usize().expect("p divides the degree");
        let d = (f.len() - 1) / r;
        f = (0..=d).map(|i| f[i * r].clone()).collect();
        n *= r as i64;
    }
    if all {
        raise(Kind::ValueError, "'all=True' is not supported yet");
    }
    (lc, factors)
}

/// `gf_Qmatrix(f, p, K)`.
pub fn gf_qmatrix(f: &[Int], p: &Int) -> Vec<Vec<Int>> {
    let n = f.len() - 1;
    let r = p.as_usize().expect("a small p");
    let mut q = vec![Int::ZERO; n];
    q[0] = Int::ONE;
    let mut rows = vec![vec![]; n];
    rows[0] = q.clone();
    for i in 1..=(n - 1) * r {
        let c = q[n - 1].clone();
        let mut qq = vec![md(&(-&c * &f[n]), p)];
        for j in 1..n {
            qq.push(md(&(&q[j - 1] - &(&c * &f[n - j])), p));
        }
        if i % r == 0 {
            rows[i / r] = qq.clone();
        }
        q = qq;
    }
    rows
}

/// `gf_Qbasis(Q, p, K)`: a basis of the kernel of `Q - 1`.
pub fn gf_qbasis(q: &[Vec<Int>], p: &Int) -> Vec<Vec<Int>> {
    let mut q = q.to_vec();
    let n = q.len();
    for (k, row) in q.iter_mut().enumerate() {
        row[k] = md(&(&row[k] - &Int::ONE), p);
    }
    for k in 0..n {
        let Some(i) = (k..n).find(|i| !q[k][*i].is_zero()) else {
            continue;
        };
        let inv = zz_invert(&q[k][i], p);
        for row in &mut q {
            row[i] = md(&(&row[i] * &inv), p);
            row.swap(k, i);
        }
        for i in 0..n {
            if i != k {
                let c = q[k][i].clone();
                for row in &mut q {
                    row[i] = md(&(&row[i] - &(&row[k] * &c)), p);
                }
            }
        }
    }
    for (i, row) in q.iter_mut().enumerate() {
        for (j, c) in row.iter_mut().enumerate() {
            *c = md(&(if i == j { &Int::ONE - &*c } else { -&*c }), p);
        }
    }
    q.retain(|r| r.iter().any(|c| !c.is_zero()));
    q
}

/// `_sort_factors(factors, multiple=False)`.
fn sorted(mut factors: Vec<Gf>) -> Vec<Gf> {
    factors.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    factors
}

pub fn gf_berlekamp(f: &[Int], p: &Int) -> Vec<Gf> {
    let v: Vec<Gf> = gf_qbasis(&gf_qmatrix(f, p), p)
        .into_iter()
        .map(|mut v| {
            v.reverse();
            gf_strip(v)
        })
        .collect();
    let mut factors = vec![f.to_vec()];
    for vk in v.iter().skip(1) {
        for mut f in factors.clone() {
            let mut s = Int::ZERO;
            while s < *p {
                let h = gf_gcd(&f, &gf_sub_ground(vk, &s, p), p);
                if !is_one(&h) && h != f {
                    let at = factors.iter().position(|g| *g == f);
                    factors.remove(at.expect("a factor found before"));
                    f = gf_quo(&f, &h, p);
                    factors.extend([f.clone(), h]);
                }
                if factors.len() == v.len() {
                    return sorted(factors);
                }
                s = s + Int::ONE;
            }
        }
    }
    sorted(factors)
}

pub fn gf_ddf_zassenhaus(f: &[Int], p: &Int) -> GfFactors {
    if !f.is_empty()
        && let Some(h) = in_words([f], p, |z, [f]| lists(z.ddf_zassenhaus(&f)))
    {
        return h;
    }
    let (mut i, mut g, mut f) = (1, x(), f.to_vec());
    let mut factors = vec![];
    let mut b = gf_frobenius_monomial_base(&f, p);
    while 2 * i <= gf_degree(&f) {
        g = gf_frobenius_map(&g, &f, &b, p);
        let h = gf_gcd(&f, &gf_sub(&g, &x(), p), p);
        if !is_one(&h) {
            f = gf_quo(&f, &h, p);
            g = gf_rem(&g, &f, p);
            b = gf_frobenius_monomial_base(&f, p);
            factors.push((h, i));
        }
        i += 1;
    }
    if !is_one(&f) {
        let d = gf_degree(&f);
        factors.push((f, d));
    }
    factors
}

pub fn gf_edf_zassenhaus(f: &[Int], n: i64, p: &Int) -> Vec<Gf> {
    if n > 0
        && !f.is_empty()
        && let Some(h) = in_words([f], p, |z, [f]| {
            z.edf_zassenhaus(&f, n, None)
                .iter()
                .map(|f| ints(f))
                .collect()
        })
    {
        return h;
    }
    let mut factors = vec![f.to_vec()];
    if gf_degree(f) <= n {
        return factors;
    }
    if n == 0 {
        raise(
            Kind::ZeroDivisionError,
            "integer division or modulo by zero",
        );
    }
    // (fewer than none of a negative degree)
    let count = (gf_degree(f) / n).max(0) as usize;
    let two = *p == int(2);
    let b = if two {
        vec![]
    } else {
        gf_frobenius_monomial_base(f, p)
    };
    let mut t = x();
    while factors.len() < count {
        let g = if two {
            let (mut h, mut r) = (t.clone(), t.clone());
            for _ in 0..n - 1 {
                r = gf_pow_mod(&r, &int(2), f, p);
                h = gf_add(&h, &r, p);
            }
            t.extend([Int::ZERO, Int::ZERO]);
            gf_gcd(f, &h, p)
        } else {
            let r = gf_random(2 * n - 1, p);
            let h = gf_pow_pnm1d2(&r, n, f, &b, p);
            gf_gcd(f, &gf_sub_ground(&h, &Int::ONE, p), p)
        };
        if !is_one(&g) && g != f {
            factors = gf_edf_zassenhaus(&g, n, p);
            factors.extend(gf_edf_zassenhaus(&gf_quo(f, &g, p), n, p));
        }
    }
    sorted(factors)
}

pub fn gf_ddf_shoup(f: &[Int], p: &Int) -> GfFactors {
    let n = gf_degree(f);
    let k = ((n / 2) as f64).sqrt().ceil() as usize;
    let mut f = f.to_vec();
    let b = gf_frobenius_monomial_base(&f, p);
    let mut u = vec![x(), gf_frobenius_map(&x(), &f, &b, p)];
    for i in 2..=k {
        u.push(gf_frobenius_map(&u[i - 1], &f, &b, p));
    }
    let h = u[k].clone();
    u.truncate(k);
    let mut v = vec![h.clone()];
    for i in 1..k {
        v.push(gf_compose_mod(&v[i - 1], &h, &f, p));
    }
    let mut factors = vec![];
    for (i, v) in v.iter().enumerate() {
        let mut h = one();
        for u in &u {
            h = gf_rem(&gf_mul(&h, &gf_sub(v, u, p), p), &f, p);
        }
        let mut g = gf_gcd(&f, &h, p);
        f = gf_quo(&f, &g, p);
        for (j, u) in u.iter().enumerate().rev() {
            let d = gf_gcd(&g, &gf_sub(v, u, p), p);
            g = gf_quo(&g, &d, p);
            if !is_one(&d) {
                factors.push((d, (k * (i + 1) - j) as i64));
            }
        }
    }
    if !is_one(&f) {
        let d = gf_degree(&f);
        factors.push((f, d));
    }
    factors
}

pub fn gf_edf_shoup(f: &[Int], n: i64, p: &Int) -> Vec<Gf> {
    let deg = gf_degree(f);
    if deg == 0 {
        return vec![];
    }
    if deg <= n {
        return vec![f.to_vec()];
    }
    let r = gf_random(deg - 1, p);
    let mut factors = vec![];
    if *p == int(2) {
        let h = gf_pow_mod(&x(), p, f, p);
        let t = gf_trace_map(&r, &h, &x(), n - 1, f, p).1;
        let h1 = gf_gcd(f, &t, p);
        let h2 = gf_quo(f, &h1, p);
        factors.extend(gf_edf_shoup(&h1, n, p));
        factors.extend(gf_edf_shoup(&h2, n, p));
    } else {
        let b = gf_frobenius_monomial_base(f, p);
        let t = gf_trace_map_frobenius(&r, n, f, &b, p);
        let e = (p - &Int::ONE).floor_div(&int(2)).expect("2");
        let h = gf_pow_mod(&t, &e, f, p);
        let h1 = gf_gcd(f, &h, p);
        let h2 = gf_gcd(f, &gf_sub_ground(&h, &Int::ONE, p), p);
        let h3 = gf_quo(f, &gf_mul(&h1, &h2, p), p);
        for h in [h1, h2, h3] {
            factors.extend(gf_edf_shoup(&h, n, p));
        }
    }
    sorted(factors)
}

pub fn gf_zassenhaus(f: &[Int], p: &Int) -> Vec<Gf> {
    if !f.is_empty()
        && let Some(h) = in_words([f], p, |z, [f]| {
            z.zassenhaus(&f).iter().map(|f| ints(f)).collect()
        })
    {
        return h;
    }
    let parts = gf_ddf_zassenhaus(f, p);
    let split = |(f, n): &(Gf, i64)| gf_edf_zassenhaus(f, *n, p);
    sorted(parts.iter().flat_map(split).collect())
}

pub fn gf_shoup(f: &[Int], p: &Int) -> Vec<Gf> {
    let parts = gf_ddf_shoup(f, p);
    let split = |(f, n): &(Gf, i64)| gf_edf_shoup(f, *n, p);
    sorted(parts.iter().flat_map(split).collect())
}

/// `gf_factor_sqf(f, p, K, method)`.
pub fn gf_factor_sqf(f: &[Int], p: &Int, method: Option<&str>) -> (Int, Vec<Gf>) {
    let (lc, f) = gf_monic(f, p);
    if gf_degree(&f) < 1 {
        return (lc, vec![]);
    }
    let method = match method {
        Some(m) => m.to_string(),
        None => query(|c| c.gf_factor_method.clone()),
    };
    let factors = match method.as_str() {
        "berlekamp" => gf_berlekamp(&f, p),
        "zassenhaus" => gf_zassenhaus(&f, p),
        "shoup" => gf_shoup(&f, p),
        m => raise(Kind::KeyError, format!("'{m}'")),
    };
    (lc, factors)
}

pub fn gf_factor(f: &[Int], p: &Int) -> (Int, GfFactors) {
    let (lc, f) = gf_monic(f, p);
    if gf_degree(&f) < 1 {
        return (lc, vec![]);
    }
    let mut factors = vec![];
    for (g, n) in gf_sqf_list(&f, p, false).1 {
        for h in gf_factor_sqf(&g, p, None).1 {
            factors.push((h, n));
        }
    }
    factors.sort_by(|(f, n), (g, m)| (f.len(), n).cmp(&(g.len(), m)).then_with(|| f.cmp(g)));
    (lc, factors)
}

pub fn gf_value(f: &[Int], a: &Int) -> Int {
    f.iter().fold(Int::ZERO, |r, c| r * a + c)
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::fmt::Debug;

    use super::*;
    use crate::kernels::tests::Dice;

    thread_local! {
        /// Whether to go without machine words.
        pub static PLAIN: Cell<bool> = const { Cell::new(false) };
    }

    /// The same result and the same random numbers with and without words.
    fn both<T: PartialEq + Debug>(seed: u64, f: impl Fn() -> T) {
        let run = |plain: bool| {
            PLAIN.set(plain);
            with_nt(|nt| nt.rng.seed(&int(seed as i64)));
            let out = f();
            PLAIN.set(false);
            (out, with_nt(|nt| nt.rng.random()))
        };
        assert_eq!(run(false), run(true));
    }

    #[test]
    fn words_agree_with_integers() {
        let mut dice = Dice(0x0dd_ba11_c0de_f00d);
        let primes = [
            2,
            3,
            5,
            7,
            11,
            101,
            1009,
            65_537,
            2_147_483_647,
            4_294_967_311,
        ];
        let large = [(1 << 45) - 55, (1 << 54) - 33];
        for round in 0..3000u64 {
            let p = match dice.below(12) {
                i if i < 10 => primes[i],
                i => large[i - 10],
            };
            let p = &int(p);
            let mut one = |n: usize| -> Gf {
                let n = 1 + dice.below(n);
                gf_trunc(&(0..n).map(|_| dice.int(64)).collect::<Vec<_>>(), p)
            };
            let n = [4, 9, 40][round as usize % 3];
            let (f, g, h) = (one(n), one(n), one(n));
            both(round, || gf_mul(&f, &g, p));
            both(round, || gf_gcd(&gf_mul(&f, &h, p), &gf_mul(&g, &h, p), p));
            both(round, || gf_gcdex(&f, &g, p));
            both(round, || gf_sqf_p(&f, p));
            if !g.is_empty() {
                both(round, || gf_div(&f, &g, p));
                both(round, || gf_pow_mod(&f, &int(round as i64), &g, p));
            }
            if n < 40 && f.len() > 1 {
                let (_, f) = gf_monic(&gf_mul(&f, &gf_mul(&h, &h, p), p), p);
                both(round, || gf_sqf_list(&f, p, false));
                both(round, || gf_factor(&f, p));
            }
        }
    }
}
