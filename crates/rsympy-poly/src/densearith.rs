//! `sympy.polys.densearith`: arithmetic of dense recursive polynomials.
//!
//! The `dmp_` functions work at every level; at level 0 they are SymPy's
//! `dup_` functions, which have names of their own here where callers use
//! them.

use crate::densebasic::*;
use crate::domain::Dom;
use crate::el::{Dmp, Dup, El};
use crate::error::{Kind, raise, zero_division};
use crate::{divide, kernels};

fn division_failed(k: &Dom) -> ! {
    raise(
        Kind::PolynomialDivisionFailed,
        format!("couldn't reduce degree in a polynomial division over {k:?}"),
    )
}

pub(crate) fn exact_failed() -> ! {
    raise(Kind::ExactQuotientFailed, "the division is not exact")
}

/// Applies `h` to the coefficients without stripping.
fn each(f: &[El], u: usize, h: &impl Fn(&El) -> El) -> Dmp {
    if u == 0 {
        f.iter().map(h).collect()
    } else {
        f.iter()
            .map(|c| El::List(each(c.list(), u - 1, h)))
            .collect()
    }
}

/// Coefficient arithmetic one level down: `a + b`.
fn el_add(a: &El, b: &El, u: usize, k: &Dom) -> El {
    if u == 0 {
        k.add(a, b)
    } else {
        El::List(dmp_add(a.list(), b.list(), u - 1, k))
    }
}

fn el_sub(a: &El, b: &El, u: usize, k: &Dom) -> El {
    if u == 0 {
        k.sub(a, b)
    } else {
        El::List(dmp_sub(a.list(), b.list(), u - 1, k))
    }
}

fn el_mul(a: &El, b: &El, u: usize, k: &Dom) -> El {
    if u == 0 {
        k.mul(a, b)
    } else {
        El::List(dmp_mul(a.list(), b.list(), u - 1, k))
    }
}

fn el_neg(a: &El, u: usize, k: &Dom) -> El {
    if u == 0 {
        k.neg(a)
    } else {
        El::List(dmp_neg(a.list(), u - 1, k))
    }
}

/// Whether a coefficient of a level `u` polynomial is zero.
pub fn el_zero_p(c: &El, u: usize) -> bool {
    if u == 0 {
        !c.truthy()
    } else {
        dmp_zero_p(c.list(), u - 1)
    }
}

/// `dmp_add_term(f, c, i, u, K)`: `f + c*x**i`.
pub fn dmp_add_term(f: &[El], c: &El, i: usize, u: usize, k: &Dom) -> Dmp {
    if el_zero_p(c, u) {
        return f.to_vec();
    }
    let n = f.len();
    if i >= n {
        let mut h = vec![c.clone()];
        h.extend(zero_els(i - n, u, k));
        h.extend_from_slice(f);
        return h;
    }
    let mut h = f.to_vec();
    let m = n - i - 1;
    h[m] = el_add(&h[m], c, u, k);
    if m == 0 { dmp_strip(h, u) } else { h }
}

pub fn dup_add_term(f: &[El], c: &El, i: usize, k: &Dom) -> Dup {
    dmp_add_term(f, c, i, 0, k)
}

/// `dmp_sub_term(f, c, i, u, K)`.
pub fn dmp_sub_term(f: &[El], c: &El, i: usize, u: usize, k: &Dom) -> Dmp {
    if el_zero_p(c, u) {
        return f.to_vec();
    }
    dmp_add_term(f, &el_neg(c, u, k), i, u, k)
}

pub fn dup_sub_term(f: &[El], c: &El, i: usize, k: &Dom) -> Dup {
    dmp_sub_term(f, c, i, 0, k)
}

/// `dmp_mul_term(f, c, i, u, K)`: `f * c*x**i`.
pub fn dmp_mul_term(f: &[El], c: &El, i: usize, u: usize, k: &Dom) -> Dmp {
    if dmp_zero_p(f, u) || el_zero_p(c, u) {
        return dmp_zero(u);
    }
    let mut h: Dmp = f.iter().map(|a| el_mul(a, c, u, k)).collect();
    h.extend(zero_els(i, u, k));
    h
}

pub fn dup_mul_term(f: &[El], c: &El, i: usize, k: &Dom) -> Dup {
    dmp_mul_term(f, c, i, 0, k)
}

pub fn dmp_add_ground(f: &[El], c: &El, u: usize, k: &Dom) -> Dmp {
    dmp_add_term(f, &ground_el(c.clone(), u), 0, u, k)
}

pub fn dmp_sub_ground(f: &[El], c: &El, u: usize, k: &Dom) -> Dmp {
    dmp_sub_term(f, &ground_el(c.clone(), u), 0, u, k)
}

/// `dmp_mul_ground(f, c, u, K)`.
pub fn dmp_mul_ground(f: &[El], c: &El, u: usize, k: &Dom) -> Dmp {
    if u == 0 {
        if !c.truthy() {
            return vec![];
        }
        return f.iter().map(|a| k.mul(a, c)).collect();
    }
    f.iter()
        .map(|a| El::List(dmp_mul_ground(a.list(), c, u - 1, k)))
        .collect()
}

pub fn dup_mul_ground(f: &[El], c: &El, k: &Dom) -> Dup {
    dmp_mul_ground(f, c, 0, k)
}

/// `dmp_quo_ground(f, c, u, K)`.
pub fn dmp_quo_ground(f: &[El], c: &El, u: usize, k: &Dom) -> Dmp {
    if !c.truthy() {
        zero_division();
    }
    if k.is_field() {
        each(f, u, &|a| k.quo(a, c))
    } else {
        each(f, u, &|a| k.floordiv(a, c))
    }
}

pub fn dup_quo_ground(f: &[El], c: &El, k: &Dom) -> Dup {
    dmp_quo_ground(f, c, 0, k)
}

pub fn dmp_exquo_ground(f: &[El], c: &El, u: usize, k: &Dom) -> Dmp {
    if !c.truthy() {
        zero_division();
    }
    each(f, u, &|a| k.exquo(a, c))
}

pub fn dup_exquo_ground(f: &[El], c: &El, k: &Dom) -> Dup {
    dmp_exquo_ground(f, c, 0, k)
}

pub fn dup_lshift(f: &[El], n: usize, k: &Dom) -> Dup {
    let mut h = f.to_vec();
    if !h.is_empty() {
        h.extend(std::iter::repeat_n(k.zero(), n));
    }
    h
}

/// `dup_rshift(f, n, K)`: `f[:-n]`, so nothing at all for n = 0.
pub fn dup_rshift(f: &[El], n: usize) -> Dup {
    if n == 0 {
        return vec![];
    }
    f[..f.len().saturating_sub(n)].to_vec()
}

pub fn dmp_abs(f: &[El], u: usize, k: &Dom) -> Dmp {
    each(f, u, &|c| k.abs(c))
}

pub fn dmp_neg(f: &[El], u: usize, k: &Dom) -> Dmp {
    each(f, u, &|c| k.neg(c))
}

pub fn dup_neg(f: &[El], k: &Dom) -> Dup {
    dmp_neg(f, 0, k)
}

/// `dmp_add(f, g, u, K)`.
pub fn dmp_add(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    if dmp_zero_p(f, u) {
        return g.to_vec();
    }
    if dmp_zero_p(g, u) {
        return f.to_vec();
    }
    let (n, m) = (f.len(), g.len());
    let mut h = Vec::with_capacity(n.max(m));
    let (long, d) = if n >= m { (f, n - m) } else { (g, m - n) };
    h.extend_from_slice(&long[..d]);
    let (f, g) = if n >= m { (&f[d..], g) } else { (f, &g[d..]) };
    h.extend(f.iter().zip(g).map(|(a, b)| el_add(a, b, u, k)));
    if n == m { dmp_strip(h, u) } else { h }
}

/// [`dmp_add`] that keeps the parts of `f`.
pub(crate) fn dmp_add_to(mut f: Dmp, g: &[El], u: usize, k: &Dom) -> Dmp {
    if dmp_zero_p(&f, u) {
        return g.to_vec();
    }
    if dmp_zero_p(g, u) {
        return f;
    }
    let (n, m) = (f.len(), g.len());
    let g = if m > n {
        f.splice(..0, g[..m - n].iter().cloned());
        &g[m - n..]
    } else {
        g
    };
    let from = f.len() - g.len();
    for (a, b) in f[from..].iter_mut().zip(g) {
        if let (El::List(l), true) = (&mut *a, u > 0) {
            *l = dmp_add_to(std::mem::take(l), b.list(), u - 1, k);
        } else {
            *a = el_add(a, b, u, k);
        }
    }
    if n == m { dmp_strip(f, u) } else { f }
}

pub fn dup_add(f: &[El], g: &[El], k: &Dom) -> Dup {
    dmp_add(f, g, 0, k)
}

/// `dmp_sub(f, g, u, K)`.
pub fn dmp_sub(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    if dmp_zero_p(f, u) {
        return dmp_neg(g, u, k);
    }
    if dmp_zero_p(g, u) {
        return f.to_vec();
    }
    let (n, m) = (f.len(), g.len());
    let mut h = Vec::with_capacity(n.max(m));
    let (f, g) = if n >= m {
        h.extend_from_slice(&f[..n - m]);
        (&f[n - m..], g)
    } else {
        h.extend(dmp_neg(&g[..m - n], u, k));
        (f, &g[m - n..])
    };
    h.extend(f.iter().zip(g).map(|(a, b)| el_sub(a, b, u, k)));
    if n == m { dmp_strip(h, u) } else { h }
}

pub fn dup_sub(f: &[El], g: &[El], k: &Dom) -> Dup {
    dmp_sub(f, g, 0, k)
}

/// `dmp_add_mul(f, g, h, u, K)`: `f + g*h`.
pub fn dmp_add_mul(f: &[El], g: &[El], h: &[El], u: usize, k: &Dom) -> Dmp {
    dmp_add(f, &dmp_mul(g, h, u, k), u, k)
}

pub fn dmp_sub_mul(f: &[El], g: &[El], h: &[El], u: usize, k: &Dom) -> Dmp {
    dmp_sub(f, &dmp_mul(g, h, u, k), u, k)
}

/// `dup_mul(f, g, K)`.
pub fn dup_mul(f: &[El], g: &[El], k: &Dom) -> Dup {
    rsympy_num::limit::tick();
    if f == g {
        return dup_sqr(f, k);
    }
    if f.is_empty() || g.is_empty() {
        return vec![];
    }
    if let Some(h) = kernels::dup_mul(f, g, k) {
        return h;
    }
    let (df, dg) = (f.len() - 1, g.len() - 1);
    let n = df.max(dg) + 1;
    if n < 100 || !k.is_exact() {
        let mut h = Vec::with_capacity(df + dg + 1);
        for i in 0..=df + dg {
            let mut c = k.zero();
            for j in i.saturating_sub(dg)..=df.min(i) {
                c = k.add(&c, &k.mul(&f[j], &g[i - j]));
            }
            h.push(c);
        }
        return dup_strip(h);
    }
    // Karatsuba's algorithm
    let n2 = n / 2;
    let (fl, gl) = (dup_slice(f, 0, n2, k), dup_slice(g, 0, n2, k));
    let fh = dup_rshift(&dup_slice(f, n2, n, k), n2);
    let gh = dup_rshift(&dup_slice(g, n2, n, k), n2);
    let (lo, hi) = (dup_mul(&fl, &gl, k), dup_mul(&fh, &gh, k));
    let mid = dup_mul(&dup_add(&fl, &fh, k), &dup_add(&gl, &gh, k), k);
    let mid = dup_sub(&mid, &dup_add(&lo, &hi, k), k);
    dup_add(
        &dup_add(&lo, &dup_lshift(&mid, n2, k), k),
        &dup_lshift(&hi, 2 * n2, k),
        k,
    )
}

/// `dmp_mul(f, g, u, K)`.
pub fn dmp_mul(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    rsympy_num::limit::tick();
    if u == 0 {
        return dup_mul(f, g, k);
    }
    if f == g {
        return dmp_sqr(f, u, k);
    }
    if dmp_zero_p(f, u) {
        return f.to_vec();
    }
    if dmp_zero_p(g, u) {
        return g.to_vec();
    }
    if let Some(h) = kernels::dmp_mul(f, g, u, k) {
        return h;
    }
    let (df, dg, v) = (f.len() - 1, g.len() - 1, u - 1);
    let mut h = Vec::with_capacity(df + dg + 1);
    for i in 0..=df + dg {
        let mut c = dmp_zero(v);
        for j in i.saturating_sub(dg)..=df.min(i) {
            c = dmp_add(&c, &dmp_mul(f[j].list(), g[i - j].list(), v, k), v, k);
        }
        h.push(El::List(c));
    }
    dmp_strip(h, u)
}

/// `dup_sqr(f, K)`.
pub fn dup_sqr(f: &[El], k: &Dom) -> Dup {
    rsympy_num::limit::tick();
    if f.is_empty() {
        return vec![];
    }
    if let Some(h) = kernels::dup_mul(f, f, k) {
        return h;
    }
    let df = f.len() - 1;
    let mut h = Vec::with_capacity(2 * df + 1);
    for i in 0..=2 * df {
        let mut c = k.zero();
        let jmin = i.saturating_sub(df);
        let n = i.min(df) + 1 - jmin;
        for j in jmin..jmin + n / 2 {
            c = k.add(&c, &k.mul(&f[j], &f[i - j]));
        }
        c = k.add(&c, &c);
        if n & 1 == 1 {
            c = k.add(&c, &k.pow(&f[jmin + n / 2], 2));
        }
        h.push(c);
    }
    dup_strip(h)
}

/// `dmp_sqr(f, u, K)`.
pub fn dmp_sqr(f: &[El], u: usize, k: &Dom) -> Dmp {
    if u == 0 {
        return dup_sqr(f, k);
    }
    if dmp_zero_p(f, u) {
        return f.to_vec();
    }
    if let Some(h) = kernels::dmp_mul(f, f, u, k) {
        return h;
    }
    let (df, v) = (f.len() - 1, u - 1);
    let two = k.from_i64(2);
    let mut h = Vec::with_capacity(2 * df + 1);
    for i in 0..=2 * df {
        let mut c = dmp_zero(v);
        let jmin = i.saturating_sub(df);
        let n = i.min(df) + 1 - jmin;
        for j in jmin..jmin + n / 2 {
            c = dmp_add(&c, &dmp_mul(f[j].list(), f[i - j].list(), v, k), v, k);
        }
        c = dmp_mul_ground(&c, &two, v, k);
        if n & 1 == 1 {
            c = dmp_add(&c, &dmp_sqr(f[jmin + n / 2].list(), v, k), v, k);
        }
        h.push(El::List(c));
    }
    dmp_strip(h, u)
}

/// `dmp_pow(f, n, u, K)`.
pub fn dmp_pow(f: &[El], n: i64, u: usize, k: &Dom) -> Dmp {
    if n == 0 {
        return dmp_one(u, k);
    }
    if n < 0 {
        raise(
            Kind::ValueError,
            "Cannot raise polynomial to a negative power",
        );
    }
    if n == 1 || dmp_zero_p(f, u) || dmp_one_p(f, u, k) {
        return f.to_vec();
    }
    let mut g = dmp_one(u, k);
    let (mut f, mut n) = (f.to_vec(), n);
    loop {
        let m = n;
        n /= 2;
        if m & 1 == 1 {
            g = dmp_mul(&g, &f, u, k);
            if n == 0 {
                return g;
            }
        }
        f = dmp_sqr(&f, u, k);
    }
}

pub fn dup_pow(f: &[El], n: i64, k: &Dom) -> Dup {
    dmp_pow(f, n, 0, k)
}

/// A power of a coefficient of a level `u` polynomial.
pub fn el_pow(c: &El, n: i64, u: usize, k: &Dom) -> El {
    if u == 0 {
        k.pow(c, n)
    } else {
        El::List(dmp_pow(c.list(), n, u - 1, k))
    }
}

/// `dmp_pdiv(f, g, u, K)`: polynomial pseudo-division.
pub fn dmp_pdiv(f: &[El], g: &[El], u: usize, k: &Dom) -> (Dmp, Dmp) {
    let (df, dg) = (dmp_degree(f, u), dmp_degree(g, u));
    if dg < 0 {
        zero_division();
    }
    let (mut q, mut r, mut dr) = (dmp_zero(u), f.to_vec(), df);
    if df < dg {
        return (q, r);
    }
    let mut n = df - dg + 1;
    let lc_g = &g[0];
    loop {
        let lc_r = r[0].clone();
        let j = (dr - dg) as usize;
        n -= 1;
        q = dmp_add_term(&dmp_mul_term(&q, lc_g, 0, u, k), &lc_r, j, u, k);
        r = dmp_sub(
            &dmp_mul_term(&r, lc_g, 0, u, k),
            &dmp_mul_term(g, &lc_r, j, u, k),
            u,
            k,
        );
        let old = dr;
        dr = dmp_degree(&r, u);
        if dr < dg {
            break;
        } else if dr >= old {
            division_failed(k);
        }
    }
    let c = el_pow(lc_g, n, u, k);
    (dmp_mul_term(&q, &c, 0, u, k), dmp_mul_term(&r, &c, 0, u, k))
}

/// `dmp_prem(f, g, u, K)`: the pseudo-remainder.
pub fn dmp_prem(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    let (df, dg) = (dmp_degree(f, u), dmp_degree(g, u));
    if dg < 0 {
        zero_division();
    }
    let (mut r, mut dr) = (f.to_vec(), df);
    if df < dg {
        return r;
    }
    let mut n = df - dg + 1;
    let lc_g = &g[0];
    loop {
        let lc_r = r[0].clone();
        let j = (dr - dg) as usize;
        n -= 1;
        r = dmp_sub(
            &dmp_mul_term(&r, lc_g, 0, u, k),
            &dmp_mul_term(g, &lc_r, j, u, k),
            u,
            k,
        );
        let old = dr;
        dr = dmp_degree(&r, u);
        if dr < dg {
            break;
        } else if dr >= old {
            division_failed(k);
        }
    }
    dmp_mul_term(&r, &el_pow(lc_g, n, u, k), 0, u, k)
}

pub fn dup_prem(f: &[El], g: &[El], k: &Dom) -> Dup {
    dmp_prem(f, g, 0, k)
}

pub fn dmp_pquo(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    dmp_pdiv(f, g, u, k).0
}

pub fn dmp_pexquo(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    let (q, r) = dmp_pdiv(f, g, u, k);
    if dmp_zero_p(&r, u) { q } else { exact_failed() }
}

/// The quotient of two leading coefficients, if the division goes on:
/// `dup_rr_div` and `dup_ff_div` at level 0, `dmp_..._div` of the
/// coefficients above it.
fn lc_quotient(a: &El, b: &El, u: usize, k: &Dom, field: bool) -> Option<El> {
    if u > 0 {
        let (c, r) = dmp_div_as(a.list(), b.list(), u - 1, k, field);
        return dmp_zero_p(&r, u - 1).then_some(El::List(c));
    }
    if !field && k.pymod(a, b).truthy() {
        return None;
    }
    Some(k.exquo(a, b))
}

/// `dmp_ff_div` (for `field`) and `dmp_rr_div`.
pub fn dmp_div_as(f: &[El], g: &[El], u: usize, k: &Dom, field: bool) -> (Dmp, Dmp) {
    let (df, dg) = (dmp_degree(f, u), dmp_degree(g, u));
    if dg < 0 {
        zero_division();
    }
    let (mut q, mut r, mut dr) = (dmp_zero(u), f.to_vec(), df);
    if df < dg {
        return (q, r);
    }
    if field == k.is_field() {
        if u == 0 {
            if let Some(h) = divide::dup_div(f, g, k) {
                return h;
            }
        } else if let Some(Some(q)) = divide::dmp_exact(f, g, u, k) {
            return (q, dmp_zero(u));
        }
    }
    while let Some(c) = lc_quotient(&r[0], &g[0], u, k, field) {
        let j = (dr - dg) as usize;
        q = dmp_add_term(&q, &c, j, u, k);
        if u == 0 && k.is_exact() {
            // r - c*x**j*g, without the terms that do not change
            let mut h = r;
            for (a, b) in h.iter_mut().zip(g) {
                *a = k.sub(a, &k.mul(b, &c));
            }
            r = dup_strip(h);
        } else {
            r = dmp_sub(&r, &dmp_mul_term(g, &c, j, u, k), u, k);
        }
        let old = dr;
        dr = dmp_degree(&r, u);
        if dr < dg {
            break;
        } else if u == 0 && field && dr == old && !k.is_exact() {
            // remove the leading term created by rounding error
            r = dup_strip(r[1..].to_vec());
            dr = dup_degree(&r);
            if dr < dg {
                break;
            }
        } else if dr >= old {
            division_failed(k);
        }
    }
    (q, r)
}

/// The quotient, if `g` divides `f`: that it does not is often known without
/// the remainder.
pub(crate) fn dmp_quotient(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Dmp> {
    if u > 0
        && !dmp_zero_p(f, u)
        && !dmp_zero_p(g, u)
        && let Some(q) = divide::dmp_exact(f, g, u, k)
    {
        return q;
    }
    let (q, r) = dmp_div(f, g, u, k);
    dmp_zero_p(&r, u).then_some(q)
}

/// `dmp_div(f, g, u, K)`.
pub fn dmp_div(f: &[El], g: &[El], u: usize, k: &Dom) -> (Dmp, Dmp) {
    dmp_div_as(f, g, u, k, k.is_field())
}

pub fn dup_div(f: &[El], g: &[El], k: &Dom) -> (Dup, Dup) {
    dmp_div(f, g, 0, k)
}

pub fn dup_rem(f: &[El], g: &[El], k: &Dom) -> Dup {
    dup_div(f, g, k).1
}

pub fn dup_quo(f: &[El], g: &[El], k: &Dom) -> Dup {
    dup_div(f, g, k).0
}

pub fn dup_exquo(f: &[El], g: &[El], k: &Dom) -> Dup {
    dmp_exquo(f, g, 0, k)
}

pub fn dmp_rem(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    dmp_div(f, g, u, k).1
}

pub fn dmp_quo(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    dmp_div(f, g, u, k).0
}

pub fn dmp_exquo(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    let (q, r) = dmp_div(f, g, u, k);
    if dmp_zero_p(&r, u) { q } else { exact_failed() }
}

/// `max(items)` of Python: the first of the greatest.
pub fn max_el(items: impl Iterator<Item = El>, k: &Dom) -> Option<El> {
    items.reduce(|a, b| if k.cmp(&b, &a).is_gt() { b } else { a })
}

pub fn dmp_max_norm(f: &[El], u: usize, k: &Dom) -> El {
    if u == 0 {
        max_el(f.iter().map(|c| k.abs(c)), k).unwrap_or_else(|| k.zero())
    } else {
        max_el(f.iter().map(|c| dmp_max_norm(c.list(), u - 1, k)), k).expect("level > 0")
    }
}

pub fn dup_max_norm(f: &[El], k: &Dom) -> El {
    dmp_max_norm(f, 0, k)
}

pub fn dmp_l1_norm(f: &[El], u: usize, k: &Dom) -> El {
    f.iter().fold(k.zero(), |s, c| {
        let n = if u == 0 {
            k.abs(c)
        } else {
            dmp_l1_norm(c.list(), u - 1, k)
        };
        k.add(&s, &n)
    })
}

pub fn dmp_l2_norm_squared(f: &[El], u: usize, k: &Dom) -> El {
    f.iter().fold(k.zero(), |s, c| {
        let n = if u == 0 {
            k.pow(c, 2)
        } else {
            dmp_l2_norm_squared(c.list(), u - 1, k)
        };
        k.add(&s, &n)
    })
}

/// `dmp_expand(polys, u, K)`: the product of a list of polynomials.
pub fn dmp_expand(polys: &[Dmp], u: usize, k: &Dom) -> Dmp {
    let Some((first, rest)) = polys.split_first() else {
        return dmp_one(u, k);
    };
    rest.iter().fold(first.clone(), |f, g| dmp_mul(&f, g, u, k))
}
