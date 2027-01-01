//! `sympy.polys.euclidtools`: gcds, remainder sequences and resultants of
//! dense recursive polynomials.

use rsympy_num::Int;

use crate::config::query;
use crate::coprime::numbers_only;
use crate::densearith::*;
use crate::densebasic::*;
use crate::densetools::*;
use crate::domain::Dom;
use crate::el::{Dmp, Dup, El};
use crate::error::{Kind, catch, raise};
use crate::galoistools::{gf_crt, gf_int};
use crate::zp::Zp;

/// A gcd with the two cofactors.
pub type Cofactors = (Dmp, Dmp, Dmp);

fn not_univariate() -> ! {
    raise(
        Kind::MultivariatePolynomialError,
        "a multivariate polynomial",
    )
}

/// `dup_half_gcdex(f, g, K)`.
pub fn dup_half_gcdex(f: &[El], g: &[El], k: &Dom) -> (Dup, Dup) {
    if !k.is_field() {
        raise(
            Kind::DomainError,
            format!("Cannot compute half extended GCD over {k:?}"),
        );
    }
    let (mut f, mut g) = (f.to_vec(), g.to_vec());
    let (mut a, mut b) = (vec![k.one()], vec![]);
    while !g.is_empty() {
        let (q, r) = dup_div(&f, &g, k);
        (f, g) = (g, r);
        let c = dmp_sub_mul(&a, &q, &b, 0, k);
        (a, b) = (b, c);
    }
    let a = dup_quo_ground(&a, &dup_lc(&f, k), k);
    (a, dup_monic(&f, k))
}

pub fn dup_gcdex(f: &[El], g: &[El], k: &Dom) -> (Dup, Dup, Dup) {
    let (s, h) = dup_half_gcdex(f, g, k);
    let t = dup_quo(&dmp_sub_mul(&h, &s, f, 0, k), g, k);
    (s, t, h)
}

pub fn dup_invert(f: &[El], g: &[El], k: &Dom) -> Dup {
    let (s, h) = dup_half_gcdex(f, g, k);
    if h.len() == 1 && h[0] == k.one() {
        dup_rem(&s, g, k)
    } else {
        raise(Kind::NotInvertible, "zero divisor")
    }
}

pub fn dmp_half_gcdex(f: &[El], g: &[El], u: usize, k: &Dom) -> (Dup, Dup) {
    if u > 0 {
        not_univariate();
    }
    dup_half_gcdex(f, g, k)
}

pub fn dmp_gcdex(f: &[El], g: &[El], u: usize, k: &Dom) -> (Dup, Dup, Dup) {
    if u > 0 {
        not_univariate();
    }
    dup_gcdex(f, g, k)
}

pub fn dmp_invert(f: &[El], g: &[El], u: usize, k: &Dom) -> Dup {
    if u > 0 {
        not_univariate();
    }
    dup_invert(f, g, k)
}

fn prs(f: &[El], g: &[El], step: impl Fn(&[El], &[El]) -> Dup) -> Vec<Dup> {
    let mut prs = vec![f.to_vec(), g.to_vec()];
    loop {
        let n = prs.len();
        let h = step(&prs[n - 2], &prs[n - 1]);
        if h.is_empty() {
            return prs;
        }
        prs.push(h);
    }
}

pub fn dup_euclidean_prs(f: &[El], g: &[El], k: &Dom) -> Vec<Dup> {
    prs(f, g, |f, g| dup_rem(f, g, k))
}

pub fn dup_primitive_prs(f: &[El], g: &[El], k: &Dom) -> Vec<Dup> {
    prs(f, g, |f, g| dup_primitive(&dup_prem(f, g, k), k).1)
}

/// `dup_inner_subresultants(f, g, K)`.
pub fn dup_inner_subresultants(f: &[El], g: &[El], k: &Dom) -> (Vec<Dup>, Vec<El>) {
    let (mut f, mut g) = (f.to_vec(), g.to_vec());
    if f.len() < g.len() {
        std::mem::swap(&mut f, &mut g);
    }
    if f.is_empty() {
        return (vec![], vec![]);
    }
    if g.is_empty() {
        return (vec![f], vec![k.one()]);
    }
    let mut m = g.len() as i64 - 1;
    let mut d = f.len() as i64 - 1 - m;
    let mut rs = vec![f.clone(), g.clone()];
    let b = k.pow(&k.neg(&k.one()), d + 1);
    let mut h = dup_mul_ground(&dup_prem(&f, &g, k), &b, k);
    let mut lc = dup_lc(&g, k);
    let mut c = k.pow(&lc, d);
    let mut ss = vec![k.one(), c.clone()];
    c = k.neg(&c);
    while !h.is_empty() {
        let e = h.len() as i64 - 1;
        rs.push(h.clone());
        d = m - e;
        m = e;
        (f, g) = (g, h);
        let b = k.mul(&k.neg(&lc), &k.pow(&c, d));
        h = dup_quo_ground(&dup_prem(&f, &g, k), &b, k);
        lc = dup_lc(&g, k);
        c = if d > 1 {
            let q = k.pow(&c, d - 1);
            k.quo(&k.pow(&k.neg(&lc), d), &q)
        } else {
            k.neg(&lc)
        };
        ss.push(k.neg(&c));
    }
    (rs, ss)
}

/// `dmp_inner_subresultants(f, g, u, K)` for `u > 0`.
fn inner_subresultants(f: &[El], g: &[El], u: usize, k: &Dom) -> (Vec<Dmp>, Vec<Dmp>) {
    let (mut n, mut m) = (dmp_degree(f, u), dmp_degree(g, u));
    let (mut f, mut g) = (f.to_vec(), g.to_vec());
    if n < m {
        std::mem::swap(&mut f, &mut g);
        std::mem::swap(&mut n, &mut m);
    }
    if dmp_zero_p(&f, u) {
        return (vec![], vec![]);
    }
    let v = u - 1;
    if dmp_zero_p(&g, u) {
        return (vec![f], vec![dmp_ground(k.one(), v)]);
    }
    let mut rs = vec![f.clone(), g.clone()];
    let mut d = n - m;
    let b = dmp_pow(&dmp_ground(k.neg(&k.one()), v), d + 1, v, k);
    let mut h = dmp_mul_term(&dmp_prem(&f, &g, u, k), &El::List(b), 0, u, k);
    let mut lc = g[0].list().clone();
    let mut c = dmp_pow(&lc, d, v, k);
    let mut ss = vec![dmp_ground(k.one(), v), c.clone()];
    c = dmp_neg(&c, v, k);
    while !dmp_zero_p(&h, u) {
        let e = dmp_degree(&h, u);
        rs.push(h.clone());
        d = m - e;
        m = e;
        (f, g) = (g, h);
        let b = dmp_mul(&dmp_neg(&lc, v, k), &dmp_pow(&c, d, v, k), v, k);
        h = dmp_prem(&f, &g, u, k)
            .iter()
            .map(|c| El::List(dmp_quo(c.list(), &b, v, k)))
            .collect();
        lc = g[0].list().clone();
        c = if d > 1 {
            let p = dmp_pow(&dmp_neg(&lc, v, k), d, v, k);
            dmp_quo(&p, &dmp_pow(&c, d - 1, v, k), v, k)
        } else {
            dmp_neg(&lc, v, k)
        };
        ss.push(dmp_neg(&c, v, k));
    }
    (rs, ss)
}

/// `dmp_inner_subresultants(f, g, u, K)`; the scalars are level `u - 1`
/// polynomials (elements for `u = 0`).
pub fn dmp_inner_subresultants(f: &[El], g: &[El], u: usize, k: &Dom) -> (Vec<Dmp>, Vec<El>) {
    if u == 0 {
        return dup_inner_subresultants(f, g, k);
    }
    let (r, s) = inner_subresultants(f, g, u, k);
    (r, s.into_iter().map(El::List).collect())
}

pub fn dmp_subresultants(f: &[El], g: &[El], u: usize, k: &Dom) -> Vec<Dmp> {
    dmp_inner_subresultants(f, g, u, k).0
}

/// The zero among the coefficients of a level `u` polynomial.
fn zero_below(u: usize, k: &Dom) -> El {
    zero_els(1, u, k).remove(0)
}

/// `dmp_prs_resultant(f, g, u, K)`.
pub fn dmp_prs_resultant(f: &[El], g: &[El], u: usize, k: &Dom) -> (El, Vec<Dmp>) {
    if dmp_zero_p(f, u) || dmp_zero_p(g, u) {
        return (zero_below(u, k), vec![]);
    }
    let (r, mut s) = dmp_inner_subresultants(f, g, u, k);
    if dmp_degree(&r[r.len() - 1], u) > 0 {
        return (zero_below(u, k), r);
    }
    let last = s.pop().expect("two scalars or more");
    if swap_negates(dmp_degree(f, u), dmp_degree(g, u)) {
        let last = match last {
            El::List(c) if u > 0 => El::List(dmp_neg(&c, u - 1, k)),
            c => k.neg(&c),
        };
        return (last, r);
    }
    (last, r)
}

/// Whether the resultant changes its sign when polynomials of degrees `n < m`
/// are exchanged, which SymPy does without counting it (`rsympy_num::fixes`).
pub(crate) fn swap_negates(n: i64, m: i64) -> bool {
    n < m && n % 2 == 1 && m % 2 == 1 && rsympy_num::fixes::on()
}

/// `dmp_zz_modular_resultant(f, g, p, u, K)`.
pub fn dmp_zz_modular_resultant(f: &[El], g: &[El], p: &Int, u: usize) -> El {
    let k = &Dom::ZZ;
    let pp = El::Int(p.clone());
    if u == 0 {
        let r = dmp_prs_resultant(f, g, 0, k).0;
        return El::Int(gf_int(k.pymod(&r, &pp).as_int(), p));
    }
    let v = u - 1;
    let (n, m) = (dmp_degree(f, u), dmp_degree(g, u));
    let bound = n * dmp_degree_in(g, 1, u) + m * dmp_degree_in(f, 1, u);
    let mut d = vec![k.one()];
    let mut a = Int::from(-1);
    let mut r = dmp_zero(v);
    while dup_degree(&d) <= bound {
        let (ff, gg) = loop {
            a = a + Int::ONE;
            if a == *p {
                raise(Kind::HomomorphismFailed, "no luck");
            }
            let at = El::Int(gf_int(&a, p));
            let ff = dmp_eval_in(f, &at, 1, u, k).into_list();
            if dmp_degree(&ff, v) == n {
                let gg = dmp_eval_in(g, &at, 1, u, k).into_list();
                if dmp_degree(&gg, v) == m {
                    break (ff, gg);
                }
            }
        };
        let at = El::Int(a.clone());
        let rr = dmp_zz_modular_resultant(&ff, &gg, p, v);
        let e = dmp_eval_in(&r, &at, 0, v, k);
        let one_up = |c: El| dmp_strip(vec![c], v);
        let c = k.invert(&dup_eval(&d, &at, k), &pp);
        let c = dmp_raise(&dup_mul_ground(&d, &c, k), v, 0);
        let c = dmp_mul(&c, &dmp_sub(&one_up(rr), &one_up(e), v, k), v, k);
        r = dmp_ground_trunc(&dmp_add(&r, &c, v, k), &pp, v, k);
        d = dup_trunc(&dup_mul(&d, &[k.one(), k.neg(&at)], k), &pp, k);
    }
    El::List(r)
}

fn factorial(n: i64) -> Int {
    (2..=n).fold(Int::ONE, |r, i| r * Int::from(i))
}

/// `dmp_zz_collins_resultant(f, g, u, K)`.
pub fn dmp_zz_collins_resultant(f: &[El], g: &[El], u: usize) -> Dmp {
    let k = &Dom::ZZ;
    let (n, m, v) = (dmp_degree(f, u), dmp_degree(g, u), u - 1);
    if n < 0 || m < 0 {
        return dmp_zero(v);
    }
    let (aa, bb) = (dmp_max_norm(f, u, k), dmp_max_norm(g, u, k));
    let (a, b) = (dmp_ground_lc(f, u, k), dmp_ground_lc(g, u, k));
    let bound =
        Int::from(2) * factorial(n + m) * aa.as_int().pow(m as u64) * bb.as_int().pow(n as u64);
    let (mut r, mut p, mut pp) = (dmp_zero(v), Int::ONE, Int::ONE);
    let divides = |c: &El, p: &Int| c.as_int().py_mod(p).expect("p > 0").is_zero();
    while pp <= bound {
        p = rsympy_ntheory::nextprime(&p);
        while divides(&a, &p) || divides(&b, &p) {
            p = rsympy_ntheory::nextprime(&p);
        }
        let q = El::Int(p.clone());
        let (ff, gg) = (dmp_ground_trunc(f, &q, u, k), dmp_ground_trunc(g, &q, u, k));
        let one = || dmp_zz_modular_resultant(&ff, &gg, &p, u);
        let Ok(rr) = catch(&[Kind::HomomorphismFailed], one) else {
            continue;
        };
        let rr = rr.into_list();
        r = if pp.is_one() {
            rr
        } else {
            let crt = |a: &El, b: &El| {
                let u = [a.as_int().clone(), b.as_int().clone()];
                let c = gf_crt(&u, &[pp.clone(), p.clone()]);
                El::Int(gf_int(&c, &(&pp * &p)))
            };
            dmp_apply_pairs(&r, &rr, &crt, v, k)
        };
        pp = pp * &p;
    }
    r
}

pub fn dmp_qq_collins_resultant(f: &[El], g: &[El], u: usize, k0: &Dom) -> Dmp {
    let (n, m) = (dmp_degree(f, u), dmp_degree(g, u));
    if n < 0 || m < 0 {
        return dmp_zero(u - 1);
    }
    let k1 = k0.get_ring();
    let (cf, f) = dmp_clear_denoms(f, u, k0, Some(&k1), true);
    let (cg, g) = dmp_clear_denoms(g, u, k0, Some(&k1), true);
    let r = dmp_convert(&dmp_zz_collins_resultant(&f, &g, u), u - 1, &k1, k0);
    let c = k0.convert(&k1.mul(&k1.pow(&cf, m), &k1.pow(&cg, n)), &k1);
    dmp_quo_ground(&r, &c, u - 1, k0)
}

/// `dmp_resultant(f, g, u, K)`: a level `u - 1` polynomial, or an element
/// for `u = 0`.
pub fn dmp_resultant(f: &[El], g: &[El], u: usize, k: &Dom) -> El {
    if u > 0 && query(|c| c.use_collins_resultant) {
        if k.is_qq() {
            return El::List(dmp_qq_collins_resultant(f, g, u, k));
        } else if k.is_zz() {
            return El::List(dmp_zz_collins_resultant(f, g, u));
        }
    }
    crate::resultant::resultant(f, g, u, k).unwrap_or_else(|| dmp_prs_resultant(f, g, u, k).0)
}

pub fn dup_resultant(f: &[El], g: &[El], k: &Dom) -> El {
    dmp_resultant(f, g, 0, k)
}

pub fn dmp_discriminant(f: &[El], u: usize, k: &Dom) -> El {
    let d = dmp_degree(f, u);
    if d <= 0 {
        return zero_below(u, k);
    }
    let s = k.from_i64(if (d * (d - 1) / 2) % 2 == 0 { 1 } else { -1 });
    let r = dmp_resultant(f, &dmp_diff(f, 1, u, k), u, k);
    if u == 0 {
        return k.quo(&r, &k.mul(&f[0], &s));
    }
    let c = dmp_mul_ground(f[0].list(), &s, u - 1, k);
    El::List(dmp_quo(r.list(), &c, u - 1, k))
}

fn signed(f: &[El], u: usize, k: &Dom) -> (Dmp, Dmp) {
    if k.is_nonnegative(&dmp_ground_lc(f, u, k)) {
        (f.to_vec(), dmp_one(u, k))
    } else {
        (dmp_neg(f, u, k), dmp_ground(k.neg(&k.one()), u))
    }
}

/// `_dmp_rr_trivial_gcd(f, g, u, K)`, and `_dup_rr_trivial_gcd`.
fn rr_trivial_gcd(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Cofactors> {
    match (dmp_zero_p(f, u), dmp_zero_p(g, u)) {
        (true, true) => return Some((dmp_zero(u), dmp_zero(u), dmp_zero(u))),
        (true, false) => {
            let (h, c) = signed(g, u, k);
            return Some((h, dmp_zero(u), c));
        }
        (false, true) => {
            let (h, c) = signed(f, u, k);
            return Some((h, c, dmp_zero(u)));
        }
        _ => {}
    }
    if u == 0 {
        return None;
    }
    if dmp_one_p(f, u, k) || dmp_one_p(g, u, k) {
        return Some((dmp_one(u, k), f.to_vec(), g.to_vec()));
    }
    simplify_gcd(f, g, u, k)
}

/// `_dmp_ff_trivial_gcd(f, g, u, K)`, and `_dup_ff_trivial_gcd`.
fn ff_trivial_gcd(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Cofactors> {
    let split = |f: &[El]| {
        let lc = dmp_ground(dmp_ground_lc(f, u, k), u);
        (dmp_ground_monic(f, u, k), lc)
    };
    match (dmp_zero_p(f, u), dmp_zero_p(g, u)) {
        (true, true) => Some((dmp_zero(u), dmp_zero(u), dmp_zero(u))),
        (true, false) => {
            let (h, c) = split(g);
            Some((h, dmp_zero(u), c))
        }
        (false, true) => {
            let (h, c) = split(f);
            Some((h, c, dmp_zero(u)))
        }
        _ if u > 0 => simplify_gcd(f, g, u, k),
        _ => None,
    }
}

/// `_dmp_simplify_gcd(f, g, u, K)`: gets rid of the main variable if one
/// of the polynomials lacks it.
fn simplify_gcd(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Cofactors> {
    if !query(|c| c.use_simplify_gcd) {
        return None;
    }
    let (df, dg, v) = (dmp_degree(f, u), dmp_degree(g, u), u - 1);
    if df > 0 && dg > 0 {
        return None;
    }
    let part = |f: &[El], d: i64| {
        if d == 0 {
            f[0].list().clone()
        } else {
            dmp_content(f, u, k)
        }
    };
    let h = dmp_gcd(&part(f, df), &part(g, dg), v, k);
    let quo = |f: &[El]| -> Dmp {
        f.iter()
            .map(|c| El::List(dmp_quo(c.list(), &h, v, k)))
            .collect()
    };
    let (cff, cfg) = (quo(f), quo(g));
    Some((vec![El::List(h)], cff, cfg))
}

fn with_quotients(h: Dmp, f: &[El], g: &[El], u: usize, k: &Dom) -> Cofactors {
    let (cff, cfg) = (dmp_quo(f, &h, u, k), dmp_quo(g, &h, u, k));
    (h, cff, cfg)
}

fn last(mut v: Vec<Dmp>) -> Dmp {
    v.pop().expect("a remainder sequence")
}

/// The gcd and the cofactors if it is known quickly that no common divisor
/// contains the main variable: then it is that of the contents.
fn without_main(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Cofactors> {
    let bounds = crate::modgcd::bounds(f, g, u, k)?;
    if bounds[0] > 0 {
        return None;
    }
    let field = k.is_field();
    let mut h = if bounds.iter().any(|&b| b > 0) {
        let v = u - 1;
        let (cf, cg) = (dmp_content(f, u, k), dmp_content(g, u, k));
        vec![El::List(dmp_gcd(&cf, &cg, v, k))]
    } else if field {
        dmp_one(u, k)
    } else {
        let c = dmp_ground_content(f, u, k);
        dmp_ground(k.gcd(&c, &dmp_ground_content(g, u, k)), u)
    };
    if field {
        h = dmp_ground_monic(&h, u, k);
    } else {
        let unit = k.canonical_unit(&dmp_ground_lc(&h, u, k));
        if unit != k.one() {
            h = dmp_mul_ground(&h, &unit, u, k);
        }
    }
    Some(with_quotients(h, f, g, u, k))
}

/// The gcd and the cofactors over ZZ_I from the gcd over QQ_I.
fn gaussian(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Cofactors> {
    let field = &Dom::QQI;
    let over = |f: &[El]| dmp_convert(f, u, k, field);
    let h = crate::modgcd::gcd(&over(f), &over(g), u, field)?.0;
    let h = dmp_clear_denoms(&h, u, field, Some(k), true).1;
    let h = dmp_ground_primitive(&h, u, k).1;
    let c = dmp_ground_content(f, u, k);
    let c = k.gcd(&c, &dmp_ground_content(g, u, k));
    let c = k.mul(&c, &k.canonical_unit(&k.mul(&c, &dmp_ground_lc(&h, u, k))));
    Some(with_quotients(dmp_mul_ground(&h, &c, u, k), f, g, u, k))
}

/// `dmp_rr_prs_gcd(f, g, u, K)`.
pub fn dmp_rr_prs_gcd(f: &[El], g: &[El], u: usize, k: &Dom) -> Cofactors {
    if let Some(r) = rr_trivial_gcd(f, g, u, k) {
        return r;
    }
    if u == 0 {
        let ((fc, ff), (gc, gg)) = (dup_primitive(f, k), dup_primitive(g, k));
        let c = k.gcd(&fc, &gc);
        let h = dup_primitive(&last(dmp_subresultants(&ff, &gg, 0, k)), k).1;
        let c = k.mul(&c, &k.canonical_unit(&dup_lc(&h, k)));
        return with_quotients(dup_mul_ground(&h, &c, k), f, g, 0, k);
    }
    if let Some(r) = without_main(f, g, u, k) {
        return r;
    }
    if matches!(k, Dom::ZZI)
        && let Some(r) = gaussian(f, g, u, k)
    {
        return r;
    }
    let ((fc, ff), (gc, gg)) = (dmp_primitive(f, u, k), dmp_primitive(g, u, k));
    let h = last(dmp_subresultants(&ff, &gg, u, k));
    let c = dmp_rr_prs_gcd(&fc, &gc, u - 1, k).0;
    let h = dmp_primitive(&h, u, k).1;
    let mut h = dmp_mul_term(&h, &El::List(c), 0, u, k);
    let unit = k.canonical_unit(&dmp_ground_lc(&h, u, k));
    if unit != k.one() {
        h = dmp_mul_ground(&h, &unit, u, k);
    }
    with_quotients(h, f, g, u, k)
}

/// `dmp_ff_prs_gcd(f, g, u, K)`.
pub fn dmp_ff_prs_gcd(f: &[El], g: &[El], u: usize, k: &Dom) -> Cofactors {
    if let Some(r) = ff_trivial_gcd(f, g, u, k) {
        return r;
    }
    if let Some(r) = crate::modgcd::gcd(f, g, u, k) {
        return r;
    }
    if u == 0 {
        let h = dup_monic(&last(dmp_subresultants(f, g, 0, k)), k);
        return with_quotients(h, f, g, 0, k);
    }
    if let Some(r) = without_main(f, g, u, k) {
        return r;
    }
    let ((fc, ff), (gc, gg)) = (dmp_primitive(f, u, k), dmp_primitive(g, u, k));
    let h = last(dmp_subresultants(&ff, &gg, u, k));
    let c = dmp_ff_prs_gcd(&fc, &gc, u - 1, k).0;
    let h = dmp_primitive(&h, u, k).1;
    let h = dmp_mul_term(&h, &El::List(c), 0, u, k);
    with_quotients(dmp_ground_monic(&h, u, k), f, g, u, k)
}

pub(crate) const HEU_GCD_MAX: usize = 6;

pub(crate) fn isqrt(n: &Int) -> Int {
    n.isqrt()
        .unwrap_or_else(|| raise(Kind::ValueError, "isqrt() argument must be nonnegative"))
}

fn fdiv(a: &Int, b: &Int) -> Int {
    a.floor_div(b)
        .unwrap_or_else(|_| crate::error::zero_division())
}

/// The first evaluation point of the heuristic gcd.
pub(crate) fn heu_start(f_norm: &Int, g_norm: &Int, f_lc: &Int, g_lc: &Int) -> Int {
    let b = Int::from(2) * f_norm.min(g_norm) + Int::from(29);
    let root = Int::from(99) * isqrt(&b);
    let q = fdiv(f_norm, &f_lc.abs()).min(fdiv(g_norm, &g_lc.abs()));
    b.min(root).max(Int::from(2) * q + Int::from(4))
}

/// `73794*x * K.sqrt(K.sqrt(x)) // 27011`: the next point.
pub(crate) fn heu_next(x: &Int) -> Int {
    fdiv(
        &(Int::from(73794) * x * isqrt(&isqrt(x))),
        &Int::from(27011),
    )
}

fn gcd_interpolate(h: &El, x: &Int, u: usize) -> Dmp {
    let k = &Dom::ZZ;
    let mut f = Vec::new();
    if u == 0 {
        let half = fdiv(x, &Int::from(2));
        let mut h = h.as_int().clone();
        while !h.is_zero() {
            let mut g = h.py_mod(x).expect("x > 0");
            if g > half {
                g = g - x;
            }
            h = fdiv(&(h - &g), x);
            f.push(El::Int(g));
        }
        f.reverse();
        return f;
    }
    let (v, xx) = (u - 1, El::Int(x.clone()));
    let mut h = h.list().clone();
    while !dmp_zero_p(&h, v) {
        let g = dmp_ground_trunc(&h, &xx, v, k);
        h = dmp_quo_ground(&dmp_sub(&h, &g, v, k), &xx, v, k);
        f.push(El::List(g));
    }
    f.reverse();
    // (f may have no terms: its LC is then 0)
    if !f.is_empty() && k.is_negative(&dmp_ground_lc(&f, u, k)) {
        dmp_neg(&f, u, k)
    } else {
        f
    }
}

/// `dmp_zz_heu_gcd(f, g, u, K)`: the heuristic gcd over ZZ.
pub fn dmp_zz_heu_gcd(f: &[El], g: &[El], u: usize) -> Cofactors {
    let k = &Dom::ZZ;
    if let Some(r) = rr_trivial_gcd(f, g, u, k) {
        return r;
    }
    let quick = if u == 0 {
        crate::heugcd::zz_gcd(f, g)
    } else {
        crate::heugcd::gcd_in_all(f, g, u)
    };
    if let Some(r) = quick {
        return r;
    }
    zz_heu_gcd(f, g, u)
}

/// The same for polynomials that are not 0.
pub(crate) fn zz_heu_gcd(f: &[El], g: &[El], u: usize) -> Cofactors {
    let k = &Dom::ZZ;
    let (gcd, f, g) = dmp_ground_extract(f, g, u, k);
    if u == 0 && (f.len() == 1 || g.len() == 1) {
        return (vec![gcd], f, g);
    }
    let (fnorm, gnorm) = (dmp_max_norm(&f, u, k), dmp_max_norm(&g, u, k));
    let (flc, glc) = (dmp_ground_lc(&f, u, k), dmp_ground_lc(&g, u, k));
    let mut x = heu_start(fnorm.as_int(), gnorm.as_int(), flc.as_int(), glc.as_int());
    let up = |h: &[El]| dmp_mul_ground(h, &gcd, u, k);
    for _ in 0..HEU_GCD_MAX {
        let at = El::Int(x.clone());
        let ff = dmp_eval_in(&f, &at, 0, u, k);
        let gg = dmp_eval_in(&g, &at, 0, u, k);
        if !(el_zero_p(&ff, u) || el_zero_p(&gg, u)) {
            let (h, cff, cfg) = if u == 0 {
                let h = k.gcd(&ff, &gg);
                let (a, b) = (k.floordiv(&ff, &h), k.floordiv(&gg, &h));
                (h, a, b)
            } else {
                let (h, a, b) = dmp_zz_heu_gcd(ff.list(), gg.list(), u - 1);
                (El::List(h), El::List(a), El::List(b))
            };
            let h = dmp_ground_primitive(&gcd_interpolate(&h, &x, u), u, k).1;
            if let Some(cff) = dmp_quotient(&f, &h, u, k)
                && let Some(cfg) = dmp_quotient(&g, &h, u, k)
            {
                return (up(&h), cff, cfg);
            }
            let cff = gcd_interpolate(&cff, &x, u);
            if let Some(h) = dmp_quotient(&f, &cff, u, k)
                && let Some(cfg) = dmp_quotient(&g, &h, u, k)
            {
                return (up(&h), cff, cfg);
            }
            let cfg = gcd_interpolate(&cfg, &x, u);
            if let Some(h) = dmp_quotient(&g, &cfg, u, k)
                && let Some(cff) = dmp_quotient(&f, &h, u, k)
            {
                return (up(&h), cff, cfg);
            }
        }
        x = heu_next(&x);
    }
    raise(Kind::HeuristicGCDFailed, "no luck")
}

/// `dmp_qq_heu_gcd(f, g, u, K0)`.
pub fn dmp_qq_heu_gcd(f: &[El], g: &[El], u: usize, k0: &Dom) -> Cofactors {
    if let Some(r) = ff_trivial_gcd(f, g, u, k0) {
        return r;
    }
    let k1 = &k0.get_ring();
    let (cf, f) = dmp_clear_denoms(f, u, k0, Some(k1), true);
    let (cg, g) = dmp_clear_denoms(g, u, k0, Some(k1), true);
    let (h, cff, cfg) = dmp_zz_heu_gcd(&f, &g, u);
    let h = dmp_convert(&h, u, k1, k0);
    let c = dmp_ground_lc(&h, u, k0);
    let h = dmp_ground_monic(&h, u, k0);
    let scale = |cof: &[El], d: &El| {
        let c = k0.quo(&c, &k0.convert_from(d, k1));
        dmp_mul_ground(&dmp_convert(cof, u, k1, k0), &c, u, k0)
    };
    let (cff, cfg) = (scale(&cff, &cf), scale(&cfg, &cg));
    (h, cff, cfg)
}

/// The monic gcd over GF(p) with its cofactors, in machine words.
fn gfp_gcd(f: &[El], g: &[El], k: &Dom) -> Option<Cofactors> {
    let Dom::FF(field) = k else { return None };
    if f.is_empty() || g.is_empty() || !rsympy_ntheory::isprime(&field.modulus) {
        return None;
    }
    let z = Zp::new(&field.modulus)?;
    let word = |c: &El| match c {
        El::Ff(c) => c.as_u64(),
        _ => None,
    };
    let f: Vec<u64> = f.iter().map(word).collect::<Option<_>>()?;
    let g: Vec<u64> = g.iter().map(word).collect::<Option<_>>()?;
    let h = z.gcd(&f, &g);
    let els = |f: &[u64]| f.iter().map(|&c| El::Ff(Int::from(c))).collect();
    let (cff, cfg) = (z.div(&f, &h).0, z.div(&g, &h).0);
    Some((els(&h), els(&cff), els(&cfg)))
}

/// `_dmp_inner_gcd(f, g, u, K)`, and `dup_inner_gcd`.
fn inner_gcd(f: &[El], g: &[El], u: usize, k: &Dom) -> Cofactors {
    // (in one variable SymPy converts only from RR and CC themselves: over
    // RR[z] the detour would leave huge factors in the cofactors)
    let inexact = if u == 0 {
        k.is_rr() || k.is_cc()
    } else {
        !k.is_exact()
    };
    if inexact {
        let Ok(exact) = catch(&[Kind::DomainError], || k.get_exact()) else {
            return (dmp_one(u, k), f.to_vec(), g.to_vec());
        };
        let to = |f: &[El]| dmp_convert(f, u, k, &exact);
        let from = |f: &[El]| dmp_convert(f, u, &exact, k);
        let (h, cff, cfg) = inner_gcd(&to(f), &to(g), u, &exact);
        return (from(&h), from(&cff), from(&cfg));
    }
    let heu = query(|c| c.use_heu_gcd);
    let failed = [Kind::HeuristicGCDFailed];
    if k.is_field() {
        if k.is_qq()
            && heu
            && let Ok(r) = catch(&failed, || dmp_qq_heu_gcd(f, g, u, k))
        {
            return r;
        }
        if u == 0
            && let Some(r) = gfp_gcd(f, g, k)
        {
            return r;
        }
        dmp_ff_prs_gcd(f, g, u, k)
    } else {
        if k.is_zz()
            && heu
            && let Ok(r) = catch(&failed, || dmp_zz_heu_gcd(f, g, u))
        {
            return r;
        }
        dmp_rr_prs_gcd(f, g, u, k)
    }
}

/// `dmp_inner_gcd(f, g, u, K)`: the gcd and the cofactors.
pub fn dmp_inner_gcd(f: &[El], g: &[El], u: usize, k: &Dom) -> Cofactors {
    if u == 0 {
        return inner_gcd(f, g, 0, k);
    }
    let (j, fg) = dmp_multi_deflate(&[f.to_vec(), g.to_vec()], u, k);
    let (h, cff, cfg) = inner_gcd(&fg[0], &fg[1], u, k);
    let up = |f: Dmp| dmp_inflate(&f, &j, u, k);
    (up(h), up(cff), up(cfg))
}

pub fn dup_inner_gcd(f: &[El], g: &[El], k: &Dom) -> Cofactors {
    dmp_inner_gcd(f, g, 0, k)
}

pub fn dmp_gcd(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    dmp_inner_gcd(f, g, u, k).0
}

pub fn dup_gcd(f: &[El], g: &[El], k: &Dom) -> Dup {
    dmp_gcd(f, g, 0, k)
}

/// `dmp_lcm(f, g, u, K)`.
pub fn dmp_lcm(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    if k.is_field() {
        let h = dmp_quo(&dmp_mul(f, g, u, k), &dmp_gcd(f, g, u, k), u, k);
        return dmp_ground_monic(&h, u, k);
    }
    if u == 0 && (f.is_empty() || g.is_empty()) {
        return vec![];
    }
    let (fc, f) = dmp_ground_primitive(f, u, k);
    let (gc, g) = dmp_ground_primitive(g, u, k);
    let mut c = k.lcm(&fc, &gc);
    let h = dmp_quo(&dmp_mul(&f, &g, u, k), &dmp_gcd(&f, &g, u, k), u, k);
    if u == 0 {
        c = k.mul(&c, &k.canonical_unit(&dup_lc(&h, k)));
    }
    dmp_mul_ground(&h, &c, u, k)
}

/// `dmp_content(f, u, K)`: the gcd of the coefficients, a level `u - 1`
/// polynomial.
pub fn dmp_content(f: &[El], u: usize, k: &Dom) -> Dmp {
    let (mut cont, v) = (f[0].list().clone(), u - 1);
    if dmp_zero_p(f, u) {
        return cont;
    }
    if v > 0 && f.len() > 1 {
        let parts: Vec<&[El]> = f.iter().map(|c| &c.list()[..]).collect();
        let parts: Vec<&[El]> = parts.into_iter().filter(|c| !dmp_zero_p(c, v)).collect();
        if numbers_only(&parts, v, k) {
            return if k.is_field() {
                dmp_one(v, k)
            } else {
                dmp_ground(dmp_ground_content(f, u, k), v)
            };
        }
    }
    for c in &f[1..] {
        cont = dmp_gcd(&cont, c.list(), v, k);
        if dmp_one_p(&cont, v, k) {
            break;
        }
    }
    if k.is_negative(&dmp_ground_lc(&cont, v, k)) {
        dmp_neg(&cont, v, k)
    } else {
        cont
    }
}

pub fn dmp_primitive(f: &[El], u: usize, k: &Dom) -> (Dmp, Dmp) {
    let (cont, v) = (dmp_content(f, u, k), u - 1);
    if dmp_zero_p(f, u) || dmp_one_p(&cont, v, k) {
        return (cont, f.to_vec());
    }
    let g = f
        .iter()
        .map(|c| El::List(dmp_quo(c.list(), &cont, v, k)))
        .collect();
    (cont, g)
}

/// `dmp_cancel(f, g, u, K, include=False)`: `(cp, cq, p, q)`.
pub fn dmp_cancel(f: &[El], g: &[El], u: usize, k0: &Dom) -> (El, El, Dmp, Dmp) {
    let field = k0.is_field() && k0.has_assoc_ring();
    let k = if field { k0.get_ring() } else { k0.clone() };
    let (cp, cq, (_, mut p, mut q)) = if field {
        let (cq, f) = dmp_clear_denoms(f, u, k0, Some(&k), true);
        let (cp, g) = dmp_clear_denoms(g, u, k0, Some(&k), true);
        (cp, cq, dmp_inner_gcd(&f, &g, u, &k))
    } else {
        (k.one(), k.one(), dmp_inner_gcd(f, g, u, &k))
    };
    let (mut cp, cq) = if field {
        let (_, cp, cq) = k.cofactors(&cp, &cq);
        p = dmp_convert(&p, u, &k, k0);
        q = dmp_convert(&q, u, &k, k0);
        (cp, cq)
    } else {
        (cp, cq)
    };
    let pneg = k0.is_negative(&dmp_ground_lc(&p, u, k0));
    let qneg = k0.is_negative(&dmp_ground_lc(&q, u, k0));
    if pneg {
        p = dmp_neg(&p, u, k0);
    }
    if qneg {
        q = dmp_neg(&q, u, k0);
    }
    if pneg != qneg {
        cp = k.neg(&cp);
    }
    (cp, cq, p, q)
}

/// `dmp_cancel(f, g, u, K)`: `(p, q)` with the constants inside.
pub fn dmp_cancel_include(f: &[El], g: &[El], u: usize, k: &Dom) -> (Dmp, Dmp) {
    let (cp, cq, p, q) = dmp_cancel(f, g, u, k);
    let up = |c: &El| {
        if k.is_field() && k.has_assoc_ring() {
            k.convert_from(c, &k.get_ring())
        } else {
            c.clone()
        }
    };
    (
        dmp_mul_ground(&p, &up(&cp), u, k),
        dmp_mul_ground(&q, &up(&cq), u, k),
    )
}
