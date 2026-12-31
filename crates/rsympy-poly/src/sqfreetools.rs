//! `sympy.polys.sqfreetools`: square-free factorization of dense
//! polynomials.

use rsympy_num::PyDict;

use crate::coprime::square_free;
use crate::densearith::*;
use crate::densebasic::*;
use crate::densetools::*;
use crate::domain::Dom;
use crate::el::{Dmp, Dup, El};
use crate::error::{Kind, raise};
use crate::euclidtools::*;
use crate::galoistools::{gf_sqf_list, gf_sqf_part};

/// Factors with their multiplicities.
pub type FactorList = Vec<(Dmp, i64)>;

/// `_dmp_check_degrees(f, u, result)`.
pub(crate) fn check_degrees(f: &[El], u: usize, result: &[(Dmp, i64)]) {
    let mut degs = vec![0; u + 1];
    for (g, k) in result {
        for (d, e) in degs.iter_mut().zip(dmp_degree_list(g, u)) {
            *d += k * e;
        }
    }
    if degs != dmp_degree_list(f, u) {
        raise(Kind::AssertionError, "");
    }
}

pub(crate) fn no_multivariate_ff() -> ! {
    raise(
        Kind::NotImplementedError,
        "multivariate polynomials over finite fields",
    )
}

pub(crate) fn need_algebraic(k: &Dom) {
    if !k.is_alg() {
        raise(Kind::DomainError, "ground domain must be algebraic");
    }
}

/// `K.unit` of an algebraic field: its primitive element.
pub(crate) fn alg_unit(k: &Dom) -> El {
    let qq = Dom::QQ;
    El::Alg(dup_rem(&[qq.one(), qq.zero()], &alg_modulus(k), &qq))
}

pub fn dmp_sqf_p(f: &[El], u: usize, k: &Dom) -> bool {
    if dmp_zero_p(f, u) || square_free(f, u, k) {
        return true;
    }
    (0..=u).all(|i| {
        let fp = dmp_diff_in(f, 1, i, u, k);
        if dmp_zero_p(&fp, u) {
            return true;
        }
        dmp_degree_in(&dmp_gcd(f, &fp, u, k), i as i64, u) == 0
    })
}

pub fn dup_sqf_p(f: &[El], k: &Dom) -> bool {
    // (where the derivative is 0, `dmp_sqf_p` answers otherwise)
    if f.len() > 2 && (k.is_zz() || k.is_qq()) {
        let known = crate::resultant::surely_coprime(f, &dup_diff(f, 1, k), 0);
        if known {
            return true;
        }
    }
    f.is_empty() || dup_gcd(f, &dup_diff(f, 1, k), k).len() <= 1
}

/// The polynomial with the part of each coefficient that belongs to the
/// power i (0 or 1) of the primitive element.
fn half(f: &[El], u: usize, i: usize, dom: &Dom) -> Dmp {
    if u > 0 {
        let all = f.iter().map(|c| El::List(half(c.list(), u - 1, i, dom)));
        return dmp_strip(all.collect(), u);
    }
    let one = |c: &El| match c {
        El::Alg(c) => c
            .len()
            .checked_sub(i + 1)
            .map_or_else(|| dom.zero(), |at| c[at].clone()),
        _ => unreachable!("no number of the field"),
    };
    dup_strip(f.iter().map(one).collect())
}

/// `dmp_norm(f, u, K)`: the norm of f in `K.dom[X]`.
pub fn dmp_norm(f: &[El], u: usize, k: &Dom) -> Dmp {
    need_algebraic(k);
    let dom = k.dom();
    let modulus = alg_modulus(k);
    if matches!(k, Dom::Alg(_))
        && let [one, b, c] = &modulus[..]
        && dom.is_one(one)
    {
        // the product of y*r + z for both roots r of x**2 + b*x + c
        let part = |i| half(f, u, i, &dom);
        let (y, z) = (part(1), part(0));
        let mut out = dmp_sqr(&z, u, &dom);
        if b.truthy() {
            let mixed = dmp_mul_ground(&dmp_mul(&y, &z, u, &dom), b, u, &dom);
            out = dmp_sub(&out, &mixed, u, &dom);
        }
        let last = dmp_mul_ground(&dmp_sqr(&y, u, &dom), c, u, &dom);
        return dmp_add(&out, &last, u, &dom);
    }
    let g = dmp_raise(&modulus, u + 1, 0);
    let (h, _) = dmp_inject(f, u, k, true);
    dmp_resultant(&g, &h, u + 1, &dom).into_list()
}

/// `dmp_sqf_norm(f, u, K)`: shifts s, the shifted f and its square-free
/// norm.
pub fn dmp_sqf_norm(f: &[El], u: usize, k: &Dom) -> (Vec<i64>, Dmp, Dmp) {
    need_algebraic(k);
    let dom = k.dom();
    let unit = alg_unit(k);
    let step = |s: &[i64]| -> Vec<El> {
        let neg = k.neg(&unit);
        s.iter().map(|s| k.mul(&neg, &k.from_i64(*s))).collect()
    };
    let n = u + 1;
    // the shifts of `_dmp_sqf_norm_shifts`, after "no shift"
    let mut singles = vec![];
    if u > 0 {
        let d = dmp_degree_list(f, u);
        let mut vars: Vec<usize> = (0..n).filter(|i| d[*i] > 0).collect();
        vars.sort_by_key(|i| (d[*i], *i));
        for i in vars {
            let mut s = vec![0; n];
            s[i] = 1;
            singles.push(s);
        }
    }
    let mut singles = singles.into_iter();
    let (mut s, mut g, mut j) = (vec![0; n], f.to_vec(), 0);
    loop {
        let r = dmp_norm(&g, u, k);
        if dmp_sqf_p(&r, u, &dom) {
            return (s, g, r);
        }
        s = singles.next().unwrap_or_else(|| {
            j += 1;
            vec![j; n]
        });
        g = dmp_shift(f, &step(&s), u, k);
    }
}

/// The integers of a polynomial over a finite field, for `galoistools`.
pub(crate) fn to_gf(f: &[El], k: &Dom) -> Vec<rsympy_num::Int> {
    // (dup_convert to ZZ gives symmetric numbers; gf_* reduce them)
    f.iter().map(|c| k.ff_to_int(c)).collect()
}

pub(crate) fn from_gf(f: &[rsympy_num::Int], k: &Dom) -> Dup {
    dup_strip(f.iter().map(|c| k.from_int(c)).collect())
}

/// `dmp_sqf_part(f, u, K)`.
pub fn dmp_sqf_part(f: &[El], u: usize, k: &Dom) -> Dmp {
    if k.is_ff() {
        if u > 0 {
            no_multivariate_ff();
        }
        return from_gf(&gf_sqf_part(&to_gf(f, k), &k.characteristic()), k);
    }
    if dmp_zero_p(f, u) {
        return f.to_vec();
    }
    let f = if k.is_negative(&dmp_ground_lc(f, u, k)) {
        dmp_neg(f, u, k)
    } else {
        f.to_vec()
    };
    let sqf = if square_free(&f, u, k) {
        f
    } else {
        let mut gcd = f.clone();
        for i in 0..=u {
            gcd = dmp_gcd(&gcd, &dmp_diff_in(&f, 1, i, u, k), u, k);
        }
        dmp_quo(&f, &gcd, u, k)
    };
    if k.is_field() {
        dmp_ground_monic(&sqf, u, k)
    } else {
        dmp_ground_primitive(&sqf, u, k).1
    }
}

pub fn dup_sqf_part(f: &[El], k: &Dom) -> Dup {
    dmp_sqf_part(f, 0, k)
}

/// The leading constant taken out of f, which is monic or primitive then.
fn normal(f: &[El], u: usize, k: &Dom) -> (El, Dmp) {
    if k.is_field() {
        return (dmp_ground_lc(f, u, k), dmp_ground_monic(f, u, k));
    }
    let (c, g) = dmp_ground_primitive(f, u, k);
    if k.is_negative(&dmp_ground_lc(&g, u, k)) {
        (k.neg(&c), dmp_neg(&g, u, k))
    } else {
        (c, g)
    }
}

/// Yun's algorithm in the main variable: `(i, factor)` pairs.
fn yun(f: &[El], u: usize, k: &Dom, all: bool) -> Vec<(i64, Dmp)> {
    let mut found = vec![];
    let (_, mut p, mut q) = dmp_inner_gcd(f, &dmp_diff(f, 1, u, k), u, k);
    let mut i = 1;
    loop {
        let h = dmp_sub(&q, &dmp_diff(&p, 1, u, k), u, k);
        if dmp_zero_p(&h, u) {
            found.push((i, p));
            return found;
        }
        let g;
        (g, p, q) = dmp_inner_gcd(&p, &h, u, k);
        if all || dmp_degree(&g, u) > 0 {
            found.push((i, g));
        }
        i += 1;
    }
}

/// `dmp_sqf_list(f, u, K, all)`.
pub fn dmp_sqf_list(f: &[El], u: usize, k: &Dom, all: bool) -> (El, FactorList) {
    if k.is_ff() {
        if u > 0 {
            no_multivariate_ff();
        }
        let (c, factors) = gf_sqf_list(&to_gf(f, k), &k.characteristic(), all);
        let factors: FactorList = factors.iter().map(|(f, i)| (from_gf(f, k), *i)).collect();
        check_degrees(f, 0, &factors);
        return (k.from_int(&c), factors);
    }
    let (mut coeff, g) = normal(f, u, k);
    let deg = dmp_degree(&g, u);
    if u == 0 {
        if deg <= 0 {
            return (coeff, vec![]);
        }
        let result: FactorList = yun(&g, 0, k, all)
            .into_iter()
            .map(|(i, p)| (p, i))
            .collect();
        check_degrees(f, 0, &result);
        return (coeff, result);
    }
    if deg < 0 {
        return (coeff, vec![]);
    }
    let (content, g) = dmp_primitive(&g, u, k);
    let mut found: PyDict<i64, Dmp> = PyDict::new();
    if deg != 0 {
        found = yun(&g, u, k, all).into_iter().collect();
    }
    let (c, rest) = dmp_sqf_list(&content, u - 1, k, all);
    coeff = k.mul(&coeff, &c);
    for (g, i) in rest {
        let g = vec![El::List(g)];
        match found.get_mut(&i) {
            Some(old) => *old = dmp_mul(old, &g, u, k),
            None => {
                found.insert(i, g);
            }
        }
    }
    let mut result: FactorList = found.into_iter().map(|(i, p)| (p, i)).collect();
    result.sort_by_key(|(_, i)| *i);
    check_degrees(f, u, &result);
    (coeff, result)
}

pub fn dup_sqf_list(f: &[El], k: &Dom, all: bool) -> (El, FactorList) {
    dmp_sqf_list(f, 0, k, all)
}

/// `dmp_sqf_list_include(f, u, K, all)`.
pub fn dmp_sqf_list_include(f: &[El], u: usize, k: &Dom, all: bool) -> FactorList {
    let (coeff, mut factors) = dmp_sqf_list(f, u, k, all);
    match factors.first_mut() {
        Some((g, 1)) => *g = dmp_mul_ground(g, &coeff, u, k),
        _ => factors.insert(0, (dmp_ground(coeff, u), 1)),
    }
    factors
}

/// `dup_gff_list(f, K)`: greatest factorial factorization.
pub fn dup_gff_list(f: &[El], k: &Dom) -> FactorList {
    if f.is_empty() {
        raise(
            Kind::ValueError,
            "greatest factorial factorization doesn't exist for a zero polynomial",
        );
    }
    let f = dup_monic(f, k);
    if f.len() == 1 {
        return vec![];
    }
    let mut g = dup_gcd(&f, &dup_shift(&f, &k.one(), k), k);
    let mut found = dup_gff_list(&g, k);
    for (h, i) in &mut found {
        g = dup_mul(&g, &dup_shift(h, &k.neg(&k.from_i64(*i)), k), k);
        *i += 1;
    }
    let f = dup_quo(&f, &g, k);
    if f.len() != 1 {
        found.insert(0, (f, 1));
    }
    found
}

#[cfg(test)]
mod tests {
    use rsympy_num::{Int, Rational};

    use super::*;
    use crate::factortools::number_field;

    #[test]
    fn norms_like_resultants() {
        let mut s = 0x7777_1234_5678_9abcu64;
        let mut dice = |n: u64| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s % n
        };
        let rat = |n: i64, d: i64| El::Rat(Rational::new(Int::from(n), Int::from(d)).unwrap());
        let field = |m: [i64; 3]| number_field(m.iter().map(|&c| rat(c, 1)).collect());
        let fields = [
            field([1, 0, 1]),
            field([1, 0, -2]),
            field([1, -1, 1]),
            field([1, 3, 1]),
        ];
        for round in 0..200 {
            let k = &fields[round % 4];
            let mut number = || {
                let mut c = || rat(dice(7) as i64 - 3, 1 + dice(3) as i64);
                El::Alg(dup_strip(vec![c(), c()]))
            };
            let mut rows = vec![];
            for _ in 0..3 {
                rows.push(El::List(dup_strip((0..3).map(|_| number()).collect())));
            }
            let f = dmp_strip(rows, 1);
            let dom = k.dom();
            let g = dmp_raise(&alg_modulus(k), 2, 0);
            let (h, _) = dmp_inject(&f, 1, k, true);
            let plain = dmp_resultant(&g, &h, 2, &dom).into_list();
            assert_eq!(dmp_norm(&f, 1, k), plain, "{f:?}");
        }
    }
}
