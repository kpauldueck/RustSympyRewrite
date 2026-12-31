//! `sympy.polys.densetools`: calculus, evaluation, content, composition and
//! the like for dense recursive polynomials.

use rsympy_num::limbs::{of_words, words_of};
use rsympy_num::{Int, Rational};

use crate::densearith::*;
use crate::densebasic::*;
use crate::domain::Dom;
use crate::el::{Dmp, Dup, El};
use crate::error::{Kind, raise};

/// Wraps the coefficients of a list one level down, to call level `u - 1`
/// functions on a coefficient of a level `u` polynomial.
fn rows(f: &[El], h: impl Fn(&[El]) -> Dmp) -> Dmp {
    f.iter().map(|c| El::List(h(c.list()))).collect()
}

fn check_in(j: usize, u: usize) {
    if j > u {
        raise(Kind::IndexError, format!("0 <= j <= {u} expected, got {j}"));
    }
}

/// `dmp_integrate(f, m, u, K)`.
pub fn dmp_integrate(f: &[El], m: i64, u: usize, k: &Dom) -> Dmp {
    if m <= 0 || dmp_zero_p(f, u) {
        return f.to_vec();
    }
    let mut g: Vec<El> = f
        .iter()
        .rev()
        .enumerate()
        .map(|(i, c)| {
            let i = i as i64;
            let mut n = k.from_i64(i + 1);
            for j in 1..m {
                n = k.mul(&n, &k.from_i64(i + j + 1));
            }
            if u == 0 {
                k.exquo(c, &n)
            } else {
                El::List(dmp_quo_ground(c.list(), &n, u - 1, k))
            }
        })
        .collect();
    g.reverse();
    g.extend(zero_els(m as usize, u, k));
    g
}

pub fn dmp_integrate_in(f: &[El], m: i64, j: usize, u: usize, k: &Dom) -> Dmp {
    check_in(j, u);
    if j == 0 {
        return dmp_integrate(f, m, u, k);
    }
    dmp_strip(rows(f, |c| dmp_integrate_in(c, m, j - 1, u - 1, k)), u)
}

/// `dmp_diff(f, m, u, K)`.
pub fn dmp_diff(f: &[El], m: i64, u: usize, k: &Dom) -> Dmp {
    if m <= 0 {
        return f.to_vec();
    }
    let n = dmp_degree(f, u);
    if n < m {
        return dmp_zero(u);
    }
    let deriv = f[..f.len() - m as usize]
        .iter()
        .zip((0..=n).rev())
        .map(|(c, n)| {
            let mut e = rsympy_num::Int::from(n);
            for i in n - m + 1..n {
                e = e * rsympy_num::Int::from(i);
            }
            let e = k.from_int(&e);
            if u == 0 {
                k.mul(&e, c)
            } else {
                El::List(dmp_mul_ground(c.list(), &e, u - 1, k))
            }
        })
        .collect();
    dmp_strip(deriv, u)
}

pub fn dup_diff(f: &[El], m: i64, k: &Dom) -> Dup {
    dmp_diff(f, m, 0, k)
}

pub fn dmp_diff_in(f: &[El], m: i64, j: usize, u: usize, k: &Dom) -> Dmp {
    check_in(j, u);
    if j == 0 {
        return dmp_diff(f, m, u, k);
    }
    dmp_strip(rows(f, |c| dmp_diff_in(c, m, j - 1, u - 1, k)), u)
}

/// `dup_eval(f, a, K)`.
pub fn dup_eval(f: &[El], a: &El, k: &Dom) -> El {
    if !a.truthy() {
        return dup_tc(f, k);
    }
    if let Some(value) = eval_words(f, a) {
        return value;
    }
    f.iter().fold(k.zero(), |r, c| k.add(&k.mul(&r, a), c))
}

/// The value over ZZ or QQ, as long as all integers stay small.
fn eval_words(f: &[El], a: &El) -> Option<El> {
    match a {
        El::Int(a) => {
            let (mut r, a) = (0i128, i128::from(a.as_i64()?));
            for c in f {
                let El::Int(c) = c else { return None };
                r = r.checked_mul(a)?.checked_add(i128::from(c.as_i64()?))?;
            }
            Some(El::Int(Int::from(r)))
        }
        El::Rat(a) => {
            let word = |n: &Int| n.as_i64().map(i128::from);
            let (p, q) = (word(a.numer())?, word(a.denom())?);
            // r/s, where s is a power of q
            let (mut r, mut s) = (0i128, 1i128);
            for (i, c) in f.iter().enumerate() {
                let El::Rat(c) = c else { return None };
                if !c.is_integer() {
                    return None;
                }
                if i > 0 && q != 1 {
                    s = s.checked_mul(q)?;
                }
                r = (r.checked_mul(p)?).checked_add(word(c.numer())?.checked_mul(s)?)?;
            }
            Some(El::Rat(Rational::new(Int::from(r), Int::from(s)).ok()?))
        }
        _ => None,
    }
}

/// `dmp_eval(f, a, u, K)` for `u > 0`: a polynomial of level `u - 1`.
pub fn dmp_eval(f: &[El], a: &El, u: usize, k: &Dom) -> Dmp {
    let v = u - 1;
    if !a.truthy() {
        return f.last().expect("a polynomial of level > 0").list().clone();
    }
    let mut result = f[0].list().clone();
    for c in &f[1..] {
        if !(matches!(k, Dom::ZZ | Dom::QQ) && k.is_one(a)) {
            result = dmp_mul_ground(&result, a, v, k);
        }
        result = dmp_add_to(result, c.list(), v, k);
    }
    result
}

/// `dmp_eval_in(f, a, j, u, K)`: a level `u - 1` polynomial, or an element
/// for `u = 0`.
pub fn dmp_eval_in(f: &[El], a: &El, j: usize, u: usize, k: &Dom) -> El {
    check_in(j, u);
    if u == 0 {
        return dup_eval(f, a, k);
    }
    if j == 0 {
        return El::List(dmp_eval(f, a, u, k));
    }
    let v = u - 1;
    let g = f.iter().map(|c| dmp_eval_in(c.list(), a, j - 1, v, k));
    El::List(dmp_strip(g.collect(), v))
}

fn rec_eval_tail(g: &[El], i: usize, a: &[El], u: usize, k: &Dom) -> El {
    if i == u {
        return dup_eval(g, &a[a.len() - 1], k);
    }
    let h: Vec<El> = g
        .iter()
        .map(|c| rec_eval_tail(c.list(), i + 1, a, u, k))
        .collect();
    if i + a.len() < u + 1 {
        El::List(h)
    } else {
        dup_eval(&h, &a[a.len() + i - 1 - u], k)
    }
}

/// `dmp_eval_tail(f, A, u, K)`: values for the last variables. An element
/// if all of them are given.
pub fn dmp_eval_tail(f: &[El], a: &[El], u: usize, k: &Dom) -> El {
    if a.is_empty() {
        return El::List(f.to_vec());
    }
    if dmp_zero_p(f, u) {
        // (SymPy's dmp_zero(-1) is [] too)
        return if a.len() > u {
            k.zero()
        } else {
            El::List(dmp_zero(u - a.len()))
        };
    }
    let e = rec_eval_tail(f, 0, a, u, k);
    if u + 1 == a.len() {
        e
    } else {
        El::List(dmp_strip(e.into_list(), u - a.len()))
    }
}

/// `dmp_diff_eval_in(f, m, a, j, u, K)` for `u > 0`.
pub fn dmp_diff_eval_in(f: &[El], m: i64, a: &El, j: usize, u: usize, k: &Dom) -> El {
    if j > u {
        raise(
            Kind::IndexError,
            format!("-{u} <= j < {u} expected, got {j}"),
        );
    }
    if j == 0 {
        let d = dmp_diff(f, m, u, k);
        return if u == 0 {
            dup_eval(&d, a, k)
        } else {
            El::List(dmp_eval(&d, a, u, k))
        };
    }
    let v = u - 1;
    let g = f
        .iter()
        .map(|c| dmp_diff_eval_in(c.list(), m, a, j - 1, v, k));
    El::List(dmp_strip(g.collect(), v))
}

/// `dup_trunc(f, p, K)`.
pub fn dup_trunc(f: &[El], p: &El, k: &Dom) -> Dup {
    let g = match (k, p) {
        (Dom::ZZ, El::Int(p)) => {
            let half = p.floor_div(&2.into()).expect("2");
            let one = |c: &El| {
                let c = c.as_int().py_mod(p).unwrap_or_else(|_| zero_div());
                El::Int(if c > half { c - p } else { c })
            };
            f.iter().map(one).collect()
        }
        (Dom::FF(_), El::Ff(p)) => {
            // (int(c) is from 0 to p - 1)
            let one = |c: &El| match c {
                El::Ff(c) => k.from_int(&c.py_mod(p).unwrap_or_else(|_| zero_div())),
                c => c.clone(),
            };
            f.iter().map(one).collect()
        }
        _ => f.iter().map(|c| k.pymod(c, p)).collect(),
    };
    dup_strip(g)
}

fn zero_div() -> ! {
    raise(
        Kind::ZeroDivisionError,
        "integer division or modulo by zero",
    )
}

/// `dmp_trunc(f, p, u, K)`: p is a polynomial of level `u - 1`.
pub fn dmp_trunc(f: &[El], p: &[El], u: usize, k: &Dom) -> Dmp {
    dmp_strip(rows(f, |c| dmp_rem(c, p, u - 1, k)), u)
}

pub fn dmp_ground_trunc(f: &[El], p: &El, u: usize, k: &Dom) -> Dmp {
    if u == 0 {
        return dup_trunc(f, p, k);
    }
    dmp_strip(rows(f, |c| dmp_ground_trunc(c, p, u - 1, k)), u)
}

pub fn dmp_ground_monic(f: &[El], u: usize, k: &Dom) -> Dmp {
    if dmp_zero_p(f, u) {
        return f.to_vec();
    }
    let lc = dmp_ground_lc(f, u, k);
    if k.is_one(&lc) {
        f.to_vec()
    } else {
        dmp_exquo_ground(f, &lc, u, k)
    }
}

pub fn dup_monic(f: &[El], k: &Dom) -> Dup {
    dmp_ground_monic(f, 0, k)
}

/// `dmp_ground_content(f, u, K)`.
pub fn dmp_ground_content(f: &[El], u: usize, k: &Dom) -> El {
    let mut cont = k.zero();
    if dmp_zero_p(f, u) {
        return cont;
    }
    for c in f {
        cont = if u == 0 {
            k.gcd(&cont, c)
        } else {
            k.gcd(&cont, &dmp_ground_content(c.list(), u - 1, k))
        };
        if !k.is_qq() && k.is_one(&cont) {
            break;
        }
    }
    cont
}

pub fn dup_content(f: &[El], k: &Dom) -> El {
    dmp_ground_content(f, 0, k)
}

pub fn dmp_ground_primitive(f: &[El], u: usize, k: &Dom) -> (El, Dmp) {
    if dmp_zero_p(f, u) {
        return (k.zero(), f.to_vec());
    }
    let cont = dmp_ground_content(f, u, k);
    if k.is_one(&cont) {
        (cont, f.to_vec())
    } else {
        let g = dmp_quo_ground(f, &cont, u, k);
        (cont, g)
    }
}

pub fn dup_primitive(f: &[El], k: &Dom) -> (El, Dup) {
    dmp_ground_primitive(f, 0, k)
}

pub fn dmp_ground_extract(f: &[El], g: &[El], u: usize, k: &Dom) -> (El, Dmp, Dmp) {
    let gcd = k.gcd(&dmp_ground_content(f, u, k), &dmp_ground_content(g, u, k));
    if k.is_one(&gcd) {
        return (gcd, f.to_vec(), g.to_vec());
    }
    let (f, g) = (dmp_quo_ground(f, &gcd, u, k), dmp_quo_ground(g, &gcd, u, k));
    (gcd, f, g)
}

/// `dup_real_imag(f, K)`: f1 and f2 with `f(x + I*y) = f1 + I*f2`.
pub fn dup_real_imag(f: &[El], k: &Dom) -> (Dmp, Dmp) {
    if !k.is_zz() && !k.is_qq() {
        raise(
            Kind::DomainError,
            format!("computing real and imaginary parts is not supported over {k:?}"),
        );
    }
    let (mut f1, mut f2) = (dmp_zero(1), dmp_zero(1));
    let Some((first, rest)) = f.split_first() else {
        return (f1, f2);
    };
    let list = El::List;
    let g = vec![
        list(vec![list(vec![k.one(), k.zero()])]),
        list(vec![list(vec![k.one()]), list(vec![])]),
    ];
    let mut h = dmp_ground(first.clone(), 2);
    for c in rest {
        h = dmp_mul(&h, &g, 2, k);
        h = dmp_add_term(&h, &list(dmp_ground(c.clone(), 1)), 0, 2, k);
    }
    for (i, c) in h.iter().rev().enumerate() {
        let c = c.list();
        // (dup_to_raw_dict keeps a zero, `[[]]`, which changes nothing)
        match i % 4 {
            0 => f1 = dmp_add(&f1, c, 1, k),
            1 => f2 = dmp_add(&f2, c, 1, k),
            2 => f1 = dmp_sub(&f1, c, 1, k),
            _ => f2 = dmp_sub(&f2, c, 1, k),
        }
    }
    (f1, f2)
}

pub fn dup_mirror(f: &[El], k: &Dom) -> Dup {
    let n = f.len();
    let sign = |(i, c): (usize, &El)| {
        if (n - i).is_multiple_of(2) {
            k.neg(c)
        } else {
            c.clone()
        }
    };
    f.iter().enumerate().map(sign).collect()
}

pub fn dup_scale(f: &[El], a: &El, k: &Dom) -> Dup {
    let mut f = f.to_vec();
    let mut b = a.clone();
    for i in (0..f.len().saturating_sub(1)).rev() {
        f[i] = k.mul(&b, &f[i]);
        b = k.mul(&b, a);
    }
    f
}

pub fn dup_shift(f: &[El], a: &El, k: &Dom) -> Dup {
    let mut f = f.to_vec();
    if let (Dom::ZZ, El::Int(a)) = (k, a) {
        let mut v: Vec<Int> = f.iter().map(|c| c.as_int().clone()).collect();
        shift(&mut v, a);
        return v.into_iter().map(El::Int).collect();
    }
    for i in (1..f.len()).rev() {
        for j in 0..i {
            f[j + 1] = k.add(&f[j + 1], &k.mul(a, &f[j]));
        }
    }
    f
}

/// `f(x + a)` for integers, in words if no number on the way is too large.
fn shift(f: &mut Vec<Int>, a: &Int) {
    macro_rules! in_words {
        ($t:ty, $a:expr) => {{
            let mut v: Vec<$t> = (f.iter())
                .map(|c| c.as_i64().map_or(0, <$t>::from))
                .collect();
            let a = <$t>::from($a);
            for i in (1..v.len()).rev() {
                for j in 0..i {
                    v[j + 1] += a * v[j];
                }
            }
            f.clear();
            f.extend(v.into_iter().map(Int::from));
        }};
    }
    let bits = f.iter().map(Int::bit_length).max().unwrap_or(0);
    if bits < 64
        && let Some(a) = a.as_i64().filter(|a| a.unsigned_abs() < 1 << 31)
    {
        // (|f| at 1 + |a|, with every coefficient the largest)
        let growth = (a.unsigned_abs() + 1) as f64;
        let most = bits as f64 + growth.log2() * f.len() as f64 + 2.0;
        let small = f.iter().all(|c| c.as_i64().is_some());
        if small && most < 63.0 {
            in_words!(i64, a);
            return;
        } else if small && most < 127.0 {
            in_words!(i128, a);
            return;
        }
    }
    if let Some(a) = a.as_i64() {
        // the same bound, in words of 64 bits
        let bits = f.iter().map(Int::bit_length).max().unwrap_or(0);
        let growth = (a.unsigned_abs() as f64 + 1.0).log2();
        let most = bits as f64 + growth * f.len() as f64 + 2.0;
        let words = ((most + 1.0) / 64.0).floor() as usize + 1;
        if words <= 32 {
            in_limbs(f, a, words);
            return;
        }
    }
    let one = a.is_one();
    for i in (1..f.len()).rev() {
        for j in 0..i {
            let (from, to) = f.split_at_mut(j + 1);
            if one {
                to[0].add_in_place(&from[j]);
            } else if !from[j].is_zero() {
                to[0].add_in_place(&(a * &from[j]));
            }
        }
    }
}

/// [`shift`] in two's complement with `words` words a number, where no
/// number on the way needs more: wrapping arithmetic is then exact.
fn in_limbs(f: &mut [Int], a: i64, words: usize) {
    let w = words;
    let mut v = vec![0u64; f.len() * w];
    for (c, out) in f.iter().zip(v.chunks_mut(w)) {
        let mag = c.to_ubig_abs();
        let mag = words_of(&mag);
        out[..mag.len()].copy_from_slice(&mag);
        if c.is_negative() {
            negate(out);
        }
    }
    let (m, minus) = (u128::from(a.unsigned_abs()), a < 0);
    let mut t = vec![0u64; w];
    for i in (1..f.len()).rev() {
        for j in 0..i {
            let (from, to) = v.split_at_mut((j + 1) * w);
            let (src, dst) = (&from[j * w..], &mut to[..w]);
            let mut carry = 0u128;
            for (t, s) in t.iter_mut().zip(src) {
                let p = u128::from(*s) * m + carry;
                *t = p as u64;
                carry = p >> 64;
            }
            let mut over = false;
            for (d, t) in dst.iter_mut().zip(&t) {
                let (x, o1) = if minus {
                    d.overflowing_sub(*t)
                } else {
                    d.overflowing_add(*t)
                };
                let (x, o2) = if minus {
                    x.overflowing_sub(u64::from(over))
                } else {
                    x.overflowing_add(u64::from(over))
                };
                *d = x;
                over = o1 || o2;
            }
        }
    }
    for (c, out) in f.iter_mut().zip(v.chunks_mut(w)) {
        let negative = out[w - 1] >> 63 == 1;
        if negative {
            negate(out);
        }
        let mag = Int::from_ubig(of_words(out));
        *c = if negative { -mag } else { mag };
    }
}

/// The two's complement of a number in words.
fn negate(x: &mut [u64]) {
    let mut carry = true;
    for w in x.iter_mut() {
        (*w, carry) = (!*w).overflowing_add(u64::from(carry));
    }
}

pub fn dmp_shift(f: &[El], a: &[El], u: usize, k: &Dom) -> Dmp {
    if u == 0 {
        return dup_shift(f, &a[0], k);
    }
    if dmp_zero_p(f, u) {
        return f.to_vec();
    }
    let (a0, a1) = (&a[0], &a[1..]);
    let mut f = if a1.iter().any(El::truthy) {
        rows(f, |c| dmp_shift(c, a1, u - 1, k))
    } else {
        f.to_vec()
    };
    if a0.truthy() {
        for i in (1..f.len()).rev() {
            for j in 0..i {
                let t = dmp_mul_ground(f[j].list(), a0, u - 1, k);
                f[j + 1] = El::List(dmp_add(f[j + 1].list(), &t, u - 1, k));
            }
        }
    }
    dmp_strip(f, u)
}

pub fn dup_transform(f: &[El], p: &[El], q: &[El], k: &Dom) -> Dup {
    let Some((first, rest)) = f.split_first() else {
        return vec![];
    };
    let (mut h, mut qi) = (vec![first.clone()], vec![k.one()]);
    for c in rest {
        qi = dup_mul(&qi, q, k);
        h = dup_add(&dup_mul(&h, p, k), &dup_mul_ground(&qi, c, k), k);
    }
    h
}

/// `dmp_compose(f, g, u, K)`.
pub fn dmp_compose(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
    if u == 0 && g.len() <= 1 {
        return dup_strip(vec![dup_eval(f, &dup_lc(g, k), k)]);
    }
    if dmp_zero_p(f, u) {
        return f.to_vec();
    }
    let mut h = vec![f[0].clone()];
    for c in &f[1..] {
        h = dmp_add_term(&dmp_mul(&h, g, u, k), c, 0, u, k);
    }
    h
}

pub fn dup_compose(f: &[El], g: &[El], k: &Dom) -> Dup {
    dmp_compose(f, g, 0, k)
}

fn dup_right_decompose(f: &[El], s: usize, k: &Dom) -> Dup {
    let n = f.len() - 1;
    let lc = dup_lc(f, k);
    let r = n / s;
    let mut g = vec![k.one()];
    for i in 1..s {
        let mut coeff = k.zero();
        for j in 0..i {
            // the coefficients of x**(n + j - i) in f, x**(s - j) in g
            let (fc, gc) = (&f[i - j], &g[j]);
            if !fc.truthy() {
                continue;
            }
            let m = k.from_i64(i as i64 - (r * j) as i64);
            coeff = k.add(&coeff, &k.mul(&k.mul(&m, fc), gc));
        }
        let d = k.mul(&k.from_i64((i * r) as i64), &lc);
        g.push(k.quo(&coeff, &d));
    }
    g.push(k.zero());
    dup_strip(g)
}

fn dup_left_decompose(f: &[El], h: &[El], k: &Dom) -> Option<Dup> {
    let (mut f, mut g) = (f.to_vec(), Vec::new());
    while !f.is_empty() {
        let (q, r) = dup_div(&f, h, k);
        if dup_degree(&r) > 0 {
            return None;
        }
        g.push(dup_lc(&r, k));
        f = q;
    }
    g.reverse();
    Some(dup_strip(g))
}

/// `dup_decompose(f, K)`.
pub fn dup_decompose(f: &[El], k: &Dom) -> Vec<Dup> {
    let mut f = f.to_vec();
    let mut found = Vec::new();
    'more: loop {
        let df = f.len().saturating_sub(1);
        for s in 2..df {
            if !df.is_multiple_of(s) {
                continue;
            }
            let h = dup_right_decompose(&f, s, k);
            if let Some(g) = dup_left_decompose(&f, &h, k) {
                f = g;
                found.push(h);
                continue 'more;
            }
        }
        found.push(f);
        found.reverse();
        return found;
    }
}

/// `dmp_alg_inject(f, u, K)`: the generator of the extension as a new first
/// variable, over `K.dom`.
pub fn dmp_alg_inject(f: &[El], u: usize, k: &Dom) -> (Dmp, usize, Dom) {
    let mut h = Terms::new();
    let mut put = |e: i64, m: &[i64], c: El| {
        if c.truthy() {
            h.insert([&[e], m].concat(), c);
        }
    };
    let terms = dmp_to_dict(f, u);
    if !(k.is_gaussian() || k.is_alg()) {
        raise(
            Kind::DomainError,
            "computation can be done only in an algebraic domain",
        );
    }
    for (m, g) in terms.iter() {
        match g {
            El::GaussZ(z) => {
                put(0, m, El::Int(z.0.clone()));
                put(1, m, El::Int(z.1.clone()));
            }
            El::GaussQ(z) => {
                put(0, m, El::Rat(z.0.clone()));
                put(1, m, El::Rat(z.1.clone()));
            }
            El::Alg(a) => {
                for (i, c) in a.iter().rev().enumerate() {
                    put(i as i64, m, c.clone());
                }
            }
            _ => unreachable!("an algebraic domain"),
        }
    }
    let dom = k.dom();
    (dmp_from_dict(&h, u + 1, &dom), u + 1, dom)
}

/// `K.mod.to_list()` of an algebraic field (for ZZ_I and QQ_I, x**2 + 1).
pub fn alg_modulus(k: &Dom) -> Dup {
    match k {
        Dom::Alg(a) => a.modulus.clone(),
        Dom::ZZI | Dom::QQI => {
            let d = k.dom();
            vec![d.one(), d.zero(), d.one()]
        }
        _ => raise(Kind::DomainError, "ground domain must be algebraic"),
    }
}

/// `dmp_lift(f, u, K)`: the norm of f, over `K.dom`.
pub fn dmp_lift(f: &[El], u: usize, k: &Dom) -> El {
    let (g, v, k2) = dmp_alg_inject(f, u, k);
    let levels: Vec<usize> = (1..=v).collect();
    let p = dmp_include(&alg_modulus(k), &levels, 0, &k2);
    crate::euclidtools::dmp_resultant(&g, &p, v, &k2)
}

/// `dup_sign_variations(f, K)`.
pub fn dup_sign_variations(f: &[El], k: &Dom) -> i64 {
    let unsupported = || {
        raise(
            Kind::DomainError,
            format!("sign variation counting not supported over {k:?}"),
        )
    };
    let is_negative = |a: &El| match k {
        Dom::ZZ | Dom::QQ | Dom::RR(_) => k.is_negative(a),
        Dom::Alg(field) => (field.ops.below_zero(k, a)).unwrap_or_else(&unsupported),
        Dom::Poly(r) | Dom::Frac(r) => (r.symbols.first())
            .and_then(|x| x.0.ops())
            .and_then(|ops| ops.below_zero(k, a))
            .unwrap_or_else(&unsupported),
        _ => unsupported(),
    };
    // (SymPy asks the domain before it looks at the polynomial)
    is_negative(&k.zero());
    if k.is_zz() || k.is_qq() {
        // (by the signs alone, without the products)
        let signs = f.iter().filter(|c| c.truthy()).map(is_negative);
        let changes = signs.fold((None, 0), |(prev, n), s| {
            (Some(s), n + i64::from(prev.is_some_and(|p| p != s)))
        });
        return changes.1;
    }
    let (mut prev, mut n) = (k.zero(), 0);
    for c in f {
        if is_negative(&k.mul(c, &prev)) {
            n += 1;
        }
        if c.truthy() {
            prev = c.clone();
        }
    }
    n
}

fn rec_clear_denoms(g: &[El], v: usize, k0: &Dom, k1: &Dom) -> El {
    g.iter().fold(k1.one(), |common, c| {
        let d = if v == 0 {
            k0.denom(c)
        } else {
            rec_clear_denoms(c.list(), v - 1, k0, k1)
        };
        k1.lcm(&common, &d)
    })
}

/// `dmp_clear_denoms(f, u, K0, K1, convert)`: the common denominator (in
/// K1) and the polynomial times it, in K0 or (`convert`) in K1.
pub fn dmp_clear_denoms(
    f: &[El],
    u: usize,
    k0: &Dom,
    k1: Option<&Dom>,
    convert: bool,
) -> (El, Dmp) {
    let k1 = match k1 {
        Some(k1) => k1.clone(),
        None if k0.has_assoc_ring() => k0.get_ring(),
        None => k0.clone(),
    };
    let common = rec_clear_denoms(f, u, k0, &k1);
    if k1.is_one(&common) {
        let g = if convert {
            dmp_convert(f, u, k0, &k1)
        } else {
            f.to_vec()
        };
        return (common, g);
    }
    if u == 0 {
        let g: Dup = f
            .iter()
            .map(|c| k1.mul(&k0.numer(c), &k1.quo(&common, &k0.denom(c))))
            .collect();
        let g = if convert {
            g
        } else {
            dmp_convert(&g, 0, &k1, k0)
        };
        return (common, g);
    }
    // (SymPy multiplies an element of K0 by one of K1)
    let g = dmp_mul_ground(f, &k0.convert_from(&common, &k1), u, k0);
    let g = if convert {
        dmp_convert(&g, u, k0, &k1)
    } else {
        g
    };
    (common, g)
}

/// `dup_revert(f, n, K)`: `f**(-1)` modulo `x**n`.
pub fn dup_revert(f: &[El], n: i64, k: &Dom) -> Dup {
    let mut g = vec![k.revert(&dup_tc(f, k))];
    if n <= 0 {
        raise(Kind::ValueError, "expected a positive input");
    }
    let mut h = vec![k.one(), k.zero(), k.zero()];
    let steps = (n as f64).log2().ceil() as i64;
    for _ in 0..steps {
        let a = dup_mul_ground(&g, &k.from_i64(2), k);
        let b = dup_mul(f, &dup_sqr(&g, k), k);
        g = dup_rem(&dup_sub(&a, &b, k), &h, k);
        let d = h.len() - 1;
        h = dup_lshift(&h, d, k);
    }
    g
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernels::tests::Dice;

    /// Values and shifts in words, across the sizes where these end.
    #[test]
    fn values_and_shifts() {
        let mut dice = Dice(0x0dd_ba11_c0de_f00d);
        for round in 0..6000 {
            let k = &[Dom::ZZ, Dom::QQ][round % 2];
            let size = [2, 10, 40, 62, 70, 200, 2100][dice.below(7)];
            let large = usize::try_from(1u64 << 33).unwrap_or(usize::MAX);
            let (len, top) = ([3, 9, 30][dice.below(3)], [3, 100, large][dice.below(3)]);
            let f = dice.dmp(k, 0, len, size, 4);
            let sign = if dice.below(3) == 0 { -1 } else { 1 };
            let a = k.from_i64(sign * (dice.below(top) as i64 - 1));
            let a = if k.is_qq() {
                k.quo(&a, &k.from_i64(1 + dice.below(4) as i64))
            } else {
                a
            };
            let step = |r: El, c: &El| k.add(&k.mul(&r, &a), c);
            assert_eq!(dup_eval(&f, &a, k), f.iter().fold(k.zero(), step));
            let mut g = f.clone();
            for i in (1..g.len()).rev() {
                for j in 0..i {
                    g[j + 1] = step(g[j].clone(), &g[j + 1]);
                }
            }
            assert_eq!(dup_shift(&f, &a, k), g, "{f:?} {a:?}");
        }
    }
}
