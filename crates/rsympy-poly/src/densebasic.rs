//! `sympy.polys.densebasic`: basic tools for dense recursive polynomials.
#![allow(non_snake_case)] // SymPy's names for polynomials as dicts

use rsympy_ntheory::with_nt;
use rsympy_num::{Int, PyDict};

use crate::domain::Dom;
use crate::el::{Dmp, Dup, El};
use crate::error::{Kind, raise};
use crate::monomials::{Monom, monomial_ldiv, monomial_min};
use crate::orderings::Order;

/// `ninf`: the degree of the zero polynomial.
pub const NINF: i64 = i64::MIN;

/// A polynomial as a dict from exponents to coefficients.
pub type Terms = PyDict<Monom, El>;

fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a as i64
}

/// `poly_LC(f, K)`: at a level above 0, the zero of the ground domain for
/// an empty list (as in SymPy).
pub fn dup_lc(f: &[El], k: &Dom) -> El {
    f.first().cloned().unwrap_or_else(|| k.zero())
}

/// `poly_TC(f, K)`.
pub fn dup_tc(f: &[El], k: &Dom) -> El {
    f.last().cloned().unwrap_or_else(|| k.zero())
}

/// `dmp_ground_LC(f, u, K)`.
pub fn dmp_ground_lc(mut f: &[El], u: usize, k: &Dom) -> El {
    for _ in 0..u {
        f = f[0].list();
    }
    dup_lc(f, k)
}

/// `dmp_ground_TC(f, u, K)`.
pub fn dmp_ground_tc(mut f: &[El], u: usize, k: &Dom) -> El {
    for _ in 0..u {
        f = f.last().expect("a polynomial of level > 0").list();
    }
    dup_tc(f, k)
}

/// `dmp_true_LT(f, u, K)`.
pub fn dmp_true_lt(mut f: &[El], u: usize, k: &Dom) -> (Monom, El) {
    let mut monom = Vec::new();
    for _ in 0..u {
        monom.push(f.len() as i64 - 1);
        f = f[0].list();
    }
    monom.push((f.len() as i64 - 1).max(0));
    (monom, dup_lc(f, k))
}

pub fn dup_degree(f: &[El]) -> i64 {
    if f.is_empty() {
        NINF
    } else {
        f.len() as i64 - 1
    }
}

pub fn dmp_degree(f: &[El], u: usize) -> i64 {
    if dmp_zero_p(f, u) {
        NINF
    } else {
        f.len() as i64 - 1
    }
}

fn rec_degree_in(g: &[El], v: usize, i: usize, j: usize) -> i64 {
    if i == j {
        return dmp_degree(g, v);
    }
    g.iter()
        .map(|c| rec_degree_in(c.list(), v - 1, i + 1, j))
        .max()
        .unwrap_or_else(|| raise(Kind::ValueError, "max() iterable argument is empty"))
}

fn check_index(j: i64, u: usize) -> usize {
    if j < 0 || j > u as i64 {
        raise(Kind::IndexError, format!("0 <= j <= {u} expected, got {j}"));
    }
    j as usize
}

/// `dmp_degree_in(f, j, u)`.
pub fn dmp_degree_in(f: &[El], j: i64, u: usize) -> i64 {
    rec_degree_in(f, u, 0, check_index(j, u))
}

fn rec_degree_list(g: &[El], v: usize, i: usize, degs: &mut [i64]) {
    degs[i] = degs[i].max(dmp_degree(g, v));
    if v > 0 {
        for c in g {
            rec_degree_list(c.list(), v - 1, i + 1, degs);
        }
    }
}

pub fn dmp_degree_list(f: &[El], u: usize) -> Vec<i64> {
    let mut degs = vec![NINF; u + 1];
    rec_degree_list(f, u, 0, &mut degs);
    degs
}

pub fn dup_strip(mut f: Dup) -> Dup {
    match f.iter().position(El::truthy) {
        Some(0) => f,
        Some(i) => f.split_off(i),
        None => vec![],
    }
}

pub fn dmp_strip(mut f: Dmp, u: usize) -> Dmp {
    if u == 0 {
        return dup_strip(f);
    }
    if dmp_zero_p(&f, u) {
        return f;
    }
    match f.iter().position(|c| !dmp_zero_p(c.list(), u - 1)) {
        Some(0) => f,
        Some(i) => f.split_off(i),
        None => dmp_zero(u),
    }
}

/// `_rec_validate(f, g, i, K)`: the levels at which coefficients stand.
fn rec_validate(g: &El, i: i64, levels: &mut Vec<i64>) {
    let level = match g {
        El::List(v) if v.is_empty() => i,
        El::List(v) => {
            for c in v {
                rec_validate(c, i + 1, levels);
            }
            return;
        }
        _ => i - 1,
    };
    if !levels.contains(&level) {
        levels.push(level);
    }
}

fn rec_strip(g: Dmp, v: usize) -> Dmp {
    if v == 0 {
        return dup_strip(g);
    }
    let rows = g
        .into_iter()
        .map(|c| El::List(rec_strip(c.into_list(), v - 1)))
        .collect();
    dmp_strip(rows, v)
}

/// `dmp_validate(f)`: the polynomial without leading zeros, and its level.
pub fn dmp_validate(f: Dmp) -> (Dmp, usize) {
    let mut levels = Vec::new();
    let f = El::List(f);
    rec_validate(&f, 0, &mut levels);
    match levels[..] {
        [u] => (rec_strip(f.into_list(), u as usize), u as usize),
        _ => raise(
            Kind::ValueError,
            "invalid data structure for a multivariate polynomial",
        ),
    }
}

pub fn dup_reverse(f: &[El]) -> Dup {
    dup_strip(f.iter().rev().cloned().collect())
}

/// Applies `h` to each coefficient, and strips.
pub fn dmp_map(f: &[El], u: usize, h: &impl Fn(&El) -> El) -> Dmp {
    if u == 0 {
        return dup_strip(f.iter().map(h).collect());
    }
    let rows = f
        .iter()
        .map(|c| El::List(dmp_map(c.list(), u - 1, h)))
        .collect();
    dmp_strip(rows, u)
}

/// `dmp_convert(f, u, K0, K1)`.
pub fn dmp_convert(f: &[El], u: usize, k0: &Dom, k1: &Dom) -> Dmp {
    if k0 == k1 {
        return f.to_vec();
    }
    dmp_map(f, u, &|c| k1.convert_from(c, k0))
}

pub fn dup_convert(f: &[El], k0: &Dom, k1: &Dom) -> Dup {
    dmp_convert(f, 0, k0, k1)
}

fn negative_index(n: i64) -> ! {
    raise(
        Kind::IndexError,
        format!("'n' must be non-negative, got {n}"),
    )
}

pub fn dup_nth(f: &[El], n: i64, k: &Dom) -> El {
    if n < 0 {
        negative_index(n);
    }
    let n = n as usize;
    if n >= f.len() {
        k.zero()
    } else {
        f[f.len() - 1 - n].clone()
    }
}

/// `dmp_nth(f, n, u, K)` for `u > 0`.
pub fn dmp_nth(f: &[El], n: i64, u: usize) -> Dmp {
    if n < 0 {
        negative_index(n);
    }
    let n = n as usize;
    if n >= f.len() {
        dmp_zero(u - 1)
    } else {
        // (for the zero polynomial SymPy indexes with -inf: a TypeError)
        if dmp_zero_p(f, u) {
            raise(Kind::TypeError, "list indices must be integers");
        }
        f[f.len() - 1 - n].list().clone()
    }
}

/// `dmp_ground_nth(f, N, u, K)`.
pub fn dmp_ground_nth(f: &[El], ns: &[i64], u: usize, k: &Dom) -> El {
    let mut at: El = El::List(f.to_vec());
    let mut v = u;
    for n in ns {
        if *n < 0 {
            negative_index(*n);
        }
        let row = at.into_list();
        if *n as usize >= row.len() {
            return k.zero();
        }
        // a zero polynomial counts as degree -1: f[-1 - n], n = 0
        let i = if dmp_zero_p(&row, v) {
            row.len() - 1
        } else {
            row.len() - 1 - *n as usize
        };
        at = row[i].clone();
        v = v.saturating_sub(1);
    }
    at
}

pub fn dmp_zero_p(mut f: &[El], u: usize) -> bool {
    for _ in 0..u {
        if f.len() != 1 {
            return false;
        }
        f = f[0].list();
    }
    f.is_empty()
}

pub fn dmp_zero(u: usize) -> Dmp {
    (0..u).fold(vec![], |r, _| vec![El::List(r)])
}

pub fn dmp_one_p(f: &[El], u: usize, k: &Dom) -> bool {
    dmp_ground_p(f, Some(&k.one()), u)
}

pub fn dmp_one(u: usize, k: &Dom) -> Dmp {
    dmp_ground(k.one(), u)
}

/// `dmp_ground_p(f, c, u)`.
pub fn dmp_ground_p(mut f: &[El], c: Option<&El>, u: usize) -> bool {
    if c.is_some_and(|c| !c.truthy()) {
        return dmp_zero_p(f, u);
    }
    for _ in 0..u {
        if f.len() != 1 {
            return false;
        }
        f = f[0].list();
    }
    match c {
        None => f.len() <= 1,
        Some(c) => f.len() == 1 && f[0] == *c,
    }
}

/// `dmp_ground(c, u)`.
pub fn dmp_ground(c: El, u: usize) -> Dmp {
    if !c.truthy() {
        return dmp_zero(u);
    }
    (0..u).fold(vec![c], |r, _| vec![El::List(r)])
}

/// `dmp_ground(c, u - 1)` as a coefficient of level `u`: `c` itself at
/// level 0.
pub fn ground_el(c: El, u: usize) -> El {
    if u == 0 {
        c
    } else {
        El::List(dmp_ground(c, u - 1))
    }
}

/// `dmp_zeros(n, u - 1, K)`: n zero coefficients for level `u`.
pub fn zero_els(n: usize, u: usize, k: &Dom) -> Vec<El> {
    let zero = if u == 0 {
        k.zero()
    } else {
        El::List(dmp_zero(u - 1))
    };
    room(n);
    vec![zero; n]
}

/// Python's `MemoryError` if a list of `n` coefficients is too long: a short
/// text has it with `x**(10**9)`.
pub fn room(n: usize) {
    rsympy_num::limit::before_items(n, size_of::<El>(), String::new);
}

pub fn dmp_negative_p(f: &[El], u: usize, k: &Dom) -> bool {
    k.is_negative(&dmp_ground_lc(f, u, k))
}

pub fn dmp_positive_p(f: &[El], u: usize, k: &Dom) -> bool {
    k.is_positive(&dmp_ground_lc(f, u, k))
}

/// `dup_from_raw_dict(f, K)`.
pub fn dup_from_raw_dict(f: &PyDict<i64, El>, k: &Dom) -> Dup {
    let Some(&n) = f.keys().max() else {
        return vec![];
    };
    room(usize::try_from(n).map_or(0, |n| n.saturating_add(1)));
    dup_strip(
        (0..=n)
            .rev()
            .map(|i| f.get(&i).cloned().unwrap_or_else(|| k.zero()))
            .collect(),
    )
}

/// `dmp_from_dict(f, u, K)`.
pub fn dmp_from_dict(f: &Terms, u: usize, k: &Dom) -> Dmp {
    let terms: Vec<(&[i64], &El)> = f.iter().map(|(m, c)| (&m[..], c)).collect();
    from_terms(&terms, u, k)
}

fn from_terms(f: &[(&[i64], &El)], u: usize, k: &Dom) -> Dmp {
    let Some(n) = f.iter().map(|(m, _)| m[0]).max() else {
        return dmp_zero(u);
    };
    if n < 0 {
        return dmp_zero(u);
    }
    room((n as usize).saturating_add(1));
    if u == 0 {
        let mut h = vec![k.zero(); n as usize + 1];
        for (m, c) in f {
            if m[0] >= 0 {
                h[(n - m[0]) as usize] = (*c).clone();
            }
        }
        return dup_strip(h);
    }
    let mut rows: Vec<Vec<(&[i64], &El)>> = vec![vec![]; n as usize + 1];
    for (m, c) in f {
        if m[0] >= 0 {
            rows[(n - m[0]) as usize].push((&m[1..], c));
        }
    }
    dmp_strip(
        rows.iter()
            .map(|r| El::List(from_terms(r, u - 1, k)))
            .collect(),
        u,
    )
}

/// `dup_to_raw_dict(f)`.
pub fn dup_to_raw_dict(f: &[El]) -> PyDict<i64, El> {
    f.iter()
        .rev()
        .enumerate()
        .filter(|(_, c)| c.truthy())
        .map(|(i, c)| (i as i64, c.clone()))
        .collect()
}

/// `dmp_to_dict(f, u, K, zero)`.
pub fn dmp_to_dict(f: &[El], u: usize) -> Terms {
    fn walk(f: &[El], u: usize, head: &mut Monom, out: &mut Terms) {
        for (i, c) in f.iter().rev().enumerate() {
            head.push(i as i64);
            if u > 0 {
                walk(c.list(), u - 1, head, out);
            } else if c.truthy() {
                out.insert(head.clone(), c.clone());
            }
            head.pop();
        }
    }
    let mut out = Terms::new();
    walk(f, u, &mut Vec::with_capacity(u + 1), &mut out);
    out
}

/// Builds a polynomial from another one's terms with new exponents.
fn remap(f: Terms, u: usize, k: &Dom, h: impl Fn(Monom) -> Monom) -> Dmp {
    let g: Terms = f.into_iter().map(|(m, c)| (h(m), c)).collect();
    dmp_from_dict(&g, u, k)
}

pub fn dmp_swap(f: &[El], i: i64, j: i64, u: usize, k: &Dom) -> Dmp {
    let top = u as i64;
    if i < 0 || j < 0 || i > top || j > top {
        raise(Kind::IndexError, format!("0 <= i < j <= {u} expected"));
    }
    if i == j {
        return f.to_vec();
    }
    if i > j {
        if dmp_zero_p(f, u) {
            return f.to_vec();
        }
        // (SymPy's slices of the exponents overlap: they get too long)
        raise(Kind::ValueError, "too many values to unpack (expected 1)");
    }
    remap(dmp_to_dict(f, u), u, k, |mut m| {
        m.swap(i as usize, j as usize);
        m
    })
}

pub fn dmp_permute(f: &[El], p: &[usize], u: usize, k: &Dom) -> Dmp {
    remap(dmp_to_dict(f, u), u, k, |m| {
        let mut n = vec![0; m.len()];
        for (e, p) in m.iter().zip(p) {
            n[*p] = *e;
        }
        n
    })
}

/// `dmp_nest(f, l, K)`.
pub fn dmp_nest(f: El, l: usize) -> Dmp {
    match f {
        El::List(f) => (0..l).fold(f, |f, _| vec![El::List(f)]),
        c => dmp_ground(c, l),
    }
}

pub fn dmp_raise(f: &[El], l: usize, u: usize) -> Dmp {
    if l == 0 {
        return f.to_vec();
    }
    if u == 0 {
        if f.is_empty() {
            return dmp_zero(l);
        }
        return f
            .iter()
            .map(|c| El::List(dmp_ground(c.clone(), l - 1)))
            .collect();
    }
    f.iter()
        .map(|c| El::List(dmp_raise(c.list(), l, u - 1)))
        .collect()
}

/// The gcd of the exponents of a univariate polynomial.
fn dup_step(f: &[El]) -> i64 {
    let mut g = 0;
    for (i, c) in f.iter().rev().enumerate() {
        if c.truthy() {
            g = gcd(g, i as i64);
            if g == 1 {
                break;
            }
        }
    }
    g
}

pub fn dup_deflate(f: &[El]) -> (i64, Dup) {
    if dup_degree(f) <= 0 {
        return (1, f.to_vec());
    }
    let g = dup_step(f);
    if g == 1 {
        return (1, f.to_vec());
    }
    (g, f.iter().step_by(g as usize).cloned().collect())
}

/// The gcd of the exponents of each generator in `f`, and in `b` before.
fn exponents(f: &[El], b: &mut [i64]) {
    let n = f.len() as i64 - 1;
    for (i, c) in f.iter().enumerate() {
        let below = b.len() > 1;
        if below && !dmp_zero_p(c.list(), b.len() - 2) {
            exponents(c.list(), &mut b[1..]);
        } else if below || !c.truthy() {
            continue;
        }
        if b[0] != 1 {
            b[0] = gcd(b[0], n - i as i64);
        }
    }
}

fn divided(m: &[i64], b: &[i64]) -> Monom {
    m.iter().zip(b).map(|(a, b)| a.div_euclid(*b)).collect()
}

pub fn dmp_deflate(f: &[El], u: usize, k: &Dom) -> (Monom, Dmp) {
    if dmp_zero_p(f, u) {
        return (vec![1; u + 1], f.to_vec());
    }
    let mut b = vec![0; u + 1];
    exponents(f, &mut b);
    b.iter_mut().for_each(|b| *b = (*b).max(1));
    if b.iter().all(|b| *b == 1) {
        return (b, f.to_vec());
    }
    let F = dmp_to_dict(f, u);
    let h = remap(F, u, k, |m| divided(&m, &b));
    (b, h)
}

pub fn dup_multi_deflate(polys: &[Dup]) -> (i64, Vec<Dup>) {
    let mut g = 0;
    for p in polys {
        let s = if dup_degree(p) <= 0 { 1 } else { dup_step(p) };
        if s == 1 {
            return (1, polys.to_vec());
        }
        g = gcd(g, s);
    }
    let step = |p: &Dup| p.iter().step_by(g.max(1) as usize).cloned().collect();
    (g, polys.iter().map(step).collect())
}

pub fn dmp_multi_deflate(polys: &[Dmp], u: usize, k: &Dom) -> (Monom, Vec<Dmp>) {
    if u == 0 {
        let (m, h) = dup_multi_deflate(polys);
        return (vec![m], h);
    }
    let mut b = vec![0; u + 1];
    polys.iter().for_each(|p| exponents(p, &mut b));
    b.iter_mut().for_each(|b| *b = (*b).max(1));
    if b.iter().all(|b| *b == 1) {
        return (b, polys.to_vec());
    }
    let F: Vec<Terms> = polys.iter().map(|p| dmp_to_dict(p, u)).collect();
    let h = F
        .into_iter()
        .map(|f| remap(f, u, k, |m| divided(&m, &b)))
        .collect();
    (b, h)
}

pub fn dup_inflate(f: &[El], m: i64, k: &Dom) -> Dup {
    if m <= 0 {
        raise(Kind::IndexError, format!("'m' must be positive, got {m}"));
    }
    room(f.len().saturating_mul(m as usize));
    let mut out = Vec::with_capacity(f.len() * m as usize);
    for c in f {
        if !out.is_empty() {
            out.extend(std::iter::repeat_n(k.zero(), m as usize - 1));
        }
        out.push(c.clone());
    }
    out
}

fn rec_inflate(g: &[El], m: &[i64], v: usize, k: &Dom) -> Dmp {
    if v == 0 {
        return dup_inflate(g, m[0], k);
    }
    if m[0] <= 0 {
        raise(
            Kind::IndexError,
            format!("all M[i] must be positive, got {}", m[0]),
        );
    }
    let mut out = Vec::new();
    for c in g {
        if !out.is_empty() {
            out.extend(zero_els(m[0] as usize - 1, v, k));
        }
        out.push(El::List(rec_inflate(c.list(), &m[1..], v - 1, k)));
    }
    out
}

pub fn dmp_inflate(f: &[El], m: &[i64], u: usize, k: &Dom) -> Dmp {
    if u > 0 && m.iter().all(|m| *m == 1) {
        return f.to_vec();
    }
    rec_inflate(f, m, u, k)
}

/// `dmp_exclude(f, u, K)`: drops the variables f does not use.
pub fn dmp_exclude(f: &[El], u: usize, k: &Dom) -> (Vec<usize>, Dmp, usize) {
    if u == 0 || dmp_ground_p(f, None, u) {
        return (vec![], f.to_vec(), u);
    }
    let F = dmp_to_dict(f, u);
    let j: Vec<usize> = (0..=u).filter(|j| F.keys().all(|m| m[*j] == 0)).collect();
    if j.is_empty() {
        return (j, f.to_vec(), u);
    }
    let v = u - j.len();
    let g = remap(F, v, k, |m| {
        m.into_iter()
            .enumerate()
            .filter(|(i, _)| !j.contains(i))
            .map(|(_, e)| e)
            .collect()
    });
    (j, g, v)
}

/// `dmp_include(f, J, u, K)`.
pub fn dmp_include(f: &[El], j: &[usize], u: usize, k: &Dom) -> Dmp {
    if j.is_empty() {
        return f.to_vec();
    }
    remap(dmp_to_dict(f, u), u + j.len(), k, |mut m| {
        for j in j {
            m.insert((*j).min(m.len()), 0);
        }
        m
    })
}

/// `dmp_inject(f, u, K, front)`: from `K[X][Y]` to one polynomial over
/// `K.dom`.
pub fn dmp_inject(f: &[El], u: usize, k: &Dom, front: bool) -> (Dmp, usize) {
    let mut h = Terms::new();
    for (fm, g) in dmp_to_dict(f, u).iter() {
        let mut put = |gm: &[i64], c: &El| {
            let m = if front {
                [gm, &fm[..]].concat()
            } else {
                [&fm[..], gm].concat()
            };
            h.insert(m, c.clone());
        };
        match g {
            El::Poly(p) => p.d.iter().for_each(|(m, c)| put(m, c)),
            El::Alg(a) => {
                for (i, c) in a.iter().rev().enumerate().filter(|(_, c)| c.truthy()) {
                    put(&[i as i64], c);
                }
            }
            _ => raise(Kind::AttributeError, "no attribute 'to_dict'"),
        }
    }
    let w = u + k.ngens();
    (dmp_from_dict(&h, w, &k.dom()), w)
}

/// `dmp_eject(f, u, K, front)`.
pub fn dmp_eject(f: &[El], u: usize, k: &Dom, front: bool) -> Dmp {
    let n = k.ngens();
    let v = u + 1 - n;
    let Dom::Poly(ring) = k else {
        raise(Kind::TypeError, "dmp_eject needs a polynomial ring")
    };
    let mut h: PyDict<Monom, Terms> = PyDict::new();
    for (m, c) in dmp_to_dict(f, u) {
        let (g, f) = if front {
            (m[..n].to_vec(), m[n..].to_vec())
        } else {
            (m[m.len() - n..].to_vec(), m[..m.len() - n].to_vec())
        };
        h.setdefault_with(f, Terms::new).insert(g, c);
    }
    let h: Terms = h
        .into_iter()
        .map(|(m, d)| (m, El::Poly(Box::new(ring.from_terms(d)))))
        .collect();
    dmp_from_dict(&h, v - 1, k)
}

pub fn dup_terms_gcd(f: &[El]) -> (i64, Dup) {
    let i = f.iter().rev().take_while(|c| !c.truthy()).count();
    (i as i64, f[..f.len() - i].to_vec())
}

pub fn dmp_terms_gcd(f: &[El], u: usize, k: &Dom) -> (Monom, Dmp) {
    if dmp_ground_tc(f, u, k).truthy() || dmp_zero_p(f, u) {
        return (vec![0; u + 1], f.to_vec());
    }
    let F = dmp_to_dict(f, u);
    let g = monomial_min(&F.keys().cloned().collect::<Vec<_>>());
    if g.iter().all(|g| *g == 0) {
        return (g, f.to_vec());
    }
    let h = remap(F, u, k, |m| monomial_ldiv(&m, &g));
    (g, h)
}

/// `dmp_list_terms(f, u, K, order)`: from the leading term down.
pub fn dmp_list_terms(f: &[El], u: usize, k: &Dom, order: Option<&Order>) -> Vec<(Monom, El)> {
    let terms = dmp_list_terms_with(f, u, order, El::clone);
    if terms.is_empty() {
        return vec![(vec![0; u + 1], k.zero())];
    }
    terms
}

/// The nonzero terms of `f`, each coefficient as `conv` makes it, with no
/// copy of the coefficients in between; empty if `f` is zero.
pub fn dmp_list_terms_with<T>(
    f: &[El],
    u: usize,
    order: Option<&Order>,
    conv: impl Fn(&El) -> T,
) -> Vec<(Monom, T)> {
    fn count(g: &[El], v: usize) -> usize {
        if v == 0 {
            g.iter().filter(|c| c.truthy()).count()
        } else {
            g.iter().map(|c| count(c.list(), v - 1)).sum()
        }
    }
    fn walk<T>(
        g: &[El],
        v: usize,
        head: &mut Monom,
        out: &mut Vec<(Monom, T)>,
        conv: &impl Fn(&El) -> T,
    ) {
        for (i, c) in g.iter().enumerate() {
            head.push((g.len() - 1 - i) as i64);
            if v > 0 {
                walk(c.list(), v - 1, head, out, conv);
            } else if c.truthy() {
                out.push((head.clone(), conv(c)));
            }
            head.pop();
        }
    }
    let mut terms = Vec::with_capacity(count(f, u));
    walk(f, u, &mut Vec::with_capacity(u + 1), &mut terms, &conv);
    if let Some(o) = order {
        terms.sort_by(|a, b| o.cmp(&b.0, &a.0));
    }
    terms
}

/// `dmp_apply_pairs(f, g, h, args, u, K)`.
pub fn dmp_apply_pairs(f: &[El], g: &[El], h: &impl Fn(&El, &El) -> El, u: usize, k: &Dom) -> Dmp {
    let pad = |p: &[El], n: usize| [zero_els(n.saturating_sub(p.len()), u, k), p.to_vec()].concat();
    let n = f.len().max(g.len());
    let (f, g) = (pad(f, n), pad(g, n));
    let out = f
        .iter()
        .zip(&g)
        .map(|(a, b)| {
            if u == 0 {
                h(a, b)
            } else {
                El::List(dmp_apply_pairs(a.list(), b.list(), h, u - 1, k))
            }
        })
        .collect();
    dmp_strip(out, u)
}

/// `dup_slice(f, m, n, K)`: the terms of degree from m up to n - 1.
pub fn dup_slice(f: &[El], m: usize, n: usize, k: &Dom) -> Dup {
    let len = f.len();
    let (hi, lo) = (len.saturating_sub(m), len.saturating_sub(n));
    let mut g = dup_strip(if lo < hi { f[lo..hi].to_vec() } else { vec![] });
    if !g.is_empty() {
        g.extend(std::iter::repeat_n(k.zero(), m));
    }
    g
}

/// `dmp_slice_in(f, m, n, j, u, K)`.
pub fn dmp_slice_in(f: &[El], m: i64, n: i64, j: i64, u: usize, k: &Dom) -> Dmp {
    let j = check_index(j, u);
    if u == 0 {
        return dup_slice(f, m.max(0) as usize, n.max(0) as usize, k);
    }
    let mut g = Terms::new();
    for (mut monom, c) in dmp_to_dict(f, u) {
        if monom[j] < m || monom[j] >= n {
            monom[j] = 0;
        }
        match g.get_mut(&monom) {
            Some(old) => *old = k.add(old, &c),
            None => {
                g.insert(monom, c);
            }
        }
    }
    dmp_from_dict(&g, u, k)
}

/// `dup_random(n, a, b, K)`, with `sympy.core.random`'s sequence.
pub fn dup_random(n: i64, a: i64, b: i64, k: &Dom) -> Dup {
    let next = || {
        let r = with_nt(|nt| nt.rng.randint(&Int::from(a), &Int::from(b)));
        k.from_int(&r.unwrap_or_else(|_| raise(Kind::ValueError, "empty range for randrange()")))
    };
    if n < 0 {
        // (`while not f[0]` of an empty list)
        raise(Kind::IndexError, "list index out of range");
    }
    room(usize::try_from(n).map_or(0, |n| n.saturating_add(1)));
    let mut f: Dup = (0..=n).map(|_| next()).collect();
    while f.first().is_some_and(|c| !c.truthy()) {
        f[0] = next();
    }
    f
}
