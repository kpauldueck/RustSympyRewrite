//! Greatest common divisors over algebraic number fields, `QQ<I>` and QQ_I
//! among them, modulo primes.
//!
//! A prime that splits the field's modulus into different linear factors
//! turns the primitive element into as many numbers. For each of them
//! Brown's algorithm finds the gcd modulo p, from its values at points in
//! place of all generators but the first. The gcd and the cofactors are put
//! together from these. That they are right is proved by the size of their
//! coefficients: products that agree modulo a number larger than twice any
//! of their coefficients are equal. No modulus gives too small a gcd as long
//! as the leading coefficients do not vanish.

use rsympy_num::{Int, Rational};

use crate::densebasic::{dmp_one, dup_strip};
use crate::densetools::alg_modulus;
use crate::domain::Dom;
use crate::el::{Dmp, El};
use crate::euclidtools::Cofactors;
use crate::kernels::{collect, extent, steps};
use crate::matrices::{Crt, add_row, invert, prime};
use crate::resultant::nested;
use crate::zp::Zp;

// ----- modulo p: coefficients by exponents, those of the last generator
// next to each other -----

fn trim(f: &[u64]) -> &[u64] {
    &f[..f.iter().rposition(|&c| c != 0).map_or(0, |i| i + 1)]
}

fn at_powers(f: &[u64], powers: &[u64], p: u64) -> u64 {
    let square = p * p;
    let sum = f.iter().zip(powers).fold(0, |s, (c, x)| {
        let s = s + c * x;
        if s >= square { s - square } else { s }
    });
    sum % p
}

/// `a` becomes the remainder; the quotient has its place in the rest.
fn divide(a: &mut [u64], b: &[u64], p: u64) {
    let m = b.len() - 1;
    let inverse = invert(b[m], p);
    for i in (m..a.len()).rev() {
        let q = a[i] % p * inverse % p;
        a[i] = q;
        if q != 0 {
            add_row(&mut a[i - m..i], p - q, &b[..m], p * p);
        }
    }
    a[..m].iter_mut().for_each(|c| *c %= p);
}

/// The monic gcd in one generator, without zeros at the end.
fn euclid(f: &[u64], g: &[u64], p: u64) -> Vec<u64> {
    let (mut a, mut b) = (trim(f).to_vec(), trim(g).to_vec());
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    while !b.is_empty() {
        divide(&mut a, &b, p);
        a.truncate(b.len() - 1);
        a.truncate(trim(&a).len());
        std::mem::swap(&mut a, &mut b);
    }
    if let Some(&lead) = a.last() {
        let inverse = invert(lead, p);
        a.iter_mut().for_each(|c| *c = *c * inverse % p);
    }
    a
}

/// The gcd of the coefficients, which are polynomials of the last generator.
fn content(f: &[u64], n: usize, p: u64) -> Vec<u64> {
    let mut c = vec![];
    for row in f.chunks_exact(n) {
        if row.iter().any(|&c| c != 0) {
            c = euclid(row, &c, p);
            if c.len() == 1 {
                break;
            }
        }
    }
    c
}

/// The coefficients without `c`, which divides them.
fn without(f: &[u64], n: usize, c: &[u64], p: u64) -> Vec<u64> {
    let mut f = f.to_vec();
    if c.len() > 1 {
        for row in f.chunks_exact_mut(n) {
            divide(row, c, p);
            row.copy_within(c.len() - 1.., 0);
            row[n + 1 - c.len()..].fill(0);
        }
    }
    f
}

fn lead(f: &[u64]) -> usize {
    trim(f).len() - 1
}

/// The gcd of two polynomials that are not 0, with leading coefficient 1.
/// It is wrong, or `None`, if p is no good.
fn brown(f: &[u64], g: &[u64], len: &[usize], p: u64) -> Option<Vec<u64>> {
    let (&n, len) = len.split_last().expect("a generator");
    if len.is_empty() {
        let mut h = euclid(f, g, p);
        h.resize(n, 0);
        return Some(h);
    }
    let (cf, cg) = (content(f, n, p), content(g, n, p));
    let common = euclid(&cf, &cg, p);
    let (f, g) = (without(f, n, &cf, p), without(g, n, &cg, p));
    let row = |f: &[u64]| {
        let i = lead(f) / n;
        trim(&f[i * n..(i + 1) * n]).to_vec()
    };
    let (lf, lg) = (row(&f), row(&g));
    // the gcd is found with this leading coefficient
    let scale = euclid(&lf, &lg, p);
    let degree = |f: &[u64]| {
        let of = |row: &[u64]| trim(row).len();
        f.chunks_exact(n).map(of).max().unwrap_or(0) - 1
    };
    let needed = scale.len() + degree(&f).min(degree(&g));
    let rows = f.len() / n;
    let mut best = usize::MAX;
    let mut found: Vec<Vec<u64>> = vec![];
    // the product of x - (the points so far)
    let mut points = vec![1];
    let mut powers = vec![1; needed.max(n) + 1];
    let mut bad = 0;
    for k in 1u64.. {
        let x = (k * 1_000_003 + 17) % p;
        for i in 1..powers.len() {
            powers[i] = powers[i - 1] * x % p;
        }
        let value = |f: &[u64]| at_powers(f, &powers, p);
        if value(&lf) == 0 || value(&lg) == 0 {
            bad += 1;
            if bad > 2 * needed + 20 {
                return None;
            }
            continue;
        }
        let image = |f: &[u64]| f.chunks_exact(n).map(value).collect::<Vec<_>>();
        let h = brown(&image(&f), &image(&g), len, p)?;
        let top = lead(&h);
        if top == 0 {
            found = vec![vec![1]];
            break;
        }
        if top > best {
            bad += 1;
            if bad > 2 * needed + 20 {
                return None;
            }
            continue;
        }
        if top < best {
            best = top;
            found = vec![vec![]; rows];
            points = vec![1];
        }
        let (s, inverse) = (value(&scale), invert(value(&points), p));
        let mut same = true;
        for (row, h) in found.iter_mut().zip(&h) {
            let e = (h * s % p + p - value(row)) % p * inverse % p;
            if e != 0 {
                same = false;
                row.resize(points.len(), 0);
                add_row(row, e, &points, p * p);
                row.iter_mut().for_each(|c| *c %= p);
            }
        }
        if same || points.len() == needed {
            break;
        }
        points.insert(0, 0);
        for i in 1..points.len() {
            points[i - 1] = (points[i - 1] + (p - x) * points[i]) % p;
        }
    }
    let size = found.iter().map(Vec::len).max().unwrap_or(1);
    let mut flat = vec![0; found.len() * size];
    for (o, row) in flat.chunks_exact_mut(size).zip(&found) {
        o[..row.len()].copy_from_slice(row);
    }
    let flat = without(&flat, size, &content(&flat, size, p), p);
    let mut out = vec![0; rows * n];
    for (o, row) in out.chunks_exact_mut(n).zip(flat.chunks_exact(size)) {
        for (i, &c) in trim(row).iter().enumerate() {
            if c != 0 {
                if i + common.len() > n {
                    return None;
                }
                add_row(&mut o[i..i + common.len()], c, &common, p * p);
            }
        }
        o.iter_mut().for_each(|c| *c %= p);
    }
    let inverse = invert(out[lead(&out)], p);
    out.iter_mut().for_each(|c| *c = *c * inverse % p);
    Some(out)
}

/// f divided by the monic h, if that leaves nothing.
fn quotient(f: &[u64], h: &[u64], p: u64) -> Option<Vec<u64>> {
    let h = trim(h);
    let m = h.len() - 1;
    let mut f = f.to_vec();
    let terms: Vec<(usize, u64)> = (h[..m].iter().copied().enumerate())
        .filter(|t| t.1 != 0)
        .collect();
    let square = p * p;
    for i in (m..f.len()).rev() {
        let q = f[i] % p;
        f[i] = q;
        if q != 0 {
            for &(j, c) in &terms {
                let o = &mut f[i - m + j];
                let v = *o + (p - q) * c;
                *o = if v >= square { v - square } else { v };
            }
        }
    }
    if f[..m].iter().any(|c| c % p != 0) {
        return None;
    }
    let mut out = f.split_off(m);
    out.resize(m + out.len(), 0);
    Some(out)
}

/// The roots of the modulus, if there are as many as its degree. (The
/// factoring functions would take numbers from SymPy's generator.)
fn roots(modulus: &[Int], p: u64) -> Option<Vec<u64>> {
    let zp = Zp::new(&Int::from(p))?;
    let mut m = zp.trunc(modulus);
    m.reverse();
    let d = modulus.len() - 1;
    if m.first() != Some(&1) || m.len() != d + 1 {
        return None;
    }
    if d == 1 {
        return Some(vec![(p - m[1]) % p]);
    }
    if zp.pow_mod(&[1, 0], &Int::from(p), &m) != [1, 0] {
        return None;
    }
    let (mut left, mut out) = (vec![m], vec![]);
    while let Some(f) = left.pop() {
        if f.len() == 2 {
            out.push((p - f[1]) % p);
            continue;
        }
        let part = (1..p).find_map(|a| {
            let s = zp.pow_mod(&[1, a], &Int::from(p / 2), &f);
            let g = zp.gcd(&zp.sub(&s, &[1]), &f);
            (g.len() > 1 && g.len() < f.len()).then_some(g)
        })?;
        left.push(zp.div(&f, &part).0);
        left.push(part);
    }
    Some(out)
}

/// The matrix that makes coefficients of powers of the primitive element
/// from the values for all roots.
fn from_values(modulus: &[Int], roots: &[u64], p: u64) -> Vec<Vec<u64>> {
    let d = roots.len();
    let m: Vec<u64> = modulus.iter().map(|c| residue(c, p)).collect();
    let mut out = vec![vec![0; d]; d];
    for (j, &r) in roots.iter().enumerate() {
        // m/(x - r), and its value at r
        let (mut c, mut value) = (vec![0; d], 0);
        let mut carry = 0;
        for i in (0..d).rev() {
            carry = (m[i + 1] + carry * r) % p;
            c[i] = carry;
        }
        for c in c.iter().rev() {
            value = (value * r + c) % p;
        }
        let inverse = invert(value, p);
        for i in 0..d {
            out[i][j] = c[i] * inverse % p;
        }
    }
    out
}

fn residue(c: &Int, p: u64) -> u64 {
    match c.as_i64() {
        Some(c) => c.rem_euclid(p as i64) as u64,
        None => c
            .py_mod(&Int::from(p))
            .expect("not 0")
            .as_u64()
            .expect("below p"),
    }
}

// ----- numbers of the field -----

/// The polynomial with integers for the coefficients of the powers of the
/// primitive element, d for each term.
struct Side {
    at: Vec<u32>,
    c: Vec<Int>,
    den: Int,
}

impl Side {
    fn new(f: &[El], step: &[u32], d: usize) -> Option<Side> {
        let mut terms = (Vec::new(), Vec::new());
        collect(f, step, 0, &mut terms);
        let zero = Rational::from_int(Int::ZERO);
        let mut all: Vec<&Rational> = Vec::with_capacity(terms.1.len() * d);
        for c in &terms.1 {
            match c {
                El::GaussQ(z) => all.extend([&z.0, &z.1]),
                El::Alg(v) => {
                    for c in v.iter().rev() {
                        let El::Rat(c) = c else { return None };
                        all.push(c);
                    }
                    all.extend(std::iter::repeat_n(&zero, d.checked_sub(v.len())?));
                }
                _ => return None,
            }
        }
        let den = all.iter().fold(Int::ONE, |m, c| {
            if c.denom().is_one() {
                m
            } else {
                m.lcm(c.denom())
            }
        });
        let c = all.iter().map(|c| {
            let n = c.numer();
            if den.is_one() {
                n.clone()
            } else {
                n * &den.floor_div(c.denom()).expect("not 0")
            }
        });
        Some(Side {
            c: c.collect(),
            at: terms.0,
            den,
        })
    }

    /// The largest coefficient.
    fn size(&self) -> Int {
        self.c.iter().map(Int::abs).max().unwrap_or(Int::ONE)
    }

    /// The values for each root; `None` if the leading coefficient vanishes.
    fn images(&self, size: usize, roots: &[u64], p: u64) -> Option<Vec<Vec<u64>>> {
        let d = roots.len();
        let c: Vec<u64> = self.c.iter().map(|c| residue(c, p)).collect();
        let one = |&r: &u64| {
            let mut out = vec![0; size];
            for (&at, c) in self.at.iter().zip(c.chunks_exact(d)) {
                out[at as usize] = c.iter().rev().fold(0, |s, c| (s * r + c) % p);
            }
            (out[self.at[0] as usize] != 0).then_some(out)
        };
        roots.iter().map(one).collect()
    }
}

/// Fractions with one denominator that are `c` modulo m.
fn fractions(c: Vec<Int>, m: &Int) -> Option<(Vec<Int>, Int)> {
    let half = m.floor_div(&Int::from(2)).expect("not 0");
    let limit = half.isqrt()?;
    let mut den = Int::ONE;
    // where the denominator changed: those before lack a factor
    let mut changes: Vec<(usize, Int)> = vec![];
    let mut out = Vec::with_capacity(c.len());
    for c in c {
        if c.is_zero() {
            out.push(c);
            continue;
        }
        let mut x = if den.is_one() {
            c
        } else {
            let x = (c * &den).py_mod(m).expect("not 0");
            if x > half { x - m } else { x }
        };
        if x.abs() > limit {
            let (mut r, mut s) = ((m.clone(), x), (Int::ZERO, Int::ONE));
            while r.1.abs() > limit {
                let (q, rest) = r.0.div_rem_trunc(&r.1).expect("not 0");
                let next = &s.0 - &(&q * &s.1);
                r = (r.1, rest);
                s = (s.1, next);
            }
            let (n, by) = if s.1.is_negative() {
                (-r.1, -s.1)
            } else {
                (r.1, s.1)
            };
            den = &den * &by;
            if by.is_zero() || den > limit {
                return None;
            }
            changes.push((out.len(), by));
            x = n;
        }
        out.push(x);
    }
    let mut factor = Int::ONE;
    for (i, c) in out.iter_mut().enumerate().rev() {
        if !factor.is_one() {
            *c = &*c * &factor;
        }
        while changes.last().is_some_and(|t| t.0 == i) {
            factor = &factor * &changes.pop().expect("just seen").1;
        }
    }
    Some((out, den))
}

/// How much a product of two numbers of the field with coefficients up to 1
/// can grow, by d and by the reduction.
fn growth(modulus: &[Int]) -> Int {
    let d = modulus.len() - 1;
    let mut power: Vec<Int> = modulus[..d].iter().map(|c| -c.clone()).collect();
    let mut sum = Int::ONE;
    for _ in d..(2 * d).saturating_sub(1) {
        sum = &sum + &power.iter().map(Int::abs).max().expect("d > 0");
        let top = power.pop().expect("d > 0");
        power.insert(0, Int::ZERO);
        for (c, m) in power.iter_mut().zip(modulus) {
            *c = &*c - &(&top * m);
        }
    }
    sum * Int::from(d as i64)
}

// ----- how much of each generator a common divisor can have -----

/// f at a point in place of all generators but one.
struct At<'a> {
    /// The powers of the numbers, by generators.
    powers: &'a [Vec<u64>],
    /// The value of the primitive element.
    root: u64,
    p: u64,
}

impl At<'_> {
    fn number(&self, c: &El) -> Option<u64> {
        let rational = |c: &Rational| {
            let n = residue(c.numer(), self.p);
            if c.denom().is_one() {
                return Some(n);
            }
            let d = residue(c.denom(), self.p);
            (d != 0).then(|| n * invert(d, self.p) % self.p)
        };
        let gauss = |a, b| (a + b * self.root) % self.p;
        Some(match c {
            El::Int(c) => residue(c, self.p),
            El::Rat(c) => rational(c)?,
            El::GaussZ(z) => gauss(residue(&z.0, self.p), residue(&z.1, self.p)),
            El::GaussQ(z) => gauss(rational(&z.0)?, rational(&z.1)?),
            El::Alg(v) => {
                let mut s = 0;
                for c in v {
                    let El::Rat(c) = c else { return None };
                    s = (s * self.root + rational(c)?) % self.p;
                }
                s
            }
            _ => return None,
        })
    }

    /// Adds the terms of f to the values for each generator that stays
    /// one: `out[x][e]` belongs to its power e. `at` has the powers of the
    /// generators above this level.
    fn add(&self, f: &[El], at: &mut Vec<usize>, out: &mut [Vec<u64>]) -> Option<()> {
        let level = at.len();
        at.push(0);
        for (i, c) in f.iter().rev().enumerate() {
            at[level] = i;
            if at.len() < out.len() {
                self.add(c.list(), at, out)?;
            } else if c.truthy() {
                let c = self.number(c)?;
                // the products of the powers before and after each generator
                let mut before = c;
                let mut after = vec![1; at.len() + 1];
                for (x, &e) in at.iter().enumerate().rev() {
                    after[x] = after[x + 1] * self.powers[x][e] % self.p;
                }
                for (x, &e) in at.iter().enumerate() {
                    let o = &mut out[x][e];
                    *o = (*o + before * after[x + 1]) % self.p;
                    before = before * self.powers[x][e] % self.p;
                }
            }
        }
        at.pop();
        Some(())
    }
}

/// For each generator the greatest degree that a common divisor of two
/// polynomials that are not 0 can have. A divisor keeps its degree if the
/// other generators become numbers modulo a prime that splits the field, as
/// long as the leading coefficient does not vanish.
pub(crate) fn bounds(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Vec<usize>> {
    #[cfg(test)]
    if tests::PLAIN.get() {
        return None;
    }
    let modulus: Vec<Int> = match k {
        Dom::ZZ | Dom::QQ => vec![Int::ZERO, Int::ONE],
        Dom::ZZI | Dom::QQI | Dom::Alg(_) => (alg_modulus(k).iter().rev())
            .map(|c| match c {
                El::Int(c) => Some(c.clone()),
                El::Rat(c) if c.is_integer() => Some(c.numer().clone()),
                _ => None,
            })
            .collect::<Option<_>>()?,
        _ => return None,
    };
    if modulus.len() > 9 || !modulus.last()?.is_one() {
        return None;
    }
    let (mut a, mut b) = (vec![0; u + 1], vec![0; u + 1]);
    extent(f, u, &mut a);
    extent(g, u, &mut b);
    let mut out: Vec<usize> = a.iter().zip(&b).map(|(a, b)| a.min(b) - 1).collect();
    let mut tries = 0;
    for i in 0..300 {
        let p = prime(i);
        let Some(&root) = roots(&modulus, p).as_ref().and_then(|r| r.first()) else {
            continue;
        };
        let powers: Vec<Vec<u64>> = (0..=u)
            .map(|x| {
                let v = (x as u64 + 1) * 0x2545_F491 % (p - 2) + 2;
                let next = |b: &u64| Some(b * v % p);
                std::iter::successors(Some(1), next)
                    .take(a[x].max(b[x]))
                    .collect()
            })
            .collect();
        let at = At {
            powers: &powers,
            root,
            p,
        };
        let image = |f: &[El], len: &[usize]| {
            let mut out: Vec<Vec<u64>> = len.iter().map(|&n| vec![0; n]).collect();
            at.add(f, &mut vec![], &mut out).map(|()| out)
        };
        if let (Some(fs), Some(gs)) = (image(f, &a), image(g, &b)) {
            for (x, o) in out.iter_mut().enumerate() {
                if fs[x].last() != Some(&0) || gs[x].last() != Some(&0) {
                    *o = (*o).min(lead(&euclid(&fs[x], &gs[x], p)));
                }
            }
        }
        tries += 1;
        if tries == 2 || out.iter().all(|&o| o == 0) {
            return Some(out);
        }
    }
    None
}

/// The gcd with leading coefficient 1 and the cofactors of polynomials that
/// are not 0; `None` if the plain version is needed.
pub(crate) fn gcd(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Cofactors> {
    #[cfg(test)]
    if tests::PLAIN.get() {
        return None;
    }
    if !matches!(k, Dom::Alg(_) | Dom::QQI) {
        return None;
    }
    let modulus: Option<Vec<Int>> = (alg_modulus(k).iter().rev())
        .map(|c| match c {
            El::Rat(c) if c.is_integer() => Some(c.numer().clone()),
            _ => None,
        })
        .collect();
    let modulus = modulus?;
    let d = modulus.len() - 1;
    if !(1..=8).contains(&d) || !modulus[d].is_one() {
        return None;
    }
    let mut len = vec![0; u + 1];
    let terms = extent(f, u, &mut len) + extent(g, u, &mut len);
    let step = steps(&len)?;
    let size = len[0] * step[0] as usize;
    if size > 1 << 16 || size > 1000 + 100 * terms {
        return None;
    }
    let (a, b) = (Side::new(f, &step, d)?, Side::new(g, &step, d)?);
    let growth = growth(&modulus);
    let mut best = usize::MAX;
    let (mut primes, mut images): (Vec<u64>, Vec<Vec<u64>>) = (vec![], vec![]);
    let mut next = 1;
    for i in 0..1000 {
        let p = prime(i);
        // (few primes split a field of high degree)
        if i > 300 && primes.is_empty() {
            return None;
        }
        let Some(roots) = roots(&modulus, p) else {
            continue;
        };
        let (Some(fs), Some(gs)) = (a.images(size, &roots, p), b.images(size, &roots, p)) else {
            continue;
        };
        let one = |(f, g): (&Vec<u64>, &Vec<u64>)| {
            let h = brown(f, g, &len, p)?;
            if lead(&h) == 0 {
                return Some([h, vec![], vec![]]);
            }
            let (f, g) = (quotient(f, &h, p)?, quotient(g, &h, p)?);
            Some([h, f, g])
        };
        let parts: Option<Vec<[Vec<u64>; 3]>> = fs.iter().zip(&gs).map(one).collect();
        let Some(parts) = parts else { continue };
        let top = parts.iter().map(|h| lead(&h[0])).min().expect("d > 0");
        if top == 0 {
            return Some((dmp_one(u, k), f.to_vec(), g.to_vec()));
        }
        if top > best || parts.iter().any(|h| lead(&h[0]) != top) {
            continue;
        }
        if top < best {
            best = top;
            primes.clear();
            images.clear();
            next = 1;
        }
        let back = from_values(&modulus, &roots, p);
        let mut image = Vec::with_capacity(3 * size * d);
        for part in 0..3 {
            for at in 0..size {
                for row in &back {
                    let terms = row.iter().zip(&parts);
                    image.push(terms.fold(0, |s, (c, h)| (s + c * h[part][at]) % p));
                }
            }
        }
        primes.push(p);
        images.push(image);
        if primes.len() < next {
            continue;
        }
        next = next + next / 3 + 1;
        let crt = Crt::new(primes.clone());
        let part = |i: usize| {
            let mut rest = vec![0; images.len()];
            let numbers = (i * size * d..(i + 1) * size * d).map(|at| {
                for (r, image) in rest.iter_mut().zip(&images) {
                    *r = image[at];
                }
                if rest.iter().all(|&r| r == 0) {
                    Int::ZERO
                } else {
                    crt.number(&rest)
                }
            });
            fractions(numbers.collect(), &crt.m)
        };
        let Some(h) = part(0) else { continue };
        let proved = |f: &Side, c: &(Vec<Int>, Int)| {
            let max = |c: &[Int]| c.iter().map(Int::abs).max().expect("not empty");
            let count = |c: &[Int]| {
                let some = |c: &&[Int]| c.iter().any(|c| !c.is_zero());
                c.chunks_exact(d).filter(some).count()
            };
            let terms = count(&h.0).min(count(&c.0));
            let product = Int::from(terms as i64) * max(&h.0) * max(&c.0) * &growth;
            let given = &h.1 * &c.1 * f.size();
            let within = Int::from(2) * product.max(given) < crt.m;
            // and as polynomials of all generators, not only of the one that
            // stands for them
            let degrees = |c: &[Int]| {
                let mut top = vec![0; len.len()];
                for (at, c) in c.chunks_exact(d).enumerate() {
                    if c.iter().any(|c| !c.is_zero()) {
                        let mut rest = at;
                        for (t, &s) in top.iter_mut().zip(&step) {
                            *t = rest.div_euclid(s as usize).max(*t);
                            rest %= s as usize;
                        }
                    }
                }
                top
            };
            let sum = degrees(&h.0).into_iter().zip(degrees(&c.0));
            within && sum.zip(&len).all(|((a, b), &n)| a + b < n)
        };
        let Some(cf) = part(1).filter(|c| proved(&a, c)) else {
            continue;
        };
        let Some(cg) = part(2).filter(|c| proved(&b, c)) else {
            continue;
        };
        let tops: Vec<usize> = len.iter().map(|n| n - 1).collect();
        let build = |(c, den): (Vec<Int>, Int), by: &Int| -> Dmp {
            let den = den * by;
            let ratio = |c: &Int| Rational::new(c.clone(), den.clone()).expect("not 0");
            let el = |c: &[Int]| {
                if c.iter().all(Int::is_zero) {
                    return None;
                }
                Some(match k {
                    Dom::QQI => El::GaussQ(Box::new((ratio(&c[0]), ratio(&c[1])))),
                    _ => El::Alg(dup_strip(
                        c.iter().rev().map(|c| El::Rat(ratio(c))).collect(),
                    )),
                })
            };
            let mut values: Vec<Option<El>> = c.chunks_exact(d).map(el).collect();
            nested(&mut values, &tops, &k.zero())
        };
        return Some((build(h, &Int::ONE), build(cf, &a.den), build(cg, &b.den)));
    }
    None
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::densearith::{dmp_add, dmp_mul};
    use crate::densebasic::{dmp_ground, dmp_zero_p};
    use crate::euclidtools::dmp_inner_gcd;
    use crate::factortools::number_field;

    thread_local! {
        /// Whether the plain version does all the work.
        pub(super) static PLAIN: Cell<bool> = const { Cell::new(false) };
    }

    type Dice<'a> = dyn FnMut(u64) -> u64 + 'a;
    type Numbers<'a> = dyn FnMut(&mut Dice) -> El + 'a;

    #[test]
    fn as_by_remainders() {
        let mut s = 0x1234_5678_9abc_def1u64;
        let mut dice = |n: u64| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s % n
        };
        let rat = |n: i64, d: i64| El::Rat(Rational::new(Int::from(n), Int::from(d)).unwrap());
        let field = |m: &[i64]| number_field(m.iter().map(|&c| rat(c, 1)).collect());
        let fields = [
            Dom::QQI,
            field(&[1, 0, 1]),
            field(&[1, 0, -2]),
            field(&[1, 1, 0, -3]),
            field(&[1, 0, -10, 0, 1]),
        ];
        for round in 0..400 {
            let k = &fields[round % fields.len()];
            let u = [0, 0, 1, 1, 2][round / 5 % 5];
            let d = alg_modulus(k).len() - 1;
            let size = [4, 4, 1 << 40][round / 25 % 3];
            let mut number = |dice: &mut Dice| {
                let mut c = || {
                    let n = if dice(3) == 0 {
                        0
                    } else {
                        dice(size) as i64 - size as i64 / 2
                    };
                    rat(n, 1 + dice(3) as i64)
                };
                if matches!(k, Dom::QQI) {
                    let (El::Rat(a), El::Rat(b)) = (c(), c()) else {
                        unreachable!()
                    };
                    return El::GaussQ(Box::new((a, b)));
                }
                El::Alg(dup_strip((0..d).map(|_| c()).collect()))
            };
            fn poly(u: usize, n: u64, dice: &mut Dice, one: &mut Numbers) -> Dmp {
                let mut out = Dmp::new();
                for _ in 0..1 + dice(n) {
                    if u == 0 {
                        let c = one(dice);
                        if !(out.is_empty() && !c.truthy()) {
                            out.push(c);
                        }
                    } else {
                        let c = poly(u - 1, n, dice, one);
                        if !(out.is_empty() && dmp_zero_p(&c, u - 1)) {
                            out.push(El::List(c));
                        }
                    }
                }
                if out.is_empty() && u > 0 {
                    out = crate::densebasic::dmp_zero(u);
                }
                out
            }
            let n = [4, 3, 2][u];
            let [f, g, h] = [0; 3].map(|_| {
                let f = poly(u, n + 1, &mut dice, &mut number);
                dmp_add(&f, &dmp_ground(k.one(), u), u, k)
            });
            let h = if round % 4 == 0 {
                dmp_mul(&h, &h, u, k)
            } else {
                h
            };
            let (f, g) = (dmp_mul(&f, &h, u, k), dmp_mul(&g, &h, u, k));
            if dmp_zero_p(&f, u) || dmp_zero_p(&g, u) {
                continue;
            }
            let fast = gcd(&f, &g, u, k);
            assert!(fast.is_some(), "{f:?} {g:?}");
            let (h1, cf, cg) = fast.clone().expect("just seen");
            assert_eq!(dmp_mul(&h1, &cf, u, k), f);
            assert_eq!(dmp_mul(&h1, &cg, u, k), g);
            assert!(h1[..].len() >= h.len());
            if u == 2 && size > 4 {
                // (the plain version takes minutes)
                continue;
            }
            PLAIN.set(true);
            let plain = dmp_inner_gcd(&f, &g, u, k);
            PLAIN.set(false);
            assert_eq!(dmp_inner_gcd(&f, &g, u, k), plain, "{f:?} {g:?}");
            if u == 0 {
                assert_eq!(fast, Some(plain), "{f:?} {g:?}");
            }
        }
    }

    #[test]
    fn without_generators() {
        let mut s = 0x9abc_def1_1234_5678u64;
        let mut dice = |n: u64| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s % n
        };
        let int = |n: u64| Int::from(n as i64 - 3);
        let mut done = 0;
        for round in 0..600 {
            let k = &[Dom::ZZI, Dom::ZZ, Dom::QQ][round % 3];
            let u = 1 + round / 3 % 2;
            let number = |dice: &mut Dice| match k {
                Dom::ZZI => El::GaussZ(Box::new((int(dice(7)), int(dice(7))))),
                Dom::ZZ => El::Int(int(dice(7))),
                _ => El::Rat(Rational::new(int(dice(7)), Int::from(1 + dice(3) as i64)).unwrap()),
            };
            // (h has not all generators)
            let part = 1 + dice((1 << (u + 1)) - 1);
            let [f, g, h] = [0, 0, 1].map(|small| {
                let mut f = crate::densebasic::dmp_zero(u);
                for _ in 0..2 + dice(2) {
                    let mut t = dmp_ground(number(&mut dice), u);
                    for x in 0..=u {
                        let most = if small == 1 && part >> x & 1 == 0 {
                            1
                        } else {
                            3
                        };
                        for _ in 0..dice(most) {
                            let mut levels = crate::densebasic::dmp_ground(k.one(), u);
                            levels = shift(&levels, x, u, k);
                            t = dmp_mul(&t, &levels, u, k);
                        }
                    }
                    f = dmp_add(&f, &t, u, k);
                }
                f
            });
            let (f, g) = (dmp_mul(&f, &h, u, k), dmp_mul(&g, &h, u, k));
            if dmp_zero_p(&f, u) || dmp_zero_p(&g, u) {
                continue;
            }
            let of = |f: &[El], g: &[El]| {
                if k.is_field() {
                    crate::euclidtools::dmp_ff_prs_gcd(f, g, u, k)
                } else {
                    crate::euclidtools::dmp_rr_prs_gcd(f, g, u, k)
                }
            };
            PLAIN.set(true);
            let plain = of(&f, &g);
            PLAIN.set(false);
            assert_eq!(of(&f, &g), plain, "{f:?} {g:?}");
            done += usize::from(bounds(&f, &g, u, k).is_some_and(|b| b[0] == 0));
        }
        assert!(done > 50, "{done}");
    }

    /// f times the generator x.
    fn shift(f: &[El], x: usize, u: usize, k: &Dom) -> Dmp {
        if x == 0 {
            let zero = if u == 0 {
                k.zero()
            } else {
                El::List(crate::densebasic::dmp_zero(u - 1))
            };
            return f.iter().cloned().chain([zero]).collect();
        }
        f.iter()
            .map(|c| El::List(shift(c.list(), x - 1, u - 1, k)))
            .collect()
    }
}
