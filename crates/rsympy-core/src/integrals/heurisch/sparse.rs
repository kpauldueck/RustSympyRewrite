//! The equations of a [`System`] as those of the coefficients of polynomials
//! modulo a prime. Each power product gives one, and few unknowns occur in it.

use rsympy_num::HashMap;

use crate::expr::Expr;

use super::modular::{Field, Stop, System, Values};

/// The exponents of a power product, that of the first variable in the
/// highest bits: products are sums and the order is the lexicographic one.
type Monom = u128;

/// The terms, highest first, without zeros.
type Poly = Vec<(Monom, u64)>;

/// `poly**n` for each entry; the polynomials have the leading coefficient 1.
type Product = Vec<(Poly, u32)>;

/// An equation: the coefficients of the unknowns, by their number, and the
/// constant on the other side as the last.
pub(super) type Row = Vec<(usize, u64)>;

/// More terms than this in one polynomial are left to the other ways.
const MAX_TERMS: usize = 200_000;

/// Polynomials in `n` variables.
struct Ring<'a> {
    field: &'a Field,
    n: usize,
    /// The bits of one exponent.
    bits: u32,
}

impl Ring<'_> {
    fn shift(&self, i: usize) -> u32 {
        self.bits * (self.n - 1 - i) as u32
    }

    fn exponent(&self, m: Monom, i: usize) -> u64 {
        ((m >> self.shift(i)) & ((1 << self.bits) - 1)) as u64
    }

    fn generator(&self, i: usize) -> Poly {
        vec![(1 << self.shift(i), self.field.one())]
    }

    fn constant(c: u64) -> Poly {
        if c == 0 { Vec::new() } else { vec![(0, c)] }
    }

    fn one(&self) -> Poly {
        Ring::constant(self.field.one())
    }

    /// The terms of a sum in any order.
    fn sum(&self, mut terms: Vec<(Monom, u64)>) -> Poly {
        terms.sort_unstable_by_key(|(m, _)| std::cmp::Reverse(*m));
        let mut out = Poly::with_capacity(terms.len());
        for (m, c) in terms {
            match out.last_mut() {
                Some((n, sum)) if *n == m => *sum = self.field.add(*sum, c),
                _ => {
                    out.pop_if(|(_, c)| *c == 0);
                    out.push((m, c));
                }
            }
        }
        out.pop_if(|(_, c)| *c == 0);
        out
    }

    fn mul(&self, a: &Poly, b: &Poly) -> Result<Poly, Stop> {
        let highest = |p: &Poly, i| p.iter().map(|(m, _)| self.exponent(*m, i)).max();
        let fits = (0..self.n).all(|i| {
            let sum = highest(a, i).unwrap_or(0) + highest(b, i).unwrap_or(0);
            sum < 1 << (self.bits - 1)
        });
        if !fits || a.len() * b.len() > MAX_TERMS {
            return Err(Stop::Unknown);
        }
        let times = |(m, c): &(Monom, u64)| {
            let (m, c) = (*m, *c);
            b.iter().map(move |(n, d)| (m + n, self.field.mul(c, *d)))
        };
        let terms: Vec<_> = a.iter().flat_map(times).collect();
        // (one term keeps the order)
        Ok(if a.len() == 1 || b.len() == 1 {
            terms
        } else {
            self.sum(terms)
        })
    }

    fn scaled(&self, p: &Poly, by: u64) -> Poly {
        if by == 0 {
            return Vec::new();
        }
        p.iter()
            .map(|(m, c)| (*m, self.field.mul(*c, by)))
            .collect()
    }

    fn power(&self, p: &Poly, n: u32) -> Result<Poly, Stop> {
        (0..n).try_fold(self.one(), |all, _| self.mul(&all, p))
    }

    /// `p` with the leading coefficient 1.
    fn monic(&self, p: &Poly) -> Result<Poly, Stop> {
        let (_, lead) = p.first().ok_or(Stop::Unlucky)?;
        Ok(self.scaled(p, self.field.inverse(*lead)?))
    }

    /// The derivative by one variable.
    fn diff(&self, p: &Poly, i: usize) -> Poly {
        let terms = p.iter().filter_map(|(m, c)| {
            let n = self.exponent(*m, i);
            let c = self.field.mul(*c, self.field.int(n));
            (n > 0).then(|| (m - (1 << self.shift(i)), c))
        });
        terms.collect()
    }

    /// `a/b` for `b` with the leading coefficient 1, if there is no rest.
    fn quotient(&self, a: &Poly, b: &Poly) -> Option<Poly> {
        let divides =
            |m: Monom, by: Monom| (0..self.n).all(|i| self.exponent(m, i) >= self.exponent(by, i));
        let lead = b[0].0;
        let last = b[b.len() - 1].0;
        // (the products of leading and of last terms are not cancelled)
        if a.last().is_some_and(|(m, _)| !divides(*m, last)) {
            return None;
        }
        let mut rest: std::collections::BTreeMap<Monom, u64> = a.iter().copied().collect();
        let mut out = Poly::new();
        while let Some((m, c)) = rest.pop_last() {
            if c == 0 {
                continue;
            }
            if !divides(m, lead) || out.len() > MAX_TERMS / 10 {
                return None;
            }
            let (m, k) = (m - lead, self.field.neg(c));
            for (n, d) in &b[1..] {
                let sum = rest.entry(m + n).or_insert(0);
                *sum = self.field.add(*sum, self.field.mul(k, *d));
            }
            out.push((m, c));
        }
        Some(out)
    }
}

/// The rows for the unknowns `A`, `B`, `C` of the system, in this order,
/// where the constants have these values.
pub(super) fn rows(
    s: &System<'_>,
    values: &mut Values,
    powers: &[Vec<u64>],
) -> Result<Vec<Row>, Stop> {
    let n = s.v.len().max(1);
    let bits = (128 / n as u32).min(16);
    if bits < 6 {
        return Err(Stop::Unknown);
    }
    let field = values.field.clone();
    let ring = &Ring {
        field: &field,
        n,
        bits,
    };
    let numers = s.numers.iter().map(|e| polynomial(ring, values, e, s.v));
    let numers = numers.collect::<Result<Vec<_>, Stop>>()?;
    let derivative = |p: &Poly| -> Result<Poly, Stop> {
        let mut terms = Vec::new();
        for (i, slope) in numers.iter().enumerate() {
            terms.extend(ring.mul(&ring.diff(p, i), slope)?);
        }
        Ok(ring.sum(terms))
    };
    // p'/p = a/b where b is 1 or p
    let logarithmic = |p: &Poly| -> Result<(Poly, Product), Stop> {
        let slope = derivative(p)?;
        Ok(match ring.quotient(&slope, p) {
            Some(q) => (q, Vec::new()),
            None => (slope, vec![(p.clone(), 1)]),
        })
    };

    // (constant factors only change the unknowns)
    let head = factors(ring, values, s.head, s.v)?.1;
    // what the columns of the unknowns have to be, as fractions
    let mut under = Vec::new();
    for (h, times) in &head {
        let (a, mut b) = logarithmic(h)?;
        merge(&mut b, &head, |one, all| one + all);
        under.push((ring.scaled(&a, field.int(u64::from(*times))), b));
    }
    let mut others: Vec<Vec<(Poly, Product)>> = Vec::new();
    for e in s.logs {
        let mut parts = Vec::new();
        for (p, times) in factors(ring, values, e, s.v)?.1 {
            let (a, b) = logarithmic(&p)?;
            parts.push((ring.scaled(&a, field.int(u64::from(times))), b));
        }
        others.push(parts);
    }
    for e in s.atans {
        let (a, b) = e.as_numer_denom();
        let a = polynomial(ring, values, &a, s.v)?;
        let b = polynomial(ring, values, &b, s.v)?;
        let mut slope = ring.mul(&derivative(&a)?, &b)?;
        let other = ring.mul(&a, &derivative(&b)?)?;
        slope.extend(ring.scaled(&other, field.neg(field.one())));
        let mut norm = ring.mul(&a, &a)?;
        norm.extend(ring.mul(&b, &b)?);
        let norm = ring.monic(&ring.sum(norm))?;
        // (a constant factor only changes the unknown)
        others.push(vec![(ring.sum(slope), vec![(norm, 1)])]);
    }
    let (p, q) = s.f.as_numer_denom();
    let goal = polynomial(ring, values, &p, s.v)?;
    let mut goal = ring.mul(&goal, &polynomial(ring, values, s.denom, s.v)?)?;
    let (c, mut q) = factors(ring, values, &q, s.v)?;
    for (p, times) in &mut q {
        while *times > 0
            && let Some(less) = ring.quotient(&goal, p)
        {
            goal = less;
            *times -= 1;
        }
    }
    let goal = ring.scaled(&goal, field.inverse(c)?);
    others.push(vec![(goal, q)]);

    let mut common = head.clone();
    for (_, b) in under.iter().chain(others.iter().flatten()) {
        merge(&mut common, b, u32::max);
    }
    // common/b
    let without = |b: &Product| -> Result<Poly, Stop> {
        let mut all = ring.one();
        for (p, times) in &common {
            let less = b.iter().find(|(q, _)| q == p).map_or(0, |(_, n)| *n);
            all = ring.mul(&all, &ring.power(p, times - less)?)?;
        }
        Ok(all)
    };
    let mut rows: HashMap<Monom, Row> = HashMap::default();
    let mut put = |m: Monom, column: usize, c: u64| {
        let row = rows.entry(m).or_default();
        match row.last_mut() {
            Some((i, sum)) if *i == column => *sum = field.add(*sum, c),
            _ => row.push((column, c)),
        }
    };

    // m/head has the derivative (sum(m_i*numers[i]/v[i]) - head'/head)*m/head
    let mut last = Vec::new();
    for (a, b) in &under {
        last.extend(ring.mul(a, &without(b)?)?);
    }
    let last = ring.scaled(&ring.sum(last), field.neg(field.one()));
    let over = without(&head)?;
    let slopes = numers.iter().map(|n| ring.mul(n, &over));
    let slopes = slopes.collect::<Result<Vec<_>, Stop>>()?;
    let limit = 1 << (bits - 1);
    for (column, m) in powers.iter().enumerate() {
        if m.iter().any(|n| *n >= limit) {
            return Err(Stop::Unknown);
        }
        let all = m.iter().enumerate();
        let all: Monom = all.map(|(i, n)| u128::from(*n) << ring.shift(i)).sum();
        for (i, n) in m.iter().enumerate().filter(|(_, n)| **n > 0) {
            let (n, m) = (field.int(*n), all - (1 << ring.shift(i)));
            for (k, c) in &slopes[i] {
                put(m + k, column, field.mul(n, *c));
            }
        }
        for (k, c) in &last {
            put(all + k, column, *c);
        }
    }
    for (i, parts) in others.iter().enumerate() {
        for (a, b) in parts {
            for (m, c) in ring.mul(a, &without(b)?)? {
                put(m, powers.len() + i, c);
            }
        }
    }
    let mut rows: Vec<(Monom, Row)> = rows.into_iter().collect();
    for (_, row) in &mut rows {
        row.retain(|(_, c)| *c != 0);
    }
    rows.sort_unstable_by_key(|(m, row)| (row.len(), *m));
    Ok(rows.into_iter().map(|(_, row)| row).collect())
}

/// Joins the factors of `b` to those of `a`.
fn merge(a: &mut Product, b: &Product, times: impl Fn(u32, u32) -> u32) {
    for (p, n) in b {
        match a.iter_mut().find(|(q, _)| q == p) {
            Some((_, m)) => *m = times(*m, *n),
            None => a.push((p.clone(), *n)),
        }
    }
}

/// The constant factor of a product, and the others.
fn factors(
    ring: &Ring<'_>,
    values: &mut Values,
    e: &Expr,
    v: &[Expr],
) -> Result<(u64, Product), Stop> {
    let mut constant = ring.field.one();
    let mut out = Product::new();
    for a in e.mul_args() {
        let (b, times) = match exponent(&a) {
            Some(n) => (a.arg(0).clone(), n),
            None => (a, 1),
        };
        let p = polynomial(ring, values, &b, v)?;
        let (m, lead) = *p.first().ok_or(Stop::Unlucky)?;
        let lead = ring.field.pow(lead, u64::from(times));
        constant = ring.field.mul(constant, lead);
        if m != 0 {
            merge(&mut out, &vec![(ring.monic(&p)?, times)], |a, b| a + b);
        }
    }
    Ok((constant, out))
}

/// The exponent of a power that is a polynomial if its base is one.
fn exponent(e: &Expr) -> Option<u32> {
    let whole = e.is_Pow() && e.arg(1).is_Integer();
    let n = whole.then(|| e.arg(1).p().as_u64())??;
    (1..100).contains(&n).then_some(n as u32)
}

fn polynomial(ring: &Ring<'_>, values: &mut Values, e: &Expr, v: &[Expr]) -> Result<Poly, Stop> {
    if let Some(i) = v.iter().position(|v| v == e) {
        return Ok(ring.generator(i));
    }
    if e.is_Add() {
        let mut terms = Vec::new();
        for a in e.args() {
            terms.extend(polynomial(ring, values, a, v)?);
        }
        return Ok(ring.sum(terms));
    }
    if e.is_Mul() {
        return e.args().iter().try_fold(ring.one(), |all, a| {
            ring.mul(&all, &polynomial(ring, values, a, v)?)
        });
    }
    if let Some(n) = exponent(e) {
        let base = polynomial(ring, values, e.arg(0), v)?;
        return ring.power(&base, n);
    }
    Ok(Ring::constant(values.constant(e)?))
}
