//! The linear system of `heurisch`, for rational coefficients.
//!
//! `heurisch` writes the antiderivative with unknown coefficients, takes its
//! derivative, and compares the coefficients of a polynomial that must
//! vanish. SymPy does all of that with expressions. When the integrand, the
//! derivation and the denominators have rational coefficients only, the same
//! equations come from polynomials: which common denominator is used changes
//! the equations, but not their solution, and the solution with all free
//! unknowns set to zero is determined by the order of the unknowns.

use rsympy_num::InOrder;
use std::collections::HashMap;
use std::sync::Arc;

use rsympy_num::Rational;
use rsympy_poly::rings::PolyElem;
use rsympy_poly::{Dom, El, Order, PolyRing};

use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::ops;
use crate::polys::domains::wrap_all;

use super::modular::{self, Hint};

/// The exponents of a power product.
type Monom = Vec<i64>;

/// A row: the coefficients of the unknowns, by their number.
type Row = Vec<(usize, Rational)>;

/// `sum(numers[i]*d/dv[i])/denom` and the ring of the variables `v`.
pub(super) struct Derivation {
    ring: Arc<PolyRing>,
    v: Vec<Expr>,
    numers: Vec<PolyElem>,
    denom: PolyElem,
    /// A constant factor of `numers[i]/denom` that is not rational and was left
    /// out, such as the `1/sqrt(pi)` of `erf`: the ring's generator is then
    /// `v[i]/scales[i]`.
    scales: Vec<Option<Expr>>,
}

/// A fraction of polynomials.
type Fraction = (PolyElem, PolyElem);

impl Derivation {
    /// `None` if a coefficient is not rational, up to one constant for the
    /// denominator and one for each variable.
    pub fn new(v: &[Expr], numers: &[Expr], denom: &Expr) -> Option<Derivation> {
        let ring = PolyRing::new(wrap_all(v), Dom::QQ, Order::Lex);
        let mut d = Derivation {
            denom: ring.zero(),
            ring,
            v: v.to_vec(),
            numers: Vec::new(),
            scales: Vec::new(),
        };
        let over = |e: &Expr, c: &Option<Expr>| match c {
            Some(c) => expand_mul(&ops::div(e, c), true),
            None => e.clone(),
        };
        let common = Derivation::scale(denom);
        let numers: Vec<Expr> = numers.iter().map(|e| over(e, &common)).collect();
        d.scales = numers.iter().map(Derivation::scale).collect();
        d.denom = d.poly(&over(denom, &common))?;
        for (e, scale) in numers.iter().zip(&d.scales) {
            d.numers.push(d.poly(&over(e, scale))?);
        }
        Some(d)
    }

    /// The factor of `e` that has no variables and is not rational, if all
    /// terms have the same.
    fn scale(e: &Expr) -> Option<Expr> {
        let of_term = |t: &Expr| {
            let known = |f: &Expr| f.is_Rational() || !f.free_symbols().is_empty();
            mul(t.mul_args().into_iter().filter(|f| !known(f)).collect())
        };
        let terms = e.add_args();
        let c = of_term(terms.first()?);
        (!c.is_Rational() && terms[1..].iter().all(|t| of_term(t) == c)).then_some(c)
    }

    /// The factor that the coefficient of the power product `m` lacks.
    fn unscaled(&self, m: &Expr) -> Option<Expr> {
        let m = self.monomial(m)?;
        let powers = self.scales.iter().zip(&m);
        let powers = powers.filter_map(|(c, n)| Some(c.as_ref()?.powi(-n)));
        Some(mul(powers.collect()))
    }

    /// The exponents of the power product `e`.
    fn monomial(&self, e: &Expr) -> Option<Monom> {
        let mut m = vec![0; self.v.len()];
        for f in e.mul_args() {
            if f.is_cls(C::One) {
                continue;
            }
            let (b, n) = f.as_base_exp();
            let i = self.v.iter().position(|v| *v == b)?;
            m[i] += n.is_Integer().then(|| n.p().as_i64())??;
        }
        Some(m)
    }

    /// `e` as a polynomial in the variables with rational coefficients.
    fn poly(&self, e: &Expr) -> Option<PolyElem> {
        if e.is_Rational() {
            return Some(self.ring.ground_new(El::Rat(e.as_rational()?)));
        }
        if e.is_Add() || e.is_Mul() {
            let mut args = e.args().iter();
            let mut all = self.poly(args.next()?)?;
            for a in args {
                let a = self.poly(a)?;
                all = if e.is_Add() { all.add(&a) } else { all.mul(&a) };
            }
            return Some(all);
        }
        if e.is_Pow() {
            let n = e.arg(1).is_Integer().then(|| e.arg(1).p().as_i64())??;
            return (1..=1000)
                .contains(&n)
                .then(|| self.poly(e.arg(0)))?
                .map(|p| p.pow(n));
        }
        let i = self.v.iter().position(|v| v == e)?;
        let scaled = self.scales.get(i).is_some_and(Option::is_some);
        (!scaled).then(|| self.ring.gen_at(i))
    }

    /// The derivative of `p`.
    fn of(&self, p: &PolyElem) -> PolyElem {
        let mut sum = self.ring.zero();
        for (i, n) in self.numers.iter().enumerate() {
            let d = p.diff(i);
            if !d.is_zero() && !n.is_zero() {
                sum = sum.add(&d.mul(n));
            }
        }
        sum
    }

    /// `a/b` without a common factor.
    fn reduced(a: PolyElem, b: PolyElem) -> Fraction {
        if b.is_ground() || a.is_zero() {
            return (a, b);
        }
        let (_, a, b) = a.cofactors(&b);
        (a, b)
    }
}

/// The antiderivative that is tried: `sum(A[i]*monoms[i])/denom`, plus
/// `B[i]*log(logs[i])`, plus `C[i]*atan(atans[i])`.
pub(super) struct Candidate<'a> {
    pub monoms: &'a [Expr],
    pub denom: &'a Expr,
    pub logs: &'a [Expr],
    pub atans: &'a [Expr],
}

/// Solves `derivation(candidate) = f` for the unknowns `A`, `B`, `C`,
/// numbered in this order. `None` if a coefficient is not a rational number
/// (up to the constants of `scales`), and `Some(None)` if there is no solution.
pub(super) fn solve(
    d: &Derivation,
    candidate: &Candidate<'_>,
    f: &Expr,
) -> Option<Option<Vec<Expr>>> {
    let (p, q) = f.as_numer_denom();
    let (p, q) = (d.poly(&p)?, d.poly(&q)?);
    let (scale, q) = Derivation::reduced(d.denom.clone(), q);
    let goal = (scale.mul(&p), q);

    // the derivative of m/denom is (m'*u - m*w)/(denom*u)
    let denom = d.poly(candidate.denom)?;
    let (w, u) = Derivation::reduced(d.of(&denom), denom.clone());
    let under = denom.mul(&u);

    let mut others: Vec<Fraction> = Vec::new();
    for e in candidate.logs {
        let p = d.poly(e)?;
        others.push(Derivation::reduced(d.of(&p), p));
    }
    for e in candidate.atans {
        let (a, b) = e.as_numer_denom();
        let (a, b) = (d.poly(&a)?, d.poly(&b)?);
        let slope = d.of(&a).mul(&b).sub(&a.mul(&d.of(&b)));
        others.push(Derivation::reduced(slope, a.mul(&a).add(&b.mul(&b))));
    }

    let dens = others.iter().chain([&goal]).map(|(_, b)| b);
    let common = dens.fold(under.clone(), |l, b| {
        if b.is_ground() || l == *b {
            l
        } else if l.is_ground() {
            b.clone()
        } else {
            l.lcm(b)
        }
    });
    let expanded = |(a, b): &Fraction| a.mul(&common.quo(b));

    let mut rows: HashMap<Monom, Row> = HashMap::new();
    let mut put = |m: Monom, column: usize, c: Rational| {
        let row = rows.entry(m).or_default();
        match row.last_mut() {
            Some((i, old)) if *i == column => *old = &*old + &c,
            _ => row.push((column, c)),
        }
    };

    let cofactor = common.quo(&under);
    let w = terms(&w.mul(&cofactor))?;
    let u = u.mul(&cofactor);
    let slopes: Vec<_> = d
        .numers
        .iter()
        .map(|n| terms(&n.mul(&u)))
        .collect::<Option<_>>()?;
    for (column, m) in candidate.monoms.iter().enumerate() {
        let m = d.monomial(m)?;
        let times = |n: &Monom| -> Monom { m.iter().zip(n).map(|(a, b)| a + b).collect() };
        for (i, slope) in slopes.iter().enumerate().filter(|(i, _)| m[*i] > 0) {
            let k = Rational::from(m[i]);
            for (n, c) in slope {
                let mut n = times(n);
                n[i] -= 1;
                put(n, column, c * &k);
            }
        }
        for (n, c) in &w {
            put(times(n), column, -c);
        }
    }
    let first = candidate.monoms.len();
    let unknowns = first + others.len();
    for (i, x) in others.iter().chain([&goal]).enumerate() {
        for (n, c) in terms(&expanded(x))? {
            put(n, first + i, c);
        }
    }
    let Some(found) = eliminate(rows.into_values().collect(), unknowns) else {
        return Some(None);
    };
    let mut found: Vec<Expr> = found.iter().map(Expr::from_rational).collect();
    for (a, m) in found.iter_mut().zip(candidate.monoms) {
        if a.truthy() {
            *a = ops::mul(a, &d.unscaled(m)?);
        }
    }
    Some(Some(found))
}

/// The terms of a polynomial over QQ.
fn terms(p: &PolyElem) -> Option<Vec<(Monom, Rational)>> {
    let term = |(m, c): (&Monom, &El)| match c {
        El::Rat(q) => Some((m.clone(), q.clone())),
        _ => None,
    };
    p.d.iter().map(term).collect()
}

/// Solves the equations `sum(c*unknown) = c'`, where `c'` stands in the
/// column `unknowns`, with zero for every unknown that they leave free. As in
/// a reduced echelon form, an unknown is free if the ones after it
/// can make up for it.
///
/// A prime tells whether there is a solution, which unknowns it needs, and
/// which equations are enough to find them. Only these are solved exactly.
fn eliminate(mut rows: Vec<Row>, unknowns: usize) -> Option<Vec<Rational>> {
    rows.retain_mut(|row| {
        row.retain(|(_, c)| !c.is_zero());
        !row.is_empty()
    });
    rows.in_order_by_key(Vec::len);
    match modular::hint(&rows, unknowns) {
        Some(Hint::Unsolvable) => return None,
        Some(Hint::Needed(needed, _)) => {
            if let Some(found) = for_needed(&rows, unknowns, &needed) {
                return Some(found);
            }
        }
        None => {}
    }
    exactly(&rows, unknowns)
}

/// The solution that is zero except for the unknowns `needed`, if it is one.
fn for_needed(rows: &[Row], unknowns: usize, needed: &[usize]) -> Option<Vec<Rational>> {
    let place = |i: usize| {
        if i == unknowns {
            return Some(needed.len());
        }
        needed.binary_search(&i).ok()
    };
    let short = |row: &Row| -> Row {
        let there = row
            .iter()
            .filter_map(|(i, c)| Some((place(*i)?, c.clone())));
        there.collect()
    };
    let rows: Vec<Row> = rows.iter().map(short).filter(|r| !r.is_empty()).collect();
    let Some(Hint::Needed(_, enough)) = modular::hint(&rows, needed.len()) else {
        return None;
    };
    let some: Vec<Row> = enough.iter().map(|i| rows[*i].clone()).collect();
    let found = exactly(&some, needed.len())?;
    let holds = |row: &Row| {
        let mut sum = Rational::from(0);
        for (i, c) in row {
            sum = match found.get(*i) {
                Some(x) => &sum + &(c * x),
                None => &sum - c,
            };
        }
        sum.is_zero()
    };
    rows.iter().all(holds).then_some(())?;
    let mut all = vec![Rational::from(0); unknowns];
    for (i, x) in needed.iter().zip(found) {
        all[*i] = x;
    }
    Some(all)
}

/// [`eliminate`] without a prime.
fn exactly(rows: &[Row], unknowns: usize) -> Option<Vec<Rational>> {
    // the row that starts with each unknown, whose coefficient there is 1
    let mut pivots: Vec<Option<Row>> = vec![None; unknowns];
    for row in rows {
        let mut row = row.clone();
        while let Some((column, lead)) = row.first().cloned() {
            if column == unknowns {
                return None; // 0 = 1
            }
            match &pivots[column] {
                Some(pivot) => row = minus(&row, pivot, &lead),
                None => {
                    let inverse = lead.recip().expect("not zero");
                    for (_, c) in &mut row {
                        *c = &*c * &inverse;
                    }
                    pivots[column] = Some(row);
                    break;
                }
            }
        }
    }
    let mut values = vec![Rational::from(0); unknowns];
    for (column, row) in pivots.iter().enumerate().rev() {
        let Some(row) = row else { continue };
        let mut value = Rational::from(0);
        for (i, c) in &row[1..] {
            if *i == unknowns {
                value = &value + c;
            } else if !values[*i].is_zero() {
                value = &value - &(c * &values[*i]);
            }
        }
        values[column] = value;
    }
    Some(values)
}

/// `a - k*b`.
fn minus(a: &Row, b: &Row, k: &Rational) -> Row {
    let mut out = Row::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        let next = |r: &Row, i: usize| r.get(i).map_or(usize::MAX, |x| x.0);
        let (p, q) = (next(a, i), next(b, j));
        if p < q {
            out.push(a[i].clone());
            i += 1;
        } else {
            let mut c = -(k * &b[j].1);
            j += 1;
            if p == q {
                c = &a[i].1 + &c;
                i += 1;
            }
            if !c.is_zero() {
                out.push((q, c));
            }
        }
    }
    out
}
