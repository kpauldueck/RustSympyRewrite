//! `cancel` of rational functions, computed with polynomials alone.
//!
//! SymPy's `cancel` first rewrites the expression (`signsimp`,
//! `factor_terms`, `as_numer_denom`), and then expands numerator and
//! denominator in a ring of polynomials. What it returns is the one fraction
//! in lowest terms whose denominator has a positive leading coefficient, so
//! if the expression has only rational numbers and symbols in it, that can be
//! computed on the way through it.

use std::cell::Cell;
use std::sync::Arc;

use rsympy_num::{HashMap, Int};
use rsympy_poly::densebasic::Terms;
use rsympy_poly::{El, Monom, PolyElem, PolyRing};

use super::{domains::poly_as_expr, polytools::sring};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;

/// The highest power of a sum that is multiplied out. (There may be a way
/// around that if the expression is looked at as a whole.)
const POWER: i64 = 8;
/// The most products of two terms in one multiplication, for the same reason.
const PRODUCTS: usize = 1 << 18;

/// A fraction in lowest terms.
struct Lowest {
    num: PolyElem,
    den: PolyElem,
    gens: Vec<Expr>,
    /// No sum was met in a higher power than this one.
    power: u32,
    /// Whether there were denominators other than numbers.
    fraction: bool,
}

impl Lowest {
    fn as_expr(&self) -> Expr {
        let expr = |p: &PolyElem| poly_as_expr(p, Some(&self.gens));
        let (p, q) = (expr(&self.num), expr(&self.den));
        crate::ops::mul(&s::one(), &crate::ops::div(&p, &q))
    }
}

/// `cancel(f)`; `None` if it has to be done with expressions.
fn cancelled(f: &Expr) -> Option<Lowest> {
    if !crate::ctx::evaluate() || !crate::ctx::distribute() {
        return None;
    }
    let mut symbols = Vec::new();
    collect(f, &mut symbols)?;
    if symbols.is_empty() {
        return None;
    }
    // (in the order that SymPy gives them)
    let (ring, _, opt) = sring(&symbols, &Default::default());
    if !ring.domain.is_zz() || opt.gens.len() != ring.ngens() {
        return None;
    }
    let places = opt.gens.iter().cloned().zip(0..).collect();
    let reader = Reader {
        ring,
        places,
        power: Cell::new(1),
    };
    let Fraction {
        mut num,
        whole,
        den,
    } = reader.read(f)?;
    let fraction = !den.is_empty();
    let mut q;
    (num, q) = num.cancel(&num.ring.ground_new(El::Int(whole)));
    for (d, n) in den {
        for left in (0..n).rev() {
            let e;
            (num, e) = num.cancel(&d);
            let same = e == d;
            q = product(&q, &e)?;
            if same {
                // (then the other `left` have no common divisor either)
                q = product(&q, &power(&d, left)?)?;
                break;
            }
        }
    }
    Some(Lowest {
        num,
        den: q,
        gens: opt.gens,
        power: reader.power.get(),
        fraction,
    })
}

/// Adds the symbols of `e`; `None` if there is something else in it.
fn collect(e: &Expr, symbols: &mut Vec<Expr>) -> Option<()> {
    if e.has_hooks() {
        return None;
    }
    match e.cls() {
        C::Symbol | C::Dummy => {
            if e.is_commutative() != Some(true) {
                return None;
            }
            if !symbols.contains(e) {
                symbols.push(e.clone());
            }
        }
        C::Add | C::Mul => {
            for x in e.args() {
                collect(x, symbols)?;
            }
        }
        C::Pow => {
            if !e.arg(1).is_Integer() {
                return None;
            }
            collect(e.arg(0), symbols)?;
        }
        _ if e.is_Rational() => {}
        _ => return None,
    }
    Some(())
}

/// `num / (whole * d1**n1 * d2**n2 * ...)`; `whole` is positive.
struct Fraction {
    num: PolyElem,
    whole: Int,
    den: Vec<(PolyElem, u32)>,
}

struct Reader {
    ring: Arc<PolyRing>,
    places: HashMap<Expr, usize>,
    power: Cell<u32>,
}

impl Reader {
    fn read(&self, e: &Expr) -> Option<Fraction> {
        let mut m = self.ring.zero_monom();
        let mut c = (Int::ONE, Int::ONE);
        if self.monomial(e, &mut m, &mut c) {
            return Some(self.plain(self.ring.term_new(m, El::Int(c.0)), c.1));
        }
        match e.cls() {
            C::Pow => self.pow(self.read(e.arg(0))?, e.arg(1).p().as_i64()?),
            C::Mul => self.mul(e.args()),
            C::Add => self.add(e.args()),
            _ => None,
        }
    }

    fn plain(&self, num: PolyElem, whole: Int) -> Fraction {
        Fraction {
            num,
            whole,
            den: Vec::new(),
        }
    }

    /// Multiplies `m` and `c` by `e`, if that is a number, a symbol, a natural
    /// power of one or a product of these.
    fn monomial(&self, e: &Expr, m: &mut Monom, c: &mut (Int, Int)) -> bool {
        if let Some(i) = self.places.get(e) {
            m[*i] += 1;
            return true;
        }
        match e.cls() {
            C::Mul => e.args().iter().all(|x| self.monomial(x, m, c)),
            C::Pow => match (self.places.get(e.arg(0)), e.arg(1).p().as_i64()) {
                (Some(i), Some(n)) if (0..1 << 20).contains(&n) => {
                    m[*i] += n;
                    true
                }
                _ => false,
            },
            _ if e.is_Rational() => {
                c.0 = &c.0 * &e.p();
                c.1 = &c.1 * &e.q();
                true
            }
            _ => false,
        }
    }

    fn pow(&self, f: Fraction, n: i64) -> Option<Fraction> {
        let times = u32::try_from(n.unsigned_abs()).ok()?;
        let single = |p: &PolyElem| p.is_monomial() || p.is_ground();
        if !(single(&f.num) && f.den.iter().all(|(d, _)| single(d))) {
            if n.abs() > POWER {
                return None;
            }
            self.power
                .set(self.power.get().saturating_mul(times.max(1)));
        }
        let ground = |c: &Int| self.ring.ground_new(El::Int(c.clone()));
        if n >= 0 {
            return Some(Fraction {
                num: power(&f.num, times)?,
                whole: f.whole.pow(u64::from(times)),
                den: f.den.into_iter().map(|(d, k)| (d, k * times)).collect(),
            });
        }
        if f.num.is_zero() {
            return None;
        }
        let mut num = ground(&f.whole);
        for (d, k) in &f.den {
            num = product(&num, &power(d, *k)?)?;
        }
        // (a positive leading coefficient, and the number apart)
        let El::Int(content) = f.num.content() else {
            return None;
        };
        let El::Int(lead) = f.num.lc() else {
            return None;
        };
        let content = if lead.is_negative() {
            -content
        } else {
            content
        };
        let den = f.num.quo_ground(&El::Int(content.clone()));
        if content.is_negative() {
            num = num.neg();
        }
        Some(Fraction {
            num: power(&num, times)?,
            whole: content.abs().pow(u64::from(times)),
            den: if den.is_one() {
                Vec::new()
            } else {
                vec![(den, times)]
            },
        })
    }

    fn mul(&self, args: &[Expr]) -> Option<Fraction> {
        let mut m = self.ring.zero_monom();
        let mut c = (Int::ONE, Int::ONE);
        let mut others = Vec::new();
        for x in args {
            let plain = x.is_Rational() || !(x.is_Add() || x.is_Mul() || x.is_Pow());
            let positive = x.is_Pow() && !x.arg(1).p().is_negative() && !x.arg(0).is_Add();
            if !((plain || positive) && self.monomial(x, &mut m, &mut c)) {
                others.push(self.read(x)?);
            }
        }
        let mut out = self.plain(self.ring.term_new(m, El::Int(c.0)), c.1);
        for f in others {
            out.num = product(&out.num, &f.num)?;
            out.whole = &out.whole * &f.whole;
            for (d, k) in f.den {
                match out.den.iter_mut().find(|(e, _)| *e == d) {
                    Some((_, n)) => {
                        *n += k;
                        self.power.set(self.power.get().max(*n));
                    }
                    None => out.den.push((d, k)),
                }
            }
        }
        Some(out)
    }

    fn add(&self, args: &[Expr]) -> Option<Fraction> {
        // the terms without denominators but numbers
        let mut plain: Vec<(Monom, (Int, Int))> = Vec::new();
        let mut others = Vec::new();
        for x in args {
            let mut m = self.ring.zero_monom();
            let mut c = (Int::ONE, Int::ONE);
            if self.monomial(x, &mut m, &mut c) {
                plain.push((m, c));
            } else {
                others.push(self.read(x)?);
            }
        }
        let mut whole = Int::ONE;
        let mut den: Vec<(PolyElem, u32)> = Vec::new();
        for (_, (_, q)) in &plain {
            whole = whole.lcm(q);
        }
        for f in &others {
            whole = whole.lcm(&f.whole);
            for (d, k) in &f.den {
                match den.iter_mut().find(|(e, _)| e == d) {
                    Some((_, n)) => *n = (*n).max(*k),
                    None => den.push((d.clone(), *k)),
                }
            }
        }
        let mut terms: HashMap<Monom, Int> = HashMap::default();
        let mut order: Vec<Monom> = Vec::new();
        for (m, (p, q)) in plain {
            let c = &p * &whole.div_exact(&q);
            match terms.get_mut(&m) {
                Some(old) => *old = &*old + &c,
                None => {
                    order.push(m.clone());
                    terms.insert(m, c);
                }
            }
        }
        let all: Terms = order
            .into_iter()
            .filter_map(|m| {
                let c = terms.remove(&m)?;
                (!c.is_zero()).then_some((m, El::Int(c)))
            })
            .collect();
        let mut parts = Vec::new();
        if !all.is_empty() {
            let mut p = self.ring.raw(all);
            for (d, n) in &den {
                p = product(&p, &power(d, *n)?)?;
            }
            parts.push(p);
        }
        for f in others {
            let c = whole.div_exact(&f.whole);
            let mut p = f.num.mul_ground(&El::Int(c));
            for (d, n) in &den {
                let has = f.den.iter().find(|(e, _)| e == d).map_or(0, |x| x.1);
                p = product(&p, &power(d, n - has)?)?;
            }
            parts.push(p);
        }
        while parts.len() > 1 {
            parts = parts
                .chunks(2)
                .map(|c| c.get(1).map_or_else(|| c[0].clone(), |b| c[0].add(b)))
                .collect();
        }
        let num = parts.pop().unwrap_or_else(|| self.ring.zero());
        Some(Fraction { num, whole, den })
    }
}

/// `a * b`, unless it is very long.
fn product(a: &PolyElem, b: &PolyElem) -> Option<PolyElem> {
    if a.is_one() {
        return Some(b.clone());
    }
    if b.is_one() {
        return Some(a.clone());
    }
    (a.d.len().saturating_mul(b.d.len()) <= PRODUCTS).then(|| a.mul(b))
}

/// `a**n`, unless it is very long.
fn power(a: &PolyElem, n: u32) -> Option<PolyElem> {
    if a.is_monomial() || a.is_ground() {
        return Some(if n == 0 {
            a.ring.one()
        } else {
            a.pow(i64::from(n))
        });
    }
    let mut out = a.ring.one();
    for _ in 0..n {
        out = product(&out, a)?;
    }
    Some(out)
}

/// `cancel(f)`; `None` if it has to be done with expressions.
pub(super) fn cancel(f: &Expr) -> Option<Expr> {
    cancelled(f).map(|f| f.as_expr())
}

/// `dotprodsimp(f)` for a large fraction `f`; `None` if it has to be done
/// step by step.
///
/// `dotprodsimp` expands, and then cancels what has 6 operations or more.
/// An expression with fewer has at most 6 numbers and symbols in it. In
/// lowest terms the longest of these are `1/(a + b + c + d)**n + e`: 9, 21,
/// 41 and 71 terms for the powers 1 to 4. So a longer one has been cancelled.
pub(crate) fn dotprodsimp(f: &Expr) -> Option<Expr> {
    /// The least number of terms that is surely enough, by the power.
    const ENOUGH: [usize; 5] = [0, 14, 28, 50, 80];
    /// Whether `e` has more than `left` symbols and numbers.
    fn is_large(e: &Expr, left: &mut usize) -> bool {
        if e.args().is_empty() {
            *left = left.saturating_sub(1);
            return *left == 0;
        }
        e.args().iter().any(|x| is_large(x, left))
    }
    if !is_large(f, &mut 20) {
        return None;
    }
    let f = cancelled(f)?;
    let enough = *ENOUGH.get(f.power as usize)?;
    (f.fraction && f.num.d.len() + f.den.d.len() >= enough).then(|| f.as_expr())
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::polys::polytools::cancel_with;
    use crate::{ops, symbol::symbol};

    /// The same as by way of `factor_terms`.
    pub(crate) fn like_expressions() {
        let gens = ["z", "x", "a", "b"].map(symbol);
        let mut seed = 7_u64;
        let mut next = |n: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % n
        };
        let mut done = 0;
        for _ in 0..1500 {
            let mut stack: Vec<Expr> = Vec::new();
            for _ in 0..4 + next(12) {
                let e = match (stack.len(), next(8)) {
                    (0 | 1, _) | (_, 0 | 1) => match next(6) {
                        0 => Expr::integer(next(9) as i64 - 4),
                        1 => ops::div(&s::one(), &Expr::integer(next(5) as i64 + 2)),
                        _ => gens[next(4)].clone(),
                    },
                    (_, 7) => {
                        let e = stack.pop().expect("two");
                        crate::power::pow(&e, &Expr::integer(next(6) as i64 - 3))
                    }
                    (_, how) => {
                        let (a, b) = (stack.pop().expect("two"), stack.pop().expect("two"));
                        match how {
                            2 => ops::add(&a, &b),
                            3 => ops::sub(&a, &b),
                            4 | 5 => ops::mul(&a, &b),
                            _ if b.is_zero() == Some(true) => a,
                            _ => ops::div(&a, &b),
                        }
                    }
                };
                stack.push(e);
            }
            let e = ops::add(
                &stack.pop().expect("one"),
                &stack.pop().unwrap_or_else(s::zero),
            );
            if let Some(got) = cancel(&e) {
                assert_eq!(got, cancel_with(&e, &Default::default(), true), "{e}");
                done += 1;
            }
        }
        assert!(done > 800, "{done}");
    }

    /// Entries as in an elimination: the same as step by step.
    pub(crate) fn large_entries_as_step_by_step() {
        let gens = ["z", "x", "a", "b", "c"].map(symbol);
        let mut seed = 11_u64;
        let mut next = |n: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % n
        };
        let mut done = 0;
        for round in 0..600 {
            let mut sum = |terms: usize| {
                let term = |next: &mut dyn FnMut(usize) -> usize| {
                    let c = Expr::integer(next(9) as i64 - 4);
                    (0..1 + next(3)).fold(c, |e, _| ops::mul(&e, &gens[next(5)]))
                };
                (0..terms).fold(ops::add(&gens[next(5)], &s::one()), |e, _| {
                    ops::add(&e, &term(&mut next))
                })
            };
            let (p, q) = (sum(3), sum(2));
            let mut fraction = |den: &Expr| ops::div(&sum(round % 10), den);
            let e = ops::sub(
                &ops::mul(&fraction(&p), &fraction(&q)),
                &ops::mul(&fraction(&q), &fraction(&p)),
            );
            let e = ops::add(&e, &fraction(&p));
            if let Some(got) = super::dotprodsimp(&e) {
                let want = crate::simplify::dotprod::dotprodsimp_with_flag(&e).0;
                assert_eq!(got, want, "{e}");
                done += 1;
            }
        }
        assert!(done > 200, "{done}");
    }
}
