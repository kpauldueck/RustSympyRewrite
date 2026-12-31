//! `cancel` of rational functions, computed with polynomials alone.
//!
//! SymPy's `cancel` first rewrites the expression (`signsimp`,
//! `factor_terms`, `as_numer_denom`), and then expands numerator and
//! denominator in a ring of polynomials. What it returns is the one fraction
//! in lowest terms whose denominator has a positive leading coefficient, so
//! if the expression has only rational numbers and symbols in it, that can be
//! computed on the way through it.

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

/// `cancel(f)` as numerator and denominator; `None` if it has to be done
/// with expressions.
pub(super) fn cancelled(f: &Expr) -> Option<(Expr, Expr)> {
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
    let Fraction {
        mut num,
        whole,
        den,
    } = Reader { ring, places }.read(f)?;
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
    let expr = |p: &PolyElem| poly_as_expr(p, Some(&opt.gens));
    Some((expr(&num), expr(&q)))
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
        if n.abs() > POWER && !(single(&f.num) && f.den.iter().all(|(d, _)| single(d))) {
            return None;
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
                    Some((_, n)) => *n += k,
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
    let (p, q) = cancelled(f)?;
    Some(crate::ops::mul(&s::one(), &crate::ops::div(&p, &q)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::polys::polytools::cancel_with;
    use crate::{ops, symbol::symbol};

    /// The same as by way of `factor_terms`.
    #[test]
    fn like_expressions() {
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
}
