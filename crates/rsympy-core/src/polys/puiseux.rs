//! `sympy.polys.puiseux`: truncated Puiseux series, that is polynomials
//! with rational exponents.
//!
//! A [`PuiseuxPoly`] is a polynomial, a monomial that divides it and the
//! common denominators of the exponents.

use rsympy_num::InOrder;
use std::sync::Arc;

use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El, Monom, PolyElem, PolyRing, rings::deflate};

use crate::add::add;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::mul::mul;
use crate::ops;

use super::domains::{to_sympy, unwrap};

/// The exponents of a term.
pub type Exponents = Vec<Rational>;

/// `sum(c*(x/monom)**(1/ns))` over the terms of `poly`. Its ring is a
/// `PuiseuxRing`, known by the polynomial's.
#[derive(Clone, PartialEq)]
pub struct PuiseuxPoly {
    pub poly: PolyElem,
    pub monom: Option<Monom>,
    pub ns: Option<Monom>,
}

fn value_error(message: &str) -> ! {
    raise(ErrorKind::ValueError, message)
}

fn gcd(a: i64, b: i64) -> i64 {
    let g = Int::from(a).gcd(&Int::from(b));
    g.as_i64().expect("no larger than they are")
}

fn small(n: &Int) -> i64 {
    n.as_i64()
        .unwrap_or_else(|| not_ported("a Puiseux series with huge exponents"))
}

fn lcm(a: i64, b: i64) -> i64 {
    small(&(Int::from(a / gcd(a, b)) * Int::from(b)))
}

fn zip(a: &[i64], b: &[i64], f: impl Fn(i64, i64) -> i64) -> Monom {
    a.iter().zip(b).map(|(a, b)| f(*a, *b)).collect()
}

/// `_mul_poly_monom(poly, monom)`.
fn shifted(p: &PolyElem, by: &[i64]) -> PolyElem {
    let terms = p.terms(None).into_iter();
    p.ring
        .from_terms(terms.map(|(m, c)| (zip(&m, by, |a, b| a + b), c)))
}

fn negated(m: &[i64]) -> Monom {
    m.iter().map(|e| -e).collect()
}

impl PuiseuxPoly {
    /// `PuiseuxPoly(poly, ring)`.
    pub fn from_poly(poly: PolyElem) -> PuiseuxPoly {
        PuiseuxPoly {
            poly,
            monom: None,
            ns: None,
        }
    }

    /// `PuiseuxPoly._new(ring, poly, monom, ns)`.
    fn new(mut poly: PolyElem, mut monom: Option<Monom>, mut ns: Option<Monom>) -> PuiseuxPoly {
        if let Some(m) = &monom {
            let low = |i: usize| poly.d.keys().map(|e| e[i]).min().unwrap_or(0).max(0);
            let degs: Monom = (0..m.len()).map(low).collect();
            if degs.iter().zip(m).all(|(d, m)| d >= m) {
                poly = shifted(&poly, &negated(m));
                monom = None;
            } else if degs.iter().any(|d| *d != 0) {
                poly = shifted(&poly, &negated(&degs));
                monom = Some(zip(m, &degs, |a, b| a - b));
            }
        }
        if let Some(n) = &ns {
            let (factors, polys) = deflate(std::slice::from_ref(&poly));
            let degrees = poly.degrees();
            let zero = vec![0; n.len()];
            let m = monom.as_ref().unwrap_or(&zero);
            let g: Monom = (0..n.len())
                .map(|i| match degrees[i] {
                    0 => gcd(n[i], m[i]),
                    _ => gcd(gcd(factors[i], n[i]), m[i]),
                })
                .collect();
            let inflations = zip(&factors, &g, i64::div_euclid);
            poly = polys.into_iter().next().expect("one");
            if inflations.iter().any(|i| *i > 1) {
                poly = poly.inflate(&inflations);
            }
            let new = zip(n, &g, i64::div_euclid);
            monom = monom.map(|m| zip(&m, &g, i64::div_euclid));
            ns = new.iter().any(|n| *n != 1).then_some(new);
        }
        PuiseuxPoly { poly, monom, ns }
    }

    pub fn ring(&self) -> &Arc<PolyRing> {
        &self.poly.ring
    }

    fn dom(&self) -> &Dom {
        &self.poly.ring.domain
    }

    /// `_monom_fromint(monom, self.monom, self.ns)`.
    fn exponents(&self, m: &[i64]) -> Exponents {
        let shift = |i: usize| self.monom.as_ref().map_or(0, |m| m[i]);
        let n = |i: usize| self.ns.as_ref().map_or(1, |n| n[i]);
        (0..m.len())
            .map(|i| Rational::new(Int::from(m[i] - shift(i)), Int::from(n(i))).expect("not 0"))
            .collect()
    }

    /// `_monom_toint(monom, dmonom, ns)`. (An exponent with another
    /// denominator loses it.)
    fn to_int(m: &[Rational], shift: Option<&Monom>, ns: Option<&Monom>) -> Monom {
        (m.iter().enumerate())
            .map(|(i, e)| {
                let e = match ns {
                    Some(ns) => e * &Rational::from(ns[i]),
                    None => e.clone(),
                };
                small(e.numer()) + shift.map_or(0, |m| m[i])
            })
            .collect()
    }

    /// `self[monom]`.
    pub fn coeff(&self, m: &[Rational]) -> Option<&El> {
        let m = PuiseuxPoly::to_int(m, self.monom.as_ref(), self.ns.as_ref());
        self.poly.d.get(&m)
    }

    /// `terms()`, in the order of the polynomial's dict.
    pub fn terms(&self) -> Vec<(Exponents, El)> {
        let term = |(m, c): (&Monom, &El)| (self.exponents(m), c.clone());
        self.poly.d.iter().map(term).collect()
    }

    /// `PuiseuxPoly.from_dict(terms, ring)`.
    pub fn from_terms(ring: &Arc<PolyRing>, terms: &[(Exponents, El)]) -> PuiseuxPoly {
        let zero = Rational::from(0);
        let mut ns = vec![1; ring.ngens()];
        let mut low = vec![zero.clone(); ring.ngens()];
        for (m, _) in terms {
            for (i, e) in m.iter().enumerate() {
                ns[i] = lcm(ns[i], small(e.denom()));
                if *e < low[i] {
                    low[i] = e.clone();
                }
            }
        }
        let monom = low.iter().any(|m| *m != zero).then(|| {
            let v = PuiseuxPoly::to_int(&low, None, Some(&ns));
            negated(&v)
        });
        let ns = ns.iter().any(|n| *n != 1).then_some(ns);
        let to_int = |m: &[Rational]| PuiseuxPoly::to_int(m, monom.as_ref(), ns.as_ref());
        let terms = terms.iter().map(|(m, c)| (to_int(m), c.clone()));
        PuiseuxPoly::new(ring.from_terms(terms), monom, ns)
    }

    /// `as_expr()`.
    pub fn as_expr(&self) -> Expr {
        let ring = self.ring();
        let term = |(m, c): (Exponents, El)| {
            let mut factors = vec![to_sympy(&ring.domain, &c)];
            for (s, e) in ring.symbols.iter().zip(m) {
                factors.push(ops::pow(&unwrap(s), &Expr::from_rational(&e)));
            }
            mul(factors)
        };
        add(self.terms().into_iter().map(term).collect())
    }

    /// `_unify(other)`: both polynomials over the same denominators and the
    /// same monomial.
    fn unify(&self, other: &PuiseuxPoly) -> (PolyElem, PolyElem, Option<Monom>, Option<Monom>) {
        let (mut a, mut b) = (self.clone(), other.clone());
        if a.ns != b.ns {
            let one = vec![1; a.ring().ngens()];
            let n1 = a.ns.take().unwrap_or(one.clone());
            let n2 = b.ns.take().unwrap_or(one);
            let ns = zip(&n1, &n2, lcm);
            for (p, n) in [(&mut a, &n1), (&mut b, &n2)] {
                let f = zip(&ns, n, |a, b| a / b);
                if f.iter().any(|f| *f != 1) {
                    p.poly = p.poly.inflate(&f);
                }
                p.monom = p.monom.take().map(|m| zip(&m, &f, |a, b| a * b));
                p.ns = Some(ns.clone());
            }
        }
        if a.monom != b.monom {
            let zero = vec![0; a.ring().ngens()];
            let m1 = a.monom.take().unwrap_or(zero.clone());
            let m2 = b.monom.take().unwrap_or(zero);
            // (with only one of them it is that one, whatever its signs)
            let monom = match (&self.monom, &other.monom) {
                (Some(_), Some(_)) => zip(&m1, &m2, i64::max),
                (Some(_), None) => m1.clone(),
                _ => m2.clone(),
            };
            // (the one that has the only `monom` keeps the order of its terms)
            if self.monom.is_none() || other.monom.is_some() {
                a.poly = shifted(&a.poly, &zip(&monom, &m1, |a, b| a - b));
            }
            if other.monom.is_none() || self.monom.is_some() {
                b.poly = shifted(&b.poly, &zip(&monom, &m2, |a, b| a - b));
            }
            a.monom = Some(monom);
        }
        (a.poly, b.poly, a.monom, a.ns)
    }

    pub fn add(&self, other: &PuiseuxPoly) -> PuiseuxPoly {
        let (a, b, monom, ns) = self.unify(other);
        PuiseuxPoly::new(a.add(&b), monom, ns)
    }

    pub fn sub(&self, other: &PuiseuxPoly) -> PuiseuxPoly {
        let (a, b, monom, ns) = self.unify(other);
        PuiseuxPoly::new(a.sub(&b), monom, ns)
    }

    pub fn mul(&self, other: &PuiseuxPoly) -> PuiseuxPoly {
        let (a, b, monom, ns) = self.unify(other);
        let monom = monom.map(|m| m.iter().map(|e| 2 * e).collect());
        PuiseuxPoly::new(a.mul(&b), monom, ns)
    }

    /// The same exponents with another polynomial.
    pub fn with(&self, poly: PolyElem) -> PuiseuxPoly {
        PuiseuxPoly {
            poly,
            monom: self.monom.clone(),
            ns: self.ns.clone(),
        }
    }

    /// `self**n`.
    pub fn pow(&self, n: i64) -> PuiseuxPoly {
        if n < 0 {
            return self.inverse().pow(-n);
        }
        let monom = self.monom.as_ref();
        let monom = monom.map(|m| m.iter().map(|e| e * n).collect());
        PuiseuxPoly::new(self.poly.pow(n), monom, self.ns.clone())
    }

    /// The only term.
    fn term(&self, message: &str) -> (Exponents, El) {
        // (is_term: 0 has at most one, and fails to unpack)
        match self.terms().as_slice() {
            [t] => t.clone(),
            [] => value_error("not enough values to unpack (expected 1, got 0)"),
            _ => value_error(message),
        }
    }

    /// `self**n` for a rational `n`.
    pub fn pow_rational(&self, n: &Rational) -> PuiseuxPoly {
        const MESSAGE: &str = "Only monomials can be raised to a rational power";
        let (m, c) = self.term(MESSAGE);
        if !self.dom().is_one(&c) {
            value_error(MESSAGE);
        }
        let m = m.iter().map(|e| e * n).collect();
        PuiseuxPoly::from_terms(self.ring(), &[(m, c)])
    }

    /// `_inv()`.
    pub fn inverse(&self) -> PuiseuxPoly {
        let (m, c) = self.term("Only terms can be inverted");
        let k = self.dom();
        if !k.is_field() && !k.is_one(&c) {
            value_error("Cannot invert non-unit coefficient");
        }
        let c = if k.is_one(&c) { c } else { k.quo(&k.one(), &c) };
        let m = m.iter().map(|e| -e).collect();
        PuiseuxPoly::from_terms(self.ring(), &[(m, c)])
    }

    /// `diff(x)` for the generator `i`.
    pub fn diff(&self, i: usize) -> PuiseuxPoly {
        let k = self.dom();
        let zero = Rational::from(0);
        let term = |(mut m, c): (Exponents, El)| {
            if m[i] == zero {
                return None;
            }
            let n = k.convert_from(&El::Rat(m[i].clone()), &Dom::QQ);
            m[i] = &m[i] - &Rational::from(1);
            Some((m, k.mul(&c, &n)))
        };
        let terms: Vec<_> = self.terms().into_iter().filter_map(term).collect();
        PuiseuxPoly::from_terms(self.ring(), &terms)
    }

    /// `repr(self)`, given the texts of the symbols and of a coefficient.
    pub fn text(&self, symbols: &[String], coeff: impl Fn(&El) -> String) -> String {
        let (zero, one) = (Rational::from(0), Rational::from(1));
        let power = |(s, e): (&String, &Rational)| {
            if *e == one {
                s.clone()
            } else if *e >= zero && e.is_integer() {
                format!("{s}**{e}")
            } else {
                format!("{s}**({e})")
            }
        };
        let mut terms = self.terms();
        terms.in_order_by(|a, b| a.0.cmp(&b.0));
        let term = |(m, c): &(Exponents, El)| {
            let powers = symbols.iter().zip(m).filter(|(_, e)| **e != zero);
            let monom = powers.map(power).collect::<Vec<_>>().join("*");
            match (self.dom().is_one(c), monom.is_empty()) {
                (true, true) => "1".to_string(),
                (true, false) => monom,
                (false, true) => coeff(c),
                (false, false) => format!("{}*{monom}", coeff(c)),
            }
        };
        terms.iter().map(term).collect::<Vec<_>>().join(" + ")
    }

    /// The same series in the generators' roots `x**(1/n)`, as a polynomial
    /// that may have negative exponents.
    pub fn in_roots(&self, ns: &[i64]) -> PolyElem {
        let own = |i: usize| self.ns.as_ref().map_or(1, |n| n[i]);
        let shift = |i: usize| self.monom.as_ref().map_or(0, |m| m[i]);
        let terms = self.poly.d.iter().map(|(m, c)| {
            let m = (m.iter().enumerate())
                .map(|(i, e)| (e - shift(i)) * (ns[i] / own(i)))
                .collect();
            (m, c.clone())
        });
        self.ring().from_terms(terms)
    }

    /// The inverse of [`PuiseuxPoly::in_roots`].
    pub fn from_roots(p: &PolyElem, ns: &[i64]) -> PuiseuxPoly {
        let terms: Vec<_> = (p.d.iter())
            .map(|(m, c)| {
                let e = |(e, n): (&i64, &i64)| {
                    Rational::new(Int::from(*e), Int::from(*n)).expect("not 0")
                };
                (m.iter().zip(ns).map(e).collect(), c.clone())
            })
            .collect();
        PuiseuxPoly::from_terms(&p.ring, &terms)
    }
}
