//! `sympy.polys.domains.old_polynomialring` and `old_fractionfield`: the
//! polynomial rings with `DMP` elements, their localizations by a monomial
//! order with `DMF` elements, and the fraction fields of `DMF`.

use rsympy_poly::densebasic::{Terms, dmp_from_dict, dmp_ground};
use rsympy_poly::{Dom, El, Monom, Order};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::ops;

use super::distributedmodules::{Sdm, sdm_from_dict};
use super::dmf::{Dmf, Operand};
use super::dmp::DMP;
use super::domains;
use super::options::Options;
use super::polyutils::{dict_from_expr, dict_reorder, expr_from_dict};

/// The class of an [`OldRing`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// `GlobalPolynomialRing`: polynomials.
    Global,
    /// `GeneralizedPolynomialRing`: the fractions whose denominator has a
    /// constant leading monomial.
    Local,
    /// `FractionField`.
    Frac,
}

/// `dom.old_poly_ring(*gens, order=order)` or `dom.old_frac_field(*gens)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OldRing {
    pub class: Class,
    pub dom: Dom,
    pub gens: Vec<Expr>,
    /// The order; `FractionField` has none.
    pub order: Order,
}

/// An element: `DMP` or `DMF`. (Some conversions give a `DMP` for a ring of
/// `DMF`.)
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OldEl {
    Dmp(DMP),
    Dmf(Dmf),
}

fn check_gens(gens: &[Expr]) {
    if gens.is_empty() {
        raise(ErrorKind::GeneratorsNeeded, "generators not specified");
    }
}

fn no_attribute(o: &str, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{o}' object has no attribute '{name}'"),
    )
}

impl OldEl {
    pub fn operand(&self) -> Operand<'_> {
        match self {
            OldEl::Dmp(p) => Operand::Dmp(p),
            OldEl::Dmf(f) => Operand::Dmf(f),
        }
    }

    pub fn is_zero(&self) -> bool {
        match self {
            OldEl::Dmp(p) => p.is_zero(),
            OldEl::Dmf(f) => f.is_zero(),
        }
    }

    pub fn dmp(&self) -> &DMP {
        match self {
            OldEl::Dmp(p) => p,
            OldEl::Dmf(_) => no_attribute("DMF", "to_dict"),
        }
    }

    /// `a op b` for `+`, `-`, `*` and `/`.
    pub fn arith(&self, op: char, g: &OldEl) -> OldEl {
        match (self, g) {
            (OldEl::Dmp(f), OldEl::Dmp(g)) => OldEl::Dmp(match op {
                '+' => f.add(g),
                '-' => f.sub(g),
                '*' => f.mul(g),
                _ => f.exquo(g),
            }),
            (OldEl::Dmf(f), g) => OldEl::Dmf(f.arith(op, g.operand())),
            // (DMF is no number for DMP.__add__: DMF.__radd__ and the others)
            (OldEl::Dmp(f), OldEl::Dmf(g)) => {
                let f = Operand::Dmp(f);
                OldEl::Dmf(match op {
                    '+' => g.arith('+', f),
                    '-' => g.neg().arith('+', f),
                    '*' => g.arith('*', f),
                    _ => g.inv().arith('*', f),
                })
            }
        }
    }

    pub fn add(&self, g: &OldEl) -> OldEl {
        self.arith('+', g)
    }

    pub fn sub(&self, g: &OldEl) -> OldEl {
        self.arith('-', g)
    }

    pub fn mul(&self, g: &OldEl) -> OldEl {
        self.arith('*', g)
    }

    pub fn neg(&self) -> OldEl {
        match self {
            OldEl::Dmp(f) => OldEl::Dmp(f.neg()),
            OldEl::Dmf(f) => OldEl::Dmf(f.neg()),
        }
    }

    pub fn pow(&self, n: i64) -> OldEl {
        match self {
            OldEl::Dmp(f) => OldEl::Dmp(f.pow(n)),
            OldEl::Dmf(f) => OldEl::Dmf(f.pow(n)),
        }
    }

    /// `a == b`.
    pub fn py_eq(&self, g: &OldEl) -> bool {
        match (self, g) {
            (OldEl::Dmp(f), OldEl::Dmp(g)) => f.py_eq(g),
            (OldEl::Dmf(f), g) => f.py_eq(g.operand()),
            (f, OldEl::Dmf(g)) => g.py_eq(f.operand()),
        }
    }
}

impl OldRing {
    /// `PolynomialRing(dom, *gens, order=order)`.
    pub fn poly_ring(dom: &Dom, gens: &[Expr], order: Option<Order>) -> OldRing {
        let order = order.unwrap_or(Order::Grevlex);
        let class = match order.is_global() {
            Some(true) => Class::Global,
            _ => Class::Local,
        };
        OldRing::new(class, dom, gens, order)
    }

    /// `FractionField(dom, *gens)`.
    pub fn frac_field(dom: &Dom, gens: &[Expr]) -> OldRing {
        OldRing::new(Class::Frac, dom, gens, Order::Lex)
    }

    /// `cls(dom, *gens, order=order)`.
    pub fn new(class: Class, dom: &Dom, gens: &[Expr], order: Order) -> OldRing {
        check_gens(gens);
        OldRing {
            class,
            dom: dom.clone(),
            gens: gens.to_vec(),
            order,
        }
    }

    pub fn lev(&self) -> usize {
        self.gens.len() - 1
    }

    /// `str(R)`.
    pub fn name(&self) -> String {
        let gens: Vec<String> = self.gens.iter().map(Expr::to_string).collect();
        let gens = gens.join(",");
        let dom = domains::name(&self.dom);
        if self.class == Class::Frac {
            return format!("{dom}({gens})");
        }
        match self.order.name() {
            o if o == "grevlex" => format!("{dom}[{gens}]"),
            o => format!("{dom}[{gens} order={o}]"),
        }
    }

    /// `R._ground_new(c)`.
    pub fn ground_new(&self, c: El) -> OldEl {
        let rep = dmp_ground(c, self.lev());
        match self.class {
            Class::Global => OldEl::Dmp(DMP::new(rep, &self.dom, self.lev())),
            _ => OldEl::Dmf(Dmf::raw(rep, None, self.lev(), &self.dom)),
        }
    }

    pub fn zero(&self) -> OldEl {
        self.ground_new(self.dom.zero())
    }

    pub fn one(&self) -> OldEl {
        self.ground_new(self.dom.one())
    }

    /// `R(terms)`, the terms a dict.
    pub fn from_terms(&self, terms: &Terms) -> OldEl {
        let rep = dmp_from_dict(terms, self.lev(), &self.dom);
        self.from_rep(rep)
    }

    /// `R(rep)`, a nested list.
    pub fn from_rep(&self, rep: Vec<El>) -> OldEl {
        match self.class {
            Class::Global => OldEl::Dmp(DMP::new(rep, &self.dom, self.lev())),
            _ => self.fraction(rep, None),
        }
    }

    /// `R((num, den))`, for the rings of `DMF`.
    pub fn fraction(&self, num: Vec<El>, den: Option<Vec<El>>) -> OldEl {
        let f = Dmf::make(num, den, self.lev(), &self.dom);
        if self.class == Class::Local && !self.holds(&f) {
            raise(
                ErrorKind::CoercionFailed,
                format!("denominator not allowed in {}", self.name()),
            );
        }
        OldEl::Dmf(f)
    }

    /// Whether the denominator has a constant leading monomial.
    pub fn holds(&self, f: &Dmf) -> bool {
        let terms = f.denom().terms(Some(&self.order));
        terms[0].0.iter().all(|e| *e == 0)
    }

    fn dict(&self, e: &Expr) -> super::polyutils::Rep {
        let opt = Options {
            gens: self.gens.clone(),
            ..Options::default()
        };
        dict_from_expr(e, &opt).0
    }

    fn coefficients(&self, rep: &super::polyutils::Rep) -> Terms {
        rep.iter()
            .map(|(m, c)| (m.clone(), domains::from_sympy(&self.dom, c)))
            .collect()
    }

    /// `R.from_sympy(e)`.
    pub fn from_sympy(&self, e: &Expr) -> OldEl {
        if self.class == Class::Global {
            let Ok(rep) = catch_any(&[ErrorKind::PolynomialError], || self.dict(e)) else {
                raise(
                    ErrorKind::CoercionFailed,
                    format!("Cannot convert {e} to type {}", self.name()),
                );
            };
            let terms = self.coefficients(&rep);
            return OldEl::Dmp(DMP::from_dict(&terms, self.lev(), &self.dom));
        }
        let (p, q) = e.as_numer_denom();
        let (p, q) = (self.dict(&p), self.dict(&q));
        let (p, q) = (self.coefficients(&p), self.coefficients(&q));
        let rep = |t: &Terms| dmp_from_dict(t, self.lev(), &self.dom);
        match self.fraction(rep(&p), Some(rep(&q))) {
            OldEl::Dmf(f) => OldEl::Dmf(f.cancel()),
            f => f,
        }
    }

    /// `R.to_sympy(a)`.
    pub fn to_sympy(&self, a: &OldEl) -> Expr {
        let expr = |p: &DMP| {
            let d = p.to_sympy_dict(false);
            expr_from_dict(d.iter().map(|(m, c)| (m.clone(), c.clone())), &self.gens)
        };
        match (self.class, a) {
            (Class::Global, OldEl::Dmp(p)) => expr(p),
            (Class::Global, OldEl::Dmf(_)) => no_attribute("DMF", "to_sympy_dict"),
            (_, OldEl::Dmf(f)) => ops::div(&expr(&f.numer()), &expr(&f.denom())),
            (_, OldEl::Dmp(_)) => no_attribute("DMP_Python", "numer"),
        }
    }

    /// The terms with the generators `gens` in those of the ring, by
    /// `_dict_reorder`, and their coefficients in its domain.
    pub fn reorder(&self, terms: &Terms, gens: &[Expr], dom: &Dom) -> Terms {
        let monoms: Vec<&Monom> = terms.iter().map(|(m, _)| m).collect();
        let monoms = if gens == self.gens {
            monoms.into_iter().cloned().collect()
        } else {
            dict_reorder(&monoms, gens, &self.gens)
        };
        let coeff = |c: &El| match *dom == self.dom {
            true => c.clone(),
            false => self.dom.convert_from(c, dom),
        };
        monoms
            .into_iter()
            .zip(terms.iter())
            .map(|(m, (_, c))| (m, coeff(c)))
            .collect()
    }

    /// `R.from_GlobalPolynomialRing(a, k0)`.
    pub fn from_global(&self, a: &DMP, k0: &OldRing) -> OldEl {
        if self.gens == k0.gens {
            let rep = match self.dom == k0.dom {
                true => a.rep.clone(),
                false => a.convert(&self.dom).rep,
            };
            return self.from_rep(rep);
        }
        self.from_terms(&self.reorder(&a.to_dict(false), &k0.gens, &k0.dom))
    }

    /// `R.from_FractionField(a, k0)` for an old field or local ring `k0`.
    pub fn from_fraction(&self, a: &Dmf, k0: &OldRing) -> Option<OldEl> {
        match self.class {
            Class::Global => (a.denom().is_one()).then(|| self.from_global(&a.numer(), k0)),
            Class::Local => {
                let field = self.get_field();
                let Some(OldEl::Dmf(f)) = field.from_fraction(a, k0) else {
                    no_attribute("NoneType", "num")
                };
                Some(self.fraction(f.num, Some(f.den)))
            }
            Class::Frac => {
                let (p, q) = (a.numer(), a.denom());
                if self.gens == k0.gens {
                    if self.dom == k0.dom {
                        return Some(OldEl::Dmf(a.clone()));
                    }
                    let (p, q) = (p.convert(&self.dom), q.convert(&self.dom));
                    return Some(self.fraction(p.rep, Some(q.rep)));
                }
                if !k0.gens.iter().all(|g| self.gens.contains(g)) {
                    return None;
                }
                let part = |p: &DMP| {
                    let terms = self.reorder(&p.to_dict(false), &k0.gens, &k0.dom);
                    dmp_from_dict(&terms, self.lev(), &self.dom)
                };
                Some(self.fraction(part(&p), Some(part(&q))))
            }
        }
    }

    /// `R.convert(a, k0)` for an element of the old ring `k0`.
    pub fn convert_from(&self, a: &OldEl, k0: &OldRing) -> OldEl {
        let r = match (a, k0.class) {
            (OldEl::Dmp(p), Class::Global) => Some(self.from_global(p, k0)),
            (OldEl::Dmf(_), Class::Global) => not_ported("a DMF for an element of DMP's ring"),
            (OldEl::Dmf(f), _) => self.from_fraction(f, k0),
            (OldEl::Dmp(_), _) => no_attribute("DMP_Python", "denom"),
        };
        r.unwrap_or_else(|| self.coercion_failed(&k0.name()))
    }

    pub fn coercion_failed(&self, from: &str) -> ! {
        raise(
            ErrorKind::CoercionFailed,
            format!("Cannot convert from {from} to {}", self.name()),
        )
    }

    /// `R.set_domain(dom)`.
    pub fn set_domain(&self, dom: &Dom) -> OldRing {
        OldRing {
            dom: dom.clone(),
            ..self.clone()
        }
    }

    /// `R.get_field()`.
    pub fn get_field(&self) -> OldRing {
        match self.class {
            Class::Frac => self.clone(),
            _ => OldRing::frac_field(&self.dom, &self.gens),
        }
    }

    /// `R.exquo(a, b)`.
    pub fn exquo(&self, a: &OldEl, b: &OldEl) -> OldEl {
        let fail = || -> ! {
            raise(
                ErrorKind::ExactQuotientFailed,
                format!("{b:?} does not divide {a:?} in {}", self.name()),
            )
        };
        match (self.class, a, b) {
            (Class::Global, OldEl::Dmp(a), OldEl::Dmp(b)) => {
                if !a.rem(b).is_zero() {
                    fail();
                }
                OldEl::Dmp(a.quo(b))
            }
            (Class::Local, ..) => {
                let OldEl::Dmf(r) = a.arith('/', b) else {
                    no_attribute("DMP_Python", "num")
                };
                let made = || self.fraction(r.num.clone(), Some(r.den.clone()));
                catch_any(&[ErrorKind::CoercionFailed], made).unwrap_or_else(|_| fail())
            }
            (Class::Frac, ..) => a.arith('/', b),
            _ => not_ported("exquo of elements of another ring"),
        }
    }

    /// `R.revert(a)`.
    pub fn revert(&self, a: &OldEl) -> OldEl {
        let not_reversible = || -> ! {
            raise(
                ErrorKind::NotReversible,
                format!("{a:?} is not a unit in {}", self.name()),
            )
        };
        match (self.class, a) {
            (Class::Frac, _) if a.is_zero() => not_reversible(),
            (Class::Frac, OldEl::Dmf(f)) => {
                // 1/a: a.invert()*1, where 1 is no list
                let _ = f;
                raise(
                    ErrorKind::TypeError,
                    "unsupported operand type(s) for /: 'int' and 'DMF'",
                )
            }
            _ => {
                let kinds = [ErrorKind::ExactQuotientFailed, ErrorKind::ZeroDivisionError];
                catch_any(&kinds, || self.exquo(&self.one(), a))
                    .unwrap_or_else(|_| not_reversible())
            }
        }
    }

    /// `R.is_unit(a)`.
    pub fn is_unit(&self, a: &OldEl) -> bool {
        match self.class {
            Class::Frac => !a.is_zero(),
            _ => catch_any(&[ErrorKind::NotReversible], || self.revert(a)).is_ok(),
        }
    }

    /// `R._vector_to_sdm(v, order)`.
    pub fn vector_to_sdm(&self, v: &[OldEl], order: &Order) -> Sdm {
        let polys: Vec<DMP> = match self.class {
            Class::Global => v.iter().map(|p| p.dmp().clone()).collect(),
            Class::Local => {
                let part = |x: &OldEl| match x {
                    OldEl::Dmf(f) => (f.numer(), f.denom()),
                    OldEl::Dmp(_) => no_attribute("DMP_Python", "denom"),
                };
                let v: Vec<(DMP, DMP)> = v.iter().map(part).collect();
                let one = DMP::one(self.lev(), &self.dom);
                let u = v.iter().fold(one, |u, x| u.mul(&x.1));
                v.iter().map(|(p, q)| p.mul(&u).exquo(q)).collect()
            }
            Class::Frac => no_attribute("FractionField", "_vector_to_sdm"),
        };
        let mut d = vec![];
        for (i, p) in polys.iter().enumerate() {
            for (m, c) in p.to_dict(false).iter() {
                let mut key = vec![i as i64];
                key.extend(m);
                d.push((key, c.clone()));
            }
        }
        sdm_from_dict(d, order)
    }

    /// `R._sdm_to_vector(s, n)`.
    pub fn sdm_to_vector(&self, s: &[(Monom, El)], n: usize) -> Vec<OldEl> {
        let mut dicts = vec![Terms::new(); n];
        for (m, c) in s {
            match dicts.get_mut(m[0] as usize) {
                Some(d) => d.insert(m[1..].to_vec(), c.clone()),
                None => raise(ErrorKind::IndexError, "list index out of range"),
            };
        }
        dicts.iter().map(|d| self.from_terms(d)).collect()
    }
}
