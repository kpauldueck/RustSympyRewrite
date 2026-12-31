//! `sympy.polys.polytools.Poly` and `PurePoly`.
//!
//! A [`Poly`] is a [`DMP`] with its generators. Inside expressions it is a
//! node of its own ([`Poly::expr`] and [`Poly::of`] go between the two),
//! whose `args` are `(as_expr(), *gens)`.

use std::borrow::Cow;
use std::sync::Arc;

use rsympy_num::Int;
use rsympy_poly::densebasic::Terms;
use rsympy_poly::{Dom, El, Monom, Order};

use crate::error::{ErrorKind, SympyError, catch_any, not_ported, raise, reraise};
use crate::expr::{Data, Expr, PolyNode};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

use super::constructor::construct_domain;
use super::dmp::{DMP, Value};
use super::domains::{self, convert_expr, from_sympy, name, to_sympy};
use super::options::Options;
use super::polyutils::{
    Rep, dict_from_expr, dict_reorder, expr_from_dict, polynomial_error, sort_gens, unify_gens,
};

/// `Poly.new(rep, *gens)`; `pure` for a `PurePoly`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Poly {
    pub rep: DMP,
    pub gens: Vec<Expr>,
    pub pure: bool,
}

/// A polynomial, or an expression where no generator is left.
#[derive(Clone, Debug, PartialEq)]
pub enum PolyOr {
    Poly(Poly),
    Expr(Expr),
}

impl PolyOr {
    pub fn as_expr(&self) -> Expr {
        match self {
            PolyOr::Poly(p) => p.as_expr(),
            PolyOr::Expr(e) => e.clone(),
        }
    }

    /// The object as a node.
    pub fn node(&self) -> Expr {
        match self {
            PolyOr::Poly(p) => p.expr(),
            PolyOr::Expr(e) => e.clone(),
        }
    }
}

/// Factors and their multiplicities.
pub type PolyFactors = Vec<(Poly, i64)>;

fn is_ring_only(d: &Dom) -> bool {
    !d.is_field()
}

/// Two polynomials over one domain in the same generators.
pub struct Unified<'a> {
    pub dom: Dom,
    pub f: Cow<'a, DMP>,
    pub g: Cow<'a, DMP>,
    pub gens: Vec<Expr>,
    pure: bool,
}

impl Unified<'_> {
    pub fn per(&self, rep: DMP) -> Poly {
        Poly {
            rep,
            gens: self.gens.clone(),
            pure: self.pure,
        }
    }

    /// `per(value, remove=0)`.
    fn per_value(&self, v: Value) -> PolyOr {
        match v {
            Value::Ground(c) => PolyOr::Expr(to_sympy(&self.f.dom, &c)),
            Value::Poly(p) => PolyOr::Poly(Poly {
                rep: p,
                gens: self.gens[1..].to_vec(),
                pure: self.pure,
            }),
        }
    }

    /// Both over the field of fractions, if `auto` asks for it; whether
    /// the result goes back to the ring.
    fn use_field(&mut self, auto: bool) -> bool {
        let up = auto && is_ring_only(&self.dom);
        if up {
            self.f = Cow::Owned(self.f.to_field());
            self.g = Cow::Owned(self.g.to_field());
        }
        up
    }
}

/// `try: Q = q.to_ring() ... except CoercionFailed: pass`.
fn retract(v: Vec<DMP>, back: bool) -> Vec<DMP> {
    if !back {
        return v;
    }
    match catch_any(&[ErrorKind::CoercionFailed], || {
        v.iter().map(DMP::to_ring).collect()
    }) {
        Ok(w) => w,
        Err(_) => v,
    }
}

fn exact_quotient_failed(f: &Poly, g: &Poly) -> ! {
    raise(
        ErrorKind::ExactQuotientFailed,
        format!("{} does not divide {}", g.as_expr(), f.as_expr()),
    )
}

/// `Poly._from_domain_element(rep, opt)`: a constant.
impl Poly {
    pub fn new(rep: DMP, gens: Vec<Expr>) -> Poly {
        if rep.lev + 1 != gens.len() {
            polynomial_error("invalid arguments");
        }
        Poly {
            rep,
            gens,
            pure: false,
        }
    }

    /// The object as a `Basic` node.
    pub fn expr(&self) -> Expr {
        self.clone().into_expr()
    }

    /// [`Poly::expr`] without a copy of the terms.
    pub fn into_expr(self) -> Expr {
        let cls = if self.pure { C::PurePoly } else { C::Poly };
        Expr::make(cls, Data::Poly(Arc::new(PolyNode::new(self))), vec![])
    }

    /// The polynomial a node is.
    pub fn of(e: &Expr) -> Option<&Poly> {
        match &e.0.data {
            Data::Poly(p) => Some(&p.poly),
            _ => None,
        }
    }

    pub fn per(&self, rep: DMP) -> Poly {
        Poly {
            rep,
            gens: self.gens.clone(),
            pure: self.pure,
        }
    }

    pub(crate) fn per_gens(&self, rep: DMP, gens: Vec<Expr>) -> Poly {
        if rep.lev + 1 != gens.len() {
            polynomial_error("invalid arguments");
        }
        Poly {
            rep,
            gens,
            pure: self.pure,
        }
    }

    /// `f.per(value, remove=j)`.
    fn per_value(&self, v: Value, j: usize) -> PolyOr {
        match v {
            Value::Ground(c) => PolyOr::Expr(to_sympy(self.dom(), &c)),
            Value::Poly(p) => {
                let mut gens = self.gens.clone();
                gens.remove(j);
                PolyOr::Poly(self.per_gens(p, gens))
            }
        }
    }

    // ----- construction -----

    /// `Poly._from_dict(rep, opt)`, for SymPy coefficients.
    pub fn from_rep(rep: &Rep, opt: &Options) -> Poly {
        if opt.gens.is_empty() {
            raise(
                ErrorKind::GeneratorsNeeded,
                "Cannot initialize from 'dict' without generators",
            );
        }
        let monoms: Vec<Monom> = rep.keys().cloned().collect();
        let (dom, coeffs) = coefficients(rep.iter().map(|(_, c)| c), opt);
        Poly::from_terms(monoms.into_iter().zip(coeffs).collect(), &dom, &opt.gens)
    }

    /// The polynomial with these terms over `dom`.
    pub fn from_terms(terms: Terms, dom: &Dom, gens: &[Expr]) -> Poly {
        Poly::new(DMP::from_dict(&terms, gens.len() - 1, dom), gens.to_vec())
    }

    /// `Poly._from_list(rep, opt)`, for elements of `dom`.
    pub fn from_list(rep: Vec<El>, dom: &Dom, opt: &Options) -> Poly {
        list_gens(opt);
        let rep = rsympy_poly::densebasic::dup_strip(rep);
        Poly::new(DMP::new(rep, dom, 0), opt.gens.clone())
    }

    /// `Poly._from_expr(rep, opt)`.
    pub fn from_expr(e: &Expr, opt: &Options) -> Poly {
        let (rep, opt) = dict_from_expr(e, opt);
        Poly::from_rep(&rep, &opt)
    }

    /// `Poly._from_poly(rep, opt)`.
    pub fn from_poly(rep: &Poly, opt: &Options) -> Poly {
        let mut rep = rep.clone();
        let gens = &opt.gens;
        if !gens.is_empty() && rep.gens != *gens {
            if !same_set(&rep.gens, gens) {
                return Poly::from_expr(&rep.as_expr(), opt);
            }
            rep = rep.reorder(gens);
        }
        if let Some(d) = &opt.domain {
            rep = rep.set_domain(d);
        } else if opt.field == Some(true) {
            rep = rep.to_field();
        }
        rep
    }

    /// `Poly(e, opt=opt)` of a SymPy object.
    pub fn from_basic(e: &Expr, opt: &Options) -> Poly {
        match Poly::of(e) {
            Some(p) => {
                let p = Poly {
                    pure: false,
                    ..p.clone()
                };
                Poly::from_poly(&p, opt)
            }
            None => Poly::from_expr(e, opt),
        }
    }

    /// `Poly(e, *gens)`.
    pub fn with_gens(e: &Expr, gens: &[Expr]) -> Poly {
        Poly::from_basic(e, &Options::with_gens(gens))
    }

    /// `Poly(e, *gens, domain=dom)`.
    pub fn with_domain(e: &Expr, gens: &[Expr], dom: &Dom) -> Poly {
        let opt = Options {
            domain: Some(dom.clone()),
            ..Options::with_gens(gens)
        };
        Poly::from_basic(e, &opt.done())
    }

    // ----- parts -----

    pub fn dom(&self) -> &Dom {
        &self.rep.dom
    }

    pub fn generator(&self) -> &Expr {
        &self.gens[0]
    }

    fn sym(&self, c: &El) -> Expr {
        to_sympy(self.dom(), c)
    }

    pub fn as_expr(&self) -> Expr {
        self.as_expr_in(&self.gens)
    }

    /// `f.as_expr(*gens)`.
    pub fn as_expr_in(&self, gens: &[Expr]) -> Expr {
        let rep = self.rep.to_sympy_dict(false);
        expr_from_dict(rep.iter().map(|(m, c)| (m.clone(), c.clone())), gens)
    }

    /// `f.free_symbols`.
    pub fn free_symbols(&self) -> Vec<Expr> {
        let mut out: Vec<Expr> = Vec::new();
        let mut add = |v: Vec<Expr>| {
            for x in v {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
        };
        if !self.pure {
            let monoms = self.monoms(None);
            for (i, g) in self.gens.iter().enumerate() {
                if monoms.iter().any(|m| m[i] != 0) {
                    add(g.free_symbols());
                }
            }
        }
        add(self.free_symbols_in_domain());
        out
    }

    pub fn free_symbols_in_domain(&self) -> Vec<Expr> {
        let d = self.dom();
        let all = if d.is_composite() {
            domains::symbols(d)
        } else if d.is_ex() {
            self.coeffs(None)
        } else {
            vec![]
        };
        let mut out: Vec<Expr> = Vec::new();
        for x in all.iter().flat_map(Expr::free_symbols) {
            if !out.contains(&x) {
                out.push(x);
            }
        }
        out
    }

    pub fn is_univariate(&self) -> bool {
        self.gens.len() == 1
    }

    pub fn coeffs(&self, order: Option<&Order>) -> Vec<Expr> {
        self.rep.coeffs(order).iter().map(|c| self.sym(c)).collect()
    }

    pub fn monoms(&self, order: Option<&Order>) -> Vec<Monom> {
        self.rep.monoms(order)
    }

    pub fn terms(&self, order: Option<&Order>) -> Vec<(Monom, Expr)> {
        self.rep.terms_with(order, |c| self.sym(c))
    }

    pub fn all_terms(&self) -> Vec<(Monom, Expr)> {
        let terms = self.rep.all_terms().into_iter();
        terms.map(|(m, c)| (m, self.sym(&c))).collect()
    }

    pub fn all_coeffs(&self) -> Vec<Expr> {
        self.all_terms().into_iter().map(|(_, c)| c).collect()
    }

    pub fn lc(&self) -> Expr {
        self.sym(&self.rep.lc())
    }

    pub fn tc(&self) -> Expr {
        self.sym(&self.rep.tc())
    }

    pub fn nth(&self, n: &[i64]) -> Expr {
        if n.len() != self.gens.len() {
            raise(
                ErrorKind::ValueError,
                "exponent of each generator must be specified",
            );
        }
        self.sym(&self.rep.nth(n))
    }

    /// `f._gen_to_level(gen)` for a generator.
    pub fn level_of(&self, g: &Expr) -> usize {
        self.gens
            .iter()
            .position(|h| h == g)
            .unwrap_or_else(|| polynomial_error(format!("a valid generator expected, got {g}")))
    }

    /// `f._gen_to_level(gen)` for a Python int.
    pub fn level(&self, i: i64) -> usize {
        let n = self.gens.len() as i64;
        if !(-n..n).contains(&i) {
            polynomial_error(format!("-{n} <= gen < {n} expected, got {i}"));
        }
        i.rem_euclid(n) as usize
    }

    /// `f.degree(j)`: `None` for `-oo`.
    pub fn degree(&self, j: usize) -> Option<i64> {
        let d = self.rep.degree(j as i64);
        (d >= 0).then_some(d)
    }

    // ----- changing the domain and the generators -----

    pub fn set_domain(&self, d: &Dom) -> Poly {
        let opt = Options {
            domain: Some(d.clone()),
            ..Options::with_gens(&self.gens)
        };
        self.per(self.rep.convert(opt.done().dom()))
    }

    pub fn to_field(&self) -> Poly {
        self.per(self.rep.to_field())
    }

    pub fn to_ring(&self) -> Poly {
        self.per(self.rep.to_ring())
    }

    pub fn to_exact(&self) -> Poly {
        self.per(self.rep.to_exact())
    }

    /// `f.retract(field)`.
    pub fn retract(&self, field: Option<bool>) -> Poly {
        let opt = Options {
            field,
            composite: self.dom().is_composite().then_some(true),
            ..Options::default()
        };
        let rep = self.rep.to_sympy_dict(true);
        let coeffs: Vec<Expr> = rep.iter().map(|(_, c)| c.clone()).collect();
        let (dom, v) = construct_domain(&coeffs, &opt);
        let terms = rep.keys().cloned().zip(v).collect();
        self.per(DMP::from_dict(&terms, self.rep.lev, &dom))
    }

    /// `f.reorder(*gens)`.
    pub fn reorder(&self, gens: &[Expr]) -> Poly {
        if !same_set(&self.gens, gens) {
            polynomial_error("generators list can differ only up to order of elements");
        }
        let d = self.rep.to_dict(false);
        let monoms: Vec<&Monom> = d.keys().collect();
        let new = dict_reorder(&monoms, &self.gens, gens);
        let terms: Terms = new
            .into_iter()
            .zip(d.iter().map(|(_, c)| c.clone()))
            .collect();
        self.per_gens(
            DMP::from_dict(&terms, gens.len() - 1, self.dom()),
            gens.to_vec(),
        )
    }

    /// `f.reorder(**args)` without generators.
    pub fn reorder_sorted(&self, opt: &Options) -> Poly {
        self.reorder(&sort_gens(&self.gens, opt))
    }

    /// `f.replace(x, y)`.
    pub fn replace(&self, x: &Expr, y: &Expr) -> Poly {
        if x == y || !self.gens.contains(x) {
            return self.clone();
        }
        if !self.gens.contains(y) {
            let d = self.dom();
            if !d.is_composite() || !domains::symbols(d).contains(y) {
                let mut gens = self.gens.clone();
                gens[self.level_of(x)] = y.clone();
                return self.per_gens(self.rep.clone(), gens);
            }
        }
        polynomial_error(format!("Cannot replace {x} with {y}"))
    }

    pub fn exclude(&self) -> Poly {
        let (j, new) = self.rep.exclude();
        let gens = self.gens.iter().enumerate();
        let gens = gens.filter(|(i, _)| !j.contains(i));
        self.per_gens(new, gens.map(|(_, g)| g.clone()).collect())
    }

    pub fn ltrim(&self, j: usize) -> Poly {
        let mut terms = Terms::new();
        for (m, c) in self.rep.to_dict(false).iter() {
            if m[..j].iter().any(|e| *e != 0) {
                polynomial_error("Cannot left trim");
            }
            terms.insert(m[j..].to_vec(), c.clone());
        }
        let gens = self.gens[j..].to_vec();
        self.per_gens(DMP::from_dict(&terms, gens.len() - 1, self.dom()), gens)
    }

    pub fn has_only_gens(&self, gens: &[Expr]) -> bool {
        let index: Vec<usize> = gens
            .iter()
            .map(|g| {
                self.gens.iter().position(|h| h == g).unwrap_or_else(|| {
                    raise(
                        ErrorKind::GeneratorsError,
                        format!("{g} is not a generator"),
                    )
                })
            })
            .collect();
        self.monoms(None).iter().all(|m| {
            m.iter()
                .enumerate()
                .all(|(i, e)| *e == 0 || index.contains(&i))
        })
    }

    pub fn inject(&self, front: bool) -> Poly {
        let d = self.dom();
        if d.is_numerical() {
            return self.clone();
        }
        if !d.is_poly() {
            raise(
                ErrorKind::DomainError,
                format!("Cannot inject generators over {}", name(d)),
            );
        }
        let (own, sym) = (self.gens.clone(), domains::symbols(d));
        let gens = if front { [sym, own] } else { [own, sym] }.concat();
        self.per_gens(self.rep.inject(front), gens)
    }

    pub fn eject(&self, gens: &[Expr]) -> Poly {
        let d = self.dom();
        if !d.is_numerical() {
            raise(
                ErrorKind::DomainError,
                format!("Cannot eject generators over {}", name(d)),
            );
        }
        let (rest, front) = if self.gens.starts_with(gens) {
            (&self.gens[gens.len()..], true)
        } else if self.gens.ends_with(gens) {
            (&self.gens[..self.gens.len() - gens.len()], false)
        } else {
            raise(
                ErrorKind::NotImplementedError,
                "can only eject front or back generators",
            )
        };
        if rest.is_empty() && !self.rep.is_zero() {
            raise(ErrorKind::IndexError, "tuple index out of range"); // monom[k]
        }
        let dom = d.inject(&domains::wrap_all(gens));
        self.per_gens(self.rep.eject(&dom, front), rest.to_vec())
    }

    // ----- two polynomials -----

    /// `f._unify(g)`.
    pub fn unify_rep<'a>(&'a self, g: &'a Poly) -> Unified<'a> {
        let fail = || -> ! {
            raise(
                ErrorKind::UnificationFailed,
                format!("Cannot unify {} with {}", self.as_expr(), g.as_expr()),
            )
        };
        if self.pure {
            if self.gens.len() != g.gens.len() {
                fail();
            }
            let dom = self
                .dom()
                .unify_with_symbols(g.dom(), &domains::wrap_all(&self.gens));
            return Unified {
                f: self.rep.convert_cow(&dom),
                g: g.rep.convert_cow(&dom),
                dom,
                gens: self.gens.clone(),
                pure: true,
            };
        }
        let gens = unify_gens(&self.gens, &g.gens);
        let dom = self
            .dom()
            .unify_with_symbols(g.dom(), &domains::wrap_all(&gens));
        let into = |p: &'a Poly| {
            if p.gens == gens {
                return p.rep.convert_cow(&dom);
            }
            let d = p.rep.to_dict(false);
            let monoms: Vec<&Monom> = d.keys().collect();
            let new = dict_reorder(&monoms, &p.gens, &gens);
            let coeffs = d.iter().map(|(_, c)| {
                if *p.dom() == dom {
                    c.clone()
                } else {
                    dom.convert(c, p.dom())
                }
            });
            Cow::Owned(DMP::from_dict(
                &new.into_iter().zip(coeffs).collect(),
                gens.len() - 1,
                &dom,
            ))
        };
        Unified {
            f: into(self),
            g: into(g),
            dom,
            gens,
            pure: false,
        }
    }

    /// `f._unify(g)` for any expression.
    pub fn unify_expr<'a>(&'a self, g: &'a Expr) -> Unified<'a> {
        if let Some(g) = Poly::of(g) {
            return self.unify_rep(g);
        }
        match catch_any(&[ErrorKind::CoercionFailed], || from_sympy(self.dom(), g)) {
            Ok(c) => Unified {
                dom: self.dom().clone(),
                f: Cow::Borrowed(&self.rep),
                g: Cow::Owned(self.rep.ground_new(c)),
                gens: self.gens.clone(),
                pure: self.pure,
            },
            Err(_) => raise(
                ErrorKind::UnificationFailed,
                format!("Cannot unify {} with {g}", self.as_expr()),
            ),
        }
    }

    /// `f.unify(g)`.
    pub fn unify(&self, g: &Poly) -> (Poly, Poly) {
        let u = self.unify_rep(g);
        (
            u.per(u.f.clone().into_owned()),
            u.per(u.g.clone().into_owned()),
        )
    }

    fn with(&self, g: &Poly, op: fn(&DMP, &DMP) -> DMP) -> Poly {
        let u = self.unify_rep(g);
        u.per(op(&u.f, &u.g))
    }

    pub fn add(&self, g: &Poly) -> Poly {
        self.with(g, DMP::add)
    }

    pub fn sub(&self, g: &Poly) -> Poly {
        self.with(g, DMP::sub)
    }

    pub fn mul(&self, g: &Poly) -> Poly {
        self.with(g, DMP::mul)
    }

    pub fn prem(&self, g: &Poly) -> Poly {
        self.with(g, DMP::prem)
    }

    pub fn pquo(&self, g: &Poly) -> Poly {
        self.with(g, DMP::pquo)
    }

    pub fn gcd(&self, g: &Poly) -> Poly {
        self.with(g, DMP::gcd)
    }

    pub fn lcm(&self, g: &Poly) -> Poly {
        self.with(g, DMP::lcm)
    }

    pub fn compose(&self, g: &Poly) -> Poly {
        self.with(g, DMP::compose)
    }

    pub fn pexquo(&self, g: &Poly) -> Poly {
        let u = self.unify_rep(g);
        match catch_any(&[ErrorKind::ExactQuotientFailed], || u.f.pexquo(&u.g)) {
            Ok(q) => u.per(q),
            Err(_) => exact_quotient_failed(self, g),
        }
    }

    pub fn pdiv(&self, g: &Poly) -> (Poly, Poly) {
        let u = self.unify_rep(g);
        let (q, r) = u.f.pdiv(&u.g);
        (u.per(q), u.per(r))
    }

    pub fn mul_ground(&self, c: &El) -> Poly {
        self.per(self.rep.mul_ground(c))
    }

    /// `f.mul_ground(coeff)` for a SymPy coefficient.
    pub fn mul_ground_expr(&self, c: &Expr) -> Poly {
        self.mul_ground(&convert_expr(self.dom(), c))
    }

    pub fn neg(&self) -> Poly {
        self.per(self.rep.neg())
    }

    pub fn abs(&self) -> Poly {
        self.per(self.rep.abs())
    }

    pub fn pow(&self, n: i64) -> Poly {
        self.per(self.rep.pow(n))
    }

    pub fn div(&self, g: &Poly, auto: bool) -> (Poly, Poly) {
        let mut u = self.unify_rep(g);
        let back = u.use_field(auto);
        let (q, r) = u.f.div(&u.g);
        let mut v = retract(vec![q, r], back).into_iter();
        let mut next = || u.per(v.next().expect("two"));
        (next(), next())
    }

    pub fn rem(&self, g: &Poly, auto: bool) -> Poly {
        let mut u = self.unify_rep(g);
        let back = u.use_field(auto);
        let r = u.f.rem(&u.g);
        u.per(retract(vec![r], back).remove(0))
    }

    pub fn quo(&self, g: &Poly, auto: bool) -> Poly {
        let mut u = self.unify_rep(g);
        let back = u.use_field(auto);
        let q = u.f.quo(&u.g);
        u.per(retract(vec![q], back).remove(0))
    }

    pub fn exquo(&self, g: &Poly, auto: bool) -> Poly {
        let mut u = self.unify_rep(g);
        let back = u.use_field(auto);
        match catch_any(&[ErrorKind::ExactQuotientFailed], || u.f.exquo(&u.g)) {
            Ok(q) => u.per(retract(vec![q], back).remove(0)),
            Err(_) => exact_quotient_failed(self, g),
        }
    }

    pub fn half_gcdex(&self, g: &Poly, auto: bool) -> (Poly, Poly) {
        let mut u = self.unify_rep(g);
        u.use_field(auto);
        let (a, h) = u.f.half_gcdex(&u.g);
        (u.per(a), u.per(h))
    }

    pub fn gcdex(&self, g: &Poly, auto: bool) -> (Poly, Poly, Poly) {
        let mut u = self.unify_rep(g);
        u.use_field(auto);
        let (a, b, h) = u.f.gcdex(&u.g);
        (u.per(a), u.per(b), u.per(h))
    }

    pub fn invert(&self, g: &Poly, auto: bool) -> Poly {
        let mut u = self.unify_rep(g);
        u.use_field(auto);
        u.per(u.f.invert(&u.g))
    }

    pub fn subresultants(&self, g: &Poly) -> Vec<Poly> {
        let u = self.unify_rep(g);
        let v = u.f.subresultants(&u.g);
        v.into_iter().map(|r| u.per(r)).collect()
    }

    pub fn resultant(&self, g: &Poly) -> PolyOr {
        let u = self.unify_rep(g);
        u.per_value(u.f.resultant(&u.g))
    }

    pub fn resultant_prs(&self, g: &Poly) -> (PolyOr, Vec<Poly>) {
        let u = self.unify_rep(g);
        let (r, prs) = u.f.resultant_prs(&u.g);
        (u.per_value(r), prs.into_iter().map(|r| u.per(r)).collect())
    }

    pub fn discriminant(&self) -> PolyOr {
        self.per_value(self.rep.discriminant(), 0)
    }

    pub fn cofactors(&self, g: &Poly) -> (Poly, Poly, Poly) {
        let u = self.unify_rep(g);
        let (h, a, b) = u.f.cofactors(&u.g);
        (u.per(h), u.per(a), u.per(b))
    }

    /// `f.cancel(g)`.
    pub fn cancel(&self, g: &Poly) -> (Expr, Poly, Poly) {
        let u = self.unify_rep(g);
        let (cp, cq, p, q) = u.f.cancel(&u.g);
        let dom = if u.dom.has_assoc_ring() {
            u.dom.get_ring()
        } else {
            u.dom.clone()
        };
        let c = ops::div(&to_sympy(&dom, &cp), &to_sympy(&dom, &cq));
        (c, u.per(p), u.per(q))
    }

    /// `f.cancel(g, include=True)`.
    pub fn cancel_include(&self, g: &Poly) -> (Poly, Poly) {
        let u = self.unify_rep(g);
        let (p, q) = u.f.cancel_include(&u.g);
        (u.per(p), u.per(q))
    }

    /// `f.transform(p, q)`.
    pub fn transform(&self, p: &Poly, q: &Poly) -> Poly {
        let (p, q) = p.unify(q);
        let (f, p) = self.unify(&p);
        let (f, q) = f.unify(&q);
        f.per(f.rep.transform(&p.rep, &q.rep))
    }

    // ----- one polynomial -----

    pub fn clear_denoms(&self, convert: bool) -> (Expr, Poly) {
        let d = self.dom();
        if !d.is_field() {
            return (s::one(), self.clone());
        }
        let ring = if d.has_assoc_ring() {
            d.get_ring()
        } else {
            d.clone()
        };
        let (c, f) = self.rep.clear_denoms();
        let (c, f) = (to_sympy(&ring, &c), self.per(f));
        // (`dom` is the ring by now, which has an associated ring)
        if !convert || !ring.has_assoc_ring() {
            (c, f)
        } else {
            (c, f.to_ring())
        }
    }

    /// `f.rat_clear_denoms(g)`.
    pub fn rat_clear_denoms(&self, g: &Poly) -> (Poly, Poly) {
        let u = self.unify_rep(g);
        let (f, g) = (
            u.per(u.f.clone().into_owned()),
            u.per(u.g.clone().into_owned()),
        );
        if !(u.dom.is_field() && u.dom.has_assoc_ring()) {
            return (f, g);
        }
        let (a, f) = f.clear_denoms(true);
        let (b, g) = g.clear_denoms(true);
        (f.mul_ground_expr(&b), g.mul_ground_expr(&a))
    }

    /// The polynomial over a field, if `auto` and its domain is a ring.
    fn auto_field(&self, auto: bool) -> Poly {
        // (every Domain of a field is a Ring too: is_Ring stays true)
        if auto { self.to_field() } else { self.clone() }
    }

    pub fn integrate(&self, specs: &[(usize, i64)], auto: bool) -> Poly {
        let f = self.auto_field(auto);
        let specs = if specs.is_empty() { &[(0, 1)] } else { specs };
        let rep = specs
            .iter()
            .fold(f.rep.clone(), |rep, (j, m)| rep.integrate(*m, *j));
        f.per(rep)
    }

    pub fn diff(&self, specs: &[(usize, i64)]) -> Poly {
        let specs = if specs.is_empty() { &[(0, 1)] } else { specs };
        let rep = specs
            .iter()
            .fold(self.rep.clone(), |rep, (j, m)| rep.diff(*m, *j));
        self.per(rep)
    }

    /// `f.eval(gens[j], a)`: `convert(domain)` gives `a` as an element of a
    /// domain, `a` is the SymPy form of it.
    pub fn eval_with(
        &self,
        j: usize,
        convert: &dyn Fn(&Dom) -> El,
        a: &dyn Fn() -> Expr,
        auto: bool,
    ) -> PolyOr {
        let f = self;
        let run = |f: &Poly, a: &El| f.per_value(f.rep.eval(a, j), j);
        match catch_any(&[ErrorKind::CoercionFailed], || run(f, &convert(f.dom()))) {
            Ok(r) => r,
            Err(_) if !auto => raise(
                ErrorKind::DomainError,
                format!("Cannot evaluate at {} in {}", a(), name(f.dom())),
            ),
            Err(_) => {
                let (d, v) = construct_domain(&[a()], &Options::default());
                let new = f.dom().unify_with_symbols(&d, &domains::wrap_all(&f.gens));
                let f = f.set_domain(&new);
                let a = new.convert(&v[0], &d);
                run(&f, &a)
            }
        }
    }

    /// `f.eval(gens[j], a)`.
    pub fn eval(&self, j: usize, a: &Expr) -> PolyOr {
        self.eval_with(j, &|d| convert_expr(d, a), &|| a.clone(), true)
    }

    pub fn terms_gcd(&self) -> (Monom, Poly) {
        let (j, f) = self.rep.terms_gcd();
        (j, self.per(f))
    }

    /// `f.one`.
    pub fn one(&self) -> Poly {
        self.per(DMP::one(self.rep.lev, self.dom()))
    }

    /// `f.ground_roots()`: the roots of the linear factors.
    pub fn ground_roots(&self) -> PyDict<Expr, i64> {
        if self.gens.len() != 1 {
            raise(
                ErrorKind::MultivariatePolynomialError,
                "Cannot compute ground roots of a multivariate polynomial",
            );
        }
        let mut roots = PyDict::new();
        for (f, k) in self.factor_list().1 {
            if f.rep.is_of_degree(1) {
                let [a, b] = &f.all_coeffs()[..] else {
                    raise(ErrorKind::ValueError, "not enough values to unpack");
                };
                roots.insert(-b / a, k);
            }
        }
        roots
    }

    /// `f.shift(a)`: `f(x + a)`.
    pub fn shift(&self, a: &Expr) -> Poly {
        self.per(self.rep.shift(&convert_expr(self.dom(), a)))
    }

    pub fn monic(&self, auto: bool) -> Poly {
        let f = self.auto_field(auto);
        f.per(f.rep.monic())
    }

    pub fn content(&self) -> Expr {
        self.sym(&self.rep.content())
    }

    pub fn primitive(&self) -> (Expr, Poly) {
        let (c, f) = self.rep.primitive();
        (self.sym(&c), self.per(f))
    }

    pub fn decompose(&self) -> Vec<Poly> {
        let v = self.rep.decompose().into_iter();
        v.map(|g| self.per(g)).collect()
    }

    fn factors(&self, v: super::dmp::Factors) -> PolyFactors {
        v.into_iter().map(|(g, k)| (self.per(g), k)).collect()
    }

    pub fn gff_list(&self) -> PolyFactors {
        self.factors(self.rep.gff_list())
    }

    pub fn sqf_norm(&self) -> (Vec<i64>, Poly, Poly) {
        let (v, g, r) = self.rep.sqf_norm();
        (v, self.per(g), self.per(r))
    }

    /// `make_monic_over_integers_by_scaling_roots()`: the polynomial and the
    /// factor.
    pub fn make_monic_over_integers_by_scaling_roots(&self) -> (Poly, Expr) {
        if self.gens.len() != 1 || !(self.dom().is_zz() || self.dom().is_qq()) {
            raise(
                ErrorKind::ValueError,
                "Polynomial must be univariate over ZZ or QQ.",
            );
        }
        if self.rep.is_monic() && self.dom().is_zz() {
            return (self.clone(), s::one());
        }
        let fm = self.monic(true);
        let (c, _) = fm.clear_denoms(false);
        let gen_poly = Poly::with_gens(&fm.gens[0], &[]);
        let u = gen_poly.unify_expr(&c);
        let t = fm.transform(
            &u.per(u.f.clone().into_owned()),
            &u.per(u.g.clone().into_owned()),
        );
        (t.to_ring(), c)
    }

    pub fn sqf_part(&self) -> Poly {
        self.per(self.rep.sqf_part())
    }

    pub fn sqf_list(&self, all: bool) -> (Expr, PolyFactors) {
        let (c, v) = self.rep.sqf_list(all);
        (self.sym(&c), self.factors(v))
    }

    pub fn sqf_list_include(&self, all: bool) -> PolyFactors {
        self.factors(self.rep.sqf_list_include(all))
    }

    pub fn factor_list(&self) -> (Expr, PolyFactors) {
        match catch_any(&[ErrorKind::DomainError], || self.rep.factor_list()) {
            Ok((c, v)) => (self.sym(&c), self.factors(v)),
            Err(_) if self.degree(0) == Some(0) => (self.as_expr(), vec![]),
            Err(_) => (s::one(), vec![(self.clone(), 1)]),
        }
    }

    pub fn factor_list_include(&self) -> PolyFactors {
        match catch_any(&[ErrorKind::DomainError], || self.rep.factor_list_include()) {
            Ok(v) => self.factors(v),
            Err(_) => vec![(self.clone(), 1)],
        }
    }

    /// `f.as_expr()/g.as_expr()`.
    pub fn truediv(&self, g: &Poly) -> Expr {
        ops::div(&self.as_expr(), &g.as_expr())
    }

    /// `Poly.__eq__(f, g)`.
    pub fn py_eq(&self, g: &Expr) -> bool {
        let made;
        let g = match Poly::of(g) {
            Some(g) => g,
            None => {
                match catch_any(
                    &[
                        ErrorKind::PolynomialError,
                        ErrorKind::DomainError,
                        ErrorKind::CoercionFailed,
                    ],
                    || Poly::with_domain(g, &self.gens, self.dom()),
                ) {
                    Ok(p) => {
                        made = Poly {
                            pure: self.pure,
                            ..p
                        };
                        &made
                    }
                    Err(_) => return false,
                }
            }
        };
        if !self.pure {
            return self.gens == g.gens && self.rep == g.rep;
        }
        if self.gens.len() != g.gens.len() {
            return false;
        }
        if self.dom() == g.dom() {
            return self.rep == g.rep;
        }
        match catch_any(&[ErrorKind::UnificationFailed], || {
            self.dom()
                .unify_with_symbols(g.dom(), &domains::wrap_all(&self.gens))
        }) {
            Ok(d) => self.rep.convert(&d) == g.rep.convert(&d),
            Err(_) => false,
        }
    }
}

/// `set(a) == set(b)`.
fn same_set(a: &[Expr], b: &[Expr]) -> bool {
    a.iter().all(|x| b.contains(x)) && b.iter().all(|x| a.contains(x))
}

/// The coefficients in `opt.domain`, or in the domain they need.
pub fn coefficients<'a>(coeffs: impl Iterator<Item = &'a Expr>, opt: &Options) -> (Dom, Vec<El>) {
    match &opt.domain {
        Some(d) => (d.clone(), coeffs.map(|c| convert_expr(d, c)).collect()),
        None => construct_domain(&coeffs.cloned().collect::<Vec<_>>(), opt),
    }
}

/// The check of the generators in `Poly._from_list`.
pub fn list_gens(opt: &Options) {
    match opt.gens.len() {
        0 => raise(
            ErrorKind::GeneratorsNeeded,
            "Cannot initialize from 'list' without generators",
        ),
        1 => {}
        _ => raise(
            ErrorKind::MultivariatePolynomialError,
            "'list' representation not supported",
        ),
    }
}

/// `f.<op>(g)` behind `_polifyit`: `op` is one of `+ - * // %`, and
/// `reflected` for `__radd__` and the like.
pub fn binary(op: char, f: &Poly, g: &Expr, reflected: bool) -> Expr {
    let Some(g) = polify(op, f, g) else {
        // the method of f.as_expr()
        crate::ctx::warn_deprecated();
        let e = &f.as_expr();
        let (a, b) = if reflected { (g, e) } else { (e, g) };
        if op == '/' && reflected && e.is_Integer() {
            not_number(g); // Integer(other)
        }
        return match op {
            '+' => ops::add(a, b),
            '-' => ops::sub(a, b),
            '*' => ops::mul(a, b),
            '/' => ops::floordiv(a, b),
            _ => ops::rem(a, b),
        };
    };
    let (a, b): (&Poly, &Poly) = if reflected { (&g, f) } else { (f, &g) };
    match op {
        '+' => a.add(b),
        '-' => a.sub(b),
        '*' => a.mul(b),
        '/' => a.quo(b, true),
        '%' => a.rem(b, true),
        _ => unreachable!("one of the operators above"),
    }
    .into_expr()
}

fn not_number(g: &Expr) -> ! {
    raise(ErrorKind::TypeError, format!("argument {g} is no number"))
}

/// `divmod(f, g)` and, `reflected`, `divmod(g, f)`.
pub fn divmod(f: &Poly, g: &Expr, reflected: bool) -> (Expr, Expr) {
    let Some(g) = polify('/', f, g) else {
        if f.as_expr().is_Number() {
            not_number(g); // Number(other)
        }
        return (binary('/', f, g, reflected), binary('%', f, g, reflected));
    };
    let (q, r) = if reflected {
        g.div(f, true)
    } else {
        f.div(&g, true)
    };
    (q.into_expr(), r.into_expr())
}

/// `_polifyit`: `g` as a polynomial, `None` where it is none in `f`'s
/// generators.
fn polify<'a>(op: char, f: &Poly, g: &'a Expr) -> Option<Cow<'a, Poly>> {
    let own = |p: Poly| Cow::Owned(Poly { pure: f.pure, ..p });
    Some(match Poly::of(g) {
        Some(g) => Cow::Borrowed(g),
        None if g.is_Integer() => own(Poly::with_domain(g, &f.gens, f.dom())),
        None if g.is_a(Tag::Expr) => catch_any(&[ErrorKind::PolynomialError], || {
            own(Poly::with_gens(g, &f.gens))
        })
        .ok()?,
        None => raise(
            ErrorKind::TypeError,
            format!(
                "unsupported operand type(s) for {op}: 'Poly' and '{}'",
                g.class_name()
            ),
        ),
    })
}

/// `f**n`.
pub fn power(f: &Poly, n: &Int) -> Option<Poly> {
    match n.as_i64() {
        Some(n) if n >= 0 => Some(f.pow(n)),
        None if n.is_positive() => not_ported("such a large power of a Poly"),
        _ => None,
    }
}

/// `f._eval_subs(old, new)`.
pub fn eval_subs(f: &Poly, old: &Expr, new: &Expr) -> Expr {
    if let Some(j) = f.gens.iter().position(|g| g == old) {
        if new.is_a(Tag::Expr) && new.is_number() {
            return f.eval(j, new).node();
        }
        if let Ok(p) = catch_any(&[ErrorKind::PolynomialError], || f.replace(old, new)) {
            return p.expr();
        }
    }
    f.as_expr().subs(old, new)
}

/// `raise ComputationFailed(func, nargs, exc)`.
pub fn computation_failed(func: &str, exc: &SympyError) -> ! {
    if exc.kind != ErrorKind::PolificationFailed {
        reraise(exc.clone());
    }
    raise(
        ErrorKind::ComputationFailed,
        format!("{func}() failed without generators"),
    )
}
