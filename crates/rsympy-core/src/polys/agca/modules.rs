//! `sympy.polys.agca.modules` and `ideals`, and
//! `sympy.polys.domains.quotientring`: finitely generated modules over the
//! old polynomial rings and over their quotients.
//!
//! A module knows the module it was made from, and SymPy asks in many places
//! whether an element belongs to this very module (`elem.module is self`),
//! so modules are shared ([`Mod`]).

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;
use rsympy_poly::{Dom, Order};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::Obj;
use crate::polys::DMP;
use crate::polys::distributedmodules::{NormalForm, Sdm, sdm_groebner, sdm_groebner_extended};
use crate::polys::dmf::Dmf;
use crate::polys::domains;
use crate::polys::old_rings::{Class, OldEl, OldRing};

fn coercion_failed() -> ! {
    raise(ErrorKind::CoercionFailed, "")
}

fn not_implemented() -> ! {
    raise(ErrorKind::NotImplementedError, "")
}

fn value_error(what: String) -> ! {
    raise(ErrorKind::ValueError, what)
}

/// `f()`, or `None` if that raises `CoercionFailed`.
pub fn coerced<T>(f: impl FnOnce() -> T) -> Option<T> {
    catch_any(&[ErrorKind::CoercionFailed], f).ok()
}

// ---------------------------------------------------------------------------
// rings

/// The ring of a module.
#[derive(Clone)]
pub enum Ring {
    Old(Rc<OldRing>),
    Quotient(Rc<QuotientRing>),
}

/// An element of a [`Ring`].
#[derive(Clone)]
pub enum RingEl {
    Old(OldEl),
    Quotient(QuotientEl),
}

/// What a ring converts to its elements.
#[derive(Clone)]
pub enum Item {
    El(RingEl),
    Int(i64),
    Obj(Obj),
}

impl From<&RingEl> for Item {
    fn from(a: &RingEl) -> Item {
        Item::El(a.clone())
    }
}

/// `QuotientRing(ring, base_ideal)`.
pub struct QuotientRing {
    pub ring: Rc<OldRing>,
    pub base_ideal: Ideal,
}

/// `QuotientRingElement(ring, data)`.
#[derive(Clone)]
pub struct QuotientEl {
    pub ring: Rc<QuotientRing>,
    pub data: OldEl,
}

fn old(a: &RingEl) -> &OldEl {
    match a {
        RingEl::Old(a) => a,
        RingEl::Quotient(_) => not_ported("an element of a quotient ring in a polynomial ring"),
    }
}

/// `R(a)` for the element `a` of an old ring.
fn as_dtype(r: &OldRing, a: OldEl) -> OldEl {
    match (r.class, &a) {
        (Class::Global, OldEl::Dmp(_)) | (Class::Local | Class::Frac, OldEl::Dmf(_)) => a,
        _ => not_ported("an element of another type for a quotient ring"),
    }
}

impl QuotientRing {
    pub fn new(ring: &Rc<OldRing>, ideal: &Ideal) -> Rc<QuotientRing> {
        if ideal.ring != Ring::Old(ring.clone()) {
            value_error(format!("Ideal must belong to {}, got {ideal}", ring.name()));
        }
        let r = Rc::new(QuotientRing {
            ring: ring.clone(),
            base_ideal: ideal.clone(),
        });
        // self.zero and self.one, which a zero generator of the ideal or its
        // order can make fail
        r.make(ring.zero());
        r.make(ring.one());
        r
    }
}

impl PartialEq for QuotientRing {
    fn eq(&self, other: &Self) -> bool {
        self.ring == other.ring && self.base_ideal == other.base_ideal
    }
}

impl PartialEq for Ring {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Ring::Old(a), Ring::Old(b)) => Rc::ptr_eq(a, b) || a == b,
            (Ring::Quotient(a), Ring::Quotient(b)) => Rc::ptr_eq(a, b) || a == b,
            _ => false,
        }
    }
}

impl std::fmt::Display for Ring {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Ring::Old(r) => write!(f, "{}", r.name()),
            Ring::Quotient(q) => write!(f, "{}/{}", q.ring.name(), q.base_ideal),
        }
    }
}

impl Ring {
    pub fn old(r: OldRing) -> Ring {
        Ring::Old(Rc::new(r))
    }

    /// The old ring below.
    pub fn base(&self) -> &Rc<OldRing> {
        match self {
            Ring::Old(r) => r,
            Ring::Quotient(q) => &q.ring,
        }
    }

    /// `R(a)` for an element of the base ring: `a` reduced.
    pub fn make(&self, a: OldEl) -> RingEl {
        match self {
            Ring::Old(r) => RingEl::Old(as_dtype(r, a)),
            Ring::Quotient(q) => RingEl::Quotient(q.make(a)),
        }
    }

    /// `R.convert(a)`.
    pub fn convert(&self, a: &Item) -> RingEl {
        match (self, a) {
            (Ring::Old(r), Item::El(RingEl::Old(e))) => {
                if (r.class == Class::Global) != matches!(e, OldEl::Dmp(_)) {
                    coercion_failed();
                }
                RingEl::Old(e.clone())
            }
            (Ring::Quotient(_), Item::El(e @ RingEl::Quotient(_))) => e.clone(),
            (_, Item::El(_)) => coercion_failed(),
            (_, Item::Int(i)) => {
                let r = self.base();
                let c = r
                    .dom
                    .convert_from(&rsympy_poly::El::Int(Int::from(*i)), &Dom::ZZ);
                self.make(r.ground_new(c))
            }
            (_, Item::Obj(o)) => crate::parsing::routes_modules::ring_convert(self, o, None),
        }
    }

    /// `R.convert(a, k0)` for an element of the ring `k0`.
    pub fn convert_from(&self, a: &RingEl, k0: &Ring) -> RingEl {
        match (self, a, k0) {
            (Ring::Old(r), RingEl::Old(a), Ring::Old(k0)) => RingEl::Old(r.convert_from(a, k0)),
            (Ring::Old(_), _, Ring::Quotient(_)) => coercion_failed(),
            (Ring::Quotient(q), RingEl::Old(a), Ring::Old(k0)) => {
                RingEl::Quotient(q.make(q.ring.convert_from(a, k0)))
            }
            (Ring::Quotient(_), _, Ring::Quotient(_)) if self == k0 => a.clone(),
            (Ring::Quotient(_), _, Ring::Quotient(_)) => coercion_failed(),
            _ => not_ported("an element that is not of its ring"),
        }
    }

    pub fn zero(&self) -> RingEl {
        self.make(self.base().zero())
    }

    pub fn one(&self) -> RingEl {
        self.make(self.base().one())
    }

    /// `R.to_sympy(a)`.
    pub fn to_sympy(&self, a: &RingEl) -> Expr {
        match (self, a) {
            (Ring::Old(r), RingEl::Old(a)) => r.to_sympy(a),
            (Ring::Quotient(q), RingEl::Quotient(a)) => q.ring.to_sympy(&a.data),
            _ => not_ported("an element that is not of its ring"),
        }
    }

    pub fn revert(&self, a: &RingEl) -> RingEl {
        match (self, a) {
            (Ring::Old(r), RingEl::Old(a)) => RingEl::Old(r.revert(a)),
            (Ring::Quotient(q), RingEl::Quotient(a)) => RingEl::Quotient(q.revert(a)),
            _ => not_ported("an element that is not of its ring"),
        }
    }

    pub fn is_unit(&self, a: &RingEl) -> bool {
        match (self, a) {
            (Ring::Old(r), RingEl::Old(a)) => r.is_unit(a),
            _ => catch_any(&[ErrorKind::NotReversible], || self.revert(a)).is_ok(),
        }
    }

    /// `R.free_module(rank)`.
    pub fn free_module(&self, rank: usize) -> Mod {
        match self {
            Ring::Old(r) if r.class == Class::Frac => not_implemented(),
            Ring::Old(_) => Module::free_poly(self, rank),
            Ring::Quotient(_) => Module::free_quotient(self, rank),
        }
    }

    /// `R.ideal(*gens)`.
    pub fn ideal(&self, gens: &[Item]) -> Ideal {
        let gens: Vec<Arg> = gens.iter().map(|g| Arg::Items(vec![g.clone()])).collect();
        Ideal {
            ring: self.clone(),
            module: self.free_module(1).submodule(&gens, &Options::default()),
        }
    }

    /// `R.quotient_ring(I)`.
    pub fn quotient_ring(&self, i: &Ideal) -> Rc<QuotientRing> {
        match self {
            Ring::Old(r) => QuotientRing::new(r, i),
            Ring::Quotient(_) => not_ported("a quotient ring of a quotient ring"),
        }
    }
}

impl QuotientRing {
    fn make(self: &Rc<Self>, a: OldEl) -> QuotientEl {
        QuotientEl {
            ring: self.clone(),
            data: self.base_ideal.reduce_element(&as_dtype(&self.ring, a)),
        }
    }

    pub fn is_zero(&self, a: &QuotientEl) -> bool {
        self.base_ideal
            .contains(&Item::El(RingEl::Old(a.data.clone())))
    }

    pub fn revert(self: &Rc<Self>, a: &QuotientEl) -> QuotientEl {
        let base = Ring::Old(self.ring.clone());
        let i = base.ideal(&[Item::El(RingEl::Old(a.data.clone()))]);
        let i = i.union(&self.base_ideal);
        let one = || i.in_terms_of_generators(&Item::Int(1)).swap_remove(0);
        match catch_any(&[ErrorKind::ValueError], one) {
            Ok(e) => self.make(old(&e).clone()),
            Err(_) => raise(
                ErrorKind::NotReversible,
                format!(
                    "{} not a unit in {}",
                    a.name(),
                    Ring::Quotient(self.clone())
                ),
            ),
        }
    }
}

impl QuotientEl {
    /// `str(a)`.
    pub fn name(&self) -> String {
        format!(
            "{} + {}",
            self.ring.ring.to_sympy(&self.data),
            self.ring.base_ideal
        )
    }

    pub fn neg(&self) -> QuotientEl {
        let r = Ring::Old(self.ring.ring.clone());
        let minus = r.convert(&Item::Int(-1));
        self.ring.make(self.data.mul(old(&minus)))
    }

    pub fn add(&self, b: &QuotientEl) -> QuotientEl {
        self.ring.make(self.data.add(&b.data))
    }

    pub fn sub(&self, b: &QuotientEl) -> QuotientEl {
        self.add(&b.neg())
    }

    pub fn mul(&self, b: &QuotientEl) -> QuotientEl {
        self.ring.make(self.data.mul(&b.data))
    }

    pub fn div(&self, b: &QuotientEl) -> QuotientEl {
        self.ring.revert(b).mul(self)
    }

    pub fn pow(&self, n: i64) -> QuotientEl {
        if n < 0 {
            return self.ring.revert(self).pow(-n);
        }
        self.ring.make(self.data.pow(n))
    }
}

impl PartialEq for QuotientEl {
    fn eq(&self, b: &Self) -> bool {
        (Rc::ptr_eq(&self.ring, &b.ring) || self.ring == b.ring) && self.ring.is_zero(&self.sub(b))
    }
}

impl PartialEq for RingEl {
    /// `a == b`.
    fn eq(&self, b: &Self) -> bool {
        match (self, b) {
            (RingEl::Old(a), RingEl::Old(b)) => a.py_eq(b),
            (RingEl::Quotient(a), RingEl::Quotient(b)) => a == b,
            _ => false,
        }
    }
}

impl RingEl {
    fn arith(&self, op: char, b: &RingEl) -> RingEl {
        match (self, b) {
            (RingEl::Old(a), RingEl::Old(b)) => RingEl::Old(a.arith(op, b)),
            (RingEl::Quotient(a), RingEl::Quotient(b)) => RingEl::Quotient(match op {
                '+' => a.add(b),
                '-' => a.sub(b),
                '*' => a.mul(b),
                _ => a.div(b),
            }),
            _ => not_ported("arithmetic with elements of different rings"),
        }
    }

    pub fn neg(&self) -> RingEl {
        match self {
            RingEl::Old(a) => RingEl::Old(a.neg()),
            RingEl::Quotient(a) => RingEl::Quotient(a.neg()),
        }
    }

    /// `1 / a`.
    pub fn one_over(&self) -> RingEl {
        match self {
            RingEl::Old(OldEl::Dmp(p)) => RingEl::Old(OldEl::Dmp(DMP::one(p.lev, &p.dom).exquo(p))),
            RingEl::Old(OldEl::Dmf(f)) if f.is_zero() => {
                raise(ErrorKind::ZeroDivisionError, "fraction denominator")
            }
            RingEl::Old(OldEl::Dmf(_)) => raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for *: 'DMF' and 'int'",
            ),
            RingEl::Quotient(a) => {
                let one = Ring::Quotient(a.ring.clone()).convert(&Item::Int(1));
                RingEl::Quotient(a.ring.revert(a)).arith('*', &one)
            }
        }
    }
}

/// `sstr(f)`.
pub fn dmf_str(f: &Dmf) -> String {
    fn list(k: &Dom, v: &[rsympy_poly::El]) -> String {
        let item = |c: &rsympy_poly::El| match c {
            rsympy_poly::El::List(v) => list(k, v),
            rsympy_poly::El::Ff(n) => match k {
                Dom::FF(f) => format!("{n} mod {}", f.modulus),
                _ => unreachable!("an element of a finite field"),
            },
            c => domains::to_sympy(k, c).to_string(),
        };
        format!("[{}]", v.iter().map(item).collect::<Vec<_>>().join(", "))
    }
    if !matches!(f.dom, Dom::ZZ | Dom::QQ | Dom::FF(_)) {
        not_ported("the str of a DMF over this domain");
    }
    let (p, q) = (list(&f.dom, &f.num), list(&f.dom, &f.den));
    format!("DMF({p}, {q}, {})", domains::name(&f.dom))
}

// ---------------------------------------------------------------------------
// elements

/// An element of a module: `FreeModuleElement` or `QuotientModuleElement`.
#[derive(Clone)]
pub struct Element {
    pub module: Mod,
    pub data: Data,
}

#[derive(Clone)]
pub enum Data {
    Vector(Vec<RingEl>),
    /// The element of the module below.
    Quotient(Box<Element>),
}

/// What a module converts to its elements.
#[derive(Clone)]
pub enum Arg {
    Element(Element),
    Items(Vec<Item>),
    /// `0`.
    Zero,
    /// What is never an element.
    Other,
}

impl From<&Element> for Arg {
    fn from(e: &Element) -> Arg {
        Arg::Element(e.clone())
    }
}

fn vector(v: &[RingEl]) -> Arg {
    Arg::Items(v.iter().map(Item::from).collect())
}

fn args(v: &[Element]) -> Vec<Arg> {
    v.iter().map(Arg::from).collect()
}

impl Element {
    fn same_class(&self, e: &Element) -> bool {
        matches!(self.data, Data::Vector(_)) == matches!(e.data, Data::Vector(_))
    }

    /// The data of a `FreeModuleElement`.
    pub fn vector(&self) -> &[RingEl] {
        match &self.data {
            Data::Vector(v) => v,
            Data::Quotient(_) => raise(
                ErrorKind::TypeError,
                "'QuotientModuleElement' object is not iterable",
            ),
        }
    }

    /// The data of a `QuotientModuleElement`.
    pub fn below(&self) -> &Element {
        match &self.data {
            Data::Quotient(e) => e,
            Data::Vector(_) => not_ported("a vector as the element of a quotient module"),
        }
    }

    fn with(&self, data: Data) -> Element {
        Element {
            module: self.module.clone(),
            data,
        }
    }

    /// `om` as an element of this one's module.
    pub fn coerce(&self, om: &Arg) -> Element {
        match om {
            Arg::Element(e) if self.same_class(e) && same(&e.module, &self.module) => e.clone(),
            om => self.module.convert(om),
        }
    }

    /// `f + g`, with `g` of the same module.
    fn plus(&self, g: &Element) -> Element {
        self.with(match (&self.data, &g.data) {
            (Data::Vector(a), Data::Vector(b)) => {
                Data::Vector(a.iter().zip(b).map(|(x, y)| x.arith('+', y)).collect())
            }
            (Data::Quotient(a), Data::Quotient(b)) => {
                Data::Quotient(Box::new(a.add(&(&**b).into())))
            }
            _ => unreachable!("elements of one module"),
        })
    }

    /// `f + om`; raises `CoercionFailed` where SymPy's method gives
    /// `NotImplemented`, as the other operators do.
    pub fn add(&self, om: &Arg) -> Element {
        self.plus(&self.coerce(om))
    }

    pub fn sub(&self, om: &Arg) -> Element {
        self.add(&(&self.coerce(om).neg()).into())
    }

    fn scale(&self, op: char, c: &RingEl) -> Element {
        self.with(match &self.data {
            Data::Vector(v) => Data::Vector(v.iter().map(|x| x.arith(op, c)).collect()),
            Data::Quotient(e) => {
                let c = Item::from(c);
                Data::Quotient(Box::new(if op == '*' { e.mul(&c) } else { e.div(&c) }))
            }
        })
    }

    pub fn neg(&self) -> Element {
        self.scale('*', &self.module.ring.convert(&Item::Int(-1)))
    }

    pub fn mul(&self, c: &Item) -> Element {
        self.scale('*', &self.module.ring.convert(c))
    }

    pub fn div(&self, c: &Item) -> Element {
        self.scale('/', &self.module.ring.convert(c))
    }

    /// `f == om`.
    pub fn py_eq(&self, om: &Arg) -> bool {
        let Some(om) = coerced(|| self.coerce(om)) else {
            return false;
        };
        match (&self.data, &om.data) {
            (Data::Vector(a), Data::Vector(b)) => a == b,
            (Data::Quotient(a), Data::Quotient(b)) => {
                let d = a.sub(&(&**b).into());
                self.module.killed().contains(&(&d).into())
            }
            _ => false,
        }
    }

    fn is_zero(&self) -> bool {
        self.py_eq(&Arg::Zero)
    }
}

impl std::fmt::Display for Element {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.data {
            Data::Vector(v) => {
                let dmp = v.iter().any(|a| matches!(a, RingEl::Old(OldEl::Dmp(_))));
                let item = |a: &RingEl| match a {
                    a if dmp => self.module.ring.to_sympy(a).to_string(),
                    RingEl::Old(OldEl::Dmf(a)) => dmf_str(a),
                    RingEl::Old(OldEl::Dmp(_)) => unreachable!("there is none"),
                    RingEl::Quotient(a) => a.name(),
                };
                let v: Vec<String> = v.iter().map(item).collect();
                write!(f, "[{}]", v.join(", "))
            }
            Data::Quotient(e) => write!(f, "{e} + {}", self.module.killed()),
        }
    }
}

// ---------------------------------------------------------------------------
// modules

pub type Mod = Rc<Module>;

/// `Module`: its ring, its rank and what its class adds.
pub struct Module {
    pub ring: Ring,
    pub rank: usize,
    pub kind: Kind,
}

pub enum Kind {
    /// `FreeModule` itself, which has no submodules.
    Free,
    /// `FreeModulePolyRing`.
    FreePoly,
    /// `FreeModuleQuotientRing`: this module as a quotient of a free module
    /// over the base ring.
    FreeQuotient { quot: Mod },
    /// `SubModulePolyRing`.
    SubPoly {
        sub: Sub,
        order: Order,
        basis: RefCell<Groebner>,
    },
    /// `SubModuleQuotientRing`.
    SubQuotientRing { sub: Sub, quot: Mod },
    /// `QuotientModule`.
    Quotient { base: Mod, killed: Mod },
    /// `SubQuotientModule`.
    SubQuotient { sub: Sub, base: Mod, killed: Mod },
}

/// `SubModule`.
pub struct Sub {
    pub gens: Vec<Element>,
    pub container: Mod,
}

/// `_gb` and `_gbe`.
#[derive(Clone, Default)]
pub struct Groebner {
    pub gb: Option<Rc<Vec<Sdm>>>,
    pub gbe: Option<Rc<Vec<Sdm>>>,
}

/// The keywords of a `SubModulePolyRing`.
#[derive(Clone, Default)]
pub struct Options {
    pub order: Option<Order>,
    pub top: Option<bool>,
}

impl Options {
    fn elimination() -> Options {
        Options {
            order: Some(Order::Inverse(Box::new(Order::Lex))),
            top: Some(false),
        }
    }

    fn none(&self) {
        if self.order.is_some() || self.top.is_some() {
            raise(ErrorKind::TypeError, "got an unexpected keyword argument");
        }
    }
}

/// `ModuleOrder(o1, o2, TOP)`: `o1` compares the generators and `o2` the
/// monomials, which `TOP` puts first.
fn module_order(o1: Order, o2: Order, top: bool, ngens: usize) -> Order {
    let (first, rest) = ((o1, vec![0]), (o2, (1..=ngens).collect()));
    Order::Product(if top {
        vec![rest, first]
    } else {
        vec![first, rest]
    })
}

/// What `module_quotient` gives.
pub enum ModuleQuotient {
    Ideal(Ideal),
    Relations(Ideal, Vec<Vec<RingEl>>),
}

/// `a == b`: SymPy goes through the generators also when `a is b`, and that
/// fails if one of them is zero.
fn same(a: &Mod, b: &Mod) -> bool {
    a.py_eq(b)
}

/// `order((i, ...))` where `order` compares generators, by their number:
/// only `lex`, turned around or not, takes an int.
fn takes_int(o: &Order) -> bool {
    match o {
        Order::Lex => true,
        Order::Inverse(o) => takes_int(o),
        _ => false,
    }
}

impl Module {
    /// `FreeModule(ring, rank)`.
    pub fn free(ring: &Ring, rank: usize) -> Mod {
        Module::of(ring, rank, Kind::Free)
    }

    fn of(ring: &Ring, rank: usize, kind: Kind) -> Mod {
        Rc::new(Module {
            ring: ring.clone(),
            rank,
            kind,
        })
    }

    /// `FreeModulePolyRing(ring, rank)`.
    pub fn free_poly(ring: &Ring, rank: usize) -> Mod {
        let wrong = |what: &str| -> ! { raise(ErrorKind::NotImplementedError, what) };
        match ring {
            Ring::Old(r) if r.class != Class::Frac => {
                // isinstance(ring.dom, Field)
                if !r.dom.is_field() || matches!(r.dom, Dom::Ext(_)) {
                    wrong("Ground domain must be a field");
                }
            }
            _ => wrong("This implementation only works over polynomial rings"),
        }
        Module::of(ring, rank, Kind::FreePoly)
    }

    /// `FreeModuleQuotientRing(ring, rank)`.
    pub fn free_quotient(ring: &Ring, rank: usize) -> Mod {
        let Ring::Quotient(q) = ring else {
            raise(
                ErrorKind::NotImplementedError,
                "This implementation only works over quotient rings",
            );
        };
        let f = Ring::Old(q.ring.clone()).free_module(rank);
        let quot = f.quotient_module(&f.multiply_ideal(&q.base_ideal), &Options::default());
        Module::of(ring, rank, Kind::FreeQuotient { quot })
    }

    /// `SubModulePolyRing(gens, container, order, TOP)`.
    pub fn sub_poly(gens: &[Arg], container: &Mod, o: &Options) -> Mod {
        let sub = Sub::new(gens, container);
        let Ring::Old(r) = &container.ring else {
            not_implemented();
        };
        if !matches!(container.kind, Kind::FreePoly) {
            not_implemented();
        }
        let first = o.order.clone().unwrap_or(Order::Lex);
        let order = module_order(first, r.order.clone(), o.top.unwrap_or(true), r.gens.len());
        let basis = RefCell::default();
        let kind = Kind::SubPoly { sub, order, basis };
        Module::of(&container.ring, container.rank, kind)
    }

    /// `SubModuleQuotientRing(gens, container)`.
    pub fn sub_quotient_ring(gens: &[Arg], container: &Mod) -> Mod {
        let sub = Sub::new(gens, container);
        let lifted: Vec<Arg> = sub
            .gens
            .iter()
            .map(|g| (&container.lift(g)).into())
            .collect();
        let quot = container.quot().submodule(&lifted, &Options::default());
        let kind = Kind::SubQuotientRing { sub, quot };
        Module::of(&container.ring, container.rank, kind)
    }

    /// `QuotientModule(ring, base, submodule)`.
    pub fn quotient(ring: &Ring, base: &Mod, killed: &Mod) -> Mod {
        if !base.is_submodule(killed) {
            value_error(format!("{killed} is not a submodule of {base}"));
        }
        let kind = Kind::Quotient {
            base: base.clone(),
            killed: killed.clone(),
        };
        Module::of(ring, base.rank, kind)
    }

    /// `SubQuotientModule(gens, container, **o)`.
    pub fn sub_quotient(gens: &[Arg], container: &Mod, o: &Options) -> Mod {
        let sub = Sub::new(gens, container);
        let Kind::Quotient { base, killed } = &container.kind else {
            raise(ErrorKind::AttributeError, "killed_module");
        };
        let below: Vec<Arg> = sub.gens.iter().map(|g| g.below().into()).collect();
        let kind = Kind::SubQuotient {
            base: base.submodule(&below, o).union(killed),
            killed: killed.clone(),
            sub,
        };
        Module::of(&container.ring, container.rank, kind)
    }

    /// The class of `self`, for more generators.
    fn sibling(&self, gens: &[Arg], container: &Mod) -> Mod {
        match &self.kind {
            Kind::SubPoly { .. } => Module::sub_poly(gens, container, &Options::default()),
            Kind::SubQuotientRing { .. } => Module::sub_quotient_ring(gens, container),
            _ => Module::sub_quotient(gens, container, &Options::default()),
        }
    }

    /// What a `SubModule` has.
    pub fn sub(&self) -> Option<&Sub> {
        match &self.kind {
            Kind::SubPoly { sub, .. }
            | Kind::SubQuotientRing { sub, .. }
            | Kind::SubQuotient { sub, .. } => Some(sub),
            _ => None,
        }
    }

    fn need_sub(&self) -> &Sub {
        self.sub()
            .unwrap_or_else(|| raise(ErrorKind::AttributeError, "gens of a module without them"))
    }

    pub fn is_free(&self) -> bool {
        matches!(
            self.kind,
            Kind::Free | Kind::FreePoly | Kind::FreeQuotient { .. }
        )
    }

    /// Whether the elements are `QuotientModuleElement`s.
    pub fn is_quotient(&self) -> bool {
        matches!(self.kind, Kind::Quotient { .. } | Kind::SubQuotient { .. })
    }

    /// `M.killed_module`.
    pub fn killed(&self) -> &Mod {
        match &self.kind {
            Kind::Quotient { killed, .. } | Kind::SubQuotient { killed, .. } => killed,
            _ => raise(ErrorKind::AttributeError, "killed_module"),
        }
    }

    /// `M.base`.
    pub fn base(&self) -> &Mod {
        match &self.kind {
            Kind::Quotient { base, .. } | Kind::SubQuotient { base, .. } => base,
            _ => raise(ErrorKind::AttributeError, "base"),
        }
    }

    /// `M.quot`.
    pub fn quot(&self) -> &Mod {
        match &self.kind {
            Kind::FreeQuotient { quot } | Kind::SubQuotientRing { quot, .. } => quot,
            _ => raise(ErrorKind::AttributeError, "quot"),
        }
    }

    /// `M.lift(elem)` of a `FreeModuleQuotientRing`.
    pub fn lift(&self, e: &Element) -> Element {
        let data = |a: &RingEl| match a {
            RingEl::Quotient(a) => Item::El(RingEl::Old(a.data.clone())),
            RingEl::Old(_) => raise(ErrorKind::AttributeError, "data"),
        };
        self.quot()
            .convert(&Arg::Items(e.vector().iter().map(data).collect()))
    }

    /// `M.convert(elem)`.
    pub fn convert(self: &Rc<Self>, elem: &Arg) -> Element {
        if let Arg::Element(e) = elem
            && Rc::ptr_eq(&e.module, self)
        {
            return e.clone();
        }
        let made = |data| Element {
            module: self.clone(),
            data,
        };
        match &self.kind {
            Kind::Free | Kind::FreePoly | Kind::FreeQuotient { .. } => match elem {
                Arg::Element(e) => {
                    let Data::Vector(v) = &e.data else {
                        // _aresame(e, 0)
                        e.is_zero();
                        coercion_failed();
                    };
                    if e.module.rank != self.rank {
                        coercion_failed();
                    }
                    let v = v.iter().map(|x| self.ring.convert_from(x, &e.module.ring));
                    made(Data::Vector(v.collect()))
                }
                Arg::Items(v) => {
                    let v: Vec<RingEl> = v.iter().map(|x| self.ring.convert(x)).collect();
                    if v.len() != self.rank {
                        coercion_failed();
                    }
                    made(Data::Vector(v))
                }
                Arg::Zero => {
                    let zero = self.ring.convert(&Item::Int(0));
                    made(Data::Vector(vec![zero; self.rank]))
                }
                Arg::Other => coercion_failed(),
            },
            Kind::Quotient { base, killed } => {
                if let Arg::Element(Element {
                    module,
                    data: Data::Quotient(e),
                }) = elem
                {
                    if !killed.is_submodule(module.killed()) {
                        coercion_failed();
                    }
                    return made(Data::Quotient(Box::new(base.convert(&(&**e).into()))));
                }
                made(Data::Quotient(Box::new(base.convert(elem))))
            }
            _ => {
                let r = made(self.need_sub().container.convert(elem).data);
                if !self.has(&r) {
                    coercion_failed();
                }
                r
            }
        }
    }

    /// `M.contains(elem)`.
    pub fn contains(self: &Rc<Self>, elem: &Arg) -> bool {
        coerced(|| self.convert(elem)).is_some()
    }

    /// `M.subset(other)`, `other` an iterable.
    pub fn subset(self: &Rc<Self>, other: &[Arg]) -> bool {
        other.iter().all(|x| self.contains(x))
    }

    /// `M._contains(e)` for an element of the container.
    fn has(&self, e: &Element) -> bool {
        match &self.kind {
            Kind::SubPoly { order, .. } => {
                let (r, x) = (self.ring.base(), self.sdm(e.vector()));
                let gb = self.groebner();
                NormalForm::Mora.apply(&x, &gb, order, &r.dom).is_empty()
            }
            Kind::SubQuotientRing { sub, quot } => quot.has(&sub.container.lift(e)),
            Kind::SubQuotient { base, .. } => base.contains(&e.below().into()),
            _ => not_implemented(),
        }
    }

    /// `R._vector_to_sdm(x, order)`.
    fn sdm(&self, x: &[RingEl]) -> Sdm {
        let Kind::SubPoly { order, .. } = &self.kind else {
            not_implemented();
        };
        let x: Vec<OldEl> = x.iter().map(|a| old(a).clone()).collect();
        let s = self.ring.base().vector_to_sdm(&x, order);
        if let Order::Product(v) = order
            && !s.is_empty()
            && v.iter().any(|(o, ix)| ix == &[0] && !takes_int(o))
        {
            raise(ErrorKind::TypeError, "'int' object is not iterable");
        }
        s
    }

    fn of_sdm(&self, s: &Sdm, n: usize) -> Vec<RingEl> {
        let v = self.ring.base().sdm_to_vector(s, n);
        v.into_iter().map(RingEl::Old).collect()
    }

    /// `M._groebner()`.
    fn groebner(&self) -> Rc<Vec<Sdm>> {
        let Kind::SubPoly { sub, order, basis } = &self.kind else {
            not_implemented();
        };
        if let Some(gb) = &basis.borrow().gb {
            return gb.clone();
        }
        let gens: Vec<Sdm> = sub.gens.iter().map(|g| self.sdm(g.vector())).collect();
        let dom = &self.ring.base().dom;
        let gb = Rc::new(sdm_groebner(&gens, NormalForm::Mora, order, dom));
        basis.borrow_mut().gb = Some(gb.clone());
        gb
    }

    /// `M._groebner(extended=True)`.
    fn groebner_extended(&self) -> (Rc<Vec<Sdm>>, Rc<Vec<Sdm>>) {
        let Kind::SubPoly { sub, order, basis } = &self.kind else {
            not_implemented();
        };
        if let Groebner {
            gb: Some(gb),
            gbe: Some(gbe),
        } = &*basis.borrow()
        {
            return (gb.clone(), gbe.clone());
        }
        let gens: Vec<Sdm> = sub.gens.iter().map(|g| self.sdm(g.vector())).collect();
        let dom = &self.ring.base().dom;
        let (gb, gbe) = sdm_groebner_extended(&gens, NormalForm::Mora, order, dom);
        let (gb, gbe) = (Rc::new(gb), Rc::new(gbe));
        *basis.borrow_mut() = Groebner {
            gb: Some(gb.clone()),
            gbe: Some(gbe.clone()),
        };
        (gb, gbe)
    }

    /// `M._groebner_vec()`.
    pub fn groebner_vec(self: &Rc<Self>) -> Vec<Element> {
        let gb = self.groebner();
        gb.iter()
            .map(|x| Element {
                module: self.clone(),
                data: Data::Vector(self.of_sdm(x, self.rank)),
            })
            .collect()
    }

    /// `M._groebner_vec(extended=True)`.
    pub fn groebner_vec_extended(self: &Rc<Self>) -> (Vec<Element>, Vec<Vec<RingEl>>) {
        let (gb, gbe) = self.groebner_extended();
        let n = self.need_sub().gens.len();
        let gb = gb
            .iter()
            .map(|x| self.convert(&vector(&self.of_sdm(x, self.rank))));
        let gb = gb.collect();
        (gb, gbe.iter().map(|x| self.of_sdm(x, n)).collect())
    }

    /// `M._syzygies()`.
    fn syzygies(&self) -> Vec<Vec<RingEl>> {
        let sub = self.need_sub();
        let k = sub.gens.len();
        match &self.kind {
            Kind::SubPoly { .. } => {
                let r = self.rank;
                let zero = self.ring.convert(&Item::Int(0));
                let one = self.ring.convert(&Item::Int(1));
                let free = self.ring.free_module(r + k);
                let new = |(j, f): (usize, &Element)| {
                    let mut m = f.vector().to_vec();
                    m.extend((0..k).map(|i| if i == j { one.clone() } else { zero.clone() }));
                    Arg::Element(Element {
                        module: free.clone(),
                        data: Data::Vector(m),
                    })
                };
                let gens: Vec<Arg> = sub.gens.iter().enumerate().map(new).collect();
                let g = free
                    .submodule(&gens, &Options::elimination())
                    .groebner_vec();
                g.iter()
                    .map(Element::vector)
                    .filter(|x| x[..r].iter().all(|y| *y == zero))
                    .map(|x| x[r..].to_vec())
                    .collect()
            }
            Kind::SubQuotientRing { quot, .. } => {
                let convert = |y: &RingEl| self.ring.convert_from(y, &quot.ring);
                let v = quot.syzygies();
                v.iter().map(|x| x.iter().map(convert).collect()).collect()
            }
            _ => {
                let v = self.base().syzygies();
                v.into_iter().map(|x| x[..k].to_vec()).collect()
            }
        }
    }

    /// `M.syzygy_module(**o)`.
    pub fn syzygy_module(&self, o: &Options) -> Mod {
        let f = self.ring.free_module(self.need_sub().gens.len());
        let gens = self.syzygies();
        let gens = gens.iter().map(|x| vector(x));
        let gens: Vec<Arg> = gens.filter(|x| !f.convert(x).is_zero()).collect();
        f.submodule(&gens, o)
    }

    /// `M.in_terms_of_generators(e)`.
    pub fn in_terms_of_generators(self: &Rc<Self>, e: &Arg) -> Vec<RingEl> {
        self.need_sub();
        match coerced(|| self.convert(e)) {
            Some(e) => self.generators(&e),
            None => value_error(format!("not an element of {self}")),
        }
    }

    fn generators(&self, e: &Element) -> Vec<RingEl> {
        let sub = self.need_sub();
        match &self.kind {
            Kind::SubPoly { .. } => {
                let mut gens = vec![e.into()];
                gens.extend(args(&sub.gens));
                let m = self.ring.free_module(self.rank);
                let m = m.submodule(&gens, &Options::default());
                let g = m.syzygy_module(&Options::elimination()).groebner_vec();
                let unit = |x: &&Element| self.ring.is_unit(&x.vector()[0]);
                let units: Vec<&Element> = g.iter().filter(unit).collect();
                let Some(e) = units.first() else {
                    raise(ErrorKind::IndexError, "list index out of range");
                };
                let v = e.vector();
                v[1..].iter().map(|x| x.neg().arith('/', &v[0])).collect()
            }
            Kind::SubQuotientRing { quot, .. } => {
                let v = quot.generators(&sub.container.lift(e));
                let convert = |x| self.ring.convert_from(x, &quot.ring);
                v.iter().map(convert).collect()
            }
            _ => {
                let mut v = self.base().generators(e.below());
                v.truncate(sub.gens.len());
                v
            }
        }
    }

    /// `M.reduce_element(x)` of a `SubModulePolyRing`; `None` for the
    /// others, which leave `x` as it is.
    pub fn reduce_element(&self, x: &[RingEl], nf: NormalForm) -> Option<Element> {
        let Kind::SubPoly { sub, order, .. } = &self.kind else {
            self.need_sub();
            return None;
        };
        let x = self.sdm(x);
        let x = nf.apply(&x, &self.groebner(), order, &self.ring.base().dom);
        Some(sub.container.convert(&vector(&self.of_sdm(&x, self.rank))))
    }

    /// `M.submodule(*gens, **o)`.
    pub fn submodule(self: &Rc<Self>, gens: &[Arg], o: &Options) -> Mod {
        match &self.kind {
            Kind::Free => not_implemented(),
            Kind::FreePoly => Module::sub_poly(gens, self, o),
            Kind::FreeQuotient { .. } => {
                o.none();
                Module::sub_quotient_ring(gens, self)
            }
            Kind::Quotient { .. } => Module::sub_quotient(gens, self, o),
            _ => {
                o.none();
                if !self.subset(gens) {
                    value_error(format!("not a subset of {self}"));
                }
                self.sibling(gens, &self.need_sub().container)
            }
        }
    }

    /// `M.quotient_module(other, **o)`.
    pub fn quotient_module(self: &Rc<Self>, other: &Mod, o: &Options) -> Mod {
        match self.sub() {
            Some(sub) => {
                if !self.is_submodule(other) {
                    value_error(format!("{other} not a submodule of {self}"));
                }
                let q = sub.container.quotient_module(other, &Options::default());
                Module::sub_quotient(&args(&sub.gens), &q, o)
            }
            None if self.is_free() => {
                o.none();
                Module::quotient(&self.ring, self, other)
            }
            None => not_implemented(),
        }
    }

    /// `M.is_submodule(other)`.
    pub fn is_submodule(self: &Rc<Self>, other: &Mod) -> bool {
        match (&self.kind, &other.kind) {
            (Kind::Free | Kind::FreePoly | Kind::FreeQuotient { .. }, _) => match other.sub() {
                Some(o) => same(&o.container, self),
                None => other.is_free() && other.ring == self.ring && other.rank == self.rank,
            },
            (Kind::Quotient { base, killed }, Kind::Quotient { base: b, killed: k }) => {
                same(killed, k) && base.is_submodule(b)
            }
            (Kind::Quotient { .. }, Kind::SubQuotient { sub, .. }) => same(&sub.container, self),
            (Kind::Quotient { .. }, _) => false,
            _ => {
                let container = &self.need_sub().container;
                match other.sub() {
                    Some(o) => same(container, &o.container) && self.subset(&args(&o.gens)),
                    None => same(container, other) && self.is_full_module(),
                }
            }
        }
    }

    /// `M == other`.
    pub fn py_eq(self: &Rc<Self>, other: &Mod) -> bool {
        if let (Kind::SubPoly { order: a, .. }, Kind::SubPoly { order: b, .. }) =
            (&self.kind, &other.kind)
            && a != b
        {
            return false;
        }
        self.is_submodule(other) && other.is_submodule(self)
    }

    /// `M.is_zero()`.
    pub fn is_zero(&self) -> bool {
        match &self.kind {
            Kind::Quotient { base, killed } => same(base, killed),
            _ => match self.sub() {
                Some(sub) => sub.gens.iter().all(Element::is_zero),
                None => self.rank == 0,
            },
        }
    }

    /// `M.is_full_module()`.
    pub fn is_full_module(self: &Rc<Self>) -> bool {
        match &self.kind {
            Kind::SubQuotient { base, .. } => base.is_full_module(),
            _ => self.subset(&args(&self.need_sub().container.basis())),
        }
    }

    /// `M.basis()`.
    pub fn basis(self: &Rc<Self>) -> Vec<Element> {
        if !self.is_free() {
            raise(ErrorKind::AttributeError, "basis");
        }
        let entry = |i, j| Item::Obj(Obj::Expr(Expr::integer(i64::from(i == j))));
        (0..self.rank)
            .map(|i| self.convert(&Arg::Items((0..self.rank).map(|j| entry(i, j)).collect())))
            .collect()
    }

    /// `M.multiply_ideal(I)`.
    pub fn multiply_ideal(self: &Rc<Self>, i: &Ideal) -> Mod {
        match self.sub() {
            Some(sub) => {
                let mut gens = vec![];
                for x in i.gens() {
                    let x = Item::El(x);
                    gens.extend(sub.gens.iter().map(|g| Arg::Element(g.mul(&x))));
                }
                self.submodule(&gens, &Options::default())
            }
            None if self.is_free() => {
                let all = self.submodule(&args(&self.basis()), &Options::default());
                all.multiply_ideal(i)
            }
            None => not_implemented(),
        }
    }

    fn same_container<'a>(&'a self, other: &'a Mod) -> (&'a Sub, &'a Sub) {
        let sub = self.need_sub();
        let Some(o) = other.sub() else {
            raise(ErrorKind::TypeError, format!("{other} is not a SubModule"));
        };
        if !same(&o.container, &sub.container) {
            value_error(format!("{other} is contained in a different free module"));
        }
        (sub, o)
    }

    /// `M.union(other)`.
    pub fn union(self: &Rc<Self>, other: &Mod) -> Mod {
        let (a, b) = self.same_container(other);
        let gens: Vec<Element> = a.gens.iter().chain(&b.gens).cloned().collect();
        self.sibling(&args(&gens), &a.container)
    }

    /// `M.intersect(other, relations=True)`: the intersection and how its
    /// generators come from those of both modules.
    pub fn intersect(&self, other: &Mod) -> (Mod, Vec<Vec<RingEl>>, Vec<Vec<RingEl>>) {
        let (a, b) = self.same_container(other);
        if !matches!(self.kind, Kind::SubPoly { .. }) {
            not_implemented();
        }
        let r = self.rank;
        let zeros = || (0..r).map(|_| Item::Int(0));
        let mut gens = vec![];
        for k in 0..r {
            let c = (0..2 * r).map(|i| Item::Int((i % r == k).into()));
            gens.push(Arg::Items(c.collect()));
        }
        let items = |f: &Element| f.vector().iter().map(Item::from).collect::<Vec<_>>();
        gens.extend(
            a.gens
                .iter()
                .map(|f| Arg::Items(items(f).into_iter().chain(zeros()).collect())),
        );
        gens.extend(
            b.gens
                .iter()
                .map(|h| Arg::Items(zeros().chain(items(h)).collect())),
        );
        let free = self.ring.free_module(2 * r);
        let syz = free.submodule(&gens, &Options::default()).syzygies();
        let zero = self.ring.zero();
        let nonzero: Vec<&Vec<RingEl>> = syz
            .iter()
            .filter(|x| x[..r].iter().any(|y| *y != zero))
            .collect();
        let gens = nonzero.iter().map(|x| {
            let v: Vec<RingEl> = x[..r].iter().map(RingEl::neg).collect();
            vector(&v)
        });
        let gens: Vec<Arg> = gens.collect();
        let n = r + a.gens.len();
        (
            a.container.submodule(&gens, &Options::default()),
            nonzero.iter().map(|x| x[r..n].to_vec()).collect(),
            nonzero.iter().map(|x| x[n..].to_vec()).collect(),
        )
    }

    /// `M.module_quotient(other, relations)`.
    pub fn module_quotient(&self, other: &Mod, relations: bool) -> ModuleQuotient {
        self.same_container(other);
        if !matches!(self.kind, Kind::SubPoly { .. }) {
            not_implemented();
        }
        self.module_quotient_of(other, relations)
    }

    fn module_quotient_of(&self, other: &Mod, relations: bool) -> ModuleQuotient {
        let (sub, o) = (self.need_sub(), other.need_sub());
        if relations && o.gens.len() != 1 {
            not_implemented();
        }
        let [g] = &o.gens[..] else {
            let ideal = |x: &Element| {
                let m = sub.container.submodule(&[x.into()], &Options::default());
                match self.module_quotient_of(&m, false) {
                    ModuleQuotient::Ideal(i) => i,
                    ModuleQuotient::Relations(..) => unreachable!("not asked for"),
                }
            };
            let all = o.gens.iter().map(ideal).reduce(|x, y| x.intersect(&y));
            return ModuleQuotient::Ideal(all.unwrap_or_else(|| self.ring.ideal(&[Item::Int(1)])));
        };
        let with = |f: &Element, c| {
            let v = f.vector().iter().map(Item::from);
            Arg::Items(v.chain([Item::Int(c)]).collect())
        };
        let mut gens = vec![with(g, 1)];
        gens.extend(sub.gens.iter().map(|x| with(x, 0)));
        let m = self.ring.free_module(self.rank + 1);
        let m = m.submodule(&gens, &Options::elimination());
        let zero = self.ring.zero();
        let only_last = |x: &Element| x.vector()[..self.rank].iter().all(|y| *y == zero);
        let ideal = |v: &mut dyn Iterator<Item = &Element>| {
            let last: Vec<Item> = v.map(|x| (&x.vector()[self.rank]).into()).collect();
            self.ring.ideal(&last)
        };
        if !relations {
            let g = m.groebner_vec();
            return ModuleQuotient::Ideal(ideal(&mut g.iter().filter(|x| only_last(x))));
        }
        let (g, r) = m.groebner_vec_extended();
        let kept: Vec<usize> = (0..g.len()).filter(|i| only_last(&g[*i])).collect();
        let relation = |i: &usize| r[*i][1..].iter().map(RingEl::neg).collect();
        ModuleQuotient::Relations(
            ideal(&mut kept.iter().map(|i| &g[*i])),
            kept.iter().map(relation).collect(),
        )
    }
}

impl Sub {
    fn new(gens: &[Arg], container: &Mod) -> Sub {
        Sub {
            gens: gens.iter().map(|x| container.convert(x)).collect(),
            container: container.clone(),
        }
    }
}

impl std::fmt::Display for Module {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.kind {
            Kind::Free | Kind::FreePoly => write!(f, "{}**{}", self.ring, self.rank),
            Kind::FreeQuotient { .. } => write!(f, "({})**{}", self.ring, self.rank),
            Kind::Quotient { base, killed } => write!(f, "{base}/{killed}"),
            _ => {
                let gens = self.need_sub().gens.iter();
                let gens: Vec<String> = gens.map(Element::to_string).collect();
                write!(f, "<{}>", gens.join(", "))
            }
        }
    }
}

// ---------------------------------------------------------------------------
// ideals

/// `ModuleImplementedIdeal(ring, module)`.
#[derive(Clone)]
pub struct Ideal {
    pub ring: Ring,
    pub module: Mod,
}

impl PartialEq for Ideal {
    fn eq(&self, j: &Self) -> bool {
        self.ring == j.ring
            && self.module.is_submodule(&j.module)
            && j.module.is_submodule(&self.module)
    }
}

impl std::fmt::Display for Ideal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let gens = self.gens();
        let gens: Vec<String> = gens
            .iter()
            .map(|g| self.ring.to_sympy(g).to_string())
            .collect();
        write!(f, "<{}>", gens.join(","))
    }
}

impl Ideal {
    fn made(&self, module: Mod) -> Ideal {
        Ideal {
            ring: self.ring.clone(),
            module,
        }
    }

    fn check(&self, j: &Ideal) {
        if self.ring != j.ring {
            value_error(format!("J must be an ideal of {}, got {j}", self.ring));
        }
    }

    /// `I.gens`.
    pub fn gens(&self) -> Vec<RingEl> {
        let gens = &self.module.need_sub().gens;
        gens.iter().map(|g| g.vector()[0].clone()).collect()
    }

    /// `I.contains(a)`.
    pub fn contains(&self, a: &Item) -> bool {
        self.has(&Item::El(self.ring.convert(a)))
    }

    /// `I._contains_elem(a)`.
    pub fn has(&self, a: &Item) -> bool {
        self.module.contains(&Arg::Items(vec![a.clone()]))
    }

    /// `I.subset(J)`.
    pub fn contains_ideal(&self, j: &Ideal) -> bool {
        self.module.is_submodule(&j.module)
    }

    pub fn quotient(&self, j: &Ideal, relations: bool) -> ModuleQuotient {
        self.check(j);
        self.module.module_quotient(&j.module, relations)
    }

    pub fn intersect(&self, j: &Ideal) -> Ideal {
        self.check(j);
        self.made(self.module.intersect(&j.module).0)
    }

    pub fn union(&self, j: &Ideal) -> Ideal {
        self.check(j);
        self.made(self.module.union(&j.module))
    }

    pub fn product(&self, j: &Ideal) -> Ideal {
        self.check(j);
        let mut gens = vec![];
        for x in self.gens() {
            for y in j.gens() {
                gens.push(vector(&[x.arith('*', &y)]));
            }
        }
        self.made(self.module.submodule(&gens, &Options::default()))
    }

    /// `I**n`, `n` not negative.
    pub fn pow(&self, n: u64) -> Ideal {
        match n {
            0 => self.ring.ideal(&[Item::Int(1)]),
            1 => self.product(&self.ring.ideal(&[Item::Int(1)])),
            n => {
                let (mut p, mut r): (Ideal, Option<Ideal>) = (self.clone(), None);
                let bits = u64::BITS - n.leading_zeros();
                for i in 0..bits {
                    if n >> i & 1 == 1 {
                        r = Some(r.map_or_else(|| p.clone(), |r| r.product(&p)));
                    }
                    if i + 1 < bits {
                        p = p.product(&p);
                    }
                }
                r.expect("a bit is set")
            }
        }
    }

    pub fn is_zero(&self) -> bool {
        self.module.is_zero()
    }

    pub fn is_whole_ring(&self) -> bool {
        self.module.is_full_module()
    }

    pub fn in_terms_of_generators(&self, e: &Item) -> Vec<RingEl> {
        self.module
            .in_terms_of_generators(&Arg::Items(vec![e.clone()]))
    }

    /// `I.reduce_element(a)` for an element of an old ring.
    pub fn reduce_element(&self, a: &OldEl) -> OldEl {
        self.reduce(&RingEl::Old(a.clone()), NormalForm::Mora, old)
    }

    /// `I.reduce_element(a, NF=nf)`, seen with `f`.
    pub fn reduce<T: Clone>(&self, a: &RingEl, nf: NormalForm, f: impl Fn(&RingEl) -> &T) -> T {
        match self.module.reduce_element(std::slice::from_ref(a), nf) {
            Some(e) => f(&e.vector()[0]).clone(),
            None => f(a).clone(),
        }
    }
}
