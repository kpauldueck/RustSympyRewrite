//! `sympy.polys.domains`: what coefficients can be, and their arithmetic.
//!
//! SymPy has a class for each domain; [`Dom`] is one enum, because domains
//! are made at run time (`QQ[x][y]`, `GF(p)`) and the algorithms switch from
//! one to another as they go. Each method follows the class that defines it
//! for that domain (`Domain`, `Ring`, `Field` or the class itself), so its
//! errors are SymPy's too.
//!
//! EX and EXRAW compute with expressions, which this crate does not know:
//! the expression core supplies them as an [`ExOps`].

use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

use rsympy_mpf::{self as mpf, Mpf, Rnd};
use rsympy_num::{Int, Rational};

use crate::densearith::{dup_add, dup_mul, dup_neg, dup_rem, dup_sub};
use crate::densebasic::dup_strip;
use crate::el::{Dup, El, Obj};
use crate::error::{Kind, catch, not_ported, raise};
use crate::extension::ExtField;
use crate::fields::{self, FracElem};
use crate::galoistools as gf;
use crate::rings::{PolyElem, PolyRing};

/// Two-argument operations of EX and EXRAW elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExBin {
    Add,
    Sub,
    Mul,
    Div,
    Gcd,
    Lcm,
}

/// The operands of an operator as Python sees them, if one is an `int`.
enum Mixed<'a> {
    Ints(&'a Int, &'a Int),
    /// Both as elements of the domain.
    Both(El, El),
}

/// Questions a domain asks about the sign of an element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    Positive,
    Negative,
    NonPositive,
    NonNegative,
}

/// What the expression core does for this crate: the arithmetic of EX and
/// EXRAW, and the way between elements and expressions.
pub trait ExOps: Send + Sync {
    /// `QQ.algebraic_field(*ext)`.
    fn algebraic_field(&self, ext: &[Obj]) -> Dom;
    /// The expression core's `Integer(n)`.
    fn integer(&self, n: &Int) -> Obj;
    /// `a <op> b` in EX (which simplifies) or, for `raw`, in EXRAW.
    fn binary(&self, raw: bool, op: ExBin, a: &Obj, b: &Obj) -> Obj;
    /// `Add(*items)`.
    fn sum(&self, items: &[Obj]) -> Obj {
        let _ = items;
        not_ported("EXRAW.sum")
    }
    fn neg(&self, raw: bool, a: &Obj) -> Obj;
    fn abs(&self, raw: bool, a: &Obj) -> Obj;
    fn pow(&self, raw: bool, a: &Obj, n: i64) -> Obj;
    fn sign(&self, raw: bool, which: Sign, a: &Obj) -> bool;
    /// `a.as_numer_denom()` in EX.
    fn numer_denom(&self, a: &Obj) -> (Obj, Obj);
    /// `a < b` in EX (by `sort_key`).
    fn cmp(&self, raw: bool, a: &Obj, b: &Obj) -> Ordering;
    /// `K.to_sympy(a)`.
    fn to_sympy(&self, k: &Dom, a: &El) -> Obj;
    /// `bool(K.to_sympy(a) < 0)` for an algebraic field, or for polynomials
    /// or fractions in one number like pi over ZZ or QQ. `None` where
    /// `K.ext` is not comparable.
    fn below_zero(&self, _k: &Dom, _a: &El) -> Option<bool> {
        None
    }
    /// Compares the moduli of two extensions, `Poly` objects, as `ordered`
    /// does.
    fn modulus_cmp(&self, _a: &ExtField, _b: &ExtField) -> Ordering {
        not_ported("comparing the moduli of two extensions")
    }
    /// `K.from_sympy(a)`.
    #[allow(clippy::wrong_self_convention)] // the name in SymPy
    fn from_sympy(&self, k: &Dom, a: &Obj) -> El;
}

/// `FiniteField(mod, symmetric)`.
#[derive(Debug)]
pub struct FiniteField {
    pub modulus: Int,
    pub symmetric: bool,
    is_field: OnceLock<bool>,
}

/// `AlgebraicField(QQ, *ext)`.
pub struct AlgField {
    pub ops: &'static dyn ExOps,
    /// `orig_ext`: the elements given.
    pub orig_ext: Vec<Obj>,
    /// `ext.root`: the primitive element.
    pub ext: Obj,
    /// `ext.alias`: the name it is printed by.
    pub alias: Option<Obj>,
    /// `mod.to_list()`: its minimal polynomial over QQ.
    pub modulus: Dup,
    /// The `Poly` that was given with the element, if one was.
    pub given: Option<Obj>,
    /// The powers of `ext` as expressions, once they are known
    /// (`K._converter`).
    pub powers: OnceLock<Vec<Obj>>,
}

impl fmt::Debug for AlgField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "QQ<{}>", self.ext)
    }
}

/// A `Domain`.
#[derive(Clone)]
pub enum Dom {
    ZZ,
    QQ,
    FF(Arc<FiniteField>),
    ZZI,
    QQI,
    /// `RealField(prec)`.
    RR(i64),
    /// `ComplexField(prec)`.
    CC(i64),
    Alg(Arc<AlgField>),
    /// `FiniteExtension(mod)`.
    Ext(Arc<ExtField>),
    /// `PolynomialRing(ring)`.
    Poly(Arc<PolyRing>),
    /// `FractionField(field)`; the field is known by its ring.
    Frac(Arc<PolyRing>),
    EX(&'static dyn ExOps),
    EXRAW(&'static dyn ExOps),
}

impl PartialEq for Dom {
    fn eq(&self, other: &Dom) -> bool {
        match (self, other) {
            (Dom::ZZ, Dom::ZZ)
            | (Dom::QQ, Dom::QQ)
            | (Dom::ZZI, Dom::ZZI)
            | (Dom::QQI, Dom::QQI)
            | (Dom::EX(_), Dom::EX(_))
            | (Dom::EXRAW(_), Dom::EXRAW(_)) => true,
            (Dom::FF(a), Dom::FF(b)) => a.modulus == b.modulus,
            (Dom::RR(a), Dom::RR(b)) | (Dom::CC(a), Dom::CC(b)) => a == b,
            (Dom::Alg(a), Dom::Alg(b)) => Arc::ptr_eq(a, b) || a.ext == b.ext && a.alias == b.alias,
            (Dom::Ext(a), Dom::Ext(b)) => Arc::ptr_eq(a, b) || a == b,
            (Dom::Poly(a), Dom::Poly(b)) | (Dom::Frac(a), Dom::Frac(b)) => {
                Arc::ptr_eq(a, b) || a == b
            }
            _ => false,
        }
    }
}

impl Eq for Dom {}

impl Hash for Dom {
    fn hash<H: Hasher>(&self, h: &mut H) {
        std::mem::discriminant(self).hash(h);
        match self {
            Dom::FF(a) => a.modulus.hash(h),
            Dom::RR(p) | Dom::CC(p) => p.hash(h),
            Dom::Alg(a) => a.ext.hash(h),
            Dom::Ext(a) => a.modulus.hash(h),
            Dom::Poly(r) | Dom::Frac(r) => r.hash(h),
            _ => {}
        }
    }
}

impl fmt::Debug for Dom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.name())
    }
}

/// `raise TypeError` for an operator the element's class does not define.
fn no_operator(k: &Dom, op: &str) -> ! {
    raise(
        Kind::TypeError,
        format!("unsupported operand type(s) for {op}: elements of {k:?}"),
    )
}

pub(crate) fn mpf_err(e: mpf::MpfError) -> ! {
    let kind = match e {
        mpf::MpfError::ZeroDivision => Kind::ZeroDivisionError,
        mpf::MpfError::NotImplemented => Kind::NotImplementedError,
        _ => Kind::ValueError,
    };
    raise(kind, e.to_string())
}

fn zero_div() -> ! {
    raise(Kind::ZeroDivisionError, "division by zero")
}

fn gz(x: Int, y: Int) -> El {
    El::GaussZ(Box::new((x, y)))
}

fn gq(x: Rational, y: Rational) -> El {
    El::GaussQ(Box::new((x, y)))
}

const N: Rnd = Rnd::Nearest;

/// `lcm(a, b)` of `sympy.external.gmpy` (`math.lcm`).
pub fn int_lcm(a: &Int, b: &Int) -> Int {
    if a.is_zero() || b.is_zero() {
        return Int::ZERO;
    }
    a.lcm(b).abs()
}

impl Dom {
    /// `FiniteField(modulus, symmetric)`.
    pub fn gf(modulus: Int, symmetric: bool) -> Dom {
        if !modulus.is_positive() {
            raise(
                Kind::ValueError,
                format!("modulus must be a positive integer, got {modulus}"),
            );
        }
        Dom::FF(Arc::new(FiniteField {
            modulus,
            symmetric,
            is_field: OnceLock::new(),
        }))
    }

    /// `K[symbols]` with an order.
    pub fn poly_ring(&self, symbols: Vec<Obj>, order: crate::Order) -> Dom {
        Dom::Poly(PolyRing::new(symbols, self.clone(), order))
    }

    pub fn frac_field(&self, symbols: Vec<Obj>, order: crate::Order) -> Dom {
        Dom::Frac(PolyRing::new(symbols, self.clone(), order))
    }

    /// `str(K)`.
    pub fn name(&self) -> String {
        let gens =
            |r: &PolyRing| -> Vec<String> { r.symbols.iter().map(|s| s.to_string()).collect() };
        match self {
            Dom::ZZ => "ZZ".into(),
            Dom::QQ => "QQ".into(),
            Dom::FF(f) => format!("GF({})", f.modulus),
            Dom::ZZI => "ZZ_I".into(),
            Dom::QQI => "QQ_I".into(),
            Dom::RR(_) => "RR".into(),
            Dom::CC(_) => "CC".into(),
            Dom::Alg(a) => format!("QQ<{}>", a.ext),
            Dom::Ext(a) => format!("{a:?}"),
            Dom::Poly(r) => format!("{}[{}]", r.domain.name(), gens(r).join(",")),
            Dom::Frac(r) => format!("{}({})", r.domain.name(), gens(r).join(",")),
            Dom::EX(_) => "EX".into(),
            Dom::EXRAW(_) => "EXRAW".into(),
        }
    }

    // ----- flags -----

    pub fn is_zz(&self) -> bool {
        matches!(self, Dom::ZZ)
    }
    pub fn is_qq(&self) -> bool {
        matches!(self, Dom::QQ)
    }
    pub fn is_ff(&self) -> bool {
        matches!(self, Dom::FF(_))
    }
    pub fn is_rr(&self) -> bool {
        matches!(self, Dom::RR(_))
    }
    pub fn is_cc(&self) -> bool {
        matches!(self, Dom::CC(_))
    }
    pub fn is_gaussian(&self) -> bool {
        matches!(self, Dom::ZZI | Dom::QQI)
    }
    pub fn is_alg(&self) -> bool {
        matches!(self, Dom::Alg(_))
    }
    /// `is_FiniteExtension`.
    pub fn is_ext(&self) -> bool {
        matches!(self, Dom::Ext(_))
    }
    pub fn is_poly(&self) -> bool {
        matches!(self, Dom::Poly(_))
    }
    pub fn is_frac(&self) -> bool {
        matches!(self, Dom::Frac(_))
    }
    pub fn is_ex(&self) -> bool {
        matches!(self, Dom::EX(_))
    }
    pub fn is_exraw(&self) -> bool {
        matches!(self, Dom::EXRAW(_))
    }
    pub fn is_composite(&self) -> bool {
        matches!(self, Dom::Poly(_) | Dom::Frac(_))
    }
    /// `is_Numerical`.
    pub fn is_numerical(&self) -> bool {
        !matches!(
            self,
            Dom::Poly(_) | Dom::Frac(_) | Dom::EX(_) | Dom::EXRAW(_) | Dom::Ext(_)
        )
    }
    pub fn is_field(&self) -> bool {
        match self {
            Dom::ZZ | Dom::ZZI | Dom::Poly(_) => false,
            Dom::FF(f) => *f
                .is_field
                .get_or_init(|| rsympy_ntheory::isprime(&f.modulus)),
            Dom::Ext(e) => e.is_field(),
            _ => true,
        }
    }
    pub fn is_exact(&self) -> bool {
        match self {
            Dom::RR(_) | Dom::CC(_) => false,
            Dom::Poly(r) | Dom::Frac(r) => r.domain.is_exact(),
            _ => true,
        }
    }
    pub fn has_assoc_ring(&self) -> bool {
        matches!(
            self,
            Dom::ZZ | Dom::QQ | Dom::ZZI | Dom::QQI | Dom::Poly(_) | Dom::Frac(_)
        )
    }
    pub fn has_assoc_field(&self) -> bool {
        !self.is_ext()
    }
    pub fn is_pid(&self) -> bool {
        match self {
            Dom::RR(_) | Dom::Ext(_) => false,
            Dom::Poly(r) => r.ngens() == 1 && r.domain.is_field() && r.domain.is_exact(),
            _ => true,
        }
    }
    pub fn has_characteristic_zero(&self) -> bool {
        match self {
            Dom::FF(_) => false,
            Dom::Poly(r) | Dom::Frac(r) => r.domain.has_characteristic_zero(),
            Dom::Ext(e) => e.domain.has_characteristic_zero(),
            _ => true,
        }
    }
    pub fn characteristic(&self) -> Int {
        match self {
            Dom::FF(f) => f.modulus.clone(),
            Dom::Poly(r) | Dom::Frac(r) => r.domain.characteristic(),
            Dom::Ext(e) => e.domain.characteristic(),
            _ => Int::ZERO,
        }
    }

    // ----- related domains -----

    /// `K.dom` / `K.domain`: the ground domain.
    pub fn dom(&self) -> Dom {
        match self {
            Dom::FF(_) | Dom::ZZI => Dom::ZZ,
            Dom::QQI | Dom::Alg(_) => Dom::QQ,
            Dom::Poly(r) | Dom::Frac(r) => r.domain.clone(),
            _ => raise(
                Kind::AttributeError,
                format!("{self:?} has no attribute 'dom'"),
            ),
        }
    }

    /// `K.symbols` of a composite domain; empty for others.
    pub fn symbols(&self) -> &[Obj] {
        match self {
            Dom::Poly(r) | Dom::Frac(r) => &r.symbols,
            _ => &[],
        }
    }

    pub fn ngens(&self) -> usize {
        match self {
            Dom::Alg(_) => 1,
            _ => self.symbols().len(),
        }
    }

    pub fn get_ring(&self) -> Dom {
        match self {
            Dom::ZZ | Dom::QQ => Dom::ZZ,
            Dom::ZZI | Dom::QQI => Dom::ZZI,
            Dom::RR(_) | Dom::Poly(_) | Dom::EX(_) => self.clone(),
            Dom::Frac(r) => Dom::Poly(r.clone()),
            Dom::FF(_) | Dom::CC(_) | Dom::Alg(_) | Dom::Ext(_) | Dom::EXRAW(_) => raise(
                Kind::DomainError,
                format!("there is no ring associated with {self:?}"),
            ),
        }
    }

    pub fn get_field(&self) -> Dom {
        match self {
            Dom::ZZ => Dom::QQ,
            Dom::ZZI => Dom::QQI,
            Dom::Poly(r) => Dom::Frac(r.clone()),
            Dom::Ext(_) => raise(
                Kind::DomainError,
                format!("there is no field associated with {self:?}"),
            ),
            _ => self.clone(),
        }
    }

    pub fn get_exact(&self) -> Dom {
        match self {
            Dom::RR(_) => Dom::QQ,
            Dom::CC(_) => Dom::QQI,
            Dom::Poly(r) | Dom::Frac(r) => self.set_domain(r.domain.get_exact()),
            _ => self.clone(),
        }
    }

    /// `CompositeDomain.set_domain(domain)`.
    pub fn set_domain(&self, domain: Dom) -> Dom {
        match self {
            Dom::Poly(r) => domain.poly_ring(r.symbols.clone(), r.order.clone()),
            Dom::Frac(r) => domain.frac_field(r.symbols.clone(), r.order.clone()),
            Dom::Ext(e) => e.set_domain(&domain),
            _ => raise(
                Kind::AttributeError,
                format!("{self:?} has no attribute 'set_domain'"),
            ),
        }
    }

    /// The same kind of composite domain with other symbols.
    fn with_symbols(&self, domain: Dom, symbols: Vec<Obj>, order: crate::Order) -> Dom {
        match self {
            Dom::Frac(_) => domain.frac_field(symbols, order),
            _ => domain.poly_ring(symbols, order),
        }
    }

    /// `K.inject(*symbols)`.
    pub fn inject(&self, symbols: &[Obj]) -> Dom {
        match self {
            Dom::Poly(r) | Dom::Frac(r) => {
                if r.symbols.iter().any(|s| symbols.contains(s)) {
                    raise(Kind::GeneratorsError, "common generators");
                }
                let all = [&r.symbols[..], symbols].concat();
                self.with_symbols(r.domain.clone(), all, r.order.clone())
            }
            _ => self.poly_ring(symbols.to_vec(), crate::Order::Lex),
        }
    }

    /// `K.drop(*symbols)`.
    pub fn drop(&self, symbols: &[Obj]) -> Dom {
        match self {
            Dom::Poly(r) | Dom::Frac(r) => {
                let rest: Vec<Obj> = r
                    .symbols
                    .iter()
                    .filter(|s| !symbols.contains(s))
                    .cloned()
                    .collect();
                let domain = r.domain.drop(symbols);
                if rest.is_empty() {
                    domain
                } else {
                    self.with_symbols(domain, rest, r.order.clone())
                }
            }
            // (the Gaussian domains are not SimpleDomains)
            Dom::ZZI | Dom::QQI => raise(Kind::NotImplementedError, "drop"),
            Dom::Ext(e) => e.drop_symbols(symbols),
            _ => self.clone(),
        }
    }

    /// `K0.unify(K1, symbols)`.
    pub fn unify_with_symbols(&self, other: &Dom, symbols: &[Obj]) -> Dom {
        let hits = |k: &Dom| k.symbols().iter().any(|s| symbols.contains(s));
        if hits(self) || hits(other) {
            raise(
                Kind::UnificationFailed,
                format!("Cannot unify {self:?} with {other:?}, given these generators"),
            );
        }
        self.unify(other)
    }

    pub fn unify_composite(&self, other: &Dom) -> Dom {
        let (k0, k1) = (self, other);
        if !k0.is_composite() && !k1.is_composite() {
            not_ported("Domain.unify, which calls itself without end here");
        }
        let ground = |k: &Dom| if k.is_composite() { k.dom() } else { k.clone() };
        let (g0, g1) = (ground(k0), ground(k1));
        let mut domain = g0.unify(&g1);
        let symbols = unify_gens(k0.symbols(), k1.symbols());
        let order = match (k0, k1) {
            (Dom::Poly(r) | Dom::Frac(r), _) | (_, Dom::Poly(r) | Dom::Frac(r)) => r.order.clone(),
            _ => raise(Kind::AttributeError, "no attribute 'order'"),
        };
        if (k0.is_frac() && k1.is_poly() || k1.is_frac() && k0.is_poly())
            && (!g0.is_field() || !g1.is_field())
            && domain.is_field()
            && domain.has_assoc_ring()
        {
            domain = domain.get_ring();
        }
        let cls = if k0.is_composite() && (!k1.is_composite() || k0.is_frac() || k1.is_poly()) {
            k0
        } else {
            k1
        };
        cls.with_symbols(domain, symbols, order)
    }

    /// `K0.unify(K1)`: the smallest domain that holds both.
    pub fn unify(&self, other: &Dom) -> Dom {
        let (mut k0, mut k1) = (self.clone(), other.clone());
        if k0 == k1 {
            return k0;
        }
        if !(k0.has_characteristic_zero() && k1.has_characteristic_zero()) {
            if k0.characteristic() != k1.characteristic() {
                raise(
                    Kind::UnificationFailed,
                    format!("Cannot unify {k0:?} with {k1:?}"),
                );
            }
            return k0.unify_composite(&k1);
        }
        for is in [Dom::is_exraw, Dom::is_ex] {
            if is(&k0) {
                return k0;
            }
            if is(&k1) {
                return k1;
            }
        }
        if k1.is_ext() {
            std::mem::swap(&mut k0, &mut k1);
        }
        if let Dom::Ext(e) = &k0 {
            return e.unify(&k0, &k1);
        }
        if k0.is_composite() || k1.is_composite() {
            return k0.unify_composite(&k1);
        }
        if k1.is_cc() {
            std::mem::swap(&mut k0, &mut k1);
        }
        if let Dom::CC(p) = k0 {
            return match k1 {
                Dom::CC(q) | Dom::RR(q) if p < q => Dom::CC(q),
                _ => k0,
            };
        }
        if k1.is_rr() {
            std::mem::swap(&mut k0, &mut k1);
        }
        if let Dom::RR(p) = k0 {
            return match k1 {
                Dom::RR(q) if p < q => k1,
                Dom::ZZI | Dom::QQI => Dom::CC(p),
                _ => k0,
            };
        }
        if k1.is_alg() {
            std::mem::swap(&mut k0, &mut k1);
        }
        if k0.is_alg() {
            return match (&k0, &k1) {
                (Dom::Alg(a), Dom::Alg(b)) => {
                    a.ops.algebraic_field(&unify_gens(&a.orig_ext, &b.orig_ext))
                }
                // K1.as_AlgebraicField()
                (Dom::Alg(a), Dom::ZZI | Dom::QQI) => {
                    let i = a.ops.to_sympy(
                        &Dom::QQI,
                        &El::GaussQ(Box::new((Rational::ZERO, Rational::ONE))),
                    );
                    a.ops.algebraic_field(&unify_gens(&a.orig_ext, &[i]))
                }
                _ => k0,
            };
        }
        match (&k0, &k1) {
            (Dom::QQI, _) => k0,
            (_, Dom::QQI) => k1,
            (Dom::ZZI, Dom::QQ) | (Dom::QQ, Dom::ZZI) => Dom::QQI,
            (Dom::ZZI, _) => k0,
            (_, Dom::ZZI) => k1,
            (Dom::QQ, _) => k0,
            (_, Dom::QQ) => k1,
            _ => k0,
        }
    }

    // ----- elements -----

    pub fn zero(&self) -> El {
        match self {
            Dom::ZZ => El::Int(Int::ZERO),
            Dom::QQ => El::Rat(Rational::ZERO),
            Dom::FF(_) => El::Ff(Int::ZERO),
            Dom::ZZI => gz(Int::ZERO, Int::ZERO),
            Dom::QQI => gq(Rational::ZERO, Rational::ZERO),
            Dom::RR(_) => El::real(mpf::FZERO),
            Dom::CC(_) => El::Cplx(Box::new(mpf::MPC_ZERO)),
            Dom::Alg(_) => El::Alg(vec![]),
            Dom::Ext(_) => El::Ext(vec![]),
            Dom::Poly(r) => El::Poly(Box::new(r.zero())),
            Dom::Frac(r) => El::Frac(Box::new(FracElem::new_raw(r, r.zero(), r.one()))),
            Dom::EX(ops) | Dom::EXRAW(ops) => El::Ex(ops.integer(&Int::ZERO)),
        }
    }

    pub fn one(&self) -> El {
        self.from_int(&Int::ONE)
    }

    /// `K(n)` for a Python int.
    pub fn from_int(&self, n: &Int) -> El {
        match self {
            Dom::ZZ => El::Int(n.clone()),
            Dom::QQ => El::Rat(Rational::from_int(n.clone())),
            Dom::FF(f) => {
                rsympy_num::limit::tick();
                El::Ff(n.py_mod(&f.modulus).expect("a positive modulus"))
            }
            Dom::ZZI => gz(n.clone(), Int::ZERO),
            Dom::QQI => gq(Rational::from_int(n.clone()), Rational::ZERO),
            Dom::RR(p) => El::real(mpf::from_int(n, *p, N)),
            Dom::CC(p) => El::Cplx(Box::new((mpf::from_int(n, *p, N), mpf::FZERO))),
            Dom::Alg(_) => El::Alg(dup_strip(vec![Dom::QQ.from_int(n)])),
            Dom::Ext(e) => e.reduce(&dup_strip(vec![e.domain.from_int(n)])),
            Dom::Poly(r) => El::Poly(Box::new(r.ground_new(r.domain.from_int(n)))),
            Dom::Frac(r) => El::Frac(Box::new(FracElem::new_raw(
                r,
                r.ground_new(r.domain.from_int(n)),
                r.one(),
            ))),
            Dom::EX(ops) | Dom::EXRAW(ops) => El::Ex(ops.integer(n)),
        }
    }

    pub fn from_i64(&self, n: i64) -> El {
        self.from_int(&Int::from(n))
    }

    /// `FiniteField.to_int(a)`.
    pub fn ff_to_int(&self, a: &El) -> Int {
        let (Dom::FF(f), El::Ff(v)) = (self, a) else {
            panic!("ff_to_int of {a:?} in {self:?}")
        };
        let half = f.modulus.floor_div(&Int::from(2)).expect("2");
        if f.symmetric && *v > half {
            v - &f.modulus
        } else {
            v.clone()
        }
    }

    pub fn is_zero(&self, a: &El) -> bool {
        !a.truthy()
    }

    pub fn is_one(&self, a: &El) -> bool {
        match (self, a) {
            (Dom::ZZ, El::Int(n)) => n.is_one(),
            (Dom::QQ, El::Rat(q)) => q.is_integer() && q.numer().is_one(),
            _ => *a == self.one(),
        }
    }

    pub fn sign(&self, which: Sign, a: &El) -> bool {
        let by = |s: i32| match which {
            Sign::Positive => s > 0,
            Sign::Negative => s < 0,
            Sign::NonPositive => s <= 0,
            Sign::NonNegative => s >= 0,
        };
        match (self, a) {
            (_, El::Int(n)) => by(n.signum()),
            (_, El::Rat(q)) => by(q.signum()),
            (_, El::Ff(v)) => match which {
                Sign::Positive => !v.is_zero(),
                Sign::Negative => false,
                Sign::NonPositive => v.is_zero(),
                Sign::NonNegative => true,
            },
            (_, El::GaussZ(_) | El::GaussQ(_) | El::Cplx(_)) => false,
            (_, El::Real(x)) => !x.is_nan() && by(mpf::mpf_sign(x)),
            // K.dom.is_...(a.LC())
            (Dom::Alg(_), El::Alg(v)) => Dom::QQ.sign(which, v.first().unwrap_or(&Dom::QQ.zero())),
            (Dom::Poly(r), El::Poly(p)) => r.domain.sign(which, &p.lc()),
            (Dom::Frac(r), El::Frac(f)) => r.domain.sign(which, &f.numer.lc()),
            (Dom::Ext(_), _) => match which {
                Sign::Negative => false,
                _ => no_operator(self, "<"),
            },
            (Dom::EX(ops), El::Ex(e)) => ops.sign(false, which, e),
            (Dom::EXRAW(ops), El::Ex(e)) => ops.sign(true, which, e),
            _ => panic!("{a:?} is not in {self:?}"),
        }
    }

    pub fn is_negative(&self, a: &El) -> bool {
        self.sign(Sign::Negative, a)
    }
    pub fn is_positive(&self, a: &El) -> bool {
        self.sign(Sign::Positive, a)
    }
    pub fn is_nonnegative(&self, a: &El) -> bool {
        self.sign(Sign::NonNegative, a)
    }
    pub fn is_nonpositive(&self, a: &El) -> bool {
        self.sign(Sign::NonPositive, a)
    }

    /// `a < b` and the like, where the elements have an order.
    pub fn cmp(&self, a: &El, b: &El) -> Ordering {
        match (self, a, b) {
            (_, El::Int(a), El::Int(b)) | (_, El::Ff(a), El::Ff(b)) => a.cmp(b),
            (_, El::Rat(a), El::Rat(b)) => a.cmp(b),
            (_, El::Real(a), El::Real(b)) => mpf::mpf_cmp(a, b).cmp(&0),
            // GaussianElement.__lt__
            (_, El::GaussZ(a), El::GaussZ(b)) => (&a.1, &a.0).cmp(&(&b.1, &b.0)),
            (_, El::GaussQ(a), El::GaussQ(b)) => (&a.1, &a.0).cmp(&(&b.1, &b.0)),
            (_, El::Alg(a), El::Alg(b)) => cmp_nested(&Dom::QQ, a, b),
            (Dom::Poly(r), El::Poly(a), El::Poly(b)) => a.sort_cmp(b, r),
            (Dom::Frac(r), El::Frac(a), El::Frac(b)) => a
                .denom
                .sort_cmp(&b.denom, r)
                .then_with(|| a.numer.sort_cmp(&b.numer, r)),
            (Dom::EX(ops), El::Ex(a), El::Ex(b)) => ops.cmp(false, a, b),
            (Dom::EXRAW(ops), El::Ex(a), El::Ex(b)) => ops.cmp(true, a, b),
            _ => no_operator(self, "<"),
        }
    }

    /// What Python makes of an operator on elements of which some are plain
    /// `int`s, as matrices over QQ may hold.
    fn mixed<'a>(&self, a: &'a El, b: &'a El) -> Option<Mixed<'a>> {
        match (self, a, b) {
            (_, El::Int(a), El::Int(b)) => Some(Mixed::Ints(a, b)),
            (Dom::QQ, El::Int(n), El::Rat(_)) => Some(Mixed::Both(self.from_int(n), b.clone())),
            (Dom::QQ, El::Rat(_), El::Int(n)) => Some(Mixed::Both(a.clone(), self.from_int(n))),
            _ => None,
        }
    }

    /// `MPQ(a)`, for an element of QQ that may be an `int`.
    fn as_rational<'a>(&self, a: &'a El) -> Cow<'a, El> {
        match (self, a) {
            (Dom::QQ, El::Int(n)) => Cow::Owned(self.from_int(n)),
            _ => Cow::Borrowed(a),
        }
    }

    pub fn add(&self, a: &El, b: &El) -> El {
        match (self, a, b) {
            (Dom::ZZ, El::Int(a), El::Int(b)) => El::Int(a + b),
            (Dom::QQ, El::Rat(a), El::Rat(b)) => El::Rat(a + b),
            (Dom::FF(_), El::Ff(a), El::Ff(b)) => self.from_int(&(a + b)),
            (_, El::GaussZ(a), El::GaussZ(b)) => gz(&a.0 + &b.0, &a.1 + &b.1),
            (_, El::GaussQ(a), El::GaussQ(b)) => gq(&a.0 + &b.0, &a.1 + &b.1),
            (Dom::RR(p), El::Real(a), El::Real(b)) => El::real(mpf::mpf_add(a, b, *p, N)),
            (Dom::CC(p), El::Cplx(a), El::Cplx(b)) => El::Cplx(Box::new(mpf::mpc_add(a, b, *p, N))),
            (Dom::Alg(_), El::Alg(a), El::Alg(b)) => El::Alg(dup_add(a, b, &Dom::QQ)),
            (Dom::Ext(k), El::Ext(a), El::Ext(b)) => k.add(a, b),
            (_, El::Poly(a), El::Poly(b)) => El::Poly(Box::new(a.add(b))),
            (_, El::Frac(a), El::Frac(b)) => El::Frac(Box::new(a.add(b))),
            (Dom::EX(o), El::Ex(a), El::Ex(b)) => El::Ex(o.binary(false, ExBin::Add, a, b)),
            (Dom::EXRAW(o), El::Ex(a), El::Ex(b)) => El::Ex(o.binary(true, ExBin::Add, a, b)),
            _ => match self.mixed(a, b) {
                Some(Mixed::Ints(a, b)) => El::Int(a + b),
                Some(Mixed::Both(a, b)) => self.add(&a, &b),
                None => panic!("{a:?} + {b:?} in {self:?}"),
            },
        }
    }

    pub fn sub(&self, a: &El, b: &El) -> El {
        match (self, a, b) {
            (Dom::ZZ, El::Int(a), El::Int(b)) => El::Int(a - b),
            (Dom::QQ, El::Rat(a), El::Rat(b)) => El::Rat(a - b),
            (Dom::FF(_), El::Ff(a), El::Ff(b)) => self.from_int(&(a - b)),
            (_, El::GaussZ(a), El::GaussZ(b)) => gz(&a.0 - &b.0, &a.1 - &b.1),
            (_, El::GaussQ(a), El::GaussQ(b)) => gq(&a.0 - &b.0, &a.1 - &b.1),
            (Dom::RR(p), El::Real(a), El::Real(b)) => El::real(mpf::mpf_sub(a, b, *p, N)),
            (Dom::CC(p), El::Cplx(a), El::Cplx(b)) => El::Cplx(Box::new(mpf::mpc_sub(a, b, *p, N))),
            (Dom::Alg(_), El::Alg(a), El::Alg(b)) => El::Alg(dup_sub(a, b, &Dom::QQ)),
            (Dom::Ext(k), El::Ext(a), El::Ext(b)) => k.sub(a, b),
            (_, El::Poly(a), El::Poly(b)) => El::Poly(Box::new(a.sub(b))),
            (_, El::Frac(a), El::Frac(b)) => El::Frac(Box::new(a.sub(b))),
            (Dom::EX(o), El::Ex(a), El::Ex(b)) => El::Ex(o.binary(false, ExBin::Sub, a, b)),
            (Dom::EXRAW(o), El::Ex(a), El::Ex(b)) => El::Ex(o.binary(true, ExBin::Sub, a, b)),
            _ => match self.mixed(a, b) {
                Some(Mixed::Ints(a, b)) => El::Int(a - b),
                Some(Mixed::Both(a, b)) => self.sub(&a, &b),
                None => panic!("{a:?} - {b:?} in {self:?}"),
            },
        }
    }

    pub fn mul(&self, a: &El, b: &El) -> El {
        match (self, a, b) {
            (Dom::ZZ, El::Int(a), El::Int(b)) => El::Int(a * b),
            (Dom::QQ, El::Rat(a), El::Rat(b)) => El::Rat(a * b),
            (Dom::FF(_), El::Ff(a), El::Ff(b)) => self.from_int(&(a * b)),
            (_, El::GaussZ(a), El::GaussZ(b)) => {
                gz(&a.0 * &b.0 - &a.1 * &b.1, &a.0 * &b.1 + &a.1 * &b.0)
            }
            (_, El::GaussQ(a), El::GaussQ(b)) => gq(
                &(&a.0 * &b.0) - &(&a.1 * &b.1),
                &(&a.0 * &b.1) + &(&a.1 * &b.0),
            ),
            (Dom::RR(p), El::Real(a), El::Real(b)) => El::real(mpf::mpf_mul(a, b, *p, N)),
            (Dom::CC(p), El::Cplx(a), El::Cplx(b)) => El::Cplx(Box::new(mpf::mpc_mul(a, b, *p, N))),
            (Dom::Alg(k), El::Alg(a), El::Alg(b)) => {
                El::Alg(dup_rem(&dup_mul(a, b, &Dom::QQ), &k.modulus, &Dom::QQ))
            }
            (Dom::Ext(k), El::Ext(a), El::Ext(b)) => k.mul(a, b),
            (_, El::Poly(a), El::Poly(b)) => El::Poly(Box::new(a.mul(b))),
            (_, El::Frac(a), El::Frac(b)) => El::Frac(Box::new(a.mul(b))),
            (Dom::EX(o), El::Ex(a), El::Ex(b)) => El::Ex(o.binary(false, ExBin::Mul, a, b)),
            (Dom::EXRAW(o), El::Ex(a), El::Ex(b)) => El::Ex(o.binary(true, ExBin::Mul, a, b)),
            _ => match self.mixed(a, b) {
                Some(Mixed::Ints(a, b)) => El::Int(a * b),
                Some(Mixed::Both(a, b)) => self.mul(&a, &b),
                None => panic!("{a:?} * {b:?} in {self:?}"),
            },
        }
    }

    /// `s + sum(x*y)`: the same as [`Dom::add`] and [`Dom::mul`] in this order.
    pub fn add_products<'a>(&self, s: El, pairs: impl Iterator<Item = (&'a El, &'a El)>) -> El {
        let is_zero = |x: &El| match x {
            El::Int(n) => n.is_zero(),
            El::Poly(p) => p.is_zero(),
            _ => false,
        };
        let mut s = s;
        for (x, y) in pairs {
            s = match (s, x, y) {
                (s @ El::Int(_), El::Int(_), El::Int(_))
                | (s @ El::Poly(_), El::Poly(_), El::Poly(_))
                    if is_zero(x) || is_zero(y) =>
                {
                    s
                }
                (El::Poly(mut s), El::Poly(x), El::Poly(y)) => {
                    s.add_in_place(&x.mul(y));
                    El::Poly(s)
                }
                (s, x, y) => self.add(&s, &self.mul(x, y)),
            };
        }
        s
    }

    pub fn neg(&self, a: &El) -> El {
        match (self, a) {
            (_, El::Int(a)) => El::Int(-a),
            (_, El::Rat(a)) => El::Rat(-a),
            (_, El::Ff(a)) => self.from_int(&-a),
            (_, El::GaussZ(a)) => gz(-&a.0, -&a.1),
            (_, El::GaussQ(a)) => gq(-&a.0, -&a.1),
            (Dom::RR(p), El::Real(a)) => El::real(mpf::mpf_neg(a, *p, N)),
            (Dom::CC(p), El::Cplx(a)) => El::Cplx(Box::new(mpf::mpc_neg(a, *p, N))),
            (_, El::Alg(a)) => El::Alg(dup_neg(a, &Dom::QQ)),
            (Dom::Ext(k), El::Ext(a)) => k.neg(a),
            (_, El::Poly(a)) => El::Poly(Box::new(a.neg())),
            (_, El::Frac(a)) => El::Frac(Box::new(a.neg())),
            (Dom::EX(o), El::Ex(a)) => El::Ex(o.neg(false, a)),
            (Dom::EXRAW(o), El::Ex(a)) => El::Ex(o.neg(true, a)),
            _ => panic!("-{a:?} in {self:?}"),
        }
    }

    /// `K.abs(a)`.
    pub fn abs(&self, a: &El) -> El {
        match (self, a) {
            (_, El::Int(a)) => El::Int(a.abs()),
            (_, El::Rat(a)) => El::Rat(a.abs()),
            (Dom::RR(p), El::Real(a)) => El::real(mpf::mpf_abs(a, *p, N)),
            (Dom::EX(o), El::Ex(a)) => El::Ex(o.abs(false, a)),
            (Dom::EXRAW(o), El::Ex(a)) => El::Ex(o.abs(true, a)),
            (Dom::CC(_), _) => not_ported("abs of an element of CC (an element of RR)"),
            _ => raise(
                Kind::TypeError,
                format!("bad operand type for abs(): an element of {self:?}"),
            ),
        }
    }

    /// `a**n`.
    pub fn pow(&self, a: &El, n: i64) -> El {
        let zd = |r: Result<Rational, _>| r.unwrap_or_else(|_| zero_div());
        match (self, a) {
            (Dom::ZZ | Dom::QQ, El::Int(a)) => {
                if n < 0 {
                    not_ported("a negative power of an int (a float)");
                }
                El::Int(a.pow(n as u64))
            }
            (_, El::Rat(a)) => El::Rat(zd(a.pow(n))),
            (Dom::FF(f), El::Ff(v)) => {
                if n == 0 {
                    return self.one();
                }
                let v = if n < 0 { self.ff_invert(v) } else { v.clone() };
                let e = Int::from(n.unsigned_abs());
                El::Ff(v.pow_mod(&e, &f.modulus).expect("a positive modulus"))
            }
            (Dom::ZZI, _) if n < 0 => {
                let q = Dom::QQI.convert_from(a, self);
                Dom::QQI.pow(&q, n)
            }
            (Dom::ZZI | Dom::QQI | Dom::Alg(_), _) => {
                let base = if n < 0 {
                    self.truediv(&self.one(), a)
                } else {
                    a.clone()
                };
                self.binary_pow(base, n.unsigned_abs())
            }
            (Dom::RR(p), El::Real(a)) => {
                El::real(mpf::mpf_pow_int(a, &Int::from(n), *p, N).unwrap_or_else(|e| mpf_err(e)))
            }
            (Dom::CC(p), El::Cplx(a)) => El::Cplx(Box::new(
                mpf::mpc_pow_int(a, &Int::from(n), *p, N).unwrap_or_else(|e| mpf_err(e)),
            )),
            (Dom::Ext(k), El::Ext(a)) => k.pow(a, n),
            (_, El::Poly(a)) => El::Poly(Box::new(a.pow(n))),
            (_, El::Frac(a)) => El::Frac(Box::new(a.pow(n))),
            (Dom::EX(o), El::Ex(a)) => El::Ex(o.pow(false, a, n)),
            (Dom::EXRAW(o), El::Ex(a)) => El::Ex(o.pow(true, a, n)),
            _ => panic!("{a:?}**{n} in {self:?}"),
        }
    }

    fn binary_pow(&self, mut base: El, mut n: u64) -> El {
        let mut out = self.one();
        while n > 0 {
            if n & 1 == 1 {
                out = self.mul(&out, &base);
            }
            n >>= 1;
            if n > 0 {
                base = self.mul(&base, &base);
            }
        }
        out
    }

    /// `ZZ.invert(value, mod)`.
    fn ff_invert(&self, v: &Int) -> Int {
        let Dom::FF(f) = self else { unreachable!() };
        zz_invert(v, &f.modulus)
    }

    /// `a / b`, Python's operator.
    pub fn truediv(&self, a: &El, b: &El) -> El {
        match (self, a, b) {
            (Dom::ZZ, ..) => not_ported("int / int (a float)"),
            (_, El::Rat(a), El::Rat(b)) => El::Rat(a.div(b).unwrap_or_else(|_| zero_div())),
            (Dom::FF(_), El::Ff(a), El::Ff(b)) => self.from_int(&(a * &self.ff_invert(b))),
            (Dom::ZZI, ..) => {
                let q = |x| Dom::QQI.convert_from(x, self);
                Dom::QQI.truediv(&q(a), &q(b))
            }
            (_, El::GaussQ(a), El::GaussQ(b)) => {
                let c = &(&b.0 * &b.0) + &(&b.1 * &b.1);
                let q = |n: Rational| n.div(&c).unwrap_or_else(|_| zero_div());
                gq(
                    q(&(&a.0 * &b.0) + &(&a.1 * &b.1)),
                    q(&(&a.1 * &b.0) - &(&a.0 * &b.1)),
                )
            }
            (Dom::RR(p), El::Real(a), El::Real(b)) => {
                El::real(mpf::mpf_div(a, b, *p, N).unwrap_or_else(|e| mpf_err(e)))
            }
            (Dom::CC(p), El::Cplx(a), El::Cplx(b)) => El::Cplx(Box::new(
                mpf::mpc_div(a, b, *p, N).unwrap_or_else(|e| mpf_err(e)),
            )),
            (Dom::Alg(k), El::Alg(_), El::Alg(b)) => {
                let inv = crate::euclidtools::dup_invert(b, &k.modulus, &Dom::QQ);
                self.mul(a, &El::Alg(inv))
            }
            (Dom::Ext(k), El::Ext(a), El::Ext(b)) => k.truediv(a, b),
            (_, El::Poly(a), El::Poly(b)) => El::Poly(Box::new(a.exquo(b))),
            (_, El::Frac(a), El::Frac(b)) => El::Frac(Box::new(a.div(b))),
            (Dom::EX(o), El::Ex(a), El::Ex(b)) => El::Ex(o.binary(false, ExBin::Div, a, b)),
            (Dom::EXRAW(o), El::Ex(a), El::Ex(b)) => El::Ex(o.binary(true, ExBin::Div, a, b)),
            (Dom::QQ, El::Int(_), El::Int(_)) => not_ported("int / int (a float)"),
            _ => match self.mixed(a, b) {
                Some(Mixed::Both(a, b)) => self.truediv(&a, &b),
                _ => panic!("{a:?} / {b:?} in {self:?}"),
            },
        }
    }

    /// `divmod(a, b)`, `a // b` and `a % b`: Python's operators.
    pub fn divmod(&self, a: &El, b: &El) -> (El, El) {
        match (a, b) {
            (El::Int(a), El::Int(b)) => {
                let (q, r) = a.div_mod(b).unwrap_or_else(|_| zero_div());
                (El::Int(q), El::Int(r))
            }
            (El::Rat(a), El::Rat(b)) => {
                let q = a.div(b).unwrap_or_else(|_| zero_div()).floor();
                let r = a - &(b * &Rational::from_int(q.clone()));
                (El::Int(q), El::Rat(r))
            }
            (El::GaussZ(x), El::GaussZ(y)) => {
                if !b.truthy() {
                    zero_div();
                }
                let c = &y.0 * &y.0 + &y.1 * &y.1;
                let re = &x.0 * &y.0 + &x.1 * &y.1;
                let im = &x.1 * &y.0 - &x.0 * &y.1;
                let two = Int::from(2);
                let c2 = &c * &two;
                let near = |n: Int| (&n * &two + &c).floor_div(&c2).expect("nonzero");
                let q = gz(near(re), near(im));
                let r = self.sub(a, &self.mul(&q, b));
                (q, r)
            }
            (El::GaussQ(_), El::GaussQ(_)) => (self.truediv(a, b), self.zero()),
            (El::Poly(f), El::Poly(g)) => {
                let (q, r) = f.div(g);
                (El::Poly(Box::new(q)), El::Poly(Box::new(r)))
            }
            _ => no_operator(self, "divmod()"),
        }
    }

    pub fn floordiv(&self, a: &El, b: &El) -> El {
        match self {
            Dom::EXRAW(_) => not_ported("// in EXRAW"),
            Dom::Ext(_) => self.truediv(a, b),
            _ => self.divmod(a, b).0,
        }
    }

    pub fn pymod(&self, a: &El, b: &El) -> El {
        match (self, a, b) {
            (Dom::FF(_), El::Ff(a), El::Ff(b)) => {
                El::Ff(a.py_mod(b).unwrap_or_else(|_| zero_div()))
            }
            (Dom::RR(p), El::Real(a), El::Real(b)) => {
                El::real(mpf::mpf_mod(a, b, *p, N).unwrap_or_else(|e| mpf_err(e)))
            }
            (Dom::EXRAW(_), ..) => not_ported("% in EXRAW"),
            (Dom::Ext(k), El::Ext(a), El::Ext(b)) => k.rem(a, b),
            (Dom::Alg(_), El::Alg(f), El::Alg(g)) => {
                // ANP.rem: 0 if their polynomials have no common factor
                let qq = &Dom::QQ;
                if crate::euclidtools::dup_half_gcdex(f, g, qq).1 != [qq.one()] {
                    raise(Kind::NotInvertible, "zero divisor");
                }
                self.zero()
            }
            (Dom::QQ, ..) => raise(
                Kind::TypeError,
                "unsupported operand type(s) for %: 'PythonMPQ' and 'PythonMPQ'",
            ),
            (_, El::Poly(f), El::Poly(g)) => El::Poly(Box::new(f.rem(std::slice::from_ref(g)))),
            _ => self.divmod(a, b).1,
        }
    }

    // ----- division as the domain does it -----

    pub fn exquo(&self, a: &El, b: &El) -> El {
        if let (Dom::Ext(k), El::Ext(a), El::Ext(b)) = (self, a, b) {
            return k.exquo(a, b);
        }
        if self.has_field_methods() {
            return self.truediv(&self.as_rational(a), &self.as_rational(b));
        }
        let (q, r) = self.divmod(a, b);
        if r.truthy() {
            raise(
                Kind::ExactQuotientFailed,
                format!("{b:?} does not divide {a:?} in {self:?}"),
            );
        }
        q
    }

    /// A method that `Domain` leaves to its subclasses, and
    /// `FiniteExtension` does not have.
    fn no_ext_method(&self, name: &str) {
        if self.is_ext() {
            raise(Kind::NotImplementedError, format!("{name} in {self:?}"));
        }
    }

    /// Whether the class is a `Field` (`GF(6)` is one, though not a field).
    fn has_field_methods(&self) -> bool {
        !matches!(self, Dom::ZZ | Dom::ZZI | Dom::Poly(_))
    }

    pub fn quo(&self, a: &El, b: &El) -> El {
        if self.is_ext() {
            return self.exquo(a, b);
        }
        if self.has_field_methods() {
            self.truediv(&self.as_rational(a), &self.as_rational(b))
        } else {
            self.floordiv(a, b)
        }
    }

    pub fn rem(&self, a: &El, b: &El) -> El {
        self.no_ext_method("rem");
        if self.has_field_methods() {
            self.zero()
        } else {
            self.pymod(a, b)
        }
    }

    pub fn div(&self, a: &El, b: &El) -> (El, El) {
        self.no_ext_method("div");
        if self.has_field_methods() {
            let q = self.truediv(&self.as_rational(a), &self.as_rational(b));
            (q, self.zero())
        } else {
            self.divmod(a, b)
        }
    }

    /// `K.invert(a, b)`: the inverse of a modulo b.
    pub fn invert(&self, a: &El, b: &El) -> El {
        self.no_ext_method("invert");
        let (s, _, h) = self.gcdex(a, b);
        if self.is_one(&h) {
            self.pymod(&s, b)
        } else {
            raise(Kind::NotInvertible, "zero divisor")
        }
    }

    /// `K.revert(a)`.
    pub fn revert(&self, a: &El) -> El {
        self.no_ext_method("revert");
        if self.has_field_methods() {
            if self.is_alg() && a.truthy() {
                raise(
                    Kind::TypeError,
                    "unsupported operand type(s) for /: 'int' and 'ANP'",
                );
            }
            if a.truthy() {
                self.truediv(&self.one(), a)
            } else {
                raise(Kind::NotReversible, "zero is not reversible")
            }
        } else if self.is_one(a) || self.is_one(&self.neg(a)) {
            a.clone()
        } else {
            raise(Kind::NotReversible, "only units are reversible in a ring")
        }
    }

    pub fn is_unit(&self, a: &El) -> bool {
        match (self, a) {
            (Dom::Poly(r), El::Poly(p)) => {
                p.is_ground() && r.domain.is_unit(&r.domain.convert_from(a, self))
            }
            (Dom::Ext(k), El::Ext(a)) => k.is_unit(a) == Some(true),
            _ if self.has_field_methods() => a.truthy(),
            _ => catch(&[Kind::NotReversible], || self.revert(a)).is_ok(),
        }
    }

    pub fn numer(&self, a: &El) -> El {
        self.no_ext_method("numer");
        match (self, a) {
            (_, El::Rat(q)) => El::Int(q.numer().clone()),
            (Dom::QQI, _) => {
                let d = Dom::QQI.convert_from(&self.denom(a), &Dom::ZZI);
                Dom::ZZI.convert_from(&self.mul(a, &d), &Dom::QQI)
            }
            (_, El::Frac(f)) => El::Poly(Box::new(f.numer.clone())),
            (Dom::EX(o), El::Ex(e)) => El::Ex(o.numer_denom(e).0),
            _ => a.clone(),
        }
    }

    pub fn denom(&self, a: &El) -> El {
        self.no_ext_method("denom");
        match (self, a) {
            (_, El::Rat(q)) => El::Int(q.denom().clone()),
            (Dom::QQI, El::GaussQ(z)) => gz(int_lcm(z.0.denom(), z.1.denom()), Int::ZERO),
            (_, El::Frac(f)) => El::Poly(Box::new(f.denom.clone())),
            (Dom::EX(o), El::Ex(e)) => El::Ex(o.numer_denom(e).1),
            (_, El::Int(_)) => El::int(1),
            _ => self.one(),
        }
    }

    /// `GaussianIntegerRing.normalize(d)`: the unit that makes d canonical.
    fn gauss_unit(&self, d: &El) -> El {
        let (x, y) = match d {
            El::GaussZ(z) => (z.0.signum(), z.1.signum()),
            El::GaussQ(z) => (z.0.signum(), z.1.signum()),
            _ => unreachable!(),
        };
        let quadrant = if y > 0 {
            if x > 0 { 0 } else { 1 }
        } else if y < 0 {
            if x < 0 { 2 } else { 3 }
        } else if x >= 0 {
            0
        } else {
            2
        };
        // units[-quadrant] of (1, I, -1, -I)
        let (x, y) = [(1, 0), (0, -1), (-1, 0), (0, 1)][quadrant];
        let z = gz(Int::from(x), Int::from(y));
        if matches!(self, Dom::QQI) {
            self.convert_from(&z, &Dom::ZZI)
        } else {
            z
        }
    }

    pub fn canonical_unit(&self, a: &El) -> El {
        match (self, a) {
            (Dom::ZZI | Dom::QQI, _) => self.gauss_unit(a),
            (Dom::Poly(r), El::Poly(p)) => {
                El::Poly(Box::new(r.ground_new(r.domain.canonical_unit(&p.lc()))))
            }
            _ if self.is_negative(a) => self.neg(&self.one()),
            _ => self.one(),
        }
    }

    pub fn gcd(&self, a: &El, b: &El) -> El {
        self.no_ext_method("gcd");
        match (self, a, b) {
            (_, El::Int(a), El::Int(b)) => El::Int(a.gcd(b)),
            (Dom::ZZI, ..) => {
                let (mut a, mut b) = (a.clone(), b.clone());
                while b.truthy() {
                    let r = self.pymod(&a, &b);
                    (a, b) = (b, r);
                }
                self.mul(&a, &self.gauss_unit(&a))
            }
            (Dom::Poly(_), El::Poly(a), El::Poly(b)) => El::Poly(Box::new(a.gcd(b))),
            (Dom::QQ | Dom::QQI | Dom::Frac(_), ..) => {
                let ring = self.get_ring();
                let p = ring.gcd(&self.numer(a), &self.numer(b));
                let q = ring.lcm(&self.denom(a), &self.denom(b));
                self.truediv(&self.convert_from(&p, &ring), &self.convert_from(&q, &ring))
            }
            _ => self.one(),
        }
    }

    pub fn lcm(&self, a: &El, b: &El) -> El {
        self.no_ext_method("lcm");
        match (self, a, b) {
            (_, El::Int(a), El::Int(b)) => El::Int(int_lcm(a, b)),
            (Dom::ZZI, ..) => self.floordiv(&self.mul(a, b), &self.gcd(a, b)),
            (Dom::Poly(_), El::Poly(a), El::Poly(b)) => El::Poly(Box::new(a.lcm(b))),
            (Dom::QQ | Dom::QQI | Dom::Frac(_), ..) => {
                let ring = self.get_ring();
                let p = ring.lcm(&self.numer(a), &self.numer(b));
                let q = ring.gcd(&self.denom(a), &self.denom(b));
                self.truediv(&self.convert_from(&p, &ring), &self.convert_from(&q, &ring))
            }
            (Dom::EX(o), El::Ex(a), El::Ex(b)) => El::Ex(o.binary(false, ExBin::Lcm, a, b)),
            _ => self.mul(a, b),
        }
    }

    /// `K.gcdex(a, b)`: `(s, t, h)` with `s*a + t*b = h`.
    pub fn gcdex(&self, a: &El, b: &El) -> (El, El, El) {
        self.no_ext_method("gcdex");
        match (self, a, b) {
            (_, El::Int(a), El::Int(b)) => {
                let (g, x, y) = rsympy_ntheory::gcdext(a, b);
                (El::Int(x), El::Int(y), El::Int(g))
            }
            (Dom::ZZI, ..) => {
                let (mut a, mut b) = (a.clone(), b.clone());
                let (mut xa, mut xb) = (self.one(), self.zero());
                let (mut ya, mut yb) = (self.zero(), self.one());
                while b.truthy() {
                    let q = self.floordiv(&a, &b);
                    let next = |u: &El, v: &El| self.sub(u, &self.mul(&q, v));
                    let (r, x, y) = (next(&a, &b), next(&xa, &xb), next(&ya, &yb));
                    (a, b) = (b, r);
                    (xa, xb) = (xb, x);
                    (ya, yb) = (yb, y);
                }
                let u = self.gauss_unit(&a);
                (self.mul(&xa, &u), self.mul(&ya, &u), self.mul(&a, &u))
            }
            (Dom::Poly(_), El::Poly(a), El::Poly(b)) => {
                let (s, t, h) = a.gcdex(b);
                let p = |x| El::Poly(Box::new(x));
                (p(s), p(t), p(h))
            }
            _ => {
                let d = self.gcd(a, b);
                if a.truthy() {
                    (self.truediv(&d, a), self.zero(), d)
                } else if b.truthy() {
                    (self.zero(), self.truediv(&d, b), d)
                } else {
                    (self.zero(), self.one(), self.zero())
                }
            }
        }
    }

    pub fn half_gcdex(&self, a: &El, b: &El) -> (El, El) {
        let (s, _, h) = self.gcdex(a, b);
        (s, h)
    }

    /// `K.cofactors(a, b)`: the gcd and the two quotients.
    pub fn cofactors(&self, a: &El, b: &El) -> (El, El, El) {
        let g = self.gcd(a, b);
        let (x, y) = (self.quo(a, &g), self.quo(b, &g));
        (g, x, y)
    }

    /// `K.sum(items)` (EXRAW adds them all at once).
    pub fn sum(&self, items: &[El]) -> El {
        if self.is_exraw() {
            let Dom::EXRAW(ops) = self else {
                unreachable!("just asked")
            };
            let items = items.iter().filter_map(|e| match e {
                El::Ex(e) => Some(e.clone()),
                _ => None,
            });
            let items: Vec<Obj> = items.collect();
            return El::Ex(ops.sum(&items));
        }
        items.iter().fold(self.zero(), |a, b| self.add(&a, b))
    }

    pub fn is_square(&self, a: &El) -> bool {
        match (self, a) {
            (_, El::Int(n)) => rsympy_ntheory::is_square(n),
            (_, El::Rat(q)) => {
                rsympy_ntheory::is_square(q.numer()) && rsympy_ntheory::is_square(q.denom())
            }
            (Dom::FF(f), El::Ff(v)) => {
                let poly = [Int::ONE, Int::ZERO, (-v).py_mod(&f.modulus).expect("p > 0")];
                !gf::gf_irred_p_rabin(&poly, &f.modulus)
            }
            (_, El::Real(x)) => mpf::mpf_ge(x, &mpf::FZERO),
            (_, El::Cplx(_)) => true,
            _ => raise(Kind::NotImplementedError, "is_square"),
        }
    }

    /// `K.exsqrt(a)`: a square root in the domain, if there is one.
    pub fn exsqrt(&self, a: &El) -> Option<El> {
        let root = |n: &Int| {
            if n.is_negative() {
                return None;
            }
            let (r, rem) = rsympy_ntheory::sqrtrem(n);
            rem.is_zero().then_some(r)
        };
        match (self, a) {
            (_, El::Int(n)) => root(n).map(El::Int),
            (_, El::Rat(q)) => {
                let (p, q) = (root(q.numer())?, root(q.denom())?);
                Some(El::Rat(Rational::new(p, q).expect("nonzero")))
            }
            (Dom::FF(f), El::Ff(v)) => {
                if f.modulus == Int::from(2) || v.is_zero() {
                    return Some(a.clone());
                }
                let poly = [Int::ONE, Int::ZERO, (-v).py_mod(&f.modulus).expect("p > 0")];
                let half = f.modulus.floor_div(&Int::from(2)).expect("2");
                gf::gf_zassenhaus(&poly, &f.modulus)
                    .into_iter()
                    .find(|g| g.len() == 2 && g[1] <= half)
                    .map(|g| self.from_int(&g[1]))
            }
            (Dom::RR(p), El::Real(x)) => mpf::mpf_ge(x, &mpf::FZERO).then(|| {
                El::real(mpf::mpf_pow(x, &mpf::FHALF, *p, N).unwrap_or_else(|e| mpf_err(e)))
            }),
            (Dom::CC(p), El::Cplx(z)) => Some(El::Cplx(Box::new(
                mpf::mpc_pow_mpf(z, &mpf::FHALF, *p, N).unwrap_or_else(|e| mpf_err(e)),
            ))),
            _ => raise(Kind::NotImplementedError, "exsqrt"),
        }
    }

    /// `RealField.to_rational(x)`.
    pub fn rr_to_rational(&self, x: &Mpf) -> (Int, Int) {
        let (Dom::RR(prec) | Dom::CC(prec)) = self else {
            panic!("to_rational in {self:?}")
        };
        let max = (&Int::ONE << *prec as u64)
            .floor_div(&Int::from(200))
            .expect("200")
            .max(Int::from(99));
        let (p, q) = mpf::to_rational(x).unwrap_or_else(|e| mpf_err(e));
        if q <= max {
            return (p, q);
        }
        let (mut p0, mut q0, mut p1, mut q1) = (Int::ZERO, Int::ONE, Int::ONE, Int::ZERO);
        let (mut n, mut d) = (p.clone(), q.clone());
        loop {
            let a = n.floor_div(&d).expect("nonzero");
            let q2 = &q0 + &(&a * &q1);
            if q2 > max {
                break;
            }
            let p2 = &p0 + &(&a * &p1);
            (p0, q0, p1, q1) = (p1, q1, p2, q2);
            let r = &n - &(&a * &d);
            (n, d) = (d, r);
        }
        let k = (&max - &q0).floor_div(&q1).expect("nonzero");
        let mk = |a: Int, b: Int| Rational::new(a, b).unwrap_or_else(|_| zero_div());
        let number = mk(p.clone(), q.clone());
        let bound1 = mk(&p0 + &(&k * &p1), &q0 + &(&k * &q1));
        let bound2 = mk(p1, q1);
        if bound2.is_zero() || bound1.is_zero() {
            (p, q)
        } else if (&bound2 - &number).abs() <= (&bound1 - &number).abs() {
            bound2.into_parts()
        } else {
            bound1.into_parts()
        }
    }

    // ----- conversion -----

    /// `K1.convert_from(a, K0)`.
    pub fn convert_from(&self, a: &El, k0: &Dom) -> El {
        self.try_convert(a, k0).unwrap_or_else(|| {
            raise(
                Kind::CoercionFailed,
                format!("Cannot convert {a:?} from {k0:?} to {self:?}"),
            )
        })
    }

    /// The `from_<K0>(a, K0)` method: `None` where it returns `None`.
    pub fn try_convert_from(&self, a: &El, k0: &Dom) -> Option<El> {
        self.try_convert(a, k0)
    }

    /// The same.
    fn try_convert(&self, a: &El, k0: &Dom) -> Option<El> {
        let missing = || -> ! {
            raise(
                Kind::AttributeError,
                format!("{self:?} has no conversion from {k0:?}"),
            )
        };
        let k1 = self;
        if let Dom::EX(ops) | Dom::EXRAW(ops) = k1 {
            return match k0 {
                Dom::Ext(e) if k1.is_ex() => e.convert_to(ext_rep(a), k1),
                Dom::EX(_) if k1.is_ex() => Some(a.clone()),
                Dom::EXRAW(_) if k1.is_exraw() => Some(a.clone()),
                // Domain.from_FF: None
                Dom::FF(_) if k1.is_ex() => None,
                Dom::EX(_) | Dom::EXRAW(_) => Some(a.clone()),
                _ => Some(El::Ex(ops.to_sympy(k0, a))),
            };
        }
        if let Dom::EX(ops) | Dom::EXRAW(ops) = k0 {
            let El::Ex(e) = a else { panic!("{a:?}") };
            return Some(ops.from_sympy(k1, e));
        }
        if let Dom::Ext(e) = k1 {
            return Some(e.convert_from(a, k0));
        }
        if let Dom::Ext(e) = k0 {
            return e.convert_to(ext_rep(a), k1);
        }
        // PolynomialRing and FractionField take numbers into their ground
        if let Dom::Poly(r) | Dom::Frac(r) = k1 {
            return convert_composite(k1, r, a, k0);
        }
        // Domain's own from_PolynomialRing and from_FractionField
        match (k0, a) {
            (Dom::Poly(r), El::Poly(p)) => {
                return p.is_ground().then(|| k1.convert_from(&p.lc(), &r.domain));
            }
            (Dom::Frac(_), _) => return None,
            (Dom::Alg(alg), El::Alg(v)) => match k1 {
                Dom::ZZ | Dom::QQ => {
                    let zero = Dom::QQ.zero();
                    return (v.len() <= 1)
                        .then(|| k1.convert_from(v.first().unwrap_or(&zero), &Dom::QQ));
                }
                Dom::FF(_) => return None,
                Dom::Alg(k) if k.ext == alg.ext => return Some(a.clone()),
                Dom::ZZI | Dom::QQI => {
                    let i = El::GaussQ(Box::new((Rational::ZERO, Rational::ONE)));
                    let ops = alg.ops;
                    return (alg.ext == ops.to_sympy(&Dom::QQI, &i))
                        .then(|| ops.from_sympy(k1, &ops.to_sympy(k0, a)));
                }
                // from_sympy(to_sympy(a)), evaluated first for RR and CC
                _ => return Some(alg.ops.from_sympy(k1, &alg.ops.to_sympy(k0, a))),
            },
            _ => {}
        }
        Some(match (k1, a) {
            (Dom::ZZ, El::Int(_)) => a.clone(),
            (Dom::ZZ, El::Rat(q)) => {
                if !q.is_integer() {
                    return None;
                }
                El::Int(q.numer().clone())
            }
            (Dom::ZZ, El::Ff(_)) => El::Int(k0.ff_to_int(a)),
            (Dom::ZZ, El::GaussZ(z)) => {
                if !z.1.is_zero() {
                    return None;
                }
                El::Int(z.0.clone())
            }
            (Dom::ZZ, El::GaussQ(_)) => missing(),
            (Dom::ZZ, El::Real(x)) => {
                let (p, q) = k0.rr_to_rational(x);
                if !q.is_one() {
                    return None;
                }
                El::Int(p)
            }
            (Dom::QQ, El::Int(n)) => El::Rat(Rational::from_int(n.clone())),
            (Dom::QQ, El::Rat(_)) => a.clone(),
            (Dom::QQ, El::GaussQ(z)) => {
                if !z.1.is_zero() {
                    return None;
                }
                El::Rat(z.0.clone())
            }
            (Dom::QQ, El::GaussZ(_)) => missing(),
            (Dom::QQ, El::Real(x)) => {
                let (p, q) = k0.rr_to_rational(x);
                El::Rat(Rational::new(p, q).unwrap_or_else(|_| zero_div()))
            }
            (Dom::FF(_), El::Int(n)) => k1.from_int(n),
            // (the value itself, not its symmetric form)
            (Dom::FF(_), El::Ff(n)) => k1.from_int(n),
            (Dom::FF(_), El::Rat(q)) => {
                if !q.is_integer() {
                    return None;
                }
                k1.from_int(q.numer())
            }
            (Dom::FF(_), El::Real(x)) => {
                let (p, q) = k0.rr_to_rational(x);
                if !q.is_one() {
                    return None;
                }
                k1.from_int(&p)
            }
            (Dom::FF(_), El::GaussZ(_) | El::GaussQ(_)) => missing(),
            (Dom::ZZI, El::Int(_)) => k1.from_int(a.as_int()),
            (Dom::ZZI, El::Rat(_)) => gz(Dom::ZZ.convert_from(a, k0).as_int().clone(), Int::ZERO),
            (Dom::ZZI, El::GaussZ(_)) | (Dom::QQI, El::GaussQ(_)) => a.clone(),
            (Dom::ZZI, El::GaussQ(z)) => {
                let i = |q: &Rational| {
                    Dom::ZZ
                        .convert_from(&El::Rat(q.clone()), &Dom::QQ)
                        .as_int()
                        .clone()
                };
                gz(i(&z.0), i(&z.1))
            }
            (Dom::QQI, El::Int(n)) => k1.from_int(n),
            (Dom::QQI, El::Rat(q)) => gq(q.clone(), Rational::ZERO),
            (Dom::QQI, El::GaussZ(z)) => gq(z.0.clone().into(), z.1.clone().into()),
            (Dom::QQI, El::Cplx(z)) => {
                let q = |x: &Mpf| {
                    let (p, q) = Dom::RR(53).rr_to_rational(&mpf::mpf_pos(x, 53, N));
                    Rational::new(p, q).unwrap_or_else(|_| zero_div())
                };
                gq(q(&z.0), q(&z.1))
            }
            (Dom::RR(p), El::Int(n)) => El::real(mpf::from_int(n, *p, N)),
            (Dom::RR(p), El::Rat(q)) => El::real(real_quotient(q, *p)),
            (Dom::RR(p), El::Real(x)) => El::real(mpf::mpf_pos(x, *p, N)),
            (Dom::RR(p), El::Cplx(z)) => {
                if z.1 != mpf::FZERO {
                    return None;
                }
                El::real(mpf::mpf_pos(&z.0, *p, N))
            }
            (Dom::RR(_), El::GaussZ(_) | El::GaussQ(_)) => missing(),
            (Dom::CC(_), El::Int(n)) => k1.from_int(n),
            (Dom::CC(p), El::Rat(q)) => El::Cplx(Box::new((real_quotient(q, *p), mpf::FZERO))),
            (Dom::CC(p), El::Real(x)) => El::Cplx(Box::new((mpf::mpf_pos(x, *p, N), mpf::FZERO))),
            (Dom::CC(p), El::Cplx(z)) => El::Cplx(Box::new(mpf::mpc_pos(z, *p, N))),
            (Dom::CC(p), El::GaussZ(z)) => El::Cplx(Box::new((
                mpf::from_int(&z.0, *p, N),
                mpf::from_int(&z.1, *p, N),
            ))),
            (Dom::CC(p), El::GaussQ(z)) => {
                let x = (real_quotient(&z.0, *p), mpf::FZERO);
                let y = (mpf::FZERO, real_quotient(&z.1, *p));
                El::Cplx(Box::new(mpf::mpc_add(&x, &y, *p, N)))
            }
            (Dom::Alg(_), El::Int(_) | El::Rat(_) | El::Real(_)) => {
                El::Alg(dup_strip(vec![Dom::QQ.convert_from(a, k0)]))
            }
            (Dom::Alg(k), El::GaussZ(_) | El::GaussQ(_)) => {
                return Some(k.ops.from_sympy(k1, &k.ops.to_sympy(k0, a)));
            }
            // Domain.from_...: None (ComplexField, FF)
            _ => return None,
        })
    }

    /// `K1.convert(a, K0)`.
    pub fn convert(&self, a: &El, k0: &Dom) -> El {
        self.convert_from(a, k0)
    }
}

fn ext_rep(a: &El) -> &[El] {
    match a {
        El::Ext(v) => v,
        _ => panic!("no element of an extension: {a:?}"),
    }
}

/// `dtype(numerator) / denominator` in an mpmath context.
fn real_quotient(q: &Rational, prec: i64) -> Mpf {
    let n = mpf::from_int(q.numer(), prec, N);
    // mpf / int: the int is exact
    let d = mpf::from_int(q.denom(), q.denom().bit_length() as i64 + 1, N);
    mpf::mpf_div(&n, &d, prec, N).unwrap_or_else(|e| mpf_err(e))
}

/// The conversions of `PolynomialRing` and `FractionField`.
fn convert_composite(k1: &Dom, r: &Arc<PolyRing>, a: &El, k0: &Dom) -> Option<El> {
    let ground = |c: El| match k1 {
        Dom::Poly(_) => El::Poly(Box::new(r.ground_new(c))),
        // (in lowest terms: a fraction in c goes into both parts)
        _ => El::Frac(Box::new(FracElem::new(&r.ground_new(c), &r.one()))),
    };
    const LOST: [Kind; 2] = [Kind::CoercionFailed, Kind::GeneratorsError];
    match (k0, a) {
        (Dom::FF(_), _) => None,
        (Dom::QQ, El::Rat(q)) if k1.is_frac() && !r.domain.is_zz() => {
            // field.ground_new falls back on the ground field
            Some(fields::ground_new(r, &El::Rat(q.clone()), k0))
        }
        (Dom::Alg(_), _) => {
            let c = if r.domain == *k0 {
                a.clone()
            } else {
                r.domain.convert_from(a, k0)
            };
            Some(ground(c))
        }
        (Dom::Poly(r0), El::Poly(p)) => {
            if k1.is_poly() {
                return catch(&LOST, || p.set_ring(r))
                    .ok()
                    .map(|p| El::Poly(Box::new(p)));
            }
            if p.is_ground() {
                return Some(k1.convert_from(&p.constant(), &r0.domain));
            }
            catch(&LOST, || {
                fields::from_poly(r, &catch_or(&LOST, || p.set_ring(r), p))
            })
            .ok()
            .map(|f| El::Frac(Box::new(f)))
        }
        (Dom::Frac(r0), El::Frac(f)) => {
            if k1.is_frac() {
                return catch(&LOST, || f.set_field(r))
                    .ok()
                    .map(|f| El::Frac(Box::new(f)));
            }
            if r.domain == *k0 {
                return Some(ground(a.clone()));
            }
            let (q, rem) = f.numer.div(&f.denom);
            if rem.is_zero() {
                k1.try_convert(&El::Poly(Box::new(q)), &Dom::Poly(r0.clone()))
            } else {
                None
            }
        }
        (Dom::QQ, El::Rat(q)) if k1.is_frac() => {
            // over ZZ: numerator over denominator
            let n = |i: &Int| r.ground_new(El::Int(i.clone()));
            Some(El::Frac(Box::new(FracElem::new_raw(
                r,
                n(q.numer()),
                n(q.denom()),
            ))))
        }
        _ => Some(ground(r.domain.convert_from(a, k0))),
    }
}

/// `try: f() except kinds: default`.
fn catch_or(kinds: &[Kind], f: impl FnOnce() -> PolyElem, default: &PolyElem) -> PolyElem {
    catch(kinds, f).unwrap_or_else(|_| default.clone())
}

/// `ZZ.invert(a, b)`.
pub fn zz_invert(a: &Int, b: &Int) -> Int {
    let (g, s, _) = rsympy_ntheory::gcdext(a, b);
    if !g.is_one() {
        raise(Kind::NotInvertible, "zero divisor");
    }
    s.py_mod(b).unwrap_or_else(|_| zero_div())
}

/// Python's `<` on (nested) lists of elements.
pub fn cmp_nested(k: &Dom, a: &[El], b: &[El]) -> Ordering {
    for (x, y) in a.iter().zip(b) {
        let c = match (x, y) {
            (El::List(x), El::List(y)) => cmp_nested(k, x, y),
            _ if x == y => Ordering::Equal,
            _ => k.cmp(x, y),
        };
        if c.is_ne() {
            return c;
        }
    }
    a.len().cmp(&b.len())
}

/// `polyutils._unify_gens(f_gens, g_gens)`: one tuple of generators that
/// has both in their order.
pub fn unify_gens(f_gens: &[Obj], g_gens: &[Obj]) -> Vec<Obj> {
    if f_gens == g_gens {
        return f_gens.to_vec();
    }
    let common: Vec<&Obj> = f_gens.iter().filter(|g| g_gens.contains(g)).collect();
    // the common ones, in f's order, are put into g's places
    let mut g: Vec<Obj> = g_gens.to_vec();
    let mut next = 0;
    for slot in g.iter_mut() {
        if common.contains(&&*slot) {
            // (generators may come twice)
            *slot = match common.get(next) {
                Some(g) => (*g).clone(),
                None => raise(Kind::IndexError, "list index out of range"),
            };
            next += 1;
        }
    }
    let place = |v: &[Obj], c: &Obj| {
        v.iter()
            .position(|x| x == c)
            .unwrap_or_else(|| raise(Kind::ValueError, "the generator is not in list"))
    };
    let (mut gens, mut f, mut h) = (Vec::new(), 0, 0);
    for c in &common {
        let i = f + place(&f_gens[f..], c);
        let j = h + place(&g[h..], c);
        gens.extend_from_slice(&f_gens[f..i]);
        gens.extend_from_slice(&g[h..j]);
        gens.push((*c).clone());
        (f, h) = (i + 1, j + 1);
    }
    gens.extend_from_slice(&f_gens[f..]);
    gens.extend_from_slice(&g[h..]);
    gens
}
