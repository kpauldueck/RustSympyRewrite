//! `sympy.polys.polyclasses.DMF`, the operators of `DMP`, the old
//! polynomial rings and fraction fields, and `sympy.polys.agca`, as
//! SymPy's tests see them.
//!
//! An old ring is an [`Instance`] with the attributes SymPy's has
//! ([`OldRing`] is what the algorithms use), a `FiniteExtension` is a domain
//! ([`Dom::Ext`]) and its elements are [`Obj::Elem`].

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

use rsympy_poly::densebasic::{Terms, dmp_from_dict, dmp_ground, dmp_strip, dmp_validate};
use rsympy_poly::{Dom, El, ExtField, Order};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::polys::DMP;
use crate::polys::agca::extensions;
use crate::polys::dmf::Dmf;
use crate::polys::domains::{self, unwrap};
use crate::polys::matrices::{DomainMatrix, Rep};
use crate::polys::old_rings::{Class, OldEl, OldRing};
use crate::polys::options;
use crate::polys::poly::Poly;
use crate::polys::polyutils::not_a_coeff;

use super::areas::Area;
use super::ast::Kind;
use super::domainmatrix;
use super::eval::{self, Args, sympify_expr, type_error, type_name};
use super::ext::PyObject;
use super::instance::{self, Instance};
use super::polyobj::{convert, elem, monom, own_domain};
use super::pyobj::Obj;
use super::routes::given;
use super::routes_domains::items;
use super::routes_modules;
use super::routes_poly::{dmp_list, int, small};
use super::routes_sdm;

pub(crate) const EXTENSION: &str = "sympy.polys.agca.extensions.MonogenicFiniteExtension";
pub(crate) const EXT_ELEMENT: &str = "sympy.polys.agca.extensions.ExtensionElement";
const GLOBAL: &str = "sympy.polys.domains.old_polynomialring.GlobalPolynomialRing";
const LOCAL: &str = "sympy.polys.domains.old_polynomialring.GeneralizedPolynomialRing";
const FIELD: &str = "sympy.polys.domains.old_fractionfield.FractionField";
pub(crate) const DMF: &str = "sympy.polys.polyclasses.DMF";
const DMP_PYTHON: &str = "sympy.polys.polyclasses.DMP_Python";

/// Whether objects of this class can be read ([`from_instance`]).
pub(crate) fn is_class(path: &str) -> bool {
    [EXTENSION, EXT_ELEMENT, LOCAL, FIELD, DMP_PYTHON].contains(&path)
        || routes_modules::is_class(path)
}

// ---------------------------------------------------------------------------
// objects and what they hold

pub(super) fn dmf_obj(f: Dmf) -> Obj {
    Obj::Py(Rc::new(f))
}

fn as_dmf(o: &Obj) -> Option<&Dmf> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

fn dmp_obj(p: DMP) -> Obj {
    Obj::Dmp(Rc::new(p))
}

pub(super) fn el_obj(a: OldEl) -> Obj {
    match a {
        OldEl::Dmp(p) => dmp_obj(p),
        OldEl::Dmf(f) => dmf_obj(f),
    }
}

pub(super) fn as_el(o: &Obj) -> Option<OldEl> {
    match o {
        Obj::Dmp(p) => Some(OldEl::Dmp((**p).clone())),
        o => as_dmf(o).map(|f| OldEl::Dmf(f.clone())),
    }
}

pub(super) fn order_obj(o: &Order) -> Obj {
    match o {
        Order::Product(_) => routes_sdm::instance_of(o),
        Order::Inverse(i) if matches!(**i, Order::Product(_) | Order::Inverse(_)) => {
            routes_sdm::instance_of(o)
        }
        o => Obj::Order(o.clone()),
    }
}

pub(super) fn is_ring(path: &str) -> bool {
    [GLOBAL, LOCAL, FIELD].contains(&path)
}

/// The object of an old ring.
pub(super) fn ring_obj(r: &OldRing) -> Obj {
    let class = match r.class {
        Class::Global => GLOBAL,
        Class::Local => LOCAL,
        Class::Frac => FIELD,
    };
    let gens = Obj::tuple(r.gens.iter().cloned().map(Obj::Expr).collect());
    let dom = Obj::Domain(r.dom.clone());
    let mut attributes = vec![
        ("ngens", int(r.gens.len() as i64)),
        ("zero", el_obj(r.zero())),
        ("one", el_obj(r.one())),
        ("domain", dom.clone()),
        ("dom", dom),
        ("symbols", gens.clone()),
        ("gens", gens),
    ];
    if r.class != Class::Frac {
        attributes.push(("order", order_obj(&r.order)));
    }
    Obj::Inst(Instance::new(class, Obj::None, attributes))
}

pub(super) fn as_ring(o: &Obj) -> Option<OldRing> {
    let Obj::Inst(i) = o else { return None };
    let class = match i.path() {
        GLOBAL => Class::Global,
        LOCAL => Class::Local,
        FIELD => Class::Frac,
        _ => return None,
    };
    let dom = match i.get("dom") {
        Obj::Domain(k) => k,
        o => not_ported(format!("an old ring over a {}", type_name(&o))),
    };
    let gens = items(&i.get("gens")).unwrap_or_default();
    let gens = gens.iter().map(sympify_expr).collect();
    let order = match class {
        Class::Frac => Order::Lex,
        _ => routes_sdm::order_of(&i.get("order"))
            .unwrap_or_else(|| not_ported("an old ring with this order")),
    };
    Some(OldRing {
        class,
        dom,
        gens,
        order,
    })
}

fn as_ext(o: &Obj) -> Option<&ExtField> {
    match o {
        Obj::Domain(Dom::Ext(e)) => Some(e),
        _ => None,
    }
}

fn ext_rep(a: &El) -> &[El] {
    match a {
        El::Ext(v) => v,
        a => unreachable!("an element of an extension: {a:?}"),
    }
}

/// The object for what [`instance::parse`] read.
pub(crate) fn from_instance(i: &Rc<Instance>) -> Obj {
    let raw = || Obj::Inst(i.clone());
    match i.path() {
        EXTENSION => match i.get("modulus") {
            Obj::Expr(e) => match Poly::of(&e) {
                Some(p) => Obj::Domain(extensions::finite_extension(p)),
                None => not_ported("this modulus of an extension"),
            },
            _ => raw(),
        },
        EXT_ELEMENT => match (i.get("rep"), i.get("ext")) {
            (Obj::Dmp(p), Obj::Domain(k)) => elem(&k, El::Ext(p.rep.clone())),
            // (the extension is being read)
            _ => raw(),
        },
        DMP_PYTHON => {
            let lev = small(&i.get("lev")) as usize;
            match i.get("dom") {
                Obj::Domain(k) => match nested(&k, &i.get("_rep")) {
                    El::List(rep) => dmp_obj(DMP::new(rep, &k, lev)),
                    _ => unreachable!("a list"),
                },
                _ => raw(),
            }
        }
        path if routes_modules::is_class(path) => routes_modules::from_instance(i),
        _ => raw(),
    }
}

/// An element that was read before its extension was complete.
pub(crate) fn completed(o: &Obj, ext: &Rc<Instance>, made: &Obj) -> Option<Obj> {
    let Obj::Inst(i) = o else {
        return None;
    };
    let Obj::Domain(k) = made else {
        return super::routes_modules::completed(i, ext, made);
    };
    // (an element that is still being read has no attributes yet)
    let has = |name: &str| i.attributes().iter().any(|(k, _)| k == name);
    if !i.is(EXT_ELEMENT)
        || !has("ext")
        || !matches!(i.get("ext"), Obj::Inst(e) if Rc::ptr_eq(&e, ext))
    {
        return None;
    }
    match i.get("rep") {
        Obj::Dmp(p) => Some(elem(k, El::Ext(p.rep.clone()))),
        _ => None,
    }
}

/// Nested lists of coefficients, which are elements of `k` already.
pub(super) fn nested(k: &Dom, o: &Obj) -> El {
    match o {
        Obj::List(l) => El::List(l.borrow().iter().map(|o| nested(k, o)).collect()),
        o => coefficient(k, o),
    }
}

/// The list `o` as the coefficients of a polynomial of level `lev`.
pub(super) fn nested_list(k: &Dom, o: &Obj, lev: usize) -> Vec<El> {
    fn fits(v: &[El], u: usize) -> bool {
        v.iter().all(|c| match c {
            El::List(v) => u > 0 && fits(v, u - 1),
            _ => u == 0,
        })
    }
    match nested(k, o) {
        El::List(v) if fits(&v, lev) => v,
        _ => not_ported("a list of another level than its polynomial's"),
    }
}

fn coefficient(k: &Dom, o: &Obj) -> El {
    match own_domain(o) {
        Some((k0, a)) if k0 == *k && !matches!(o, Obj::Bool(_) | Obj::Float(_)) => a,
        _ if k.is_exraw() => convert(k, o),
        _ => not_ported(format!("a {} in a DMP", type_name(o))),
    }
}

/// `{monomial: coefficient}`.
fn terms(k: &Dom, d: &[(Obj, Obj)]) -> Terms {
    d.iter()
        .map(|(m, c)| (monom(m), coefficient(k, c)))
        .collect()
}

// ---------------------------------------------------------------------------
// writing: the attributes of what holds an extension

/// The [`Instance`]s of extensions and of what the codec has no short text
/// for because of them.
#[derive(Default)]
pub(super) struct Instances {
    extensions: HashMap<*const ExtField, Rc<Instance>>,
    modules: routes_modules::Parts,
    /// All that were made: the writer tells objects apart by their
    /// addresses, which must not be used again.
    kept: Vec<Rc<Instance>>,
}

impl Drop for Instances {
    fn drop(&mut self) {
        // (an extension and its elements hold each other)
        for i in self.extensions.values() {
            i.clear();
        }
    }
}

/// Whether the text of a domain names an extension.
fn over_extension(k: &Dom) -> bool {
    match k {
        Dom::Ext(_) => true,
        Dom::Poly(r) | Dom::Frac(r) => over_extension(&r.domain),
        _ => false,
    }
}

fn unencodable() -> ! {
    not_ported("the text of an object that holds an ExtensionElement")
}

impl Instances {
    pub(super) fn of(&mut self, o: &Obj) -> Option<Rc<Instance>> {
        let i = self.instance(o)?;
        self.kept.push(i.clone());
        Some(i)
    }

    fn instance(&mut self, o: &Obj) -> Option<Rc<Instance>> {
        match o {
            Obj::Domain(k) if over_extension(k) => Some(self.domain(k)),
            Obj::Elem(e) if over_extension(&e.0) => match (&e.0, &e.1) {
                (Dom::Ext(_), El::Ext(v)) => {
                    let ext = self.domain(&e.0);
                    let Dom::Ext(k) = &e.0 else { unreachable!() };
                    Some(element_instance(v, k, &ext))
                }
                _ => unencodable(),
            },
            Obj::Dmp(p) if over_extension(&p.dom) => Some(Instance::new(
                DMP_PYTHON,
                Obj::None,
                vec![
                    ("lev", int(p.lev as i64)),
                    ("dom", Obj::Domain(p.dom.clone())),
                    ("_rep", dmp_list(p)),
                ],
            )),
            Obj::Expr(e) if let Some(p) = Poly::of(e) => match over_extension(p.dom()) {
                true => unencodable(),
                false => None,
            },
            o if routes_modules::is_ours(o) => self.modules.of(o),
            o => self.matrix(domainmatrix::as_matrix(o)?),
        }
    }

    fn matrix(&mut self, m: &domainmatrix::MatrixObj) -> Option<Rc<Instance>> {
        let (m, whole) = (
            m.m.borrow().clone(),
            m.wrapper == domainmatrix::Wrapper::DomainMatrix,
        );
        let k = m.domain();
        if !over_extension(k) {
            return None;
        }
        let rep = matrix_rep(&m);
        if !whole {
            return Some(rep);
        }
        let (rows, cols) = m.shape();
        let shape = Obj::tuple(vec![int(rows as i64), int(cols as i64)]);
        Some(Instance::new(
            domainmatrix::DOMAIN_MATRIX,
            Obj::None,
            vec![
                ("rep", Obj::Inst(rep)),
                ("shape", shape),
                ("domain", Obj::Domain(k.clone())),
            ],
        ))
    }

    fn domain(&mut self, k: &Dom) -> Rc<Instance> {
        let Dom::Ext(e) = k else { unencodable() };
        let at: *const ExtField = Arc::as_ptr(e);
        if let Some(i) = self.extensions.get(&at) {
            return i.clone();
        }
        let i = Instance::new(EXTENSION, Obj::None, vec![]);
        self.extensions.insert(at, i.clone());
        for (name, v) in extension_attributes(e, &|rep| Obj::Inst(element_instance(rep, e, &i))) {
            i.set(name, v);
        }
        i
    }
}

fn matrix_rep(m: &DomainMatrix) -> Rc<Instance> {
    let k = m.domain();
    let e = |a: &El| elem(k, a.clone());
    let (rows, cols) = m.shape();
    let (class, base) = match &m.rep {
        Rep::Dense(d) => {
            let rows = d.rows.iter();
            let rows = rows.map(|r| Obj::list(r.iter().map(e).collect()));
            (domainmatrix::DDM, Obj::list(rows.collect()))
        }
        Rep::Sparse(s) => {
            let dict = |v: Vec<(Obj, Obj)>| Obj::Dict(Rc::new(RefCell::new(v)));
            let key = |i: usize| int(i as i64);
            let rows = s.map.iter().map(|(i, r)| {
                let r = r.iter().map(|(j, a)| (key(*j), e(a))).collect();
                (key(*i), dict(r))
            });
            (domainmatrix::SDM, dict(rows.collect()))
        }
    };
    let (m, n) = (int(rows as i64), int(cols as i64));
    let shape = Obj::tuple(vec![m.clone(), n.clone()]);
    let mut attributes = vec![("shape", shape)];
    if class == domainmatrix::DDM {
        attributes.extend([("rows", m), ("cols", n)]);
    }
    attributes.push(("domain", Obj::Domain(k.clone())));
    Instance::new(class, base, attributes)
}

fn element_instance(v: &[El], k: &ExtField, ext: &Rc<Instance>) -> Rc<Instance> {
    let rep = DMP::new(v.to_vec(), &k.domain, 0);
    let attributes = vec![("rep", dmp_obj(rep)), ("ext", Obj::Inst(ext.clone()))];
    Instance::new(EXT_ELEMENT, Obj::None, attributes)
}

/// What `MonogenicFiniteExtension.__init__` sets, with `element` for
/// `ExtElem(rep, self)`.
fn extension_attributes(e: &ExtField, element: &dyn Fn(&[El]) -> Obj) -> Vec<(&'static str, Obj)> {
    let k = &e.domain;
    let made = |rep: Vec<El>| match e.reduce(&rep) {
        El::Ext(v) => element(&v),
        _ => unreachable!("an element"),
    };
    let power = |n: usize| {
        let mut rep = vec![k.zero(); n + 1];
        rep[0] = k.one();
        made(rep)
    };
    let rank = e.modulus.len() - 1;
    let modulus = extensions::modulus(e);
    vec![
        ("rank", int(rank as i64)),
        ("modulus", Obj::Expr(modulus.expr())),
        ("mod", dmp_obj(modulus.rep.clone())),
        ("domain", Obj::Domain(k.clone())),
        ("ring", ring_obj(&extensions::ring(e))),
        ("zero", element(&[])),
        ("one", power(0)),
        ("symbol", Obj::Expr(unwrap(&e.symbol))),
        ("generator", power(1)),
        ("basis", Obj::tuple((0..rank).map(power).collect())),
        ("is_Field", Obj::Bool(e.is_field())),
    ]
}

/// The text of `o`, if the codec writes it by its attributes because of an
/// extension in it.
pub(crate) fn state_text(o: &Obj) -> Option<String> {
    if routes_modules::is_ours(o) {
        return Some(routes_modules::state_text(o));
    }
    // (dropping it clears the instances)
    let mut instances = Instances::default();
    let i = instances.of(o)?;
    Some(instance::encode(&Obj::Inst(i)))
}

/// [`state_text`] of a matrix.
pub(super) fn matrix_text(m: &domainmatrix::MatrixObj) -> Option<String> {
    let mut instances = Instances::default();
    let i = instances.matrix(m)?;
    Some(instance::encode(&Obj::Inst(i)))
}

/// `type(o)` for what [`state_text`] writes.
pub(crate) fn type_path(o: &Obj) -> Option<&'static str> {
    Some(match o {
        Obj::Domain(k) => crate::testing::domain_type(k),
        Obj::Elem(e) => crate::testing::element_type(&e.0),
        Obj::Dmp(_) => DMP_PYTHON,
        Obj::Py(p) => p.class(),
        _ => return None,
    })
}

/// Whether an object is of one of the classes here that no domain converts.
pub(super) fn is_ours(o: &Obj) -> bool {
    as_dmf(o).is_some()
}

// ---------------------------------------------------------------------------
// conversions

fn coercion_failed(what: &Obj, to: &str) -> ! {
    raise(
        ErrorKind::CoercionFailed,
        format!(
            "Cannot convert {what:?} of type {} to {to}",
            type_name(what)
        ),
    )
}

fn no_attribute(o: &Obj, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", type_name(o)),
    )
}

/// `R.convert_from(a, k0)` for a domain `k0`: the methods `from_<K0>`.
fn ring_from_domain(r: &OldRing, a: &El, k0: &Dom) -> OldEl {
    let fail = || -> ! { r.coercion_failed(&domains::name(k0)) };
    let ground = |c: El| match r.class {
        // (K1(c), which converts once more)
        Class::Frac => r.from_rep(dmp_ground(c, r.lev())),
        _ => r.ground_new(c),
    };
    match (k0, a) {
        (Dom::QQ, _) if r.class == Class::Frac => raise(
            ErrorKind::AttributeError,
            "'FractionField' object has no attribute 'from_QQ'",
        ),
        (Dom::ZZ | Dom::QQ | Dom::RR(_), _) => ground(r.dom.convert_from(a, k0)),
        (Dom::Alg(_), _) if r.class != Class::Frac && r.dom == *k0 => ground(a.clone()),
        (Dom::Alg(_) | Dom::FF(_) | Dom::CC(_), _) => fail(),
        (Dom::ZZI | Dom::QQI, _) => raise(
            ErrorKind::AttributeError,
            format!("{} has no conversion from {}", r.name(), domains::name(k0)),
        ),
        (Dom::Poly(p), El::Poly(q)) => {
            if r.class == Class::Frac {
                if q.is_ground() {
                    let c = elem(&p.domain, q.lc());
                    return ring_convert(r, &c, Some(&Obj::Domain(p.domain.clone())));
                }
                fail()
            }
            let gens = domains::unwrap_all(&p.symbols);
            let t = r.reorder(&q.d, &gens, &p.domain);
            if gens == r.gens && p.domain == r.dom {
                return r.from_terms(&t);
            }
            // K1._from_dict(...), a DMP in any ring
            OldEl::Dmp(DMP::from_dict(&t, r.lev(), &r.dom))
        }
        (Dom::Frac(f), _) => match r.class {
            Class::Frac if f.symbols.is_empty() => not_ported("a field without generators"),
            Class::Frac => fail(),
            // a.denom() calls a PolyElement without a value
            Class::Global => raise(ErrorKind::ValueError, "expected at least 1 values, got 0"),
            Class::Local => raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'num'",
            ),
        },
        (Dom::Ext(e), El::Ext(v)) => {
            let p = DMP::new(v.clone(), &e.domain, 0);
            r.convert_from(&OldEl::Dmp(p), &extensions::ring(e))
        }
        (Dom::EX(_) | Dom::EXRAW(_), a) => r.from_sympy(&domains::ex(a)),
        _ => unreachable!("an element of {k0:?}"),
    }
}

/// `R.convert(a, base)`.
pub(super) fn ring_convert(r: &OldRing, a: &Obj, base: Option<&Obj>) -> OldEl {
    if matches!(a, Obj::Expr(e) if not_a_coeff(e)) {
        coercion_failed(a, &r.name());
    }
    if let Some(base) = base {
        return match base {
            Obj::Domain(k0) => ring_from_domain(r, &domain_element(k0, a), k0),
            base if let Some(k0) = as_ring(base) => match as_el(a) {
                Some(a) => r.convert_from(&a, &k0),
                None => not_ported(format!("a {} for an element of an old ring", type_name(a))),
            },
            base => {
                routes_modules::from_quotient_ring(base, &type_name(&ring_obj(r)));
                not_ported(format!("converting from a {}", type_name(base)))
            }
        };
    }
    // of_type
    match (r.class, as_el(a)) {
        (Class::Global, Some(a @ OldEl::Dmp(_))) => return a,
        (Class::Local | Class::Frac, Some(a @ OldEl::Dmf(_))) => return a,
        (_, Some(_)) => coercion_failed(a, &r.name()),
        _ => {}
    }
    let from_expr = |e: &Expr| {
        let kinds = [ErrorKind::TypeError, ErrorKind::ValueError];
        catch_any(&kinds, || r.from_sympy(e)).unwrap_or_else(|_| coercion_failed(a, &r.name()))
    };
    match a {
        Obj::Expr(e) if Poly::of(e).is_some() => not_ported("a Poly in an old ring"),
        Obj::Expr(e) => from_expr(e),
        a if let Some((k0, c)) = own_domain(a) => match k0 {
            Dom::QQ => from_expr(&domains::to_sympy(&k0, &c)),
            Dom::Alg(_) => coercion_failed(a, &r.name()),
            Dom::RR(p) | Dom::CC(p) if p != 53 => {
                not_ported("converting a number of another precision")
            }
            _ => ring_from_domain(r, &c, &k0),
        },
        Obj::None | Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Str(_) | Obj::Py(_) => {
            coercion_failed(a, &r.name())
        }
        a => not_ported(format!("converting a {} to an old ring", type_name(a))),
    }
}

/// `a`, an element of `k` already.
fn domain_element(k: &Dom, a: &Obj) -> El {
    super::routes_domains::own(k, a)
}

/// `K.convert(a)` for a finite extension: into `K.ring`, and reduced.
pub(super) fn ext_convert(k: &Dom, a: &Obj) -> El {
    let Dom::Ext(e) = k else {
        unreachable!("an extension")
    };
    if matches!(a, Obj::Elem(x) if x.0 == *k) {
        return own_domain(a).expect("an element").1;
    }
    ext_reduce(e, ring_convert(&extensions::ring(e), a, None))
}

/// `ExtElem(rep % K.mod, K)`.
fn ext_reduce(e: &ExtField, rep: OldEl) -> El {
    let rep = rep.dmp().clone();
    if rep.dom == e.domain && rep.lev == 0 {
        return e.reduce(&rep.rep);
    }
    let modulus = DMP::new(e.modulus.clone(), &e.domain, 0);
    let r = rep.rem(&modulus);
    if r.dom != e.domain {
        not_ported("an ExtensionElement over another domain than its extension's");
    }
    El::Ext(r.rep)
}

/// `K1.convert(a, R)` for a domain `K1` and an old ring `R`.
fn domain_from_ring(k: &Dom, a: &OldEl, r: &OldRing) -> El {
    let fail = || -> ! {
        raise(
            ErrorKind::CoercionFailed,
            format!("Cannot convert from {} to {}", r.name(), domains::name(k)),
        )
    };
    match (a, r.class) {
        (OldEl::Dmp(p), Class::Global) => match k {
            Dom::Ext(e) => ext_reduce(e, extensions::ring(e).convert_from(a, r)),
            Dom::Poly(q) => {
                if domains::unwrap_all(&q.symbols) == r.gens {
                    let mut out = q.zero();
                    for (m, c) in p.to_dict(false).iter() {
                        let c = match q.domain == r.dom {
                            true => c.clone(),
                            false => convert(&q.domain, &elem(&r.dom, c.clone())),
                        };
                        if c.truthy() {
                            out.d.insert(m.clone(), c);
                        }
                    }
                    El::Poly(Box::new(out))
                } else if p.is_ground() && r.dom == *k {
                    match p.rep.first() {
                        Some(El::List(_)) => not_ported("a nested list as an element"),
                        Some(c) => k.convert_from(c, &r.dom),
                        None => raise(ErrorKind::IndexError, "list index out of range"),
                    }
                } else {
                    fail()
                }
            }
            _ if p.degree(0) <= 0 => k.convert_from(&p.lc(), &r.dom),
            _ => fail(),
        },
        (OldEl::Dmf(f), Class::Local | Class::Frac) => match k {
            Dom::EX(_) => domains::ex_el(&r.to_sympy(a)),
            Dom::Frac(_) => raise(ErrorKind::AttributeError, "set_field"),
            Dom::Ext(e) => ext_reduce(e, extensions::ring(e).convert_from(a, r)),
            Dom::Poly(_) => {
                if r.class == Class::Local {
                    raise(
                        ErrorKind::AttributeError,
                        "'DMF' object has no attribute 'div'",
                    );
                }
                if f.numer().div(&f.denom()).1.is_zero() {
                    raise(ErrorKind::AttributeError, "no attribute 'field'");
                }
                fail()
            }
            _ => fail(),
        },
        _ => not_ported("an element that is not of this old ring"),
    }
}

// ---------------------------------------------------------------------------
// calls

/// `DMF(rep, dom, lev)`; `new` keeps common factors.
fn dmf_parse(rep: &Obj, k: &Dom, lev: Option<usize>, new: bool) -> Dmf {
    let make = |num, den, lev| match new {
        true => Dmf::raw(num, den, lev, k),
        false => Dmf::make(num, den, lev, k),
    };
    let list = |o: &Obj| match nested(k, o) {
        El::List(v) => v,
        _ => unreachable!("a list"),
    };
    let part = |o: &Obj, lev: usize| match o {
        Obj::Dict(d) => dmp_from_dict(&terms(k, &d.borrow()), lev, k),
        Obj::List(_) => nested_list(k, o, lev),
        o => not_ported(format!("a {} in a DMF", type_name(o))),
    };
    match (rep, lev) {
        (Obj::Tuple(t), lev) => {
            let [num, den] = &t[..] else {
                raise(ErrorKind::ValueError, "too many values to unpack");
            };
            if let Some(lev) = lev {
                return make(part(num, lev), Some(part(den, lev)), lev);
            }
            let valid = |o: &Obj| match o {
                Obj::List(_) => dmp_validate(list(o)),
                _ => not_ported("a DMF of this"),
            };
            let ((num, u), (den, v)) = (valid(num), valid(den));
            if u != v {
                raise(ErrorKind::ValueError, "inconsistent number of levels");
            }
            make(num, Some(den), u)
        }
        (Obj::List(_), None) => {
            let (num, lev) = dmp_validate(list(rep));
            make(num, None, lev)
        }
        (_, None) => not_ported("a DMF of this"),
        (Obj::Dict(_) | Obj::List(_), Some(lev)) => make(part(rep, lev), None, lev),
        (c, Some(lev)) => {
            let c = dmp_ground(convert(k, c), lev);
            make(c, None, lev)
        }
    }
}

/// `R(a)`.
pub(super) fn ring_new(r: &OldRing, a: &Obj) -> OldEl {
    if r.class != Class::Global {
        let f = dmf_parse(a, &r.dom, Some(r.lev()), false);
        if r.class == Class::Local && !r.holds(&f) {
            raise(
                ErrorKind::CoercionFailed,
                format!("denominator not allowed in {}", r.name()),
            );
        }
        return OldEl::Dmf(f);
    }
    match a {
        Obj::Dict(d) => OldEl::Dmp(DMP::from_dict(&terms(&r.dom, &d.borrow()), r.lev(), &r.dom)),
        Obj::List(_) => OldEl::Dmp(DMP::new(nested_list(&r.dom, a, r.lev()), &r.dom, r.lev())),
        a => match catch_any(&[ErrorKind::CoercionFailed], || convert(&r.dom, a)) {
            Ok(c) => r.ground_new(c),
            Err(_) => raise(ErrorKind::CoercionFailed, "expected a list"),
        },
    }
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let gens = |args: &Args| -> Vec<Expr> { args.pos[1..].iter().map(sympify_expr).collect() };
    Ok(match target {
        EXTENSION | "sympy.polys.agca.extensions.FiniteExtension" => {
            let [m] = args.bind(["mod"], 1);
            match &m {
                Some(Obj::Expr(e)) if let Some(p) = Poly::of(e) => {
                    Obj::Domain(extensions::finite_extension(p))
                }
                _ => type_error("modulus must be a univariate Poly"),
            }
        }
        EXT_ELEMENT | "sympy.polys.agca.extensions.ExtElem" => match args.bind(["rep", "ext"], 2) {
            [Some(Obj::Dmp(p)), Some(Obj::Domain(k))]
                if as_ext(&Obj::Domain(k.clone()))
                    .is_some_and(|e| e.domain == p.dom && p.lev == 0) =>
            {
                elem(&k, El::Ext(p.rep.clone()))
            }
            _ => not_ported("an ExtensionElement of these"),
        },
        DMF => {
            let [rep, dom, lev] = args.bind(["rep", "dom", "lev"], 2);
            let Some(Obj::Domain(k)) = dom else {
                not_ported("a DMF over this domain")
            };
            let lev = given(lev).map(|l| small(&l) as usize);
            dmf_obj(dmf_parse(&rep.expect("required"), &k, lev, false))
        }
        "sympy.polys.domains.old_polynomialring.PolynomialRing" => {
            let Some(Obj::Domain(k)) = args.pos.first() else {
                return Err(args);
            };
            let k = k.clone();
            args.pos.remove(0);
            old_poly_ring(&k, args)
        }
        GLOBAL | LOCAL => {
            let order = args.take("order");
            args.no_more_keywords();
            let Some(Obj::Domain(k)) = args.pos.first() else {
                return Err(args);
            };
            let class = match target {
                GLOBAL => Class::Global,
                _ => Class::Local,
            };
            let order = order.map_or(Order::Grevlex, |o| order_arg(&o));
            ring_obj(&OldRing::new(class, k, &gens(&args), order))
        }
        FIELD => {
            args.no_more_keywords();
            let Some(Obj::Domain(k)) = args.pos.first() else {
                return Err(args);
            };
            ring_obj(&OldRing::frac_field(k, &gens(&args)))
        }
        _ => return Err(args),
    })
}

pub(super) fn order_arg(o: &Obj) -> Order {
    routes_sdm::order_of(o).unwrap_or_else(|| options::monomial_key(o))
}

/// `K.old_poly_ring(*gens, order=...)`.
fn old_poly_ring(k: &Dom, mut args: Args) -> Obj {
    let order = args.take("order");
    args.no_more_keywords();
    let gens: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
    let order = order.map(|o| match &o {
        // (a Symbol or a string is not iterable; an order neither)
        Obj::Tuple(_) | Obj::List(_) => order_arg(&routes_sdm::build_product_order(
            &o,
            &Obj::tuple(args.pos.clone()),
        )),
        o => order_arg(o),
    });
    ring_obj(&OldRing::poly_ring(k, &gens, order))
}

fn call_object(o: &Obj, args: Args) -> Result<Obj, Args> {
    if let Some(r) = as_ring(o) {
        args.no_more_keywords();
        return Ok(match &args.pos[..] {
            [a] => el_obj(ring_new(&r, a)),
            _ => type_error("new() takes one argument"),
        });
    }
    Err(args)
}

// ---------------------------------------------------------------------------
// attributes and methods

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    match o {
        Obj::Domain(Dom::Ext(e)) => {
            let known = [
                "rank",
                "mod",
                "modulus",
                "domain",
                "ring",
                "symbol",
                "generator",
                "basis",
            ];
            if !known.contains(&name) {
                return None;
            }
            let k = Dom::Ext(e.clone());
            extension_attributes(e, &|v| elem(&k, El::Ext(v.to_vec())))
                .into_iter()
                .find(|(n, _)| *n == name)
                .map(|(_, v)| v)
        }
        Obj::Entry(class) if class.target == DMP_CLASS && DMP_CLASS_METHODS.contains(&name) => {
            Some(Obj::Method(std::rc::Rc::new((o.clone(), name.to_string()))))
        }
        Obj::Elem(x) => match (&x.0, name) {
            (Dom::Ext(e), "rep") => Some(dmp_obj(DMP::new(ext_rep(&x.1).to_vec(), &e.domain, 0))),
            (k @ Dom::Ext(_), "ext") => Some(Obj::Domain(k.clone())),
            (Dom::Ext(_), "is_ground") => Some(Obj::Bool(ext_rep(&x.1).len() <= 1)),
            _ => None,
        },
        o => {
            let r = as_ring(o)?;
            ring_attribute(&r, name).or_else(|| {
                if r.class == Class::Frac && BASE_METHODS.contains(&name) {
                    no_attribute(o, name);
                }
                (RING_METHODS.contains(&name) || BASE_METHODS.contains(&name))
                    .then(|| Obj::Method(std::rc::Rc::new((o.clone(), name.to_string()))))
            })
        }
    }
}

/// The methods that only `PolynomialRingBase` has.
const BASE_METHODS: &[&str] = &[
    "_from_dict",
    "_ground_new",
    "_sdm_to_dics",
    "_sdm_to_vector",
    "_vector_to_sdm",
    "from_QQ",
];

/// The methods of the old rings and fields.
const RING_METHODS: &[&str] = &[
    "abs",
    "add",
    "alg_field_from_poly",
    "algebraic_field",
    "almosteq",
    "canonical_unit",
    "characteristic",
    "cofactors",
    "convert",
    "convert_from",
    "cyclotomic_field",
    "denom",
    "div",
    "drop",
    "evalf",
    "exquo",
    "exsqrt",
    "factorial",
    "frac_field",
    "free_module",
    "from_AlgebraicField",
    "from_ComplexField",
    "from_ExpressionDomain",
    "from_ExpressionRawDomain",
    "from_FF",
    "from_FF_gmpy",
    "from_FF_python",
    "from_FractionField",
    "from_GeneralizedPolynomialRing",
    "from_GlobalPolynomialRing",
    "from_MonogenicFiniteExtension",
    "from_PolynomialRing",
    "from_QQ_gmpy",
    "from_QQ_python",
    "from_RealField",
    "from_ZZ",
    "from_ZZ_gmpy",
    "from_ZZ_python",
    "from_sympy",
    "gcd",
    "gcdex",
    "get_exact",
    "get_field",
    "get_ring",
    "half_gcdex",
    "ideal",
    "imag",
    "inject",
    "invert",
    "is_negative",
    "is_nonnegative",
    "is_nonpositive",
    "is_one",
    "is_positive",
    "is_square",
    "is_unit",
    "is_zero",
    "lcm",
    "log",
    "map",
    "mul",
    "n",
    "neg",
    "new",
    "normal",
    "numer",
    "of_type",
    "old_frac_field",
    "old_poly_ring",
    "poly_ring",
    "pos",
    "pow",
    "quo",
    "quotient_ring",
    "real",
    "rem",
    "revert",
    "set_domain",
    "sqrt",
    "sub",
    "sum",
    "to_sympy",
    "unify",
    "unify_composite",
    "unify_with_symbols",
];

fn ring_attribute(r: &OldRing, name: &str) -> Option<Obj> {
    let (global, frac) = (r.class == Class::Global, r.class == Class::Frac);
    Some(match name {
        "is_PolynomialRing" | "is_Poly" => Obj::Bool(global),
        "is_FractionField" | "is_Frac" | "is_Field" | "is_PID" => Obj::Bool(frac),
        "is_Ring" | "is_Composite" | "has_assoc_Ring" | "has_assoc_Field" => Obj::Bool(true),
        "is_Exact" => Obj::Bool(r.dom.is_exact()),
        "has_CharacteristicZero" => Obj::Bool(r.dom.has_characteristic_zero()),
        "is_FiniteField"
        | "is_FF"
        | "is_IntegerRing"
        | "is_ZZ"
        | "is_RationalField"
        | "is_QQ"
        | "is_GaussianRing"
        | "is_ZZ_I"
        | "is_GaussianField"
        | "is_QQ_I"
        | "is_RealField"
        | "is_RR"
        | "is_ComplexField"
        | "is_CC"
        | "is_AlgebraicField"
        | "is_Algebraic"
        | "is_SymbolicDomain"
        | "is_EX"
        | "is_SymbolicRawDomain"
        | "is_EXRAW"
        | "is_FiniteExtension"
        | "is_Numerical"
        | "is_Simple" => Obj::Bool(false),
        "alias" | "rep" => Obj::None,
        "default_order" if !frac => Obj::str("grevlex"),
        _ => return None,
    })
}

fn one(pos: &[Obj]) -> &Obj {
    match pos {
        [a] => a,
        _ => type_error("expected one argument"),
    }
}

fn two(pos: &[Obj]) -> (&Obj, &Obj) {
    match pos {
        [a, b] => (a, b),
        _ => type_error("expected two arguments"),
    }
}

fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match o {
        Obj::Domain(k) => domain_method(k, name, args),
        Obj::Elem(x) if let Dom::Ext(e) = &x.0 => Ok(ext_element_method(o, e, &x.1, name, args)),
        Obj::Entry(class) if [DMP_PYTHON, DMP_CLASS].contains(&class.target) => {
            dmp_class_method(name, args)
        }
        o => match as_ring(o) {
            Some(r) => ring_method(&r, name, args),
            None => Err(args),
        },
    }
}

/// The methods of domains that have to do with old rings, those of
/// extensions, and the `from_*` that say `None`.
fn domain_method(k: &Dom, name: &str, mut args: Args) -> Result<Obj, Args> {
    let old = args.pos.get(1).and_then(as_ring);
    match name {
        "old_poly_ring" => return Ok(old_poly_ring(k, args)),
        "old_frac_field" => {
            if !args.kw.is_empty() {
                args.no_more_keywords();
            }
            let gens: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            return Ok(ring_obj(&OldRing::frac_field(k, &gens)));
        }
        // EXRAW.convert_from(a, K): K.to_sympy(a)
        "convert" | "convert_from"
            if k.is_exraw()
                && let [a, base] = &args.pos[..]
                && !matches!(base, Obj::Domain(_) | Obj::None) =>
        {
            args.no_more_keywords();
            return Ok(super::dispatch::method(
                base,
                "to_sympy",
                vec![a.clone()],
                vec![],
            ));
        }
        "convert" | "convert_from" if let Some(r) = old => {
            args.no_more_keywords();
            let (a, _) = two(&args.pos);
            let a = as_el(a).unwrap_or_else(|| not_ported("this element of an old ring"));
            return Ok(elem(k, domain_from_ring(k, &a, &r)));
        }
        "from_FractionField" | "from_PolynomialRing" | "from_GlobalPolynomialRing"
            if args.kw.is_empty() && args.pos.len() == 2 =>
        {
            let (a, k0) = two(&args.pos);
            let made = match (name, k0) {
                ("from_GlobalPolynomialRing", _) => {
                    let (Some(r), Some(a)) = (as_ring(k0), as_el(a)) else {
                        return Err(args);
                    };
                    catch_any(&[ErrorKind::CoercionFailed], || domain_from_ring(k, &a, &r)).ok()
                }
                ("from_FractionField", Obj::Domain(k0 @ Dom::Frac(_)))
                | ("from_PolynomialRing", Obj::Domain(k0 @ Dom::Poly(_)))
                    if matches!(k, Dom::Poly(_) | Dom::Frac(_)) =>
                {
                    k.try_convert_from(&domain_element(k0, a), k0)
                }
                _ => return Err(args),
            };
            return Ok(made.map_or(Obj::None, |a| elem(k, a)));
        }
        _ => {}
    }
    let Dom::Ext(e) = k else { return Err(args) };
    Ok(match name {
        "from_sympy" => {
            let [a] = args.bind(["f"], 1);
            elem(k, ext_convert(k, &a.expect("required")))
        }
        "is_unit" => {
            let [a] = args.bind(["a"], 1);
            let a = domain_element(k, &a.expect("required"));
            e.is_unit(ext_rep(&a)).map_or(Obj::None, Obj::Bool)
        }
        "convert" | "convert_from" => {
            let [a, base] = args.bind(["f", "base"], if name == "convert" { 1 } else { 2 });
            let a = a.expect("required");
            let r = ring_convert(&extensions::ring(e), &a, given(base).as_ref());
            elem(k, ext_reduce(e, r))
        }
        // Domain.is_positive(a): a > 0
        "is_positive" | "is_nonpositive" | "is_nonnegative" => {
            type_error("'>' not supported between instances of 'ExtensionElement' and 'int'")
        }
        "abs" => type_error("bad operand type for abs(): 'ExtensionElement'"),
        "inject" | "poly_ring" | "frac_field" => return Err(args),
        _ => return Err(args),
    })
}

fn ext_element_method(o: &Obj, e: &ExtField, a: &El, name: &str, mut args: Args) -> Obj {
    let Obj::Elem(x) = o else {
        unreachable!("an element")
    };
    let (k, rep) = (&x.0, ext_rep(a));
    let mut none = || {
        let [] = args.bind([], 0);
    };
    match name {
        "parent" => {
            none();
            Obj::Domain(k.clone())
        }
        "as_expr" => {
            none();
            Obj::Expr(domains::to_sympy(k, a))
        }
        "inverse" => {
            none();
            elem(k, El::Ext(e.inverse(rep)))
        }
        "_divcheck" => {
            none();
            e.divcheck(rep);
            Obj::Bool(true)
        }
        "to_ground" => {
            none();
            match rep {
                [c] => elem(&e.domain, c.clone()),
                _ => raise(ErrorKind::ValueError, "values to unpack (expected 1)"),
            }
        }
        _ => not_ported(format!("the method ExtensionElement.{name}")),
    }
}

/// The elements of an iterable, as elements of the ring already.
fn els(o: &Obj) -> Vec<OldEl> {
    let v = items(o).unwrap_or_else(|| not_ported("a vector of this type"));
    v.iter()
        .map(|a| as_el(a).unwrap_or_else(|| no_attribute(a, "to_dict")))
        .collect()
}

fn ring_method(r: &OldRing, name: &str, mut args: Args) -> Result<Obj, Args> {
    let this = || ring_obj(r);
    let k = &r.dom;
    let dmp_ring = r.class == Class::Global;
    if name == "convert" {
        let [a, base] = args.bind(["element", "base"], 1);
        let base = given(base);
        return Ok(el_obj(ring_convert(
            r,
            &a.expect("required"),
            base.as_ref(),
        )));
    }
    if !args.kw.is_empty() {
        return Err(args);
    }
    let pos = &args.pos;
    let el = |o: &Obj| {
        as_el(o).unwrap_or_else(|| {
            not_ported(format!("a {} for an element of an old ring", type_name(o)))
        })
    };
    let a = || el(one(pos));
    let ab = || (el(two(pos).0), el(two(pos).1));
    let truth = Obj::Bool;
    let lc = |a: OldEl| match (&a, r.class) {
        (OldEl::Dmp(p), Class::Global) => p.lc(),
        (OldEl::Dmf(f), Class::Frac) => f.numer().lc(),
        _ => type_error("'<' not supported between instances of 'DMF' and 'int'"),
    };
    // (a DMF is compared with 0 in the local rings)
    let signs = |which: &str| {
        if r.class == Class::Local {
            raise(ErrorKind::UnificationFailed, "Cannot unify a DMF with 0");
        }
        let c = lc(a());
        match which {
            "is_positive" => k.is_positive(&c),
            "is_negative" => k.is_negative(&c),
            "is_nonpositive" => k.is_nonpositive(&c),
            _ => k.is_nonnegative(&c),
        }
    };
    let dmps = || match ab() {
        (OldEl::Dmp(a), OldEl::Dmp(b)) => (a, b),
        _ => raise(
            ErrorKind::AttributeError,
            "'DMF' object has no such attribute",
        ),
    };
    let pair = |a, b| Obj::tuple(vec![a, b]);
    Ok(match name {
        "new" => el_obj(ring_new(r, one(pos))),
        "convert_from" => {
            let (a, base) = two(pos);
            el_obj(ring_convert(r, a, Some(base)))
        }
        "of_type" => truth(match as_el(one(pos)) {
            Some(OldEl::Dmp(_)) => dmp_ring,
            Some(OldEl::Dmf(_)) => !dmp_ring,
            None => false,
        }),
        "to_sympy" => Obj::Expr(r.to_sympy(&a())),
        "from_sympy" => match one(pos) {
            Obj::Expr(e) => el_obj(r.from_sympy(e)),
            _ => not_ported("from_sympy of this object"),
        },
        "set_domain" => match one(pos) {
            Obj::Domain(d) => ring_obj(&r.set_domain(d)),
            _ => not_ported("an old ring over this domain"),
        },
        "get_exact" => ring_obj(&r.set_domain(&k.get_exact())),
        "characteristic" => {
            let [] = args.bind([], 0);
            Obj::Int(k.characteristic())
        }
        // PolynomialRing(self.dom, *self.gens): (domain, symbols, order)
        "get_ring" if r.class == Class::Frac => match &r.gens[..] {
            [_] if k.is_field() && k.is_exact() => {
                type_error("object of type 'Symbol' has no len()")
            }
            [_] => Obj::Domain(domains::poly_ring(k, &r.gens)),
            [_, y] => raise(
                ErrorKind::ValueError,
                format!("supported monomial orderings are 'lex', 'grlex' and 'grevlex', got '{y}'"),
            ),
            _ => type_error("PolynomialRing.__init__() takes from 2 to 4 positional arguments"),
        },
        "get_ring" => this(),
        "get_field" => ring_obj(&r.get_field()),
        "poly_ring" | "frac_field" => {
            raise(ErrorKind::NotImplementedError, "nested domains not allowed")
        }
        "inject" | "drop" if r.class == Class::Frac => {
            if name == "inject" && pos.iter().any(|s| r.gens.contains(&sympify_expr(s))) {
                raise(ErrorKind::GeneratorsError, "common generators");
            }
            raise(
                ErrorKind::AttributeError,
                "'FractionField' object has no attribute 'order'",
            )
        }
        "from_GlobalPolynomialRing" | "from_FractionField" | "from_GeneralizedPolynomialRing" => {
            let (a, k0) = two(pos);
            let (Some(a), Some(k0)) = (as_el(a), as_ring(k0)) else {
                return Err(args);
            };
            match (a, name) {
                (OldEl::Dmp(p), "from_GlobalPolynomialRing") => el_obj(r.from_global(&p, &k0)),
                (OldEl::Dmf(f), n) if n != "from_GlobalPolynomialRing" => {
                    r.from_fraction(&f, &k0).map_or(Obj::None, el_obj)
                }
                _ => not_ported("this conversion of an old ring"),
            }
        }
        "is_zero" => truth(a().is_zero()),
        "is_one" => truth(a().py_eq(&r.one())),
        "is_positive" | "is_negative" | "is_nonpositive" | "is_nonnegative" => truth(signs(name)),
        "canonical_unit" => el_obj(match signs("is_negative") {
            true => r.one().neg(),
            false => r.one(),
        }),
        "is_unit" => truth(r.is_unit(&a())),
        "revert" => el_obj(r.revert(&a())),
        "exquo" => el_obj(r.exquo(&ab().0, &ab().1)),
        "quo" if r.class == Class::Frac => el_obj(ab().0.arith('/', &ab().1)),
        "rem" if r.class == Class::Frac => el_obj(r.zero()),
        "div" if r.class == Class::Frac => {
            pair(el_obj(ab().0.arith('/', &ab().1)), el_obj(r.zero()))
        }
        "quo" | "rem" | "div" if r.class == Class::Local => {
            type_error("unsupported operand type(s): 'DMF' and 'DMF'")
        }
        "quo" => dmp_obj(dmps().0.quo(&dmps().1)),
        "rem" => dmp_obj(dmps().0.rem(&dmps().1)),
        "div" => {
            let (a, b) = dmps();
            let (q, s) = a.div(&b);
            pair(dmp_obj(q), dmp_obj(s))
        }
        "gcd" | "lcm" | "gcdex" | "half_gcdex" | "cofactors" | "invert"
            if r.class == Class::Frac =>
        {
            return Err(args);
        }
        "gcd" => dmp_obj(dmps().0.gcd(&dmps().1)),
        "lcm" => dmp_obj(dmps().0.lcm(&dmps().1)),
        "gcdex" => {
            let (s, t, h) = dmps().0.gcdex(&dmps().1);
            Obj::tuple(vec![dmp_obj(s), dmp_obj(t), dmp_obj(h)])
        }
        "half_gcdex" => {
            let (s, _, h) = dmps().0.gcdex(&dmps().1);
            pair(dmp_obj(s), dmp_obj(h))
        }
        "cofactors" => {
            let (a, b) = dmps();
            let g = a.gcd(&b);
            let (p, q) = (a.quo(&g), b.quo(&g));
            Obj::tuple(vec![dmp_obj(g), dmp_obj(p), dmp_obj(q)])
        }
        "invert" => {
            let (a, b) = dmps();
            let (s, _, h) = a.gcdex(&b);
            if !h.py_eq(r.one().dmp()) {
                raise(ErrorKind::NotInvertible, "zero divisor");
            }
            dmp_obj(s.rem(&b))
        }
        "numer" if r.class == Class::Frac => match a() {
            OldEl::Dmf(f) => dmp_obj(f.numer()),
            OldEl::Dmp(_) => no_attribute(one(pos), "numer"),
        },
        "denom" if r.class == Class::Frac => match a() {
            OldEl::Dmf(f) => dmp_obj(f.denom()),
            OldEl::Dmp(_) => no_attribute(one(pos), "denom"),
        },
        "numer" => one(pos).clone(),
        "denom" => el_obj(r.one()),
        "neg" => el_obj(a().neg()),
        "add" => eval::binop(Kind::Add, two(pos).0, two(pos).1),
        "sub" => eval::binop(Kind::Sub, two(pos).0, two(pos).1),
        "mul" => eval::binop(Kind::Mult, two(pos).0, two(pos).1),
        "pow" => eval::binop(Kind::Pow, two(pos).0, two(pos).1),
        "_ground_new" if r.class != Class::Frac => el_obj(r.ground_new(coefficient(k, one(pos)))),
        "_from_dict" if r.class != Class::Frac => match one(pos) {
            Obj::Dict(d) => dmp_obj(DMP::from_dict(&terms(k, &d.borrow()), r.lev(), k)),
            _ => not_ported("a dict expected"),
        },
        "_vector_to_sdm" if r.class != Class::Frac => {
            let (v, order) = two(pos);
            let order = order_arg(order);
            routes_sdm::sdm_obj(k, r.vector_to_sdm(&els(v), &order))
        }
        "_sdm_to_vector" if r.class != Class::Frac => {
            let (s, n) = two(pos);
            let s = routes_sdm::sdm(k, s);
            let v = r.sdm_to_vector(&s, small(n) as usize);
            Obj::list(v.into_iter().map(el_obj).collect())
        }
        _ => return Err(args),
    })
}

fn contains(o: &Obj, item: &Obj) -> Option<bool> {
    let r = as_ring(o)?;
    let made = catch_any(&[ErrorKind::CoercionFailed], || {
        ring_convert(&r, item, None)
    });
    Some(match (made, r.class) {
        (Err(_), _) => false,
        (Ok(OldEl::Dmf(f)), Class::Local) => r.holds(&f),
        (Ok(OldEl::Dmp(_)), Class::Local) => raise(
            ErrorKind::AttributeError,
            "'DMP_Python' object has no attribute 'denom'",
        ),
        _ => true,
    })
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    if let (Some(x), Some(y)) = (as_ring(a), as_ring(b)) {
        return Some(match (x.class, y.class) {
            (Class::Frac, Class::Frac) => x.dom == y.dom && x.gens == y.gens,
            (Class::Frac, _) | (_, Class::Frac) => false,
            _ => x == y,
        });
    }
    for (r, o) in [(a, b), (b, a)] {
        if matches!(o, Obj::Domain(_) | Obj::Int(_) | Obj::None | Obj::Str(_))
            && as_ring(r).is_some()
        {
            return Some(false);
        }
    }
    // (DMP and DMF both know each other: DMF.__eq__(DMP))
    match (as_dmf(a), as_dmf(b)) {
        (None, None) => None,
        _ => match (as_el(a), as_el(b)) {
            (Some(x), Some(y)) => Some(x.py_eq(&y)),
            _ => Some(false),
        },
    }
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let f = as_dmf(a)?;
    match op {
        Kind::USub => Some(dmf_obj(f.neg())),
        _ => type_error("bad operand type for unary: 'DMF'"),
    }
}

/// The hooks of these objects, for [`super::areas`].
pub(crate) const AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    unary,
    eq,
    contains,
    call_object,
    ..Area::NONE
};

// ---------------------------------------------------------------------------
// operators

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if as_dmf(a).is_none() && as_dmf(b).is_none() {
        return None;
    }
    if let Some(f) = as_dmf(a)
        && let Some(r) = dmf_method(op, f, b)
    {
        return Some(r);
    }
    // what a's own method does with a DMF: nothing, or the error of
    // DMP.__mod__ and DMP.__floordiv__
    if let Obj::Dmp(_) = a {
        match op {
            Kind::Mod => raise(ErrorKind::UnificationFailed, "Cannot unify DMP with DMF"),
            Kind::FloorDiv => coercion_failed(b, "a domain"),
            Kind::Pow => type_error("``int`` expected"),
            _ => {}
        }
    }
    let r = match as_dmf(b) {
        Some(f) if as_dmf(a).is_none() => match op {
            Kind::Add => dmf_method(Kind::Add, f, a),
            Kind::Sub => dmf_method(Kind::Add, &f.neg(), a),
            Kind::Mult => dmf_method(Kind::Mult, f, a),
            Kind::Div => {
                // invert(f)*g, an expression of its own
                let made = dmf_method(Kind::Mult, &invert(f), a);
                Some(made.unwrap_or_else(|| eval::unsupported(op, a, b)))
            }
            _ => None,
        },
        _ => None,
    };
    Some(r.unwrap_or_else(|| eval::unsupported(op, a, b)))
}

/// `f.invert(check=False)`.
fn invert(f: &Dmf) -> Dmf {
    f.inv()
}

/// `DMF.__op__(f, g)`; `None` is `NotImplemented`.
fn dmf_method(op: Kind, f: &Dmf, g: &Obj) -> Option<Obj> {
    let c = match op {
        Kind::Add => '+',
        Kind::Sub => '-',
        Kind::Mult => '*',
        Kind::Div => '/',
        Kind::Pow => {
            return match g {
                Obj::Int(_) | Obj::Bool(_) => Some(dmf_obj(f.pow(small(g)))),
                g => type_error(format!("``int`` expected, got {}", type_name(g))),
            };
        }
        _ => return None,
    };
    if let Some(g) = as_el(g) {
        return Some(dmf_obj(f.arith(c, g.operand())));
    }
    if op == Kind::Add
        && let Ok(a) = catch_any(&[ErrorKind::CoercionFailed], || convert(&f.dom, g))
    {
        return Some(dmf_obj(f.add(&f.ground_new(a))));
    }
    match g {
        // f.half_per(g)
        Obj::List(_) => {
            let g = nested_list(&f.dom, g, f.lev);
            let g = OldEl::Dmp(DMP::new(g, &f.dom, f.lev));
            Some(dmf_obj(f.arith(c, g.operand())))
        }
        _ => None,
    }
}

const DMP_CLASS: &str = "sympy.polys.polyclasses.DMP";
const DMP_CLASS_METHODS: &[&str] = &["from_dict", "from_list", "from_sympy_list"];

/// `DMP.from_...(rep, lev, dom)`.
fn dmp_class_method(name: &str, mut args: Args) -> Result<Obj, Args> {
    if !DMP_CLASS_METHODS.contains(&name) || !matches!(args.pos.get(2), Some(Obj::Domain(_))) {
        return Err(args);
    }
    let [rep, lev, dom] = args.bind(["rep", "lev", "dom"], 3);
    let (Some(rep), Some(lev), Some(Obj::Domain(k))) = (rep, lev, dom) else {
        unreachable!("three arguments")
    };
    let lev = small(&lev) as usize;
    let coefficients = |f: &dyn Fn(&Obj) -> El| {
        fn walk(o: &Obj, u: usize, f: &dyn Fn(&Obj) -> El) -> Vec<El> {
            let Obj::List(l) = o else {
                not_ported("a DMP of what is no list")
            };
            let l = l.borrow();
            let v = match u {
                0 => l.iter().map(f).collect(),
                u => l.iter().map(|c| El::List(walk(c, u - 1, f))).collect(),
            };
            dmp_strip(v, u)
        }
        DMP::new(walk(&rep, lev, f), &k, lev)
    };
    Ok(dmp_obj(match (name, &rep) {
        ("from_dict", Obj::Dict(d)) => DMP::from_dict(&terms(&k, &d.borrow()), lev, &k),
        ("from_dict", _) => not_ported("DMP.from_dict of this object"),
        ("from_list", _) => coefficients(&|c| convert(&k, c)),
        _ => coefficients(&|c| domains::from_sympy(&k, &sympify_expr(c))),
    }))
}

/// `DMP.__op__(p, g)` or, with `reflected`, `DMP.__rop__(p, g)`; `None` is
/// `NotImplemented`.
pub(super) fn dmp_method(op: Kind, p: &DMP, g: &Obj, reflected: bool) -> Option<Obj> {
    let some = |p| Some(dmp_obj(p));
    if op == Kind::Pow {
        if reflected {
            return None;
        }
        return match g {
            Obj::Int(_) | Obj::Bool(_) => some(p.pow(small(g))),
            g => type_error(format!("``int`` expected, got {}", type_name(g))),
        };
    }
    if reflected && matches!(op, Kind::FloorDiv | Kind::Mod) {
        return None;
    }
    if let Obj::Dmp(g) = g {
        return some(match op {
            Kind::Add => p.add(g),
            Kind::Sub => p.sub(g),
            Kind::Mult => p.mul(g),
            Kind::Div => p.exquo(g),
            Kind::FloorDiv => p.quo(g),
            Kind::Mod => p.rem(g),
            _ => return None,
        });
    }
    let c = || convert(&p.dom, g);
    let ground = || catch_any(&[ErrorKind::CoercionFailed], c).ok();
    match (op, reflected) {
        (Kind::Add, _) => some(p.add_ground(&ground()?)),
        (Kind::Sub, false) => some(p.sub_ground(&ground()?)),
        (Kind::Sub, true) => some(p.neg().add_ground(&ground()?)),
        // (SymPy's __truediv__ multiplies too)
        (Kind::Mult, _) | (Kind::Div, false) => some(p.mul_ground(&ground()?)),
        (Kind::Div, true) => {
            let made = || DMP::one(p.lev, &p.dom).mul_ground(&c()).exquo(p);
            some(catch_any(&[ErrorKind::CoercionFailed], made).ok()?)
        }
        (Kind::FloorDiv, _) => {
            some(catch_any(&[ErrorKind::TypeError], || p.quo_ground(&c())).ok()?)
        }
        (Kind::Mod, _) => raise(
            ErrorKind::UnificationFailed,
            format!("Cannot unify a DMP with a {}", type_name(g)),
        ),
        _ => None,
    }
}

/// `ExtensionElement.__op__(a, g)` or `__rop__`; `None` is
/// `NotImplemented`.
pub(super) fn ext_method(op: Kind, k: &Dom, a: &El, g: &Obj, reflected: bool) -> Option<Obj> {
    let Dom::Ext(e) = k else {
        unreachable!("an extension")
    };
    let v = ext_rep(a);
    if op == Kind::Pow {
        if reflected {
            return None;
        }
        return match g {
            Obj::Int(_) | Obj::Bool(_) => Some(elem(k, e.pow(v, small(g)))),
            _ => type_error("exponent of type 'int' expected"),
        };
    }
    if !matches!(
        op,
        Kind::Add | Kind::Sub | Kind::Mult | Kind::Div | Kind::FloorDiv | Kind::Mod
    ) {
        return None;
    }
    let b = match g {
        Obj::Elem(x) if matches!(x.0, Dom::Ext(_)) => {
            if x.0 != *k {
                if reflected && matches!(op, Kind::Div | Kind::FloorDiv | Kind::Mod) {
                    // (f.ext.convert(g), then g / f of one extension)
                    not_ported("quotients of elements of two extensions");
                }
                return None;
            }
            x.1.clone()
        }
        g => catch_any(&[ErrorKind::CoercionFailed], || ext_convert(k, g)).ok()?,
    };
    let b = ext_rep(&b);
    let (x, y) = if reflected { (b, v) } else { (v, b) };
    Some(elem(
        k,
        match op {
            Kind::Add => e.add(x, y),
            Kind::Sub => e.sub(x, y),
            Kind::Mult => e.mul(x, y),
            Kind::Div | Kind::FloorDiv => e.truediv(x, y),
            _ => e.rem(x, y),
        },
    ))
}

/// `a.__cmp__(b)` for `DMP` and `DMF`, which compare the lists of their
/// coefficients; `None` for other objects.
pub(super) fn order(a: &Obj, b: &Obj) -> Option<std::cmp::Ordering> {
    let bad = || -> ! { raise(ErrorKind::UnificationFailed, "Cannot unify the operands") };
    match (as_el(a), as_el(b)) {
        (None, None) => None,
        (Some(OldEl::Dmp(f)), Some(OldEl::Dmp(g))) => {
            let (f, g) = f.unify(&g);
            Some(rsympy_poly::domain::cmp_nested(&f.dom, &f.rep, &g.rep))
        }
        (Some(OldEl::Dmf(f)), Some(OldEl::Dmf(g))) => Some(f.order(&g)),
        _ => bad(),
    }
}

impl PyObject for Dmf {
    fn class(&self) -> &'static str {
        DMF
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        crate::testing::dmf_text(self)
    }

    fn eq(&self, other: &Obj) -> bool {
        as_el(other).is_some_and(|g| self.py_eq(g.operand()))
    }

    fn truthy(&self) -> bool {
        !self.is_zero()
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        Some(match name {
            "num" => dmp_list(&self.numer()),
            "den" => dmp_list(&self.denom()),
            "lev" => int(self.lev as i64),
            "dom" => Obj::Domain(self.dom.clone()),
            "is_zero" => Obj::Bool(self.is_zero()),
            "is_one" => Obj::Bool(self.is_one()),
            _ => return None,
        })
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        if name == "invert" {
            let [_check] = args.bind(["check"], 0);
            return dmf_obj(self.inv());
        }
        args.no_more_keywords();
        let pos = &args.pos;
        let none = || {
            if !pos.is_empty() {
                type_error(format!("DMF.{name}() takes no arguments"));
            }
        };
        let g = || match as_el(one(pos)) {
            Some(g) => g,
            None => raise(ErrorKind::UnificationFailed, "Cannot unify a DMF with this"),
        };
        let level = || {
            if let Obj::Domain(_) = one(pos) {
                not_ported("DMF.zero of this")
            }
        };
        dmf_obj(match name {
            "numer" => {
                none();
                return dmp_obj(self.numer());
            }
            "denom" => {
                none();
                return dmp_obj(self.denom());
            }
            "cancel" => {
                none();
                self.cancel()
            }
            "neg" => {
                none();
                self.neg()
            }
            "add" => self.arith('+', g().operand()),
            "sub" => self.arith('-', g().operand()),
            "mul" => self.arith('*', g().operand()),
            "quo" | "exquo" => self.arith('/', g().operand()),
            "pow" => match one(pos) {
                n @ (Obj::Int(_) | Obj::Bool(_)) => self.pow(small(n)),
                _ => type_error("``int`` expected"),
            },
            "ground_new" => dmf_parse(one(pos), &self.dom, Some(self.lev), true),
            "add_ground" => {
                level();
                let c = dmf_parse(one(pos), &self.dom, Some(self.lev), true);
                self.add(&c)
            }
            _ => not_ported(format!("the method DMF.{name}")),
        })
    }
}

/// `repr` of a nested list of elements of `k`.
fn nested_repr(k: &Dom, v: &[El]) -> String {
    let item = |c: &El| match (k, c) {
        (_, El::List(v)) => nested_repr(k, v),
        (Dom::ZZ, El::Int(n)) => n.to_string(),
        (Dom::QQ, El::Rat(q)) => format!("MPQ({},{})", q.numer(), q.denom()),
        (Dom::FF(f), El::Ff(n)) => domains::modular_repr(f, n),
        _ => not_ported("repr() of a DMP over this domain"),
    };
    format!("[{}]", v.iter().map(item).collect::<Vec<_>>().join(", "))
}

/// `str(o)` and `repr(o)`, which are the same for what is here.
pub(super) fn text(o: &Obj) -> Option<String> {
    if let Some(r) = as_ring(o) {
        return Some(r.name());
    }
    if let Some(f) = as_dmf(o) {
        let (p, q) = (nested_repr(&f.dom, &f.num), nested_repr(&f.dom, &f.den));
        return Some(format!("DMF(({p}, {q}), {})", domains::name(&f.dom)));
    }
    if let Obj::Dmp(p) = o {
        let rep = nested_repr(&p.dom, &p.rep);
        return Some(format!("DMP_Python({rep}, {})", domains::name(&p.dom)));
    }
    routes_modules::text(o)
}
