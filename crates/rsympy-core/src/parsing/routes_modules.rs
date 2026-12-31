//! Modules, ideals, homomorphisms and quotient rings of `sympy.polys.agca`
//! as SymPy's tests see them ([`Agca`]).

use rsympy_num::HashMap;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_poly::{Dom, El, Order};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::polys::agca::extensions;
use crate::polys::agca::homomorphisms::{self as homs, Homomorphism, homomorphism};
use crate::polys::agca::modules::{
    Arg, Data, Element, Groebner, Ideal, Item, Kind as ModKind, Mod, Module, ModuleQuotient,
    Options, QuotientEl, QuotientRing, Ring, RingEl, Sub, coerced,
};
use crate::polys::distributedmodules::{NormalForm, Sdm};
use crate::polys::old_rings::{Class, OldEl};
use crate::polys::polyutils::not_a_coeff;
use crate::polys::{DMP, domains};

use super::areas::Area;
use super::ast::Kind;
use super::dispatch;
use super::eval::{self, Args, type_error, type_name};
use super::ext::PyObject;
use super::instance::{self, Instance};
use super::polyobj::own_domain;
use super::pyobj::Obj;
use super::routes_agca::{self, as_el, as_ring, el_obj, order_arg, ring_obj};
use super::routes_poly::{int, small};
use super::routes_sdm::{self, MODULE_ORDER};

const MODULES: &str = "sympy.polys.agca.modules.";
const HOMOMORPHISMS: &str = "sympy.polys.agca.homomorphisms.";
pub(super) const FREE: &str = "sympy.polys.agca.modules.FreeModule";
pub(super) const FREE_POLY: &str = "sympy.polys.agca.modules.FreeModulePolyRing";
pub(super) const VECTOR: &str = "sympy.polys.agca.modules.FreeModuleElement";
pub(super) const HOMOMORPHISM: &str = "sympy.polys.agca.homomorphisms.FreeModuleHomomorphism";

const FREE_QUOTIENT: &str = "sympy.polys.agca.modules.FreeModuleQuotientRing";
const SUB_POLY: &str = "sympy.polys.agca.modules.SubModulePolyRing";
const SUB_QUOTIENT_RING: &str = "sympy.polys.agca.modules.SubModuleQuotientRing";
const QUOTIENT: &str = "sympy.polys.agca.modules.QuotientModule";
const SUB_QUOTIENT: &str = "sympy.polys.agca.modules.SubQuotientModule";
const QUOTIENT_ELEMENT: &str = "sympy.polys.agca.modules.QuotientModuleElement";
const IDEAL: &str = "sympy.polys.agca.ideals.ModuleImplementedIdeal";
const RING: &str = "sympy.polys.domains.quotientring.QuotientRing";
const RING_ELEMENT: &str = "sympy.polys.domains.quotientring.QuotientRingElement";
const SUB_HOMOMORPHISM: &str = "sympy.polys.agca.homomorphisms.SubModuleHomomorphism";

const CLASSES: [&str; 14] = [
    FREE,
    FREE_POLY,
    FREE_QUOTIENT,
    SUB_POLY,
    SUB_QUOTIENT_RING,
    QUOTIENT,
    SUB_QUOTIENT,
    VECTOR,
    QUOTIENT_ELEMENT,
    IDEAL,
    RING,
    RING_ELEMENT,
    HOMOMORPHISM,
    SUB_HOMOMORPHISM,
];

/// One of the objects.
#[derive(Clone)]
pub(super) enum Agca {
    Module(Mod),
    Element(Element),
    Ideal(Ideal),
    Ring(Rc<QuotientRing>),
    RingEl(QuotientEl),
    Hom(Rc<Homomorphism>),
}

/// A zero or one that was read before its quotient ring was complete.
pub(super) fn completed(i: &Rc<Instance>, ring: &Rc<Instance>, made: &Obj) -> Option<Obj> {
    let has = i.attributes().iter().any(|(k, _)| k == "data");
    if !i.is(RING_ELEMENT) || !has || !matches!(i.get("ring"), Obj::Inst(r) if Rc::ptr_eq(&r, ring))
    {
        return None;
    }
    let Some(Agca::Ring(q)) = agca(made) else {
        return None;
    };
    Some(obj(Agca::RingEl(QuotientEl {
        ring: q.clone(),
        data: as_el(&i.get("data"))?,
    })))
}

/// Whether objects of this class can be read ([`from_instance`]).
pub(crate) fn is_class(path: &str) -> bool {
    CLASSES.contains(&path)
}

/// Whether objects of this class are never told apart when they are equal.
pub(super) fn is_value(path: &str) -> bool {
    is_class(path) || path == MODULE_ORDER || routes_agca::is_ring(path)
}

/// The object for what [`crate::testing::parse_object`] read.
pub(crate) fn from_instance(i: &Rc<Instance>) -> Obj {
    let maybe = |name: &str| match i.get(name) {
        Obj::None => None,
        o => match agca(&o) {
            Some(Agca::Module(m)) => Some(m.clone()),
            _ => not_ported("this module"),
        },
    };
    let module = |name: &str| maybe(name).unwrap_or_else(|| not_ported("no module"));
    let vectors = |name: &str| -> Vec<Element> {
        let v = dispatch::iterate(&i.get(name));
        v.iter()
            .map(|e| match agca(e) {
                Some(Agca::Element(e)) => e.clone(),
                _ => not_ported("this element of a module"),
            })
            .collect()
    };
    let ring = || {
        let ring = i.get("ring");
        ring_of(&ring).unwrap_or_else(|| not_ported("a module over this ring"))
    };
    match i.path() {
        VECTOR => {
            let data = i.get("data");
            let data = dispatch::iterate(&data);
            let data = data
                .iter()
                .map(|a| ring_el(a).unwrap_or_else(|| not_ported("this vector")));
            obj(Agca::Element(Element {
                module: module("module"),
                data: Data::Vector(data.collect()),
            }))
        }
        QUOTIENT_ELEMENT => {
            let Some(Agca::Element(e)) = agca(&i.get("data")).cloned() else {
                not_ported("this element of a quotient module")
            };
            obj(Agca::Element(Element {
                module: module("module"),
                data: Data::Quotient(Box::new(e)),
            }))
        }
        path @ (HOMOMORPHISM | SUB_HOMOMORPHISM) => {
            let matrix: Vec<Arg> = vectors("matrix").iter().map(Arg::from).collect();
            let sub = path == SUB_HOMOMORPHISM;
            let h = Homomorphism::new(&module("domain"), &module("codomain"), &matrix, sub);
            h.set_computed(maybe("_ker"), maybe("_img"));
            hom_obj(h)
        }
        IDEAL => ideal_obj(Ideal {
            ring: ring(),
            module: module("_module"),
        }),
        RING => {
            let base = i.get("ring");
            let (Some(base), Some(Agca::Ideal(ideal))) =
                (as_ring(&base), agca(&i.get("base_ideal")).cloned())
            else {
                not_ported("a quotient ring of this ring");
            };
            obj(Agca::Ring(Rc::new(QuotientRing {
                ring: Rc::new(base),
                base_ideal: ideal,
            })))
        }
        RING_ELEMENT => match agca(&i.get("ring")) {
            Some(Agca::Ring(q)) => {
                let data = as_el(&i.get("data"));
                obj(Agca::RingEl(QuotientEl {
                    ring: q.clone(),
                    data: data.unwrap_or_else(|| not_ported("this element of a quotient ring")),
                }))
            }
            // (zero or one of the ring that is being read, which has its own)
            _ => Obj::Inst(i.clone()),
        },
        path => {
            let ring = ring();
            let rank = small(&i.get("rank")) as usize;
            let sub = || Sub {
                gens: vectors("gens"),
                container: module("container"),
            };
            let (base, killed) = ("base", "killed_module");
            let kind = match path {
                FREE => ModKind::Free,
                FREE_POLY => ModKind::FreePoly,
                FREE_QUOTIENT => ModKind::FreeQuotient {
                    quot: module("quot"),
                },
                SUB_POLY => {
                    let old = ring.base();
                    let order = order_from(&i.get("order"), old.gens.len());
                    let basis = |name: &str| match i.get(name) {
                        Obj::None => None,
                        v => {
                            let v = dispatch::iterate(&v);
                            let v = v.iter().map(|s| routes_sdm::sdm(&old.dom, s));
                            Some(Rc::new(v.collect()))
                        }
                    };
                    let basis = Groebner {
                        gb: basis("_gb"),
                        gbe: basis("_gbe"),
                    };
                    ModKind::SubPoly {
                        sub: sub(),
                        order,
                        basis: RefCell::new(basis),
                    }
                }
                SUB_QUOTIENT_RING => ModKind::SubQuotientRing {
                    sub: sub(),
                    quot: module("quot"),
                },
                QUOTIENT => ModKind::Quotient {
                    base: module(base),
                    killed: module(killed),
                },
                _ => ModKind::SubQuotient {
                    sub: sub(),
                    base: module(base),
                    killed: module(killed),
                },
            };
            mod_obj(&Rc::new(Module { ring, rank, kind }))
        }
    }
}

/// The function of `sympy.polys.agca.modules` that takes a part of a
/// monomial: its index, or the rest.
fn part_function(first: bool) -> Obj {
    let name = if first { "_subs0" } else { "_subs1" };
    dispatch::object(&format!("{MODULES}{name}"), false)
}

/// `ModuleOrder(o1, o2, TOP)`.
pub(super) fn module_order(o1: Obj, o2: Obj, top: bool) -> Obj {
    let mut args = vec![
        Obj::tuple(vec![o1, part_function(true)]),
        Obj::tuple(vec![o2, part_function(false)]),
    ];
    if top {
        args.reverse();
    }
    let args = vec![("args", Obj::tuple(args))];
    Obj::Inst(Instance::new(MODULE_ORDER, Obj::None, args))
}

/// The `ModuleOrder` of a [`ModKind::SubPoly`].
fn order_to(o: &Order) -> Obj {
    let Order::Product(v) = o else {
        unreachable!("a ModuleOrder")
    };
    let pair = |(o, ix): &(Order, Vec<usize>)| {
        let order = routes_agca::order_obj(o);
        Obj::tuple(vec![order, part_function(ix[..] == [0])])
    };
    let args = Obj::tuple(v.iter().map(pair).collect());
    Obj::Inst(Instance::new(MODULE_ORDER, Obj::None, vec![("args", args)]))
}

/// A `ModuleOrder` for monomials with any number of generators.
pub(super) fn order_from_rest(o: &Obj) -> Order {
    order_with(o, &[rsympy_poly::orderings::REST])
}

fn order_from(o: &Obj, ngens: usize) -> Order {
    order_with(o, &(1..=ngens).collect::<Vec<_>>())
}

fn order_with(o: &Obj, rest: &[usize]) -> Order {
    let bad = || -> ! { not_ported("this order of a module") };
    let Obj::Inst(i) = o else { bad() };
    let pairs = dispatch::iterate(&i.get("args"));
    let pair = |p: &Obj| {
        let p = dispatch::iterate(p);
        let [o, Obj::Entry(f)] = &p[..] else { bad() };
        let ix = match f.target.strip_prefix(MODULES) {
            Some("_subs0") => vec![0],
            Some("_subs1") => rest.to_vec(),
            _ => bad(),
        };
        (routes_sdm::order_of(o).unwrap_or_else(|| bad()), ix)
    };
    Order::Product(pairs.iter().map(pair).collect())
}

// ---------------------------------------------------------------------------
// objects and what they hold

fn obj(a: Agca) -> Obj {
    Obj::Py(Rc::new(a))
}

fn mod_obj(m: &Mod) -> Obj {
    obj(Agca::Module(m.clone()))
}

fn ideal_obj(i: Ideal) -> Obj {
    obj(Agca::Ideal(i))
}

fn hom_obj(h: Homomorphism) -> Obj {
    obj(Agca::Hom(Rc::new(h)))
}

fn elem_obj(e: &Element) -> Obj {
    obj(Agca::Element(e.clone()))
}

fn agca(o: &Obj) -> Option<&Agca> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

pub(crate) fn is_ours(o: &Obj) -> bool {
    agca(o).is_some()
}

/// The ring that is an object.
fn ring_of(o: &Obj) -> Option<Ring> {
    match agca(o) {
        Some(Agca::Ring(q)) => Some(Ring::Quotient(q.clone())),
        _ => as_ring(o).map(Ring::old),
    }
}

fn any_ring_obj(r: &Ring) -> Obj {
    match r {
        Ring::Old(r) => ring_obj(r),
        Ring::Quotient(q) => obj(Agca::Ring(q.clone())),
    }
}

fn ring_el(o: &Obj) -> Option<RingEl> {
    match agca(o) {
        Some(Agca::RingEl(a)) => Some(RingEl::Quotient(a.clone())),
        _ => as_el(o).map(RingEl::Old),
    }
}

fn ring_el_obj(a: &RingEl) -> Obj {
    match a {
        RingEl::Old(a) => el_obj(a.clone()),
        RingEl::Quotient(a) => obj(Agca::RingEl(a.clone())),
    }
}

fn els_obj(v: &[RingEl]) -> Vec<Obj> {
    v.iter().map(ring_el_obj).collect()
}

fn item(o: &Obj) -> Item {
    ring_el(o).map_or_else(|| Item::Obj(o.clone()), Item::El)
}

/// The items of what `sympy.utilities.iterables.iterable` calls iterable.
fn iterable(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::Tuple(_)
        | Obj::List(_)
        | Obj::Set(_)
        | Obj::FrozenSet(_)
        | Obj::Iter(_)
        | Obj::PyRange(..)
        | Obj::Matrix(_) => Some(dispatch::iterate(o)),
        Obj::Expr(e) => match e.class_name() {
            "Tuple" | "FiniteSet" => Some(dispatch::iterate(o)),
            _ if e.is_Number() || e.is_Symbol() || e.is_Add() || e.is_Mul() || e.is_Pow() => None,
            name => not_ported(format!("a {name} as an element of a module")),
        },
        Obj::Py(_) => match agca(o) {
            Some(Agca::Element(Element {
                data: Data::Vector(v),
                ..
            })) => Some(els_obj(v)),
            Some(_) => None,
            None if as_el(o).is_some() => None,
            None => not_ported(format!("a {} as an element of a module", type_name(o))),
        },
        Obj::Int(_)
        | Obj::Bool(_)
        | Obj::Float(_)
        | Obj::Complex(..)
        | Obj::Str(_)
        | Obj::Dict(_)
        | Obj::None
        | Obj::Dmp(_)
        | Obj::Elem(_) => None,
        o if as_ring(o).is_some() => None,
        o => not_ported(format!("a {} as an element of a module", type_name(o))),
    }
}

fn arg(o: &Obj) -> Arg {
    if let Some(Agca::Element(e)) = agca(o) {
        return Arg::Element(e.clone());
    }
    if matches!(o, Obj::Int(i) if i.is_zero()) {
        return Arg::Zero;
    }
    match iterable(o) {
        Some(v) => Arg::Items(v.iter().map(item).collect()),
        None => Arg::Other,
    }
}

fn not_iterable(o: &Obj) -> ! {
    type_error(format!("'{}' object is not iterable", type_name(o)))
}

fn all(o: &Obj) -> Vec<Obj> {
    iterable(o).unwrap_or_else(|| not_iterable(o))
}

/// The keywords `order` and `TOP`.
fn options(args: &mut Args) -> Options {
    Options {
        order: args.take("order").map(|o| order_arg(&o)),
        top: args.take("TOP").map(|o| o.truthy()),
    }
}

/// `R.convert(o, base)`.
pub(crate) fn ring_convert(r: &Ring, o: &Obj, base: Option<&Obj>) -> RingEl {
    let fail = || -> ! {
        raise(
            ErrorKind::CoercionFailed,
            format!("Cannot convert a {} to {r}", type_name(o)),
        )
    };
    let q = match r {
        Ring::Old(old) => {
            if ring_el(o).is_some_and(|a| matches!(a, RingEl::Quotient(_)))
                || base.is_some_and(|b| matches!(agca(b), Some(Agca::Ring(_))))
            {
                fail();
            }
            return RingEl::Old(routes_agca::ring_convert(old, o, base));
        }
        Ring::Quotient(q) => &q.ring,
    };
    let through = |a: &Obj, k0: &Obj| r.make(routes_agca::ring_convert(q, a, Some(k0)));
    let from_domain = |k0: &Dom, a: &El| {
        let c = super::polyobj::elem(k0, a.clone());
        match (k0, own_domain(&c)) {
            (Dom::QQ | Dom::ZZI | Dom::QQI, _) => {
                no_attribute("QuotientRing", &format!("from_{}", domains::name(k0)))
            }
            (Dom::ZZ | Dom::RR(_) | Dom::Frac(_), _) => through(&c, &Obj::Domain(k0.clone())),
            (Dom::Poly(p), Some((_, El::Poly(f)))) if f.is_ground() => {
                let lc = super::polyobj::elem(&p.domain, f.lc());
                ring_convert(r, &lc, Some(&Obj::Domain(p.domain.clone())))
            }
            (Dom::Ext(e), Some((_, El::Ext(v)))) => {
                let p = OldEl::Dmp(DMP::new(v, &e.domain, 0));
                through(&el_obj(p), &ring_obj(&extensions::ring(e)))
            }
            (Dom::EX(_) | Dom::EXRAW(_), _) => r.make(q.from_sympy(&domains::ex(a))),
            _ => fail(),
        }
    };
    if matches!(o, Obj::Expr(e) if not_a_coeff(e)) {
        fail();
    }
    match base {
        Some(Obj::Domain(k0)) => {
            return from_domain(k0, &super::routes_domains::own(k0, o));
        }
        Some(base) => {
            let (Some(a), Some(k0)) = (ring_el(o), ring_of(base)) else {
                not_ported("this conversion to a quotient ring");
            };
            return r.convert_from(&a, &k0);
        }
        None => {}
    }
    if let Some(a) = ring_el(o) {
        return r.convert(&Item::El(a));
    }
    let from_expr = |e: &crate::expr::Expr| {
        let kinds = [ErrorKind::TypeError, ErrorKind::ValueError];
        catch_any(&kinds, || r.make(q.from_sympy(e))).unwrap_or_else(|_| fail())
    };
    match o {
        Obj::Expr(e) if crate::polys::poly::Poly::of(e).is_some() => {
            not_ported("a Poly in a quotient ring")
        }
        Obj::Expr(e) => from_expr(e),
        o if let Some((k0, c)) = own_domain(o) => match k0 {
            Dom::QQ => from_expr(&domains::to_sympy(&k0, &c)),
            Dom::Alg(_) => fail(),
            Dom::RR(p) | Dom::CC(p) if p != 53 => {
                not_ported("converting a number of another precision")
            }
            _ => from_domain(&k0, &c),
        },
        Obj::None | Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Str(_) | Obj::Py(_) => {
            fail()
        }
        o => not_ported(format!("converting a {} to a quotient ring", type_name(o))),
    }
}

/// The `AttributeError` of converting from a quotient ring: no domain has a
/// `from_QuotientRing`.
pub(super) fn from_quotient_ring(base: &Obj, class: &str) {
    if let Some(Agca::Ring(_)) = agca(base) {
        no_attribute(class, "from_QuotientRing");
    }
}

/// `Q(a)`.
fn ring_new(q: &Rc<QuotientRing>, a: &Obj) -> RingEl {
    let ring = Ring::Quotient(q.clone());
    let made = match (q.ring.class, as_el(a)) {
        (Class::Global, Some(e @ OldEl::Dmp(_))) | (Class::Local, Some(e @ OldEl::Dmf(_))) => e,
        _ if is_ours(a) => not_ported("this in a quotient ring"),
        _ => routes_agca::ring_new(&q.ring, a),
    };
    ring.make(made)
}

fn ideal(r: &Ring, gens: &[Obj]) -> Ideal {
    r.ideal(&gens.iter().map(item).collect::<Vec<_>>())
}

/// `R.quotient_ring(e)`.
fn quotient_ring(r: &Ring, e: &Obj) -> Obj {
    let i = match agca(e) {
        Some(Agca::Ideal(i)) => i.clone(),
        _ => ideal(r, &all(e)),
    };
    obj(Agca::Ring(r.quotient_ring(&i)))
}

fn normal_form(o: Option<Obj>) -> NormalForm {
    match o {
        None | Some(Obj::None) => NormalForm::Mora,
        Some(Obj::Entry(f)) => match f.target.rsplit('.').next() {
            Some("sdm_nf_mora") => NormalForm::Mora,
            Some("sdm_nf_buchberger") => NormalForm::Buchberger,
            Some("sdm_nf_buchberger_reduced") => NormalForm::BuchbergerReduced,
            _ => not_ported("this normal form"),
        },
        Some(_) => not_ported("this normal form"),
    }
}

// ---------------------------------------------------------------------------
// calls

fn need_module(o: Option<&Obj>) -> Mod {
    match o.and_then(agca) {
        Some(Agca::Module(m)) => m.clone(),
        _ => not_ported("this for a module"),
    }
}

fn need_ideal(o: &Obj) -> Ideal {
    match agca(o) {
        Some(Agca::Ideal(i)) => i.clone(),
        _ => raise(ErrorKind::ValueError, "J must be an ideal"),
    }
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "sympy.polys.domains.quotientring.QuotientRing" {
        let [r, i] = args.bind(["ring", "ideal"], 2);
        let (Some(Ring::Old(r)), Some(i)) = (r.as_ref().and_then(ring_of), i) else {
            not_ported("a QuotientRing of these");
        };
        return Ok(obj(Agca::Ring(QuotientRing::new(&r, &need_ideal(&i)))));
    }
    if target == RING_ELEMENT {
        let [ring, data] = args.bind(["ring", "data"], 2);
        let attributes = [("ring", ring), ("data", data)];
        let attributes = attributes.map(|(k, v)| (k, v.expect("required")));
        let made = Instance::new(RING_ELEMENT, Obj::None, attributes.to_vec());
        return Ok(from_instance(&made));
    }
    if target == IDEAL {
        let [r, m] = args.bind(["ring", "module"], 2);
        let Some(ring) = r.as_ref().and_then(ring_of) else {
            not_ported("an ideal of this ring");
        };
        let module = need_module(m.as_ref());
        return Ok(ideal_obj(Ideal { ring, module }));
    }
    if [VECTOR, QUOTIENT_ELEMENT].contains(&target) {
        let [m, data] = args.bind(["module", "data"], 2);
        let (module, data) = (need_module(m.as_ref()), data.expect("required"));
        let data = if target == VECTOR {
            let data = dispatch::iterate(&data);
            let own = |a: &Obj| ring_el(a).unwrap_or_else(|| not_ported("this vector"));
            Data::Vector(data.iter().map(own).collect())
        } else {
            let Some(Agca::Element(e)) = agca(&data) else {
                not_ported("this element of a quotient module")
            };
            Data::Quotient(Box::new(e.clone()))
        };
        return Ok(elem_obj(&Element { module, data }));
    }
    if target == "sympy.polys.agca.homomorphisms.homomorphism" {
        let [d, c, m] = args.bind(["domain", "codomain", "matrix"], 3);
        let (d, c) = (d.expect("required"), c.expect("required"));
        let (Some(Agca::Module(d)), Some(Agca::Module(c))) = (agca(&d), agca(&c)) else {
            // (freepres asks for the attributes of a submodule)
            for (o, what) in [(&d, "Source"), (&c, "Target")] {
                if agca(o).is_some() {
                    continue;
                }
                let free = dispatch::attribute(o, "container");
                dispatch::method(o, "submodule", vec![], vec![]);
                if agca(&free).is_none() {
                    type_error(format!("{what} must be a module"));
                }
            }
            not_ported("a homomorphism between these");
        };
        let m = all(&m.expect("required"));
        let m: Vec<Arg> = m.iter().map(arg).collect();
        return Ok(hom_obj(homomorphism(d, c, &m)));
    }
    if let Some(name) = target.strip_prefix(HOMOMORPHISMS) {
        let sub = match name {
            "FreeModuleHomomorphism" => false,
            "SubModuleHomomorphism" => true,
            _ => return Err(args),
        };
        let [d, c, m] = args.bind(["domain", "codomain", "matrix"], 3);
        for (o, what) in [(&d, "Source"), (&c, "Target")] {
            if !matches!(o.as_ref().and_then(agca), Some(Agca::Module(_))) {
                type_error(format!("{what} must be a module"));
            }
        }
        let m = all(&m.expect("required"));
        let m: Vec<Arg> = m.iter().map(arg).collect();
        let (d, c) = (need_module(d.as_ref()), need_module(c.as_ref()));
        return Ok(hom_obj(Homomorphism::new(&d, &c, &m, sub)));
    }
    let Some(name) = target.strip_prefix(MODULES) else {
        return Err(args);
    };
    Ok(mod_obj(&match name {
        "FreeModule" | "FreeModulePolyRing" | "FreeModuleQuotientRing" => {
            let [ring, rank] = args.bind(["ring", "rank"], 2);
            let (ring, rank) = (ring.expect("required"), rank.expect("required"));
            let rank = usize::try_from(small(&rank))
                .unwrap_or_else(|_| not_ported("a free module of negative rank"));
            let Some(ring) = ring_of(&ring) else {
                if matches!(ring, Obj::Domain(_)) && name != "FreeModule" {
                    raise(
                        ErrorKind::NotImplementedError,
                        "This implementation only works over polynomial or quotient rings",
                    );
                }
                not_ported("a module over this ring");
            };
            match name {
                "FreeModule" => Module::free(&ring, rank),
                "FreeModulePolyRing" => Module::free_poly(&ring, rank),
                _ => Module::free_quotient(&ring, rank),
            }
        }
        "SubModulePolyRing" | "SubModuleQuotientRing" | "SubQuotientModule" => {
            // (`order` and `TOP`)
            if name != "SubModuleQuotientRing" && args.pos.len() > 2 {
                let more = args.pos.split_off(2);
                let names = ["order", "TOP"].map(String::from);
                args.kw.extend(names.into_iter().zip(more));
            }
            let o = if name == "SubModuleQuotientRing" {
                Options::default()
            } else {
                options(&mut args)
            };
            let [gens, container] = args.bind(["gens", "container"], 2);
            let gens = all(&gens.expect("required"));
            let gens: Vec<Arg> = gens.iter().map(arg).collect();
            let container = need_module(container.as_ref());
            match name {
                "SubModulePolyRing" => Module::sub_poly(&gens, &container, &o),
                "SubQuotientModule" => Module::sub_quotient(&gens, &container, &o),
                _ if matches!(container.kind, ModKind::FreeQuotient { .. }) => {
                    Module::sub_quotient_ring(&gens, &container)
                }
                _ => not_ported("a SubModuleQuotientRing of this module"),
            }
        }
        "QuotientModule" => {
            let [ring, base, sub] = args.bind(["ring", "base", "submodule"], 3);
            let ring = ring.as_ref().and_then(ring_of);
            let ring = ring.unwrap_or_else(|| not_ported("a module over this ring"));
            Module::quotient(
                &ring,
                &need_module(base.as_ref()),
                &need_module(sub.as_ref()),
            )
        }
        _ => return Err(args),
    }))
}

// ---------------------------------------------------------------------------
// attributes and methods

/// The methods of the old rings that have to do with modules.
fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    if !["ideal", "free_module", "quotient_ring"].contains(&name) {
        return Err(args);
    }
    match as_ring(o) {
        Some(r) => Ok(ring_method(&Ring::old(r), name, args)),
        None => Err(args),
    }
}

fn ring_method(r: &Ring, name: &str, mut args: Args) -> Obj {
    match name {
        "ideal" => {
            args.no_more_keywords();
            ideal_obj(ideal(r, &args.pos))
        }
        "free_module" => {
            let [rank] = args.bind(["rank"], 1);
            let rank = small(&rank.expect("required"));
            if rank < 0 {
                not_ported("a free module of negative rank");
            }
            mod_obj(&r.free_module(rank as usize))
        }
        _ => {
            let [e] = args.bind(["e"], 1);
            quotient_ring(r, &e.expect("required"))
        }
    }
}

fn quotient_obj(q: ModuleQuotient) -> Obj {
    match q {
        ModuleQuotient::Ideal(i) => ideal_obj(i),
        ModuleQuotient::Relations(i, r) => Obj::tuple(vec![ideal_obj(i), vectors(&r)]),
    }
}

/// A list of lists.
fn vectors(v: &[Vec<RingEl>]) -> Obj {
    Obj::list(v.iter().map(|x| Obj::list(els_obj(x))).collect())
}

fn elements(v: &[Element]) -> Obj {
    Obj::tuple(v.iter().map(elem_obj).collect())
}

/// `isinstance(o, Module)`, or the error that `name` makes of others.
fn other_module(o: Option<Obj>, name: &str) -> Mod {
    match o.as_ref().and_then(agca) {
        Some(Agca::Module(m)) => m.clone(),
        _ if ["union", "intersect", "module_quotient"].contains(&name) => {
            type_error("this is not a SubModule")
        }
        _ => not_ported(format!("{name} with what is no module")),
    }
}

fn module_method(m: &Mod, name: &str, mut args: Args) -> Obj {
    let truth = Obj::Bool;
    let sub_only = |ok: bool| {
        if !ok {
            raise(
                ErrorKind::AttributeError,
                format!("the module has no attribute '{name}'"),
            );
        }
    };
    match name {
        "submodule" => {
            let o = options(&mut args);
            args.no_more_keywords();
            let gens: Vec<Arg> = args.pos.iter().map(arg).collect();
            return mod_obj(&m.submodule(&gens, &o));
        }
        "convert" => {
            let [e, _m] = args.bind(["elem", "M"], 1);
            return elem_obj(&m.convert(&arg(&e.expect("required"))));
        }
        "contains" => {
            let [e] = args.bind(["elem"], 1);
            return truth(m.contains(&arg(&e.expect("required"))));
        }
        "subset" => {
            let [o] = args.bind(["other"], 1);
            let o = all(&o.expect("required"));
            return truth(m.subset(&o.iter().map(arg).collect::<Vec<_>>()));
        }
        "quotient_module" => {
            let o = options(&mut args);
            let [n] = args.bind(["other"], 1);
            return mod_obj(&m.quotient_module(&other_module(n, name), &o));
        }
        "is_submodule" => {
            let [n] = args.bind(["other"], 1);
            let n = n.expect("required");
            return truth(match agca(&n) {
                Some(Agca::Module(n)) => m.is_submodule(n),
                _ => false,
            });
        }
        "multiply_ideal" => {
            let [i] = args.bind(["other"], 1);
            match agca(&i.expect("required")) {
                Some(Agca::Ideal(i)) => return mod_obj(&m.multiply_ideal(i)),
                _ => not_ported("multiply_ideal of what is no ideal"),
            }
        }
        "union" => {
            sub_only(m.sub().is_some());
            let [n] = args.bind(["other"], 1);
            return mod_obj(&m.union(&other_module(n, name)));
        }
        "intersect" | "module_quotient" => {
            sub_only(m.sub().is_some());
            let relations = args.take("relations").is_some_and(|r| r.truthy());
            let [n] = args.bind(["other"], 1);
            let n = other_module(n, name);
            if name == "module_quotient" {
                return quotient_obj(m.module_quotient(&n, relations));
            }
            let (i, a, b) = m.intersect(&n);
            if relations {
                let tuples = |v: &[Vec<RingEl>]| {
                    Obj::list(v.iter().map(|x| Obj::tuple(els_obj(x))).collect())
                };
                return Obj::tuple(vec![mod_obj(&i), tuples(&a), tuples(&b)]);
            }
            return mod_obj(&i);
        }
        "syzygy_module" => {
            sub_only(m.sub().is_some());
            let o = options(&mut args);
            let [] = args.bind([], 0);
            return mod_obj(&m.syzygy_module(&o));
        }
        "in_terms_of_generators" => {
            sub_only(m.sub().is_some());
            let [e] = args.bind(["e"], 1);
            let v = m.in_terms_of_generators(&arg(&e.expect("required")));
            return Obj::list(els_obj(&v));
        }
        "reduce_element" => {
            sub_only(m.sub().is_some());
            let [x, nf] = args.bind(["x", "NF"], 1);
            let x = x.expect("required");
            if !matches!(m.kind, ModKind::SubPoly { .. }) {
                return x;
            }
            let v = all(&x);
            let v = v.iter().map(|a| ring_el(a).unwrap_or_else(|| no_dict(a)));
            let e = m.reduce_element(&v.collect::<Vec<_>>(), normal_form(nf));
            return elem_obj(&e.expect("a submodule of a polynomial ring's module"));
        }
        "lift" => {
            let [e] = args.bind(["elem"], 1);
            match agca(&e.expect("required")) {
                Some(Agca::Element(e)) => return elem_obj(&m.lift(e)),
                _ => not_ported("lift of this object"),
            }
        }
        "unlift" => {
            m.quot();
            let [e] = args.bind(["elem"], 1);
            match agca(&e.expect("required")) {
                Some(Agca::Element(e)) => return elem_obj(&m.convert(&Arg::from(e.below()))),
                _ => not_ported("unlift of this object"),
            }
        }
        "_groebner_vec" => {
            let [extended] = args.bind(["extended"], 0);
            let list = |v: &[Element]| Obj::list(v.iter().map(elem_obj).collect());
            if extended.is_some_and(|e| e.truthy()) {
                let (g, r) = m.groebner_vec_extended();
                return Obj::tuple(vec![list(&g), vectors(&r)]);
            }
            return list(&m.groebner_vec());
        }
        _ => {}
    }
    let [] = args.bind([], 0);
    match name {
        "is_zero" => truth(m.is_zero()),
        "is_full_module" => {
            sub_only(m.sub().is_some());
            truth(m.is_full_module())
        }
        "basis" => elements(&m.basis()),
        "identity_hom" => hom_obj(homs::identity(m)),
        "inclusion_hom" => hom_obj(homs::inclusion(m)),
        "quotient_hom" => {
            sub_only(m.is_quotient());
            hom_obj(homs::quotient(m))
        }
        _ => not_ported(format!("the method {name} of a module")),
    }
}

fn no_dict(o: &Obj) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute 'to_dict'", type_name(o)),
    )
}

fn ideal_method(i: &Ideal, name: &str, mut args: Args) -> Obj {
    let truth = Obj::Bool;
    match name {
        "contains" => {
            let [e] = args.bind(["elem"], 1);
            truth(i.contains(&item(&e.expect("required"))))
        }
        "subset" => {
            let [o] = args.bind(["other"], 1);
            let o = o.expect("required");
            truth(match agca(&o) {
                Some(Agca::Ideal(j)) => i.contains_ideal(j),
                _ => all(&o).iter().all(|x| i.has(&item(x))),
            })
        }
        "quotient" => {
            let relations = args.take("relations").is_some_and(|r| r.truthy());
            let [j] = args.bind(["J"], 1);
            quotient_obj(i.quotient(&need_ideal(&j.expect("required")), relations))
        }
        "intersect" | "union" | "product" => {
            let [j] = args.bind(["J"], 1);
            let j = need_ideal(&j.expect("required"));
            ideal_obj(match name {
                "intersect" => i.intersect(&j),
                "union" => i.union(&j),
                _ => i.product(&j),
            })
        }
        "in_terms_of_generators" => {
            let [e] = args.bind(["e"], 1);
            Obj::list(els_obj(
                &i.in_terms_of_generators(&item(&e.expect("required"))),
            ))
        }
        "reduce_element" => {
            let [x, nf] = args.bind(["x", "NF"], 1);
            let x = x.expect("required");
            if !matches!(i.module.kind, ModKind::SubPoly { .. }) {
                return x;
            }
            let a = ring_el(&x).unwrap_or_else(|| no_dict(&x));
            ring_el_obj(&i.reduce(&a, normal_form(nf), |a| a))
        }
        "is_zero" => {
            let [] = args.bind([], 0);
            truth(i.is_zero())
        }
        "is_whole_ring" => {
            let [] = args.bind([], 0);
            truth(i.is_whole_ring())
        }
        "is_prime" | "is_maximal" | "is_radical" | "is_primary" | "is_principal" | "radical"
        | "depth" | "height" | "saturate" => raise(ErrorKind::NotImplementedError, ""),
        _ => not_ported(format!("the method {name} of an ideal")),
    }
}

/// What the operators of a module element use for the data of the elements.
fn element_method(e: &Element, name: &str, args: Args) -> Obj {
    let op = match name {
        "add" => Kind::Add,
        "mul" => Kind::Mult,
        "div" => Kind::Div,
        "eq" => Kind::Sub,
        _ => not_ported(format!("the method {name} of an element of a module")),
    };
    args.no_more_keywords();
    let [a, b] = &args.pos[..] else {
        type_error(format!("{name}() takes 3 positional arguments"));
    };
    match &e.data {
        Data::Vector(_) => {
            let v = dispatch::iterate(a);
            if matches!(op, Kind::Mult | Kind::Div) {
                return Obj::tuple(v.iter().map(|x| eval::binop(op, x, b)).collect());
            }
            let w = dispatch::iterate(b);
            let mut pairs = v.iter().zip(&w);
            match op {
                Kind::Add => Obj::tuple(pairs.map(|(x, y)| eval::binop(op, x, y)).collect()),
                _ => Obj::Bool(pairs.all(|(x, y)| eval::py_eq(x, y))),
            }
        }
        Data::Quotient(_) if name == "eq" => {
            let (ModKind::Quotient { killed, .. } | ModKind::SubQuotient { killed, .. }) =
                &e.module.kind
            else {
                not_ported("eq of an element of this module");
            };
            Obj::Bool(killed.contains(&arg(&eval::binop(op, a, b))))
        }
        Data::Quotient(_) => eval::binop(op, a, b),
    }
}

fn quotient_ring_method(q: &Rc<QuotientRing>, name: &str, mut args: Args) -> Obj {
    let ring = Ring::Quotient(q.clone());
    let own = |o: &Obj| match agca(o) {
        Some(Agca::RingEl(a)) => a.clone(),
        _ => raise(ErrorKind::AttributeError, "'data'"),
    };
    match name {
        "ideal" | "free_module" | "quotient_ring" => return ring_method(&ring, name, args),
        "poly_ring" | "frac_field" => {
            raise(ErrorKind::NotImplementedError, "nested domains not allowed")
        }
        "convert" | "convert_from" => {
            let [a, base] = args.bind(["element", "base"], if name == "convert" { 1 } else { 2 });
            let base = super::routes::given(base);
            let a = ring_convert(&ring, &a.expect("required"), base.as_ref());
            return ring_el_obj(&a);
        }
        _ => args.no_more_keywords(),
    }
    let pos = &args.pos;
    let one = || match &pos[..] {
        [a] => a,
        _ => type_error("expected one argument"),
    };
    match name {
        "new" => ring_el_obj(&ring_new(q, one())),
        "from_sympy" => match one() {
            Obj::Expr(e) => ring_el_obj(&ring.make(q.ring.from_sympy(e))),
            _ => not_ported("from_sympy of this object"),
        },
        "to_sympy" => Obj::Expr(q.ring.to_sympy(&own(one()).data)),
        "revert" => ring_el_obj(&RingEl::Quotient(q.revert(&own(one())))),
        "is_unit" => {
            let a = own(one());
            Obj::Bool(catch_any(&[ErrorKind::NotReversible], || q.revert(&a)).is_ok())
        }
        "is_zero" => Obj::Bool(q.is_zero(&own(one()))),
        "of_type" => Obj::Bool(matches!(agca(one()), Some(Agca::RingEl(_)))),
        "from_QuotientRing" => {
            let [a, k0] = &pos[..] else {
                type_error("expected two arguments")
            };
            match agca(k0) {
                Some(Agca::Ring(_)) if super::eval::py_eq(k0, &obj(Agca::Ring(q.clone()))) => {
                    a.clone()
                }
                _ => Obj::None,
            }
        }
        // K1(K1.ring.convert(a, K0))
        "from_ZZ"
        | "from_ZZ_python"
        | "from_ZZ_gmpy"
        | "from_QQ_python"
        | "from_QQ_gmpy"
        | "from_RealField"
        | "from_GlobalPolynomialRing"
        | "from_FractionField" => {
            let [a, k0] = &pos[..] else {
                type_error("expected two arguments")
            };
            let a = routes_agca::ring_convert(&q.ring, a, Some(k0));
            ring_el_obj(&ring.make(a))
        }
        _ => not_ported(format!("the method QuotientRing.{name}")),
    }
}

fn hom_method(h: &Rc<Homomorphism>, name: &str, mut args: Args) -> Obj {
    if let "restrict_domain" | "restrict_codomain" | "quotient_domain" | "quotient_codomain" = name
    {
        let [sm] = args.bind(["sm"], 1);
        let sm = other_module(sm, name);
        let f = (**h).clone();
        return hom_obj(match name {
            "restrict_domain" => f.restrict_domain(&sm),
            "restrict_codomain" => f.restrict_codomain(&sm),
            "quotient_domain" => f.quotient_domain(&sm),
            _ => f.quotient_codomain(&sm),
        });
    }
    let [] = args.bind([], 0);
    let truth = Obj::Bool;
    match name {
        "kernel" => mod_obj(&h.kernel()),
        "image" => mod_obj(&h.image()),
        "is_injective" => truth(h.is_injective()),
        "is_surjective" => truth(h.is_surjective()),
        "is_isomorphism" => truth(h.is_injective() && h.is_surjective()),
        "is_zero" => truth(h.is_zero()),
        "_sympy_matrix" => sympy_matrix(h),
        _ => not_ported(format!("the method {name} of a homomorphism")),
    }
}

/// `f._sympy_matrix()`.
fn sympy_matrix(h: &Homomorphism) -> Obj {
    let rows = h.rows();
    let rows = rows
        .into_iter()
        .map(|r| Obj::list(r.into_iter().map(Obj::Expr).collect()));
    let class = dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true);
    let m = dispatch::call(&class, vec![Obj::list(rows.collect())], vec![]);
    dispatch::method(&m, "transpose", vec![], vec![])
}

fn hom_text(h: &Homomorphism) -> String {
    let repr = dispatch::object("builtins.repr", false);
    let Obj::Str(text) = dispatch::call(&repr, vec![sympy_matrix(h)], vec![]) else {
        unreachable!("a string")
    };
    let mut lines: Vec<String> = text.split('\n').map(str::to_string).collect();
    let t = format!(" : {} -> {}", h.domain, h.codomain);
    let s = " ".repeat(t.chars().count());
    let middle = lines.len() / 2;
    for (i, line) in lines.iter_mut().enumerate() {
        line.push_str(if i == middle { &t } else { &s });
    }
    lines.join("\n")
}

/// `str(o)` and `repr(o)`, which are the same.
pub(super) fn text(o: &Obj) -> Option<String> {
    Some(match agca(o)? {
        Agca::Module(m) => m.to_string(),
        Agca::Element(e) => e.to_string(),
        Agca::Ideal(i) => i.to_string(),
        Agca::Ring(q) => Ring::Quotient(q.clone()).to_string(),
        Agca::RingEl(a) => a.name(),
        Agca::Hom(h) => hom_text(h),
    })
}

// ---------------------------------------------------------------------------
// operators

/// `a.__op__(b)`; `None` is `NotImplemented`.
fn forward(op: Kind, a: &Agca, b: &Obj) -> Option<Obj> {
    match a {
        Agca::Module(m) => match op {
            Kind::Div => {
                let e = match agca(b) {
                    Some(Agca::Module(e)) => e.clone(),
                    _ => {
                        let gens: Vec<Arg> = all(b).iter().map(arg).collect();
                        m.submodule(&gens, &Options::default())
                    }
                };
                Some(mod_obj(&m.quotient_module(&e, &Options::default())))
            }
            Kind::Mult => {
                let i = match agca(b) {
                    Some(Agca::Ideal(i)) => i.clone(),
                    _ => {
                        let kinds = [ErrorKind::CoercionFailed, ErrorKind::NotImplementedError];
                        let b = std::slice::from_ref(b);
                        catch_any(&kinds, || ideal(&m.ring, b)).ok()?
                    }
                };
                Some(mod_obj(&m.multiply_ideal(&i)))
            }
            Kind::Add if let Some(sub) = m.sub() => {
                let q = sub.container.quotient_module(m, &Options::default());
                Some(elem_obj(&q.convert(&arg(b))))
            }
            _ => None,
        },
        Agca::Ideal(i) => match op {
            Kind::Add => {
                if let Some(Agca::Ideal(j)) = agca(b) {
                    return Some(ideal_obj(i.union(j)));
                }
                let q = i.ring.quotient_ring(i);
                Some(match ring_el(b) {
                    Some(RingEl::Quotient(_)) => b.clone(),
                    Some(RingEl::Old(_)) => ring_el_obj(&ring_new(&q, b)),
                    None => ring_el_obj(&ring_convert(&Ring::Quotient(q), b, None)),
                })
            }
            Kind::Mult => {
                let j = match agca(b) {
                    Some(Agca::Ideal(j)) => j.clone(),
                    _ => coerced(|| ideal(&i.ring, std::slice::from_ref(b)))?,
                };
                Some(ideal_obj(i.product(&j)))
            }
            Kind::Pow => match b {
                Obj::Int(n) if n.is_negative() => None,
                Obj::Int(_) => Some(ideal_obj(i.pow(small(b) as u64))),
                _ => not_ported("a power of an ideal with this exponent"),
            },
            _ => None,
        },
        Agca::Element(e) => {
            let scalar = |f: &dyn Fn(&Item) -> Element| {
                let c = coerced(|| e.module.ring.convert(&item(b)))?;
                Some(elem_obj(&f(&Item::El(c))))
            };
            let om = || coerced(|| e.coerce(&arg(b))).map(Arg::Element);
            match op {
                Kind::Add => Some(elem_obj(&e.add(&om()?))),
                Kind::Sub => Some(elem_obj(&e.sub(&om()?))),
                Kind::Mult => scalar(&|c| e.mul(c)),
                Kind::Div => scalar(&|c| e.div(c)),
                _ => None,
            }
        }
        Agca::RingEl(a) => {
            let kinds = [ErrorKind::NotImplementedError, ErrorKind::CoercionFailed];
            let ring = Ring::Quotient(a.ring.clone());
            let convert = |b: &Obj| match catch_any(&kinds, || ring.convert(&item(b))) {
                Ok(RingEl::Quotient(b)) => Some(b),
                _ => None,
            };
            let made = |a| Some(ring_el_obj(&RingEl::Quotient(a)));
            match op {
                Kind::Add => made(a.add(&convert(b)?)),
                Kind::Sub => made(match agca(b) {
                    Some(Agca::RingEl(b)) => a.sub(b),
                    _ => a.add(&convert(&eval::unary(Kind::USub, b))?),
                }),
                Kind::Mult => made(a.mul(&convert(b)?)),
                Kind::Div => made(a.div(&convert(b)?)),
                Kind::Pow => match b {
                    Obj::Int(_) => made(a.pow(small(b))),
                    _ => not_ported("a power of a QuotientRingElement with this exponent"),
                },
                _ => None,
            }
        }
        Agca::Hom(f) => {
            let ring = &f.domain.ring;
            let scalar = || coerced(|| ring.convert(&item(b)));
            match (op, agca(b)) {
                (Kind::Mult, Some(Agca::Hom(g))) if let Some(h) = f.compose(g) => Some(hom_obj(h)),
                (Kind::Mult, _) => {
                    let c = scalar()?;
                    coerced(|| hom_obj(f.scale(&c)))
                }
                (Kind::Div, _) => {
                    let c = scalar()?;
                    coerced(|| hom_obj(f.scale(&c.one_over())))
                }
                (Kind::Add, Some(Agca::Hom(g))) => f.add(g).map(hom_obj),
                (Kind::Sub, Some(Agca::Hom(g))) => f.sub(g).map(hom_obj),
                _ => None,
            }
        }
        Agca::Ring(q) => match op {
            Kind::Div => Some(quotient_ring(&Ring::Quotient(q.clone()), b)),
            _ => None,
        },
    }
}

/// `b.__rop__(a)`.
fn backward(op: Kind, a: &Obj, b: &Agca) -> Option<Obj> {
    match (op, b) {
        (Kind::Mult | Kind::Add, Agca::Ring(_)) | (Kind::Add, Agca::Hom(_)) => None,
        (Kind::Mult | Kind::Add, b) => forward(op, b, a),
        (Kind::Sub, Agca::Element(e)) => forward(Kind::Add, &Agca::Element(e.neg()), a),
        (Kind::Sub, Agca::RingEl(e)) => forward(Kind::Add, &Agca::RingEl(e.neg()), a),
        (Kind::Div, Agca::RingEl(e)) => forward(Kind::Mult, &Agca::RingEl(e.ring.revert(e)), a),
        _ => None,
    }
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if let (Kind::Div, Some(r)) = (op, as_ring(a)) {
        return Some(quotient_ring(&Ring::old(r), b));
    }
    let (x, y) = (agca(a), agca(b));
    if x.is_none() && y.is_none() {
        return None;
    }
    if x.is_none() {
        // (what the methods of the other object do)
        match a {
            Obj::Matrix(_) | Obj::Str(_) => not_ported("an operator with this object"),
            _ if !matches!(op, Kind::Add | Kind::Sub | Kind::Mult | Kind::Div) => {
                not_ported("this operator with an object of sympy.polys.agca")
            }
            _ => {}
        }
    }
    if let Some(x) = x
        && let Some(r) = forward(op, x, b)
    {
        return Some(r);
    }
    // (objects of one class are not asked twice)
    let again = match (x, y) {
        (Some(x), Some(y)) => x.class() != y.class(),
        _ => true,
    };
    let r = y.filter(|_| again).and_then(|y| backward(op, a, y));
    Some(r.unwrap_or_else(|| eval::unsupported(op, a, b)))
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let x = agca(a)?;
    Some(match (op, x) {
        (Kind::USub, Agca::Element(e)) => elem_obj(&e.neg()),
        (Kind::USub, Agca::RingEl(e)) => ring_el_obj(&RingEl::Quotient(e.neg())),
        _ => type_error(format!("bad operand type for unary: '{}'", type_name(a))),
    })
}

fn contains(o: &Obj, e: &Obj) -> Option<bool> {
    Some(match agca(o)? {
        Agca::Module(m) => m.contains(&arg(e)),
        Agca::Ring(q) => coerced(|| ring_convert(&Ring::Quotient(q.clone()), e, None)).is_some(),
        Agca::Element(m) => {
            let v = els_obj(m.vector());
            v.iter().any(|x| eval::py_eq(x, e))
        }
        _ => type_error("argument is not iterable"),
    })
}

/// The hooks of these objects, for [`super::areas`]. (Those of the
/// [`PyObject`] come first.)
pub(crate) const AREA: Area = Area {
    call,
    method,
    binop,
    unary,
    contains,
    ..Area::NONE
};

/// The objects with the attributes that SymPy's have, by their places.
#[derive(Default)]
pub(super) struct Parts(HashMap<*const (), (Rc<Instance>, Obj)>);

impl Parts {
    pub(super) fn of(&mut self, o: &Obj) -> Option<Rc<Instance>> {
        Some(match agca(o)? {
            Agca::Module(m) => self.module(m),
            Agca::Element(e) => self.element(e),
            Agca::Ideal(i) => self.ideal(i),
            Agca::Ring(q) => self.ring(q),
            Agca::RingEl(a) => self.ring_element(a),
            Agca::Hom(h) => {
                let (kernel, image) = h.known();
                let mut module = |m: Option<Mod>| m.map_or(Obj::None, |m| self.module_obj(&m));
                let (kernel, image) = (module(kernel), module(image));
                let attributes = vec![
                    ("domain", self.module_obj(&h.domain)),
                    ("codomain", self.module_obj(&h.codomain)),
                    ("ring", self.any_ring(&h.domain.ring)),
                    ("_ker", kernel),
                    ("_img", image),
                    ("matrix", self.elements(&h.matrix)),
                ];
                Instance::new(agca(o)?.class(), Obj::None, attributes)
            }
        })
    }

    fn any_ring(&mut self, r: &Ring) -> Obj {
        match r {
            Ring::Old(r) => ring_obj(r),
            Ring::Quotient(q) => Obj::Inst(self.ring(q)),
        }
    }

    /// `QuotientRing`, whose zero and one hold it.
    fn ring(&mut self, q: &Rc<QuotientRing>) -> Rc<Instance> {
        let at = Rc::as_ptr(q).cast();
        if let Some((i, _)) = self.0.get(&at) {
            return i.clone();
        }
        let i = Instance::new(RING, Obj::None, vec![]);
        self.0.insert(at, (i.clone(), obj(Agca::Ring(q.clone()))));
        i.set("ring", ring_obj(&q.ring));
        i.set("base_ideal", Obj::Inst(self.ideal(&q.base_ideal)));
        let ring = Ring::Quotient(q.clone());
        for (name, a) in [("zero", ring.zero()), ("one", ring.one())] {
            i.set(name, self.coefficient(&a));
        }
        i
    }

    fn ring_element(&mut self, a: &QuotientEl) -> Rc<Instance> {
        let attributes = vec![
            ("ring", Obj::Inst(self.ring(&a.ring))),
            ("data", el_obj(a.data.clone())),
        ];
        Instance::new(RING_ELEMENT, Obj::None, attributes)
    }

    fn coefficient(&mut self, a: &RingEl) -> Obj {
        match a {
            RingEl::Old(a) => el_obj(a.clone()),
            RingEl::Quotient(a) => Obj::Inst(self.ring_element(a)),
        }
    }

    fn ideal(&mut self, i: &Ideal) -> Rc<Instance> {
        let attributes = vec![
            ("ring", self.any_ring(&i.ring)),
            ("_module", self.module_obj(&i.module)),
        ];
        Instance::new(IDEAL, Obj::None, attributes)
    }

    fn element(&mut self, e: &Element) -> Rc<Instance> {
        let module = self.module_obj(&e.module);
        let (class, data) = match &e.data {
            Data::Vector(v) => {
                let v = v.iter().map(|a| self.coefficient(a)).collect();
                (VECTOR, Obj::tuple(v))
            }
            Data::Quotient(e) => (QUOTIENT_ELEMENT, Obj::Inst(self.element(e))),
        };
        Instance::new(class, Obj::None, vec![("module", module), ("data", data)])
    }

    fn elements(&mut self, v: &[Element]) -> Obj {
        Obj::tuple(v.iter().map(|e| Obj::Inst(self.element(e))).collect())
    }

    fn module_obj(&mut self, m: &Mod) -> Obj {
        Obj::Inst(self.module(m))
    }

    fn module(&mut self, m: &Mod) -> Rc<Instance> {
        let at = Rc::as_ptr(m).cast();
        if let Some((i, _)) = self.0.get(&at) {
            return i.clone();
        }
        let rank = ("rank", int(m.rank as i64));
        let mut attributes = vec![("ring", self.any_ring(&m.ring))];
        match m.sub() {
            Some(sub) => {
                // (the elements of a quotient module are those of another class)
                let dtype = match sub.container.is_quotient() {
                    true => QUOTIENT_ELEMENT,
                    false => VECTOR,
                };
                attributes.extend([
                    ("gens", self.elements(&sub.gens)),
                    ("container", self.module_obj(&sub.container)),
                    rank,
                    ("dtype", dispatch::object(dtype, true)),
                ]);
            }
            None if !m.is_quotient() => attributes.push(rank),
            None => {}
        }
        match &m.kind {
            ModKind::Free | ModKind::FreePoly => {}
            ModKind::FreeQuotient { quot } | ModKind::SubQuotientRing { quot, .. } => {
                attributes.push(("quot", self.module_obj(quot)));
            }
            ModKind::SubPoly { order, basis, .. } => {
                let dom = &m.ring.base().dom;
                let known = |v: &Option<Rc<Vec<Sdm>>>| {
                    v.as_ref().map_or(Obj::None, |v| {
                        let v = v.iter().map(|s| routes_sdm::sdm_obj(dom, s.clone()));
                        Obj::tuple(v.collect())
                    })
                };
                let basis = basis.borrow();
                attributes.extend([
                    ("order", order_to(order)),
                    ("_gb", known(&basis.gb)),
                    ("_gbe", known(&basis.gbe)),
                ]);
            }
            ModKind::Quotient { base, killed } => attributes.extend([
                ("base", self.module_obj(base)),
                ("killed_module", self.module_obj(killed)),
                ("rank", int(m.rank as i64)),
            ]),
            ModKind::SubQuotient { base, killed, .. } => attributes.extend([
                ("killed_module", self.module_obj(killed)),
                ("base", self.module_obj(base)),
            ]),
        }
        let i = Instance::new(module_class(m), Obj::None, attributes);
        self.0.insert(at, (i.clone(), mod_obj(m)));
        i
    }
}

pub(crate) fn state_text(o: &Obj) -> String {
    let mut parts = Parts::default();
    let i = parts.of(o).expect("an object of this module");
    instance::encode(&Obj::Inst(i))
}

fn module_class(m: &Mod) -> &'static str {
    match m.kind {
        ModKind::Free => FREE,
        ModKind::FreePoly => FREE_POLY,
        ModKind::FreeQuotient { .. } => FREE_QUOTIENT,
        ModKind::SubPoly { .. } => SUB_POLY,
        ModKind::SubQuotientRing { .. } => SUB_QUOTIENT_RING,
        ModKind::Quotient { .. } => QUOTIENT,
        ModKind::SubQuotient { .. } => SUB_QUOTIENT,
    }
}

fn no_attribute(class: &str, name: &str) -> ! {
    let class = class.rsplit('.').next().unwrap_or_default();
    raise(
        ErrorKind::AttributeError,
        format!("'{class}' object has no attribute '{name}'"),
    )
}

impl PyObject for Agca {
    fn same(&self, other: &Obj) -> Option<bool> {
        match (self, agca(other)) {
            (Agca::Module(a), Some(Agca::Module(b))) => Some(Rc::ptr_eq(a, b)),
            _ => None,
        }
    }

    fn class(&self) -> &'static str {
        match self {
            Agca::Module(m) => module_class(m),
            Agca::Element(e) => match e.data {
                Data::Vector(_) => VECTOR,
                Data::Quotient(_) => QUOTIENT_ELEMENT,
            },
            Agca::Ideal(_) => IDEAL,
            Agca::Ring(_) => RING,
            Agca::RingEl(_) => RING_ELEMENT,
            Agca::Hom(h) if h.sub => SUB_HOMOMORPHISM,
            Agca::Hom(_) => HOMOMORPHISM,
        }
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        state_text(&obj(self.clone()))
    }

    fn eq(&self, other: &Obj) -> bool {
        match (self, agca(other)) {
            (Agca::Element(e), _) => e.py_eq(&arg(other)),
            (Agca::Module(m), Some(Agca::Module(n))) => m.py_eq(n),
            (Agca::Ideal(i), Some(Agca::Ideal(j))) => i == j,
            (Agca::Ring(q), Some(Agca::Ring(r))) => Rc::ptr_eq(q, r) || q == r,
            (Agca::RingEl(a), Some(Agca::RingEl(b))) => a == b,
            (Agca::Hom(f), Some(Agca::Hom(g))) => f.py_eq(g),
            _ => false,
        }
    }

    fn truthy(&self) -> bool {
        match self {
            Agca::RingEl(a) => !a.ring.is_zero(a),
            _ => true,
        }
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        Some(match (self, name) {
            (Agca::Module(m), _) => match name {
                "ring" => any_ring_obj(&m.ring),
                "rank" => int(m.rank as i64),
                "gens" | "container" if m.sub().is_none() => no_attribute(self.class(), name),
                "gens" => elements(&m.sub()?.gens),
                "container" => mod_obj(&m.sub()?.container),
                "killed_module" if m.is_quotient() => mod_obj(m.killed()),
                "base" if m.is_quotient() => mod_obj(m.base()),
                "quot"
                    if matches!(
                        m.kind,
                        ModKind::FreeQuotient { .. } | ModKind::SubQuotientRing { .. }
                    ) =>
                {
                    mod_obj(m.quot())
                }
                "order" => match &m.kind {
                    ModKind::SubPoly { order, .. } => order_to(order),
                    _ => no_attribute(self.class(), name),
                },
                "killed_module" | "base" | "quot" => no_attribute(self.class(), name),
                "dtype" => {
                    let quotient = match m.sub() {
                        Some(sub) => sub.container.is_quotient(),
                        None => m.is_quotient(),
                    };
                    dispatch::object(if quotient { QUOTIENT_ELEMENT } else { VECTOR }, true)
                }
                _ => return None,
            },
            (Agca::Element(e), "module") => mod_obj(&e.module),
            (Agca::Element(e), "data") => match &e.data {
                Data::Vector(v) => Obj::tuple(els_obj(v)),
                Data::Quotient(e) => elem_obj(e),
            },
            (Agca::Ideal(i), "ring") => any_ring_obj(&i.ring),
            (Agca::Ideal(i), "_module") => mod_obj(&i.module),
            // (a generator)
            (Agca::Ideal(i), "gens") => dispatch::call(
                &dispatch::object("builtins.iter", false),
                vec![Obj::list(els_obj(&i.gens()))],
                vec![],
            ),
            (Agca::Ring(q), _) => match name {
                "ring" => ring_obj(&q.ring),
                "base_ideal" => ideal_obj(q.base_ideal.clone()),
                "zero" => ring_el_obj(&Ring::Quotient(q.clone()).zero()),
                "one" => ring_el_obj(&Ring::Quotient(q.clone()).one()),
                "is_Ring" | "has_assoc_Ring" => Obj::Bool(true),
                "is_Field" | "has_assoc_Field" | "is_PolynomialRing" | "is_Poly"
                | "is_FractionField" | "is_Numerical" | "is_Composite" | "is_PID" => {
                    Obj::Bool(false)
                }
                _ => return None,
            },
            (Agca::RingEl(a), "ring") => obj(Agca::Ring(a.ring.clone())),
            (Agca::RingEl(a), "data") => el_obj(a.data.clone()),
            (Agca::Hom(h), _) => match name {
                "domain" => mod_obj(&h.domain),
                "codomain" => mod_obj(&h.codomain),
                "ring" => any_ring_obj(&h.domain.ring),
                "matrix" => elements(&h.matrix),
                _ => return None,
            },
            _ => return None,
        })
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        match self {
            Agca::Module(m) => module_method(m, name, args),
            Agca::Ideal(i) => ideal_method(i, name, args),
            Agca::Ring(q) => quotient_ring_method(q, name, args),
            Agca::Hom(h) => hom_method(h, name, args),
            Agca::Element(e) => element_method(e, name, args),
            _ => not_ported(format!("the method {name} of a {}", self.class())),
        }
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        match self {
            Agca::Element(Element {
                data: Data::Vector(v),
                ..
            }) => eval::subscript(&Obj::tuple(els_obj(v)), idx),
            _ => type_error(format!("'{}' object is not subscriptable", self.class())),
        }
    }

    fn length(&self) -> usize {
        type_error(format!("object of type '{}' has no len()", self.class()))
    }

    fn call(&self, args: Args) -> Obj {
        args.no_more_keywords();
        let [a] = &args.pos[..] else {
            type_error("expected one argument");
        };
        match self {
            Agca::Hom(h) => elem_obj(&h.apply(&arg(a))),
            Agca::Ring(q) => ring_el_obj(&ring_new(q, a)),
            _ => type_error(format!("'{}' object is not callable", self.class())),
        }
    }

    fn iterate(&self) -> Vec<Obj> {
        match self {
            Agca::Element(e) => els_obj(e.vector()),
            _ => type_error(format!("'{}' object is not iterable", self.class())),
        }
    }
}
