//! The objects of `sympy.polys.numberfields`: modules, their elements, prime
//! ideals and `AlgIntPowers`, as SymPy's tests see them, and the functions
//! around them.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use rsympy_num::{Int, Rational};
use rsympy_poly::densearith::{
    dup_add, dup_mul, dup_neg, dup_pow, dup_quo_ground, dup_rem, dup_sub,
};
use rsympy_poly::densebasic::dup_strip;
use rsympy_poly::euclidtools::{dup_half_gcdex, dup_invert};
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::polys::algebraic::Coeffs;
use crate::polys::matrices::DomainMatrix;
use crate::polys::numberfields::basis::{nilradical_mod_p, round_two, round_two_of_field};
use crate::polys::numberfields::modules::{
    Element, Hnf, Module, MultTab, PowerBasis, Submodule, field_ext, find_min_poly,
    is_sq_maxrank_hnf, power, to_col,
};
use crate::polys::numberfields::primes::{
    PrimeIdeal, check_maximal_order, prime_decomp, prime_valuation, two_elt_rep,
};
use crate::polys::numberfields::utilities::{
    AlgIntPowers, CoeffSearch, Exponents, extract_fundamental_discriminant, supplement_a_subspace,
};
use crate::polys::poly::Poly;

use super::areas::Area;
use super::ast::Kind;
use super::dispatch::iterate;
use super::domainmatrix::{domain_matrix, wrap};
use super::eval::{self, Args, sympify_expr, type_error, type_name};
use super::ext::PyObject;
use super::instance::{self, Instance};
use super::polyobj::own_domain;
use super::pyobj::Obj;

const PACKAGE: &str = "sympy.polys.numberfields.";
const MODULE: &str = "sympy.polys.numberfields.modules.Module";
const POWER_BASIS: &str = "sympy.polys.numberfields.modules.PowerBasis";
const SUBMODULE: &str = "sympy.polys.numberfields.modules.Submodule";
const ELEMENT: &str = "sympy.polys.numberfields.modules.ModuleElement";
const POWER_BASIS_ELEMENT: &str = "sympy.polys.numberfields.modules.PowerBasisElement";
const RING: &str = "sympy.polys.numberfields.modules.EndomorphismRing";
const PRIME_IDEAL: &str = "sympy.polys.numberfields.primes.PrimeIdeal";
const POWERS: &str = "sympy.polys.numberfields.utilities.AlgIntPowers";
const INTEGER_POWERABLE: &str = "sympy.polys.polyutils.IntegerPowerable";

pub(crate) fn is_class(path: &str) -> bool {
    let all = [
        MODULE,
        POWER_BASIS,
        SUBMODULE,
        ELEMENT,
        POWER_BASIS_ELEMENT,
        RING,
        PRIME_IDEAL,
        POWERS,
    ];
    all.contains(&path)
}

/// An object of one of the classes above.
enum Field {
    /// `Module()`, which has no methods that work.
    Abstract,
    Module(Module),
    Element(Element),
    Ideal(PrimeIdeal),
    Powers(Rc<AlgIntPowers>),
    /// `EndomorphismRing(domain)`.
    Ring(Module),
}

fn object(f: Field) -> Obj {
    Obj::Py(Rc::new(f))
}

fn module(m: &Module) -> Obj {
    object(Field::Module(m.clone()))
}

fn sub(s: Rc<Submodule>) -> Obj {
    object(Field::Module(Module::Sub(s)))
}

fn element(e: Element) -> Obj {
    object(Field::Element(e))
}

fn ideal(p: PrimeIdeal) -> Obj {
    object(Field::Ideal(p))
}

fn field(o: &Obj) -> Option<&Field> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

/// An `ANP` over QQ that does not say which field it is of.
struct Anp {
    rep: Vec<El>,
    modulus: Vec<El>,
}

pub(crate) const ANP: &str = "sympy.polys.polyclasses.ANP";

/// `ANP(rep, mod, QQ)`.
pub(crate) fn anp(rep: Vec<El>, modulus: Vec<El>) -> Obj {
    let rep = dup_strip(rep);
    Obj::Py(Rc::new(Anp { rep, modulus }))
}

fn as_anp(o: &Obj) -> Option<&Anp> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

/// An `ANP` as such, or as an element of its field.
pub(super) fn to_anp(o: &Obj) -> Option<(Vec<El>, Vec<El>)> {
    if let Some(a) = as_anp(o) {
        return Some((a.rep.clone(), a.modulus.clone()));
    }
    match o {
        Obj::Elem(e) => match (&e.0, &e.1) {
            (Dom::Alg(f), El::Alg(v)) => Some((v.clone(), f.modulus.clone())),
            _ => None,
        },
        _ => None,
    }
}

/// The coefficients of a modulus, which may have been given as integers.
fn rationals(modulus: &[El]) -> Vec<El> {
    let q = |c: &El| match c {
        El::Int(n) => El::Rat(Rational::from_int(n.clone())),
        c => c.clone(),
    };
    modulus.iter().map(q).collect()
}

/// `o` as an element of the algebraic field `k`, if it is an `ANP` with the
/// modulus of `k`.
pub(super) fn in_field(k: &Dom, o: &Obj) -> Option<El> {
    match (k, as_anp(o)) {
        (Dom::Alg(f), Some(a)) if rationals(&a.modulus) == f.modulus => {
            Some(El::Alg(a.rep.clone()))
        }
        _ => None,
    }
}

/// `f.unify_ANP(g)`: the representations and the modulus in QQ.
fn unify_anp(f: &Obj, g: &Obj) -> (Vec<El>, Vec<El>, Vec<El>) {
    if let (Some((f, m)), Some((g, n))) = (to_anp(f), to_anp(g))
        && rationals(&m) == rationals(&n)
    {
        return (f, g, rationals(&m));
    }
    raise(ErrorKind::UnificationFailed, "Cannot unify");
}

/// The operators of `ANP`, where one operand at least is an [`Anp`].
fn anp_binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let k = &Dom::QQ;
    // an element of a ring over the field takes it as a coefficient
    let ring = |o: &Obj| match own_domain(o) {
        Some((Dom::Poly(r) | Dom::Frac(r), _)) => Some(r.domain.clone()),
        _ => None,
    };
    for (x, first) in [(a, true), (b, false)] {
        let y = if first { b } else { a };
        if as_anp(x).is_some()
            && let Some(d) = ring(y)
        {
            if first && op == Kind::Sub && !y.truthy() {
                // (converted to a rational number first)
                type_error("bad operand type for unary -: 'list'");
            }
            let Some(e) = in_field(&d, x) else {
                not_ported("an ANP and a polynomial over another domain");
            };
            let x = Obj::Elem(Rc::new((d, e)));
            let (a, b) = if first { (&x, b) } else { (a, &x) };
            return Some(eval::binop(op, a, b));
        }
    }
    let rational = |o: &Obj| {
        catch_any(&[ErrorKind::CoercionFailed], || {
            super::polyobj::convert(k, o)
        })
        .ok()
        .map(|c| dup_strip(vec![c]))
    };
    let (Some((f, m)), Some((g, _))) = (to_anp(a), to_anp(b)) else {
        // one of them is a number
        let Some((f, m)) = to_anp(a) else {
            let (g, m) = to_anp(b)?;
            let v = match op {
                Kind::Add => dup_add(&g, &rational(a)?, k),
                Kind::Sub => dup_add(&dup_neg(&g, k), &rational(a)?, k),
                Kind::Mult => dup_mul(&g, &rational(a)?, k),
                _ => return None,
            };
            return Some(anp(v, m));
        };
        let v = match op {
            Kind::Add => dup_add(&f, &rational(b)?, k),
            Kind::Sub => {
                let c = rational(b)?;
                if c.is_empty() {
                    // (as `DMP::sub_ground`)
                    type_error("bad operand type for unary -: 'list'");
                }
                dup_sub(&f, &c, k)
            }
            Kind::Mult => dup_mul(&f, &rational(b)?, k),
            Kind::Div => {
                let c = rational(b)?;
                let c = c.first().cloned().unwrap_or_else(|| k.zero());
                dup_quo_ground(&f, &c, k)
            }
            Kind::Mod => unify_anp(a, b).0,
            Kind::Pow => {
                let Obj::Int(n) = b else {
                    type_error("``int`` expected");
                };
                let n = n.as_i64().unwrap_or_else(|| not_ported("a huge exponent"));
                let q = rationals(&m);
                let f = if n < 0 { dup_invert(&f, &q, k) } else { f };
                dup_rem(&dup_pow(&f, n.abs(), k), &q, k)
            }
            _ => return None,
        };
        return Some(anp(v, m));
    };
    if !matches!(
        op,
        Kind::Add | Kind::Sub | Kind::Mult | Kind::Div | Kind::Mod
    ) {
        if op == Kind::Pow {
            type_error("``int`` expected");
        }
        return None;
    }
    let (_, _, q) = unify_anp(a, b);
    let v = match op {
        Kind::Add => dup_add(&f, &g, k),
        Kind::Sub => dup_sub(&f, &g, k),
        Kind::Mult => dup_rem(&dup_mul(&f, &g, k), &q, k),
        Kind::Div => dup_rem(&dup_mul(&f, &dup_invert(&g, &q, k), k), &q, k),
        _ => {
            let (_, h) = dup_half_gcdex(&f, &g, k);
            if h != [k.one()] {
                raise(ErrorKind::NotInvertible, "zero divisor");
            }
            vec![]
        }
    };
    Some(anp(v, m))
}

impl PyObject for Anp {
    fn class(&self) -> &'static str {
        ANP
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        crate::testing::anp_text(&self.rep, &self.modulus)
    }

    fn eq(&self, other: &Obj) -> bool {
        if let Obj::Elem(e) = other
            && let (Dom::Poly(r), El::Poly(p)) = (&e.0, &e.1)
        {
            // `PolyElement.__eq__`: its constant term, if it has no other
            if self.rep.is_empty() || p.is_zero() {
                return self.rep.is_empty() && p.is_zero();
            }
            let c = Obj::Elem(Rc::new((r.domain.clone(), p.constant())));
            return p.is_ground() && self.eq(&c);
        }
        match (to_anp(other), own_domain(other)) {
            (Some((rep, m)), _) => rationals(&self.modulus) == rationals(&m) && self.rep == rep,
            (None, Some((d, _))) if d.is_frac() => {
                not_ported("comparing an ANP with a fraction");
            }
            _ => false,
        }
    }

    fn truthy(&self) -> bool {
        !self.rep.is_empty()
    }
}

// ---------------------------------------------------------------------------
// arguments

fn need(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn unknown(o: &Obj, what: &str) -> ! {
    not_ported(format!("a {} for {what}", type_name(o)))
}

fn module_of(o: &Obj) -> Module {
    match field(o) {
        Some(Field::Module(m)) => m.clone(),
        _ => unknown(o, "a module"),
    }
}

fn sub_of(o: &Obj) -> Rc<Submodule> {
    match field(o) {
        Some(Field::Module(Module::Sub(s))) => s.clone(),
        _ => unknown(o, "a Submodule"),
    }
}

fn element_of(o: &Obj) -> Element {
    match field(o) {
        Some(Field::Element(e)) => e.clone(),
        _ => unknown(o, "a ModuleElement"),
    }
}

fn elements_of(o: &Obj) -> Vec<Element> {
    iterate(o).iter().map(element_of).collect()
}

fn matrix_of(o: &Obj) -> DomainMatrix {
    domain_matrix(o).unwrap_or_else(|| unknown(o, "a DomainMatrix"))
}

fn int_of(o: &Obj) -> Int {
    match o {
        Obj::Int(n) => n.clone(),
        _ => unknown(o, "an int"),
    }
}

fn small_of(o: &Obj) -> i64 {
    (int_of(o).as_i64()).unwrap_or_else(|| not_ported("an int of this size"))
}

fn ints_of(o: &Obj) -> Vec<Int> {
    iterate(o).iter().map(int_of).collect()
}

fn denom_of(o: Option<Obj>) -> Int {
    o.map_or(Int::ONE, |o| int_of(&o))
}

fn poly_of(o: &Obj) -> Poly {
    match o {
        Obj::Expr(e) if let Some(p) = Poly::of(e) => p.clone(),
        _ => unknown(o, "a Poly"),
    }
}

fn domain_of(o: &Obj) -> Dom {
    match o {
        Obj::Domain(k) => k.clone(),
        o => unknown(o, "a domain"),
    }
}

/// `is_rat(o)`: an `int` or an element of QQ.
fn rational_of(o: &Obj) -> Option<Rational> {
    match (o, own_domain(o)) {
        (Obj::Int(n), _) => Some(Rational::from_int(n.clone())),
        (_, Some((Dom::QQ, El::Rat(q)))) => Some(q),
        _ => None,
    }
}

fn need_rational(o: &Obj) -> Rational {
    rational_of(o).unwrap_or_else(|| unknown(o, "a rational number"))
}

fn expr_of(o: Option<Obj>) -> Option<Expr> {
    given(o).map(|o| sympify_expr(&o))
}

// ---------------------------------------------------------------------------
// values

fn int(n: impl Into<Int>) -> Obj {
    Obj::Int(n.into())
}

fn size(n: usize) -> Obj {
    int(n as i64)
}

fn ints(v: &[Int]) -> Obj {
    Obj::list(v.iter().cloned().map(Obj::Int).collect())
}

fn elements(v: Vec<Element>) -> Obj {
    Obj::list(v.into_iter().map(element).collect())
}

fn poly(p: &Poly) -> Obj {
    Obj::Expr(p.expr())
}

fn dict(v: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(v)))
}

fn exponents(v: Exponents) -> Obj {
    dict(v.into_iter().map(|(p, e)| (Obj::Int(p), int(e))).collect())
}

fn tab_obj(tab: &MultTab) -> Obj {
    let row = |(u, row): (usize, &Vec<Vec<Int>>)| {
        let row = row.iter().enumerate();
        (
            size(u),
            dict(row.map(|(i, c)| (size(u + i), ints(c))).collect()),
        )
    };
    dict(tab.iter().enumerate().map(row).collect())
}

fn tab_of(o: &Obj) -> MultTab {
    let pairs = |o: &Obj| match o {
        Obj::Dict(d) => d.borrow().clone(),
        _ => unknown(o, "a multiplication table"),
    };
    let rows = pairs(o).into_iter().enumerate().map(|(u, (k, row))| {
        let row = pairs(&row).into_iter().enumerate().map(|(i, (v, c))| {
            if small_of(&v) != (u + i) as i64 || small_of(&k) != u as i64 {
                not_ported("a multiplication table in this order");
            }
            ints_of(&c)
        });
        row.collect()
    });
    Rc::new(rows.collect())
}

fn option<T>(o: &Option<T>, f: impl Fn(&T) -> Obj) -> Obj {
    o.as_ref().map_or(Obj::None, f)
}

// ---------------------------------------------------------------------------
// the attributes, as they are written and read

/// The object with its attributes, if it is of this package.
pub(super) fn instance(o: &Obj) -> Option<Rc<Instance>> {
    Instances::default().of(o)
}

/// The objects that have been taken apart, by their places: what two objects
/// share is one object again.
#[derive(Default)]
pub(super) struct Instances(HashMap<*const (), Rc<Instance>>);

fn place<T>(rc: &Rc<T>) -> *const () {
    Rc::as_ptr(rc).cast()
}

impl Instances {
    pub(super) fn of(&mut self, o: &Obj) -> Option<Rc<Instance>> {
        let Obj::Py(p) = o else { return None };
        match field(o)? {
            Field::Abstract => Some(self.made(Rc::as_ptr(p).cast(), |_| (MODULE, vec![]))),
            Field::Module(m) => Some(self.module(m)),
            Field::Element(e) => Some(self.element(e)),
            Field::Ideal(p) => Some(self.ideal(p)),
            Field::Powers(p) => Some(self.made(place(p), |_| {
                let powers = p.powers.borrow();
                let attributes = vec![
                    ("T", poly(&p.poly)),
                    ("modulus", option(&p.modulus, |m| Obj::Int(m.clone()))),
                    ("n", size(p.n)),
                    (
                        "powers_n_and_up",
                        Obj::list(powers.iter().map(|c| ints(c)).collect()),
                    ),
                    ("max_so_far", size(p.max_so_far())),
                ];
                (POWERS, attributes)
            })),
            Field::Ring(m) => Some(self.made(Rc::as_ptr(p).cast(), |all| {
                (RING, vec![("domain", Obj::Inst(all.module(m)))])
            })),
        }
    }

    fn made(
        &mut self,
        at: *const (),
        attributes: impl FnOnce(&mut Self) -> (&'static str, Vec<(&'static str, Obj)>),
    ) -> Rc<Instance> {
        if let Some(i) = self.0.get(&at) {
            return i.clone();
        }
        let (class, attributes) = attributes(self);
        let i = Instance::new(class, Obj::None, attributes);
        self.0.insert(at, i.clone());
        i
    }

    fn module(&mut self, m: &Module) -> Rc<Instance> {
        let tab = |t: &RefCell<Option<MultTab>>| option(&t.borrow(), tab_obj);
        match m {
            Module::Power(p) => self.made(place(p), |_| {
                let attributes = vec![
                    ("K", option(&p.field, |k| Obj::Domain(k.clone()))),
                    ("T", poly(&p.t)),
                    ("_n", size(p.n)),
                    ("_mult_tab", tab(&p.tab)),
                ];
                (POWER_BASIS, attributes)
            }),
            Module::Sub(s) => self.made(place(s), |all| {
                let matrix = |m: &DomainMatrix| wrap(m.clone());
                let flag = |b: Option<bool>| b.map_or(Obj::None, Obj::Bool);
                let attributes = vec![
                    ("_parent", Obj::Inst(all.module(&s.parent))),
                    ("_matrix", matrix(&s.matrix)),
                    ("_denom", Obj::Int(s.denom.clone())),
                    ("_mult_tab", tab(&s.tab)),
                    ("_n", size(s.n)),
                    ("_QQ_matrix", option(&s.qq_matrix.borrow(), matrix)),
                    ("_starts_with_unity", flag(s.unity.get())),
                    ("_is_sq_maxrank_HNF", flag(s.square.get())),
                ];
                (SUBMODULE, attributes)
            }),
        }
    }

    fn element(&mut self, e: &Element) -> Rc<Instance> {
        self.made(e.place(), |all| {
            let attributes = vec![
                ("module", Obj::Inst(all.module(&e.module))),
                ("col", wrap(e.col.clone())),
                ("denom", Obj::Int(e.denom.clone())),
                ("_QQ_col", option(&e.qq_col.borrow(), |m| wrap(m.clone()))),
            ];
            (element_class(e), attributes)
        })
    }

    fn ideal(&mut self, p: &PrimeIdeal) -> Rc<Instance> {
        self.made(p.place(), |all| {
            let factor = p.test_factor.borrow().clone();
            let attributes = vec![
                ("ZK", Obj::Inst(all.module(&p.order.module()))),
                ("p", Obj::Int(p.p.clone())),
                ("alpha", Obj::Inst(all.element(&p.alpha))),
                ("f", int(p.f)),
                (
                    "_test_factor",
                    factor.map_or(Obj::None, |e| Obj::Inst(all.element(&e))),
                ),
                ("e", int(p.e)),
            ];
            (PRIME_IDEAL, attributes)
        })
    }
}

fn element_class(e: &Element) -> &'static str {
    match e.power {
        true => POWER_BASIS_ELEMENT,
        false => ELEMENT,
    }
}

/// The object that `New_(n, class, None, attributes)` stands for.
pub(crate) fn from_instance(i: &Instance) -> Obj {
    let get = |name: &str| i.get(name);
    let maybe = |name: &str| given(i.find(name));
    let path = i.path();
    object(match path {
        MODULE => Field::Abstract,
        POWER_BASIS => {
            let p = PowerBasis::make(&poly_of(&get("T")), maybe("K").map(|k| domain_of(&k)));
            *p.tab.borrow_mut() = maybe("_mult_tab").map(|t| tab_of(&t));
            Field::Module(Module::Power(p))
        }
        SUBMODULE => {
            let flag = |name: &str| maybe(name).map(|b| b.truthy());
            let s = Submodule::new(
                &module_of(&get("_parent")),
                matrix_of(&get("_matrix")),
                int_of(&get("_denom")),
                maybe("_mult_tab").map(|t| tab_of(&t)),
            );
            *s.qq_matrix.borrow_mut() = maybe("_QQ_matrix").map(|m| matrix_of(&m));
            s.unity.set(flag("_starts_with_unity"));
            s.square.set(flag("_is_sq_maxrank_HNF"));
            Field::Module(Module::Sub(Rc::new(s)))
        }
        ELEMENT | POWER_BASIS_ELEMENT => {
            let e = Element::new(
                &module_of(&get("module")),
                matrix_of(&get("col")),
                int_of(&get("denom")),
                path == POWER_BASIS_ELEMENT,
            );
            *e.qq_col.borrow_mut() = maybe("_QQ_col").map(|m| matrix_of(&m));
            Field::Element(e)
        }
        PRIME_IDEAL => Field::Ideal(PrimeIdeal::from_parts(
            &sub_of(&get("ZK")),
            &int_of(&get("p")),
            &element_of(&get("alpha")),
            small_of(&get("f")),
            maybe("_test_factor").map(|e| element_of(&e)),
            small_of(&get("e")),
        )),
        POWERS => {
            let modulus = maybe("modulus").map(|m| int_of(&m));
            let p = AlgIntPowers::new(&poly_of(&get("T")), modulus);
            let powers = iterate(&get("powers_n_and_up"));
            *p.powers.borrow_mut() = powers.iter().map(ints_of).collect();
            Field::Powers(Rc::new(p))
        }
        _ => Field::Ring(module_of(&get("domain"))),
    })
}

/// `str(o)` and `repr(o)`.
pub(super) fn py_str(o: &Obj, repr: bool) -> Option<String> {
    Some(match field(o)? {
        Field::Module(m) => m.to_string(),
        Field::Element(e) => e.to_string(),
        Field::Ideal(p) if repr => p.repr(None, false),
        Field::Ideal(p) => p.to_string(),
        _ => not_ported("the text of an object by its address"),
    })
}

/// `isinstance(o, class)`, for an object of this package.
pub(super) fn isinstance(o: &Obj, class: &str) -> Option<bool> {
    let f = field(o)?;
    let own = f.class();
    Some(
        class == own
            || match class {
                "builtins.object" => true,
                MODULE => matches!(f, Field::Module(_)),
                ELEMENT => matches!(f, Field::Element(_)),
                INTEGER_POWERABLE => {
                    own == SUBMODULE || matches!(f, Field::Element(_) | Field::Ideal(_))
                }
                _ => false,
            },
    )
}

// ---------------------------------------------------------------------------
// attributes and methods

/// `hnf=True, hnf_modulus=None`.
fn hnf_of(hnf: Option<Obj>, modulus: &Option<Int>) -> Hnf<'_> {
    Hnf {
        hnf: hnf.is_none_or(|h| h.truthy()),
        modulus: modulus.as_ref(),
    }
}

fn modulus_of(o: Option<Obj>) -> Option<Int> {
    given(o).map(|m| int_of(&m))
}

fn no_arguments(mut args: Args) {
    let [] = args.bind([], 0);
}

fn one(mut args: Args, name: &str) -> Obj {
    let [o] = args.bind([name], 1);
    need(o)
}

fn module_attribute(m: &Module, name: &str) -> Option<Obj> {
    let whole = || instance(&module(m)).map(|i| i.get(name));
    Some(match (name, m) {
        ("n", _) => size(m.n()),
        ("parent", _) => m.parent().map_or(Obj::None, module),
        ("number_field", _) | ("K", Module::Power(_)) => {
            option(&m.power_basis().field, |k| Obj::Domain(k.clone()))
        }
        ("T", Module::Power(p)) => poly(&p.t),
        ("matrix", Module::Sub(s)) => wrap(s.matrix.clone()),
        ("coeffs", Module::Sub(s)) => ints(&s.coeffs()),
        ("denom", Module::Sub(s)) => Obj::Int(s.denom.clone()),
        ("QQ_matrix", Module::Sub(s)) => wrap(s.qq_matrix()),
        ("_n" | "_mult_tab", _)
        | (
            "_matrix" | "_denom" | "_QQ_matrix" | "_starts_with_unity" | "_is_sq_maxrank_HNF",
            Module::Sub(_),
        ) => whole()?,
        ("_parent", Module::Sub(s)) => module(&s.parent),
        _ => return None,
    })
}

fn module_method(m: &Module, name: &str, mut args: Args) -> Obj {
    if let Module::Sub(s) = m {
        args = match submodule_method(s, name, args) {
            Ok(v) => return v,
            Err(args) => args,
        };
    }
    match name {
        "mult_tab" => {
            no_arguments(args);
            tab_obj(&m.mult_tab())
        }
        "compute_mult_tab" => {
            no_arguments(args);
            match m {
                Module::Sub(s) => s.compute_mult_tab(),
                Module::Power(_) => _ = m.mult_tab(),
            }
            Obj::None
        }
        "represent" => wrap(m.represent(&element_of(&one(args, "elt")))),
        "ancestors" => {
            let [slf] = args.bind(["include_self"], 0);
            let all = m.ancestors(slf.is_some_and(|b| b.truthy()));
            Obj::list(all.iter().map(module).collect())
        }
        "power_basis_ancestor" => {
            no_arguments(args);
            module(&Module::Power(m.power_basis().clone()))
        }
        "nearest_common_ancestor" => {
            let other = module_of(&one(args, "other"));
            (m.nearest_common_ancestor(&other)).map_or(Obj::None, |m| module(&m))
        }
        "is_compat_col" => {
            let col = domain_matrix(&one(args, "col"));
            Obj::Bool(col.is_some_and(|c| m.is_compat_col(&c)))
        }
        "starts_with_unity" => {
            no_arguments(args);
            Obj::Bool(m.starts_with_unity())
        }
        "basis_elements" => {
            no_arguments(args);
            elements(m.basis_elements())
        }
        "zero" => {
            no_arguments(args);
            element(m.zero())
        }
        "one" => {
            no_arguments(args);
            element(m.one())
        }
        "element_from_rational" => {
            element(m.element_from_rational(&need_rational(&one(args, "a"))))
        }
        "element_from_poly" if let Module::Power(p) = m => {
            element(p.element_from_poly(&poly_of(&one(args, "f"))))
        }
        "element_from_ANP" if let Module::Power(p) = m => {
            let a = one(args, "a");
            let Some(a) = as_anp(&a) else {
                unknown(&a, "an ANP")
            };
            element(p.element_from_anp(&a.rep, &a.modulus))
        }
        "submodule_from_gens" => {
            let [gens, hnf, modulus] = args.bind(["gens", "hnf", "hnf_modulus"], 1);
            let modulus = modulus_of(modulus);
            sub(m.submodule_from_gens(&elements_of(&need(gens)), hnf_of(hnf, &modulus)))
        }
        "submodule_from_matrix" => {
            let [b, denom] = args.bind(["B", "denom"], 1);
            sub(m.submodule_from_matrix(matrix_of(&need(b)), denom_of(denom)))
        }
        "whole_submodule" => {
            no_arguments(args);
            sub(m.whole_submodule())
        }
        "endomorphism_ring" => {
            no_arguments(args);
            object(Field::Ring(m.clone()))
        }
        _ => not_ported(format!("the method {name} of a module")),
    }
}

fn submodule_method(s: &Rc<Submodule>, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "reduced" => {
            no_arguments(args);
            sub(s.reduced())
        }
        "discard_before" => {
            let r = usize::try_from(small_of(&one(args, "r")));
            sub(s.discard_before(r.unwrap_or_else(|_| not_ported("a negative index"))))
        }
        "is_sq_maxrank_HNF" => {
            no_arguments(args);
            Obj::Bool(s.is_sq_maxrank_hnf())
        }
        "is_power_basis_submodule" => {
            no_arguments(args);
            Obj::Bool(matches!(s.parent, Module::Power(_)))
        }
        "basis_element_pullbacks" => {
            no_arguments(args);
            elements(s.pullbacks())
        }
        "is_compat_submodule" => Obj::Bool(match field(&one(args, "other")) {
            Some(Field::Module(Module::Sub(b))) => s.is_compat(b),
            _ => false,
        }),
        "add" => {
            let [other, hnf, modulus] = args.bind(["other", "hnf", "hnf_modulus"], 1);
            let modulus = modulus_of(modulus);
            sub(s.add(&sub_of(&need(other)), hnf_of(hnf, &modulus)))
        }
        "mul" => {
            let [other, hnf, modulus] = args.bind(["other", "hnf", "hnf_modulus"], 1);
            let (other, modulus) = (need(other), modulus_of(modulus));
            let hnf = hnf_of(hnf, &modulus);
            let product = match operand(&other) {
                Operand::Rational(q) => Some(s.mul_rational(&q)),
                Operand::Element(e) => s.mul_element(&e, hnf),
                Operand::Sub(b) => s.mul(&b, hnf),
                _ => None,
            };
            sub(product.unwrap_or_else(|| not_ported("NotImplemented as a value")))
        }
        "reduce_element" => element(s.reduce_element(&element_of(&one(args, "elt")))),
        _ => return Err(args),
    })
}

fn element_attribute(e: &Element, name: &str) -> Option<Obj> {
    Some(match name {
        "module" => module(&e.module),
        "col" => wrap(e.col.clone()),
        "denom" => Obj::Int(e.denom.clone()),
        "_QQ_col" => option(&e.qq_col.borrow(), |m| wrap(m.clone())),
        "n" => size(e.n()),
        "coeffs" => ints(&e.coeffs()),
        "QQ_col" => wrap(e.qq_col()),
        "T" if e.power => poly(&e.module.power_basis().t),
        "is_rational" if e.power => Obj::Bool(e.is_rational()),
        "generator" if e.power => Obj::Expr(generator(e)),
        _ => return None,
    })
}

/// `PowerBasisElement.generator`.
fn generator(e: &Element) -> Expr {
    let p = e.module.power_basis();
    let alias = p.field.as_ref().and_then(|k| field_ext(k).alias);
    alias.unwrap_or_else(|| p.t.gens[0].clone())
}

fn element_method(e: &Element, name: &str, mut args: Args) -> Obj {
    match name {
        "reduced" => {
            no_arguments(args);
            element(e.reduced())
        }
        "reduced_mod_p" => element(e.reduced_mod_p(&int_of(&one(args, "p")))),
        "column" => {
            let [k] = args.bind(["domain"], 0);
            wrap(match given(k) {
                None => e.col.clone(),
                Some(Obj::Domain(k)) => e.col.convert_to(&k),
                Some(o) => unknown(&o, "a domain"),
            })
        }
        "to_parent" => {
            no_arguments(args);
            element(e.to_parent())
        }
        "to_ancestor" => element(e.to_ancestor(&module_of(&one(args, "anc")))),
        "over_power_basis" => {
            no_arguments(args);
            element(e.over_power_basis())
        }
        "is_compat" => Obj::Bool(match field(&one(args, "other")) {
            Some(Field::Element(b)) => e.is_compat(b),
            _ => false,
        }),
        "unify" => {
            let (a, b) = e.unify(&element_of(&one(args, "other")));
            Obj::tuple(vec![element(a), element(b)])
        }
        "equiv" => Obj::Bool(match operand(&one(args, "other")) {
            Operand::Element(b) => e.equiv(&b),
            Operand::Rational(q) => e.equiv_rational(&q),
            _ => false,
        }),
        "numerator" if e.power => {
            let [x] = args.bind(["x"], 0);
            poly(&e.numerator(expr_of(x).as_ref()))
        }
        "poly" if e.power => {
            let [x] = args.bind(["x"], 0);
            poly(&e.poly(expr_of(x).as_ref()))
        }
        "as_expr" if e.power => {
            let [x] = args.bind(["x"], 0);
            let x = expr_of(x).unwrap_or_else(|| generator(e));
            Obj::Expr(e.poly(Some(&x)).as_expr())
        }
        "norm" if e.power => {
            let [t] = args.bind(["T"], 0);
            Obj::Expr(e.norm(given(t).map(|t| poly_of(&t)).as_ref()))
        }
        "inverse" if e.power => {
            no_arguments(args);
            element(e.inverse())
        }
        "to_ANP" if e.power => {
            no_arguments(args);
            let (rep, modulus) = e.to_anp();
            anp(rep, modulus)
        }
        "to_alg_num" if e.power => {
            no_arguments(args);
            let Some(k) = &e.module.power_basis().field else {
                raise(ErrorKind::StructureError, "No associated AlgebraicField")
            };
            let (rep, _) = e.to_anp();
            Obj::Expr(field_ext(k).field_element(Coeffs::Anp(rep)).expr())
        }
        _ => not_ported(format!("the method {name} of a ModuleElement")),
    }
}

fn ideal_attribute(p: &PrimeIdeal, name: &str) -> Option<Obj> {
    Some(match name {
        "ZK" => sub(p.order.clone()),
        "p" => Obj::Int(p.p.clone()),
        "alpha" => element(p.alpha.clone()),
        "f" => int(p.f),
        "e" => int(p.e),
        "is_inert" => Obj::Bool(p.is_inert()),
        "_test_factor" => option(&p.test_factor.borrow(), |e| element(e.clone())),
        _ => return None,
    })
}

fn ideal_method(p: &PrimeIdeal, name: &str, mut args: Args) -> Obj {
    match name {
        "repr" => {
            let [x, just_gens] = args.bind(["field_gen", "just_gens"], 0);
            let just_gens = just_gens.is_some_and(|b| b.truthy());
            Obj::str(&p.repr(expr_of(x).as_ref(), just_gens))
        }
        "as_submodule" => {
            no_arguments(args);
            sub(p.as_submodule())
        }
        "test_factor" => {
            no_arguments(args);
            element(p.test_factor())
        }
        "valuation" => int(p.valuation(&sub_of(&one(args, "I")))),
        "reduce_element" => {
            let e = element_of(&one(args, "elt"));
            element(p.as_submodule().reduce_element(&e))
        }
        "reduce_ANP" => {
            let a = one(args, "a");
            let Some(a) = as_anp(&a) else {
                unknown(&a, "an ANP")
            };
            let e = (p.order.parent.power_basis()).element_from_anp(&a.rep, &a.modulus);
            let (rep, modulus) = p.as_submodule().reduce_element(&e).to_anp();
            anp(rep, modulus)
        }
        _ => not_ported(format!("the method PrimeIdeal.{name}")),
    }
}

impl PyObject for Field {
    fn class(&self) -> &'static str {
        match self {
            Field::Abstract => MODULE,
            Field::Module(Module::Power(_)) => POWER_BASIS,
            Field::Module(Module::Sub(_)) => SUBMODULE,
            Field::Element(e) => element_class(e),
            Field::Ideal(_) => PRIME_IDEAL,
            Field::Powers(_) => POWERS,
            Field::Ring(_) => RING,
        }
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        instance::encode(&match self {
            Field::Abstract => object(Field::Abstract),
            Field::Module(m) => module(m),
            Field::Element(e) => element(e.clone()),
            Field::Ideal(p) => ideal(p.clone()),
            Field::Powers(p) => object(Field::Powers(p.clone())),
            Field::Ring(m) => object(Field::Ring(m.clone())),
        })
    }

    fn eq(&self, other: &Obj) -> bool {
        match (self, field(other)) {
            (Field::Module(a), Some(Field::Module(b))) => a == b,
            (Field::Element(a), Some(Field::Element(b))) => a == b,
            (Field::Ideal(a), Some(Field::Ideal(b))) => a == b,
            (Field::Powers(a), Some(Field::Powers(b))) => Rc::ptr_eq(a, b),
            // (each object is equal to itself only)
            (a, Some(b)) => std::ptr::eq(a, b),
            _ => false,
        }
    }

    fn truthy(&self) -> bool {
        match self {
            Field::Element(e) => e.n() > 0,
            _ => true,
        }
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        match (self, name) {
            (Field::Abstract, "n") => raise(ErrorKind::NotImplementedError, ""),
            (Field::Abstract, "parent") => Some(Obj::None),
            (Field::Abstract, _) => None,
            (Field::Module(m), _) => module_attribute(m, name),
            (Field::Element(e), _) => element_attribute(e, name),
            (Field::Ideal(p), _) => ideal_attribute(p, name),
            (Field::Ring(m), "domain") => Some(module(m)),
            (Field::Ring(_), _) => None,
            (Field::Powers(_), _) => {
                instance(&object(Field::Powers(self.powers().clone())))?.find(name)
            }
        }
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        match (self, name) {
            (Field::Module(m), _) => module_method(m, name, args),
            (Field::Element(e), _) => element_method(e, name, args),
            (Field::Ideal(p), _) => ideal_method(p, name, args),
            (
                Field::Abstract,
                "mult_tab" | "represent" | "starts_with_unity" | "element_from_rational" | "one",
            ) => raise(ErrorKind::NotImplementedError, ""),
            (Field::Abstract, "power_basis_ancestor") => Obj::None,
            (Field::Ring(_), "represent") => match one(args, "element") {
                Obj::Py(_) => not_ported("this object in an endomorphism ring"),
                _ => raise(ErrorKind::NotImplementedError, ""),
            },
            (Field::Powers(p), "get") => ints(&p.get(small_of(&one(args, "e")))),
            (Field::Powers(p), "red") => {
                let [e] = args.bind(["exp"], 1);
                let e = need(e);
                match &p.modulus {
                    None => e,
                    Some(m) => Obj::Int(int_of(&e).py_mod(m).unwrap_or_else(|_| {
                        raise(ErrorKind::ZeroDivisionError, "integer modulo by zero")
                    })),
                }
            }
            _ => not_ported(format!("the method {name} of a {}", self.class())),
        }
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        match self {
            Field::Powers(p) => ints(&p.get(small_of(idx))),
            _ => type_error("object is not subscriptable"),
        }
    }

    fn length(&self) -> usize {
        match self {
            Field::Element(e) => e.n(),
            _ => type_error("object has no len()"),
        }
    }

    /// `module(spec, denom)`.
    fn call(&self, mut args: Args) -> Obj {
        let m = match self {
            Field::Module(m) => m,
            _ => not_ported("calling this object"),
        };
        let [spec, denom] = args.bind(["spec", "denom"], 1);
        let (spec, denom) = (need(spec), denom_of(denom));
        if let Some(col) = domain_matrix(&spec) {
            return element(m.call(col, denom));
        }
        let place = match &spec {
            Obj::Int(j) => j.as_i64().and_then(|j| usize::try_from(j).ok()),
            _ => None,
        };
        match place.filter(|j| *j < m.n()) {
            Some(j) => element(m.element(m.generator(j).col.clone(), denom)),
            None => raise(ErrorKind::ValueError, "Compatible column vector required."),
        }
    }
}

impl Field {
    fn powers(&self) -> &Rc<AlgIntPowers> {
        match self {
            Field::Powers(p) => p,
            _ => unreachable!("only called for one"),
        }
    }
}

// ---------------------------------------------------------------------------
// operators

enum Operand {
    Rational(Rational),
    Element(Element),
    Sub(Rc<Submodule>),
    Ideal(PrimeIdeal),
    Other,
}

fn operand(o: &Obj) -> Operand {
    if let Some(q) = rational_of(o) {
        return Operand::Rational(q);
    }
    match (field(o), o) {
        (Some(Field::Element(e)), _) => Operand::Element(e.clone()),
        (Some(Field::Module(Module::Sub(s))), _) => Operand::Sub(s.clone()),
        (Some(Field::Ideal(p)), _) => Operand::Ideal(p.clone()),
        (None, Obj::Bool(_) | Obj::Expr(_)) => {
            not_ported(format!("an operator with a {}", type_name(o)))
        }
        _ => Operand::Other,
    }
}

/// `a <op> b`; `None` where Python has no answer.
fn apply(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    use Operand::{Element as E, Ideal as P, Rational as Q, Sub as S};
    let hnf = Hnf::PLAIN;
    let compat = |a: &Submodule, b: &Submodule| a.is_compat(b);
    match (op, operand(a), operand(b)) {
        (Kind::Add, E(a), E(b)) => a.add(&b).map(element),
        (Kind::Add, E(a), Q(q)) | (Kind::Add, Q(q), E(a)) => a.add_rational(&q).map(element),
        (Kind::Add, S(a), S(b)) => compat(&a, &b).then(|| sub(a.add(&b, hnf))),
        (Kind::Add, P(a), P(b)) => {
            let (a, b) = (b.as_submodule(), a.as_submodule());
            compat(&a, &b).then(|| sub(a.add(&b, hnf)))
        }
        (Kind::Add, P(a), S(b)) | (Kind::Add, S(b), P(a)) => {
            let a = a.as_submodule();
            compat(&a, &b).then(|| sub(a.add(&b, hnf)))
        }
        (Kind::Sub, E(a), E(b)) => a.add(&b.neg()).map(element),
        (Kind::Sub, E(a), Q(q)) => {
            let q = Rational::from_reduced(-q.numer(), q.denom().clone());
            a.add_rational(&q).map(element)
        }
        (Kind::Sub, Q(q), E(a)) => a.neg().add_rational(&q).map(element),
        (Kind::Mult, E(a), E(b)) => a.mul(&b).map(element),
        (Kind::Mult, E(a), Q(q)) | (Kind::Mult, Q(q), E(a)) => Some(element(a.mul_rational(&q))),
        (Kind::Mult, S(a), Q(q)) | (Kind::Mult, Q(q), S(a)) => Some(sub(a.mul_rational(&q))),
        (Kind::Mult, S(a), E(e)) | (Kind::Mult, E(e), S(a)) => a.mul_element(&e, hnf).map(sub),
        (Kind::Mult, S(a), S(b)) => a.mul(&b, hnf).map(sub),
        (Kind::Mult, P(a), P(b)) => b.as_submodule().mul(&a.as_submodule(), hnf).map(sub),
        (Kind::Mult, P(a), S(b)) | (Kind::Mult, S(b), P(a)) => {
            a.as_submodule().mul(&b, hnf).map(sub)
        }
        (Kind::Mult, P(a), Q(q)) | (Kind::Mult, Q(q), P(a)) => {
            Some(sub(a.as_submodule().mul_rational(&q)))
        }
        (Kind::Mult, P(a), E(e)) | (Kind::Mult, E(e), P(a)) => {
            a.as_submodule().mul_element(&e, hnf).map(sub)
        }
        (Kind::FloorDiv, E(a), Q(q)) => Some(element(a.div_rational(&q))),
        (Kind::FloorDiv, Q(q), E(a)) => Some(element(a.rdiv_rational(&q))),
        (Kind::FloorDiv, E(a), E(b)) => {
            let b = b.rdiv_rational(&Rational::from_int(Int::ONE));
            a.mul(&b).map(element)
        }
        (Kind::Mod, E(a), Q(q)) => {
            let whole = a.module.whole_submodule().mul_rational(&q);
            Some(element(whole.reduce_element(&a)))
        }
        (Kind::Mod, E(a), S(m)) => (m.parent == a.module).then(|| element(m.reduce_element(&a))),
        (Kind::Pow, base, Q(n)) if n.is_integer() => {
            let n = small_of(&Obj::Int(n.numer().clone()));
            match (base, n) {
                (E(a), _) => a.pow(n).map(element),
                (S(a), 1) => Some(sub(a)),
                (P(p), 0) => Some(sub(p.order.clone())),
                (P(p), 1) => Some(ideal(p)),
                (P(p), 2..) => Some(sub(p.power(n as u64))),
                (S(a), 2..) => Some(sub(power(&a, n as u64, |a, b| {
                    a.mul(b, hnf)
                        .unwrap_or_else(|| unreachable!("both are in one module"))
                }))),
                _ => None,
            }
        }
        _ => None,
    }
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if as_anp(a).is_some() || as_anp(b).is_some() {
        return Some(anp_binop(op, a, b).unwrap_or_else(|| eval::unsupported(op, a, b)));
    }
    if field(a).is_none() && field(b).is_none() {
        return None;
    }
    Some(apply(op, a, b).unwrap_or_else(|| eval::unsupported(op, a, b)))
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    if let Some(f) = as_anp(a) {
        return match op {
            Kind::USub => Some(anp(dup_neg(&f.rep, &Dom::QQ), f.modulus.clone())),
            Kind::UAdd => Some(a.clone()),
            _ => type_error("bad operand type for unary operator"),
        };
    }
    match (op, field(a)?) {
        (Kind::USub, Field::Element(e)) => Some(element(e.neg())),
        _ => type_error("bad operand type for unary operator"),
    }
}

// ---------------------------------------------------------------------------
// classes and functions

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    match target.strip_prefix(PACKAGE) {
        Some(name) => functions(name, args),
        None => Err(args),
    }
}

fn functions(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "modules.Module" => {
            no_arguments(args);
            object(Field::Abstract)
        }
        "modules.PowerBasis" => {
            let t = one(args, "T");
            module(&Module::Power(match &t {
                Obj::Domain(k) if k.is_alg() => PowerBasis::of_field(k),
                t => PowerBasis::new(&poly_of(t)),
            }))
        }
        "modules.Submodule" => {
            let [parent, matrix, denom, tab] =
                args.bind(["parent", "matrix", "denom", "mult_tab"], 2);
            sub(Rc::new(Submodule::new(
                &module_of(&need(parent)),
                matrix_of(&need(matrix)),
                denom_of(denom),
                given(tab).map(|t| tab_of(&t)),
            )))
        }
        "modules.ModuleElement" | "modules.PowerBasisElement" | "modules.make_mod_elt" => {
            let [m, col, denom] = args.bind(["module", "col", "denom"], 2);
            let (m, col) = (module_of(&need(m)), matrix_of(&need(col)));
            let denom = denom_of(denom);
            element(match name {
                "modules.make_mod_elt" => m.element(col, denom),
                _ => Element::new(&m, col, denom, name.ends_with("PowerBasisElement")),
            })
        }
        "modules.EndomorphismRing" => object(Field::Ring(module_of(&one(args, "domain")))),
        "modules.to_col" => wrap(to_col(&ints_of(&one(args, "coeffs")))),
        "modules.is_sq_maxrank_HNF" => Obj::Bool(is_sq_maxrank_hnf(&matrix_of(&one(args, "dm")))),
        "modules.find_min_poly" => {
            let [alpha, domain, x, powers] = args.bind(["alpha", "domain", "x", "powers"], 2);
            let domain = match need(domain) {
                Obj::Domain(k) => k,
                o => unknown(&o, "a domain"),
            };
            let (m, found) = find_min_poly(&element_of(&need(alpha)), &domain, expr_of(x).as_ref());
            if let Some(Obj::List(l)) = given(powers) {
                l.borrow_mut().extend(found.into_iter().map(element));
            }
            m.map_or(Obj::None, |m| poly(&m))
        }
        "basis.nilradical_mod_p" => {
            let [h, p, q] = args.bind(["H", "p", "q"], 2);
            let q = modulus_of(q);
            let p = int_of(&need(p));
            sub(nilradical_mod_p(&module_of(&need(h)), &p, q.as_ref()))
        }
        "basis.round_two" => {
            let [t, radicals] = args.bind(["T", "radicals"], 1);
            let found = match &need(t) {
                Obj::Domain(k) if k.is_alg() => round_two_of_field(k),
                t => round_two(&poly_of(t)),
            };
            if let (Some((p, m)), Some(Obj::Dict(d))) = (found.radical, radicals) {
                let mut d = d.borrow_mut();
                let (p, m) = (Obj::Int(p), sub(m));
                match d.iter_mut().find(|(k, _)| eval::py_eq(k, &p)) {
                    Some(slot) => slot.1 = m,
                    None => d.push((p, m)),
                }
            }
            let discriminant = Obj::Expr(Expr::integer(found.discriminant));
            Obj::tuple(vec![sub(found.order), discriminant])
        }
        "primes.PrimeIdeal" => {
            let [order, p, alpha, f, e] = args.bind(["ZK", "p", "alpha", "f", "e"], 4);
            ideal(PrimeIdeal::new(
                &sub_of(&need(order)),
                &int_of(&need(p)),
                &element_of(&need(alpha)),
                small_of(&need(f)),
                given(e).map(|e| small_of(&e)),
            ))
        }
        "primes._check_formal_conditions_for_maximal_order" => {
            check_maximal_order(&sub_of(&one(args, "submodule")));
            Obj::None
        }
        "primes.prime_valuation" => {
            let [i, p] = args.bind(["I", "P"], 2);
            match field(&need(p)) {
                Some(Field::Ideal(p)) => int(prime_valuation(&sub_of(&need(i)), p)),
                _ => not_ported("this object for a PrimeIdeal"),
            }
        }
        "primes._two_elt_rep" => {
            let [gens, order, p, f, norm] = args.bind(["gens", "ZK", "p", "f", "Np"], 3);
            element(two_elt_rep(
                &elements_of(&need(gens)),
                &sub_of(&need(order)),
                &int_of(&need(p)),
                given(f).map(|f| small_of(&f)),
                modulus_of(norm).as_ref(),
            ))
        }
        "primes.prime_decomp" => {
            let [p, t, order, discriminant, radical] =
                args.bind(["p", "T", "ZK", "dK", "radical"], 1);
            let discriminant = given(discriminant).map(|d| match &d {
                Obj::Expr(e) if let Some(n) = e.as_int() => n.clone(),
                d => int_of(d),
            });
            let primes = prime_decomp(
                &int_of(&need(p)),
                given(t).map(|t| poly_of(&t)).as_ref(),
                given(order).map(|o| sub_of(&o)).as_ref(),
                discriminant.as_ref(),
                given(radical).map(|r| sub_of(&r)).as_ref(),
            );
            Obj::list(primes.into_iter().map(ideal).collect())
        }
        "utilities.is_rat" => Obj::Bool(rational_of(&one(args, "c")).is_some()),
        "utilities.is_int" => Obj::Bool(matches!(one(args, "c"), Obj::Int(_) | Obj::Bool(_))),
        "utilities.get_num_denom" => {
            let q = need_rational(&one(args, "c"));
            Obj::tuple(vec![
                Obj::Int(q.numer().clone()),
                Obj::Int(q.denom().clone()),
            ])
        }
        "utilities.extract_fundamental_discriminant" => {
            let (d, f) = extract_fundamental_discriminant(&int_of(&one(args, "a")));
            Obj::tuple(vec![exponents(d), exponents(f)])
        }
        "utilities.AlgIntPowers" => {
            let [t, modulus] = args.bind(["T", "modulus"], 1);
            let powers = AlgIntPowers::new(&poly_of(&need(t)), modulus_of(modulus));
            object(Field::Powers(Rc::new(powers)))
        }
        "utilities.coeff_search" => {
            let [m, r] = args.bind(["m", "R"], 2);
            let m = usize::try_from(small_of(&need(m)))
                .unwrap_or_else(|_| not_ported("a negative length"));
            let all = CoeffSearch::new(m, small_of(&need(r)));
            Obj::iter(all.map(|c| Obj::list(c.into_iter().map(int).collect())))
        }
        "utilities.supplement_a_subspace" => {
            wrap(supplement_a_subspace(&matrix_of(&one(args, "M"))))
        }
        _ => return Err(args),
    })
}

/// What an `AlgebraicField` gets from its ring of integers.
pub(super) fn field_method(k: &Dom, name: &str, mut args: Args) -> Obj {
    match name {
        "maximal_order" => {
            no_arguments(args);
            sub(round_two_of_field(k).order)
        }
        "discriminant" => {
            no_arguments(args);
            Obj::Expr(Expr::integer(round_two_of_field(k).discriminant))
        }
        "integral_basis" => {
            let [fmt] = args.bind(["fmt"], 0);
            let m = round_two_of_field(k).order.qq_matrix();
            let columns = m.to_list();
            let n = columns.first().map_or(0, Vec::len);
            let basis = (0..n).map(|j| {
                let rep = columns.iter().rev().map(|row| row[j].clone()).collect();
                El::Alg(dup_strip(rep))
            });
            let form = |b: El| match &fmt {
                Some(Obj::Str(f)) if &**f == "sympy" => {
                    Obj::Expr(crate::polys::domains::to_sympy(k, &b))
                }
                Some(Obj::Str(f)) if &**f == "alg" => {
                    let El::Alg(b) = b else {
                        unreachable!("made above")
                    };
                    Obj::Expr(field_ext(k).field_element(Coeffs::Anp(b)).expr())
                }
                _ => super::polyobj::elem(k, b),
            };
            Obj::list(basis.map(form).collect())
        }
        _ => {
            // primes_above(p)
            let p = int_of(&one(args, "p"));
            let found = round_two_of_field(k);
            let radical = found.radical.as_ref().filter(|(q, _)| *q == p);
            let primes = prime_decomp(
                &p,
                None,
                Some(&found.order),
                Some(&found.discriminant),
                radical.map(|(_, m)| m),
            );
            Obj::list(primes.into_iter().map(ideal).collect())
        }
    }
}

/// `Class.method(obj, ...)`, and `ModuleElement.from_int_list`.
fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Entry(e) = o else { return Err(args) };
    if !is_class(e.target) {
        return Err(args);
    }
    if name == "from_int_list" {
        let [m, coeffs, denom] = args.bind(["module", "coeffs", "denom"], 2);
        let col = to_col(&ints_of(&need(coeffs)));
        let power = e.target == POWER_BASIS_ELEMENT;
        let new = Element::new(&module_of(&need(m)), col, denom_of(denom), power);
        return Ok(element(new));
    }
    match args.pos.first() {
        Some(Obj::Py(p)) if p.class() == e.target => {
            let Obj::Py(p) = args.pos.remove(0) else {
                unreachable!("just looked at")
            };
            Ok(p.method(name, args))
        }
        _ => not_ported(format!("{}.{name}", e.target)),
    }
}

/// How the evaluator reaches the above. (The methods of the objects go
/// through [`super::ext`].)
pub(super) const AREA: Area = Area {
    call,
    method,
    binop,
    unary,
    ..Area::NONE
};
