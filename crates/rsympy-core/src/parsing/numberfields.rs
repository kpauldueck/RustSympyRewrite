//! The objects of `sympy.polys.numberfields`: modules, their elements, prime
//! ideals and `AlgIntPowers`, as SymPy's tests see them, and the functions
//! around them.

use rsympy_num::HashMap;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::polys::algebraicnumber::{self, Coeffs};
use crate::polys::domains;
use crate::polys::matrices::DomainMatrix;
use crate::polys::numberfields::basis::{nilradical_mod_p, round_two, round_two_of};
use crate::polys::numberfields::modules::{
    Element, Hnf, Module, MultTab, PowerBasis, Submodule, find_min_poly, hom_kernel, hom_matrix,
    is_sq_maxrank_hnf, power, product, stacked, to_col,
};
use crate::polys::numberfields::primes::{
    PrimeIdeal, check_maximal_order, prime_decomp, prime_valuation, two_elt_rep,
};
use crate::polys::numberfields::utilities::{
    AlgIntPowers, CoeffSearch, Exponents, extract_fundamental_discriminant, supplement_a_subspace,
};
use crate::polys::poly::Poly;

use super::anp::{self, anp, anp_binop, as_anp, to_anp};
use super::areas::Area;
use super::ast::Kind;
use super::dispatch::{self, iterate};
use super::domainmatrix::{domain_matrix, wrap};
use super::eval::{self, Args, sympify_expr, type_error, type_name};
use super::ext::PyObject;
use super::instance::{self, Instance};
use super::polyobj::own_domain;
use super::pyobj::Obj;
use super::pyrun::Native;

const PACKAGE: &str = "sympy.polys.numberfields.";
const MODULE: &str = "sympy.polys.numberfields.modules.Module";
const POWER_BASIS: &str = "sympy.polys.numberfields.modules.PowerBasis";
const SUBMODULE: &str = "sympy.polys.numberfields.modules.Submodule";
const ELEMENT: &str = "sympy.polys.numberfields.modules.ModuleElement";
const POWER_BASIS_ELEMENT: &str = "sympy.polys.numberfields.modules.PowerBasisElement";
const RING: &str = "sympy.polys.numberfields.modules.EndomorphismRing";
const HOMOMORPHISM: &str = "sympy.polys.numberfields.modules.ModuleHomomorphism";
const ENDOMORPHISM: &str = "sympy.polys.numberfields.modules.ModuleEndomorphism";
const INNER: &str = "sympy.polys.numberfields.modules.InnerEndomorphism";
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
        HOMOMORPHISM,
        ENDOMORPHISM,
        INNER,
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
    Map(Rc<Map>),
}

/// What a homomorphism leads to.
#[derive(Clone)]
enum Codomain {
    Module(Module),
    /// `EndomorphismRing(domain)`.
    Ring(Module),
}

impl Codomain {
    fn of(o: &Obj) -> Codomain {
        match field(o) {
            Some(Field::Ring(m)) => Codomain::Ring(m.clone()),
            _ => Codomain::Module(module_of(o)),
        }
    }

    fn obj(&self) -> Obj {
        match self {
            Codomain::Module(m) => module(m),
            Codomain::Ring(m) => object(Field::Ring(m.clone())),
        }
    }

    /// `self.n`; a ring has none.
    fn n(&self) -> usize {
        match self {
            Codomain::Module(m) => m.n(),
            Codomain::Ring(_) => raise(
                ErrorKind::AttributeError,
                "'EndomorphismRing' object has no attribute 'n'",
            ),
        }
    }
}

/// `EndomorphismRing(ring).represent(element)`.
fn represent_map(ring: &Module, element: &Obj) -> DomainMatrix {
    match field(element) {
        Some(Field::Map(m)) if m.class != HOMOMORPHISM && m.domain == *ring => {
            stacked(m.matrix(None))
        }
        _ => raise(ErrorKind::NotImplementedError, ""),
    }
}

/// A homomorphism of modules.
struct Map {
    class: &'static str,
    domain: Module,
    codomain: Codomain,
    mapping: Obj,
    /// Of an `InnerEndomorphism`.
    multiplier: Option<Element>,
}

impl Map {
    /// `ModuleEndomorphism.__init__` and the like.
    fn endomorphism(domain: Module, mapping: Obj) -> Obj {
        object(Field::Map(Rc::new(Map {
            class: ENDOMORPHISM,
            codomain: Codomain::Module(domain.clone()),
            domain,
            mapping,
            multiplier: None,
        })))
    }

    fn inner(domain: Module, multiplier: Element) -> Obj {
        let mapping = Native::returned(Native::MULTIPLY, vec![element(multiplier.clone())]);
        object(Field::Map(Rc::new(Map {
            class: INNER,
            codomain: Codomain::Module(domain.clone()),
            domain,
            mapping,
            multiplier: Some(multiplier),
        })))
    }

    /// The coordinates of the image of `x`.
    fn image(&self, x: &Element) -> DomainMatrix {
        let y = match &self.multiplier {
            Some(m) => product(m, x),
            None => {
                let y = dispatch::call(&self.mapping, vec![element(x.clone())], vec![]);
                if let Codomain::Ring(ring) = &self.codomain {
                    return represent_map(ring, &y);
                }
                element_of(&y)
            }
        };
        match &self.codomain {
            Codomain::Module(m) => m.represent(&y),
            Codomain::Ring(_) => raise(ErrorKind::NotImplementedError, ""),
        }
    }

    fn matrix(&self, modulus: Option<&Int>) -> DomainMatrix {
        hom_matrix(&self.domain, self.rows(), |x| self.image(x), modulus)
    }

    /// `self.codomain.n`, which only a matrix without columns asks for.
    fn rows(&self) -> usize {
        match self.domain.n() {
            0 => self.codomain.n(),
            _ => 0,
        }
    }
}

fn object(f: Field) -> Obj {
    Obj::Py(Rc::new(f))
}

fn module(m: &Module) -> Obj {
    object(Field::Module(m.clone()))
}

pub(super) fn sub(s: Rc<Submodule>) -> Obj {
    object(Field::Module(Module::Sub(s)))
}

fn element(e: Element) -> Obj {
    object(Field::Element(e))
}

pub(super) fn ideal(p: PrimeIdeal) -> Obj {
    object(Field::Ideal(p))
}

fn field(o: &Obj) -> Option<&Field> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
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
    Obj::Dict(Rc::new(RefCell::new(v.into())))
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
            Field::Map(m) => Some(self.made(place(m), |all| {
                let mut attributes = vec![
                    ("domain", Obj::Inst(all.module(&m.domain))),
                    (
                        "codomain",
                        match &m.codomain {
                            Codomain::Module(m) => Obj::Inst(all.module(m)),
                            Codomain::Ring(_) => {
                                not_ported("pickling a map into an EndomorphismRing")
                            }
                        },
                    ),
                    ("mapping", m.mapping.clone()),
                ];
                if let Some(e) = &m.multiplier {
                    attributes.push(("multiplier", Obj::Inst(all.element(e))));
                }
                (m.class, attributes)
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
            let field = maybe("K").map(|k| match k {
                Obj::Domain(k) => k,
                k => unknown(&k, "a field"),
            });
            let p = PowerBasis::within(&poly_of(&get("T")), field.as_ref());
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
        HOMOMORPHISM | ENDOMORPHISM | INNER => Field::Map(Rc::new(Map {
            class: match path {
                HOMOMORPHISM => HOMOMORPHISM,
                ENDOMORPHISM => ENDOMORPHISM,
                _ => INNER,
            },
            domain: module_of(&get("domain")),
            codomain: Codomain::of(&get("codomain")),
            mapping: get("mapping"),
            multiplier: maybe("multiplier").map(|e| element_of(&e)),
        })),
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
            let Some((rep, modulus)) = to_anp(&a) else {
                unknown(&a, "an ANP")
            };
            element(p.element_from_anp(&rep, &modulus))
        }
        "element_from_alg_num" if let Module::Power(p) = m => {
            element(from_alg_num(p, &one(args, "a")))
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
        "parent" if let Some(p) = m.parent() => {
            // `module.parent(spec)`
            super::eval::call(&module(p), args.pos, args.kw)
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
        "generator" if e.power => Obj::Expr(e.symbol()),
        _ => return None,
    })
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
            Obj::Expr(
                e.poly(Some(&expr_of(x).unwrap_or_else(|| e.symbol())))
                    .as_expr(),
            )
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
            to_alg_num(e)
        }
        _ => not_ported(format!("the method {name} of a ModuleElement")),
    }
}

/// `K.to_alg_num(e.to_ANP())`.
fn to_alg_num(e: &Element) -> Obj {
    let Some(Dom::Alg(f)) = &e.module.power_basis().field else {
        raise(ErrorKind::StructureError, "No associated AlgebraicField")
    };
    let ext = domains::generator(f);
    let ext = algebraicnumber::number(&ext).expect("K.ext");
    Obj::Expr(ext.field_element(Coeffs::Anp(&e.to_anp().0)))
}

/// `P.element_from_alg_num(a)`.
fn from_alg_num(p: &Rc<PowerBasis>, a: &Obj) -> Element {
    let Obj::Expr(e) = a else {
        unknown(a, "an AlgebraicNumber")
    };
    let Some(n) = algebraicnumber::number(e) else {
        unknown(a, "an AlgebraicNumber")
    };
    p.element_from_anp(&n.data.rep.rep, &n.data.minpoly.rep.rep)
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
            let Some((rep, modulus)) = to_anp(&a) else {
                unknown(&a, "an ANP")
            };
            let e = (p.order.parent.power_basis()).element_from_anp(&rep, &modulus);
            let (rep, modulus) = p.as_submodule().reduce_element(&e).to_anp();
            anp(rep, modulus)
        }
        "reduce_alg_num" => {
            let e = from_alg_num(p.order.parent.power_basis(), &one(args, "a"));
            to_alg_num(&p.as_submodule().reduce_element(&e))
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
            Field::Map(m) => m.class,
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
            Field::Map(m) => object(Field::Map(m.clone())),
        })
    }

    fn same(&self, other: &Obj) -> Option<bool> {
        match (self, other) {
            (Field::Module(a), Obj::Py(b)) => match (a, b.as_any().downcast_ref()) {
                (Module::Power(a), Some(Field::Module(Module::Power(b)))) => Some(Rc::ptr_eq(a, b)),
                (Module::Sub(a), Some(Field::Module(Module::Sub(b)))) => Some(Rc::ptr_eq(a, b)),
                _ => None,
            },
            _ => None,
        }
    }

    fn eq(&self, other: &Obj) -> bool {
        match (self, field(other)) {
            (Field::Module(a), Some(Field::Module(b))) => a == b,
            (Field::Element(a), Some(Field::Element(b))) => a == b,
            (Field::Ideal(a), Some(Field::Ideal(b))) => a == b,
            (Field::Powers(a), Some(Field::Powers(b))) => Rc::ptr_eq(a, b),
            (Field::Map(a), Some(Field::Map(b))) => Rc::ptr_eq(a, b),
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
            (Field::Map(m), "domain") => Some(module(&m.domain)),
            (Field::Map(m), "codomain") => Some(m.codomain.obj()),
            (Field::Map(m), "mapping") => Some(m.mapping.clone()),
            (Field::Map(m), "multiplier") => m.multiplier.clone().map(element),
            (Field::Map(_), _) => None,
            (Field::Powers(_), _) => {
                instance(&object(Field::Powers(self.powers().clone())))?.find(name)
            }
        }
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        match (self, name) {
            (Field::Module(m), _) => module_method(m, name, args),
            (Field::Element(e), _) => element_method(e, name, args),
            // (a module is called to make an element of it)
            (Field::Ideal(p), "ZK") => {
                let zk = ideal_attribute(p, name).expect("it has one");
                super::dispatch::call(&zk, args.pos, args.kw)
            }
            (Field::Ideal(p), _) => ideal_method(p, name, args),
            (
                Field::Abstract,
                "mult_tab" | "represent" | "starts_with_unity" | "element_from_rational" | "one",
            ) => raise(ErrorKind::NotImplementedError, ""),
            (Field::Abstract, "power_basis_ancestor") => Obj::None,
            (Field::Ring(ring), "represent") => wrap(represent_map(ring, &one(args, "element"))),
            (Field::Ring(ring), "inner_endomorphism") => {
                Map::inner(ring.clone(), element_of(&one(args, "multiplier")))
            }
            (Field::Map(m), "matrix") => {
                let [p] = args.bind(["modulus"], 0);
                wrap(m.matrix(modulus_of(p).as_ref()))
            }
            (Field::Map(m), "kernel") => {
                let [p] = args.bind(["modulus"], 0);
                let p = modulus_of(p);
                let n = m.rows();
                sub(hom_kernel(&m.domain, n, |x| m.image(x), p.as_ref()))
            }
            (Field::Powers(p), "get") => ints(&p.get(small_of(&one(args, "e")))),
            (Field::Powers(p), "compute_up_through") => {
                p.get(small_of(&one(args, "e")));
                Obj::None
            }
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
            Kind::USub => Some(anp::neg(f)),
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
        None => anp::call(target, args),
    }
}

/// `PowerBasis(K)`.
fn power_basis(k: &Dom) -> Rc<PowerBasis> {
    let Dom::Alg(f) = k else {
        unreachable!("an algebraic field")
    };
    let ext = domains::generator(f);
    let ext = algebraicnumber::number(&ext).expect("K.ext");
    PowerBasis::within(&ext.minpoly_of_element(), Some(k))
}

fn functions(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "modules.Module" => {
            no_arguments(args);
            object(Field::Abstract)
        }
        "modules.PowerBasis" => {
            let p = match one(args, "T") {
                Obj::Domain(k @ Dom::Alg(_)) => power_basis(&k),
                t => PowerBasis::new(&poly_of(&t)),
            };
            module(&Module::Power(p))
        }
        "modules.ModuleHomomorphism" => {
            let [a, b, f] = args.bind(["domain", "codomain", "mapping"], 3);
            object(Field::Map(Rc::new(Map {
                class: HOMOMORPHISM,
                domain: module_of(&need(a)),
                codomain: Codomain::of(&need(b)),
                mapping: need(f),
                multiplier: None,
            })))
        }
        "modules.ModuleEndomorphism" => {
            let [m, f] = args.bind(["domain", "mapping"], 2);
            Map::endomorphism(module_of(&need(m)), need(f))
        }
        "modules.InnerEndomorphism" => {
            let [m, x] = args.bind(["domain", "multiplier"], 2);
            Map::inner(module_of(&need(m)), element_of(&need(x)))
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
            let found = match need(t) {
                Obj::Domain(k @ Dom::Alg(_)) => round_two_of(&k),
                t => round_two(&poly_of(&t)),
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
