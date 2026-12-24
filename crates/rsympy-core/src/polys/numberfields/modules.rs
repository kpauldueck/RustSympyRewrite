//! `sympy.polys.numberfields.modules`: finitely generated modules over ZZ in
//! a number field, their elements, and homomorphisms between them.
//!
//! The objects keep what they computed once, as SymPy's do; what a Python
//! method answers with `NotImplemented` is `None` here.

use std::cell::{Cell, RefCell};
use std::fmt;
use std::rc::Rc;

use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::ops;
use crate::polys::algebraic::AlgebraicNumber;
use crate::polys::matrices::DomainMatrix;
use crate::polys::matrices::normalforms::hermite_normal_form;
use crate::polys::options::Options;
use crate::polys::poly::Poly;
use crate::symbol::dummy;

use super::utilities::{AlgIntPowers, degree, floor, int_of};

/// The products of the generators: those of `u` with `v`, `v >= u`, are at
/// `[u][v - u]`.
pub type MultTab = Rc<Vec<Vec<Vec<Int>>>>;

// ---------------------------------------------------------------------------
// matrices

/// `to_col(coeffs)`.
pub fn to_col(coeffs: &[Int]) -> DomainMatrix {
    let rows = coeffs.iter().map(|c| vec![El::Int(c.clone())]).collect();
    DomainMatrix::dense(rows, (coeffs.len(), 1), &Dom::ZZ)
}

/// `m.flat()` of a matrix over ZZ.
fn flat(m: &DomainMatrix) -> Vec<Int> {
    m.to_list().iter().flatten().map(int_of).collect()
}

pub(super) fn times_int(m: &DomainMatrix, n: &Int) -> DomainMatrix {
    m.scalarmul(&m.domain().from_int(n))
}

pub(super) fn over_int(m: &DomainMatrix, n: &Int) -> DomainMatrix {
    m.div(&El::Int(n.clone()), &Dom::ZZ)
}

/// `m[:, start:stop]`.
pub(super) fn columns(m: &DomainMatrix, start: usize, stop: usize) -> DomainMatrix {
    let rows: Vec<usize> = (0..m.shape().0).collect();
    let cols: Vec<usize> = (start..stop).collect();
    m.extract_slice(&rows, &cols)
}

/// `is_sq_maxrank_HNF(dm)`.
pub fn is_sq_maxrank_hnf(m: &DomainMatrix) -> bool {
    if !m.domain().is_zz() || !m.is_square() || !m.is_upper() {
        return false;
    }
    let n = m.shape().0;
    (0..n).all(|i| {
        let d = int_of(&m.get(i, i));
        d.signum() > 0
            && (i + 1..n).all(|j| {
                let x = int_of(&m.get(i, j));
                x.signum() >= 0 && x < d
            })
    })
}

// ---------------------------------------------------------------------------
// modules

/// A `PowerBasis` or a `Submodule`. (Clones are the same object.)
#[derive(Clone)]
pub enum Module {
    Power(Rc<PowerBasis>),
    Sub(Rc<Submodule>),
}

/// The module that the powers of a root of a monic irreducible polynomial
/// over ZZ generate.
pub struct PowerBasis {
    /// `K`: the field it was made for, if not only for a polynomial.
    pub field: Option<Dom>,
    pub t: Poly,
    pub n: usize,
    pub tab: RefCell<Option<MultTab>>,
}

/// A module by the coordinates of its generators in another module.
pub struct Submodule {
    pub parent: Module,
    pub matrix: DomainMatrix,
    pub denom: Int,
    pub n: usize,
    pub tab: RefCell<Option<MultTab>>,
    /// `matrix / denom`.
    pub qq_matrix: RefCell<Option<DomainMatrix>>,
    pub unity: Cell<Option<bool>>,
    pub square: Cell<Option<bool>>,
}

/// How [`Submodule::add`] and [`Submodule::mul`] bring their matrices to
/// normal form.
#[derive(Clone, Copy)]
pub struct Hnf<'a> {
    pub hnf: bool,
    pub modulus: Option<&'a Int>,
}

impl Hnf<'_> {
    pub const PLAIN: Hnf<'static> = Hnf {
        hnf: true,
        modulus: None,
    };

    fn apply(self, m: DomainMatrix) -> DomainMatrix {
        match self.hnf {
            true => hermite_normal_form(&m, self.modulus, false),
            false => m,
        }
    }
}

fn closure_failure(message: &str) -> ! {
    raise(ErrorKind::ClosureFailure, message)
}

/// `K.ext.minpoly_of_element()`.
pub fn minpoly_of_field(k: &Dom) -> Poly {
    field_ext(k).minpoly_of_element()
}

/// `K.ext`.
pub fn field_ext(k: &Dom) -> AlgebraicNumber {
    let Dom::Alg(k) = k else {
        unreachable!("an algebraic field")
    };
    let ext = crate::polys::domains::unwrap(&k.ext);
    let ext = AlgebraicNumber::of(&ext);
    ext.expect("an AlgebraicNumber").clone()
}

impl PowerBasis {
    pub fn new(t: &Poly) -> Rc<PowerBasis> {
        PowerBasis::make(t, None)
    }

    /// `PowerBasis(K)` of an algebraic field.
    pub fn of_field(k: &Dom) -> Rc<PowerBasis> {
        PowerBasis::make(&minpoly_of_field(k), Some(k.clone()))
    }

    /// The object with these `T` and `K`.
    pub fn make(t: &Poly, field: Option<Dom>) -> Rc<PowerBasis> {
        let t = t.set_domain(&Dom::ZZ);
        Rc::new(PowerBasis {
            field,
            n: degree(&t),
            t,
            tab: RefCell::default(),
        })
    }

    fn mult_tab(&self) -> MultTab {
        let mut tab = self.tab.borrow_mut();
        let tab = tab.get_or_insert_with(|| {
            let powers = AlgIntPowers::new(&self.t, None);
            let row = |u: usize| (u..self.n).map(|v| powers.get((u + v) as i64)).collect();
            Rc::new((0..self.n).map(row).collect())
        });
        tab.clone()
    }

    /// `element_from_poly(f)`.
    pub fn element_from_poly(self: &Rc<Self>, f: &Poly) -> Element {
        let module = Module::Power(self.clone());
        let n = self.n;
        let f = match f.degree(0) {
            Some(k) if k >= n as i64 => f.rem(&self.t, true),
            _ => f.clone(),
        };
        if f.rep.is_zero() {
            return module.zero();
        }
        if !(f.dom().is_zz() || f.dom().is_qq()) {
            not_ported("an element from a polynomial over this domain");
        }
        let f = f.set_domain(&Dom::QQ);
        let (d, c) = rsympy_poly::densetools::dmp_clear_denoms(&f.rep.rep, 0, &Dom::QQ, None, true);
        let mut c: Vec<Int> = c.iter().rev().map(int_of).collect();
        c.resize(n, Int::ZERO);
        module.element(to_col(&c), int_of(&d))
    }

    /// `element_from_ANP(ANP(rep, modulus, QQ))`.
    pub fn element_from_anp(self: &Rc<Self>, rep: &[El], modulus: &[El]) -> Element {
        let opt = Options::with_gens(&self.t.gens);
        if Poly::from_list(modulus.to_vec(), &Dom::QQ, &opt).rep != self.t.rep.convert(&Dom::QQ) {
            raise(
                ErrorKind::UnificationFailed,
                "Element does not appear to be in the same field.",
            );
        }
        self.element_from_poly(&Poly::from_list(rep.to_vec(), &Dom::QQ, &opt))
    }
}

impl Submodule {
    pub fn new(parent: &Module, matrix: DomainMatrix, denom: Int, tab: Option<MultTab>) -> Self {
        Submodule {
            parent: parent.clone(),
            n: matrix.shape().1,
            matrix,
            denom,
            tab: RefCell::new(tab),
            qq_matrix: RefCell::default(),
            unity: Cell::new(None),
            square: Cell::new(None),
        }
    }

    pub fn module(self: &Rc<Self>) -> Module {
        Module::Sub(self.clone())
    }

    pub fn coeffs(&self) -> Vec<Int> {
        flat(&self.matrix)
    }

    /// `reduced()`.
    pub fn reduced(self: &Rc<Self>) -> Rc<Submodule> {
        let Some(g) = common(&self.denom, &self.coeffs()) else {
            return self.clone();
        };
        Rc::new(Submodule::new(
            &self.parent,
            over_int(&self.matrix, &g).convert_to(&Dom::ZZ),
            floor(&self.denom, &g),
            self.tab.borrow().clone(),
        ))
    }

    /// `discard_before(r)`: the module of the generators from `r` on.
    pub fn discard_before(&self, r: usize) -> Rc<Submodule> {
        let tab = self.tab.borrow().as_ref().map(|t| {
            let row = |u: &Vec<Vec<Int>>| u.iter().map(|c| c[r..].to_vec()).collect();
            Rc::new(t[r.min(self.n)..].iter().map(row).collect())
        });
        let matrix = columns(&self.matrix, r.min(self.n), self.n);
        Rc::new(Submodule::new(
            &self.parent,
            matrix,
            self.denom.clone(),
            tab,
        ))
    }

    /// `compute_mult_tab()`.
    pub fn compute_mult_tab(self: &Rc<Self>) {
        let gens = self.pullbacks();
        let row = |u: usize| {
            (u..self.n)
                .map(|v| flat(&self.represent(&product(&gens[u], &gens[v]))))
                .collect()
        };
        let tab = Rc::new((0..self.n).map(row).collect());
        *self.tab.borrow_mut() = Some(tab);
    }

    pub fn qq_matrix(&self) -> DomainMatrix {
        let mut m = self.qq_matrix.borrow_mut();
        m.get_or_insert_with(|| over_int(&self.matrix, &self.denom).to_dense())
            .clone()
    }

    pub fn starts_with_unity(self: &Rc<Self>) -> bool {
        if let Some(b) = self.unity.get() {
            return b;
        }
        let first = self.module().generator(0);
        let b = first.equiv_rational(&Rational::from_int(Int::ONE));
        self.unity.set(Some(b));
        b
    }

    pub fn is_sq_maxrank_hnf(&self) -> bool {
        let b = (self.square.get()).unwrap_or_else(|| is_sq_maxrank_hnf(&self.matrix));
        self.square.set(Some(b));
        b
    }

    /// `basis_element_pullbacks()`: the generators in the parent.
    pub fn pullbacks(self: &Rc<Self>) -> Vec<Element> {
        let all = self.module().basis_elements();
        all.iter().map(Element::to_parent).collect()
    }

    /// `represent(elt)`: the coordinates of an element of an ancestor.
    pub fn represent(self: &Rc<Self>, elt: &Element) -> DomainMatrix {
        if elt.module == self.module() {
            return elt.col.clone();
        }
        if elt.module == self.parent {
            let (a, b) = (self.qq_matrix(), elt.qq_col());
            return match catch(|| a.solve(&b).0.transpose().convert_to(&Dom::ZZ)) {
                Ok(x) => x,
                Err(e) if e.kind.is_subclass_of(ErrorKind::DMBadInputError) => {
                    closure_failure("Element outside QQ-span of this basis.")
                }
                Err(e) if e.kind.is_subclass_of(ErrorKind::CoercionFailed) => {
                    closure_failure("Element in QQ-span but not ZZ-span of this basis.")
                }
                Err(e) => reraise(e),
            };
        }
        match &self.parent {
            Module::Sub(p) => {
                let e = self.parent.call(p.represent(elt), Int::ONE);
                self.represent(&e)
            }
            Module::Power(_) => closure_failure("Element outside ancestor chain of this module."),
        }
    }

    pub fn is_compat(&self, other: &Submodule) -> bool {
        other.parent == self.parent
    }

    /// `add(other, hnf, hnf_modulus)`.
    pub fn add(&self, other: &Submodule, hnf: Hnf) -> Rc<Submodule> {
        let m = self.denom.lcm(&other.denom);
        let part = |s: &Submodule| times_int(&s.matrix, &floor(&m, &s.denom));
        let b = part(self).hstack(&[&part(other)]);
        self.parent.submodule_from_matrix(hnf.apply(b), m)
    }

    /// `mul(q)` for a rational number.
    pub fn mul_rational(self: &Rc<Self>, q: &Rational) -> Rc<Submodule> {
        if q.is_integer() && q.numer().is_one() {
            return self.clone();
        }
        Rc::new(Submodule::new(
            &self.parent,
            times_int(&self.matrix, q.numer()),
            &self.denom * q.denom(),
            None,
        ))
        .reduced()
    }

    pub fn mul_int(self: &Rc<Self>, n: &Int) -> Rc<Submodule> {
        self.mul_rational(&Rational::from_int(n.clone()))
    }

    /// `mul(elt, hnf, hnf_modulus)`.
    pub fn mul_element(self: &Rc<Self>, elt: &Element, hnf: Hnf) -> Option<Rc<Submodule>> {
        if elt.module != self.parent {
            return None;
        }
        let gens: Vec<Element> = (self.pullbacks().iter()).map(|e| product(elt, e)).collect();
        Some(self.parent.submodule_from_gens(&gens, hnf))
    }

    /// `mul(other, hnf, hnf_modulus)`.
    pub fn mul(self: &Rc<Self>, other: &Rc<Self>, hnf: Hnf) -> Option<Rc<Submodule>> {
        if !self.is_compat(other) {
            return None;
        }
        let (alphas, betas) = (self.pullbacks(), other.pullbacks());
        let gens: Vec<Element> = alphas
            .iter()
            .flat_map(|a| betas.iter().map(move |b| product(a, b)))
            .collect();
        Some(self.parent.submodule_from_gens(&gens, hnf))
    }

    /// `reduce_element(elt)`.
    pub fn reduce_element(self: &Rc<Self>, elt: &Element) -> Element {
        if elt.module != self.parent {
            raise(ErrorKind::NotImplementedError, "");
        }
        if !self.is_sq_maxrank_hnf() {
            raise(
                ErrorKind::StructureError,
                "Reduction not implemented unless matrix square max-rank HNF",
            );
        }
        let basis = self.pullbacks();
        let mut a = elt.clone();
        for i in (0..self.n).rev() {
            let b = &basis[i];
            let q = floor(&(&a.coeffs()[i] * &b.denom), &(&b.coeffs()[i] * &a.denom));
            a = sum(&a, &b.mul_int(&q).neg());
        }
        a
    }
}

/// `igcd(denom, *coeffs)`, unless there is nothing to cancel.
fn common(denom: &Int, coeffs: &[Int]) -> Option<Int> {
    if denom.is_one() {
        return None;
    }
    let g = coeffs.iter().fold(denom.abs(), |g, c| g.gcd(c));
    (!g.is_one()).then_some(g)
}

/// `a == b`: by the polynomials, or by the parents and the matrices over QQ.
impl PartialEq for Module {
    fn eq(&self, other: &Module) -> bool {
        match (self, other) {
            (Module::Power(a), Module::Power(b)) => {
                a.t == b.t || crate::numbers::py_eq(&a.t.expr(), &b.t.expr())
            }
            (Module::Sub(a), Module::Sub(b)) => {
                a.is_compat(b) && {
                    let b = b.qq_matrix();
                    b == a.qq_matrix()
                }
            }
            _ => false,
        }
    }
}

impl fmt::Display for Module {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Module::Power(p) => write!(f, "PowerBasis({})", p.t.as_expr()),
            Module::Sub(s) => {
                let cols = s.matrix.transpose().to_list();
                let list = |c: &Vec<El>| ints_text(&c.iter().map(int_of).collect::<Vec<_>>());
                let cols: Vec<String> = cols.iter().map(list).collect();
                write!(f, "Submodule[{}]", cols.join(", "))?;
                over(f, &s.denom)
            }
        }
    }
}

fn ints_text(v: &[Int]) -> String {
    let v: Vec<String> = v.iter().map(Int::to_string).collect();
    format!("[{}]", v.join(", "))
}

fn over(f: &mut fmt::Formatter<'_>, denom: &Int) -> fmt::Result {
    match *denom > 1 {
        true => write!(f, "/{denom}"),
        false => Ok(()),
    }
}

impl Module {
    pub fn n(&self) -> usize {
        match self {
            Module::Power(p) => p.n,
            Module::Sub(s) => s.n,
        }
    }

    pub fn parent(&self) -> Option<&Module> {
        match self {
            Module::Power(_) => None,
            Module::Sub(s) => Some(&s.parent),
        }
    }

    pub fn as_submodule(&self) -> Option<&Rc<Submodule>> {
        match self {
            Module::Power(_) => None,
            Module::Sub(s) => Some(s),
        }
    }

    pub fn mult_tab(&self) -> MultTab {
        match self {
            Module::Power(p) => p.mult_tab(),
            Module::Sub(s) => {
                if s.tab.borrow().is_none() {
                    s.compute_mult_tab();
                }
                s.tab.borrow().clone().expect("just computed")
            }
        }
    }

    /// `ancestors(include_self)`, from the power basis down.
    pub fn ancestors(&self, include_self: bool) -> Vec<Module> {
        let mut all = match self.parent() {
            None => vec![],
            Some(p) => p.ancestors(true),
        };
        if include_self {
            all.push(self.clone());
        }
        all
    }

    pub fn power_basis(&self) -> &Rc<PowerBasis> {
        match self {
            Module::Power(p) => p,
            Module::Sub(s) => s.parent.power_basis(),
        }
    }

    pub fn nearest_common_ancestor(&self, other: &Module) -> Option<Module> {
        let (a, b) = (self.ancestors(true), other.ancestors(true));
        (a.into_iter().zip(&b))
            .take_while(|(a, b)| a == *b)
            .last()
            .map(|(a, _)| a)
    }

    pub fn is_compat_col(&self, col: &DomainMatrix) -> bool {
        col.shape() == (self.n(), 1) && col.domain().is_zz()
    }

    /// `make_mod_elt(self, col, denom)`.
    pub fn element(&self, col: DomainMatrix, denom: Int) -> Element {
        Element::new(self, col, denom, matches!(self, Module::Power(_)))
    }

    /// `self(col, denom)`.
    pub fn call(&self, col: DomainMatrix, denom: Int) -> Element {
        if !self.is_compat_col(&col) {
            raise(ErrorKind::ValueError, "Compatible column vector required.");
        }
        self.element(col, denom)
    }

    /// `self(j)`.
    pub fn generator(&self, j: usize) -> Element {
        let n = self.n();
        if j >= n {
            raise(ErrorKind::ValueError, "Compatible column vector required.");
        }
        let one = |i: usize| Int::from(i64::from(i == j));
        self.element(to_col(&(0..n).map(one).collect::<Vec<_>>()), Int::ONE)
    }

    pub fn starts_with_unity(&self) -> bool {
        match self {
            Module::Power(_) => true,
            Module::Sub(s) => s.starts_with_unity(),
        }
    }

    pub fn basis_elements(&self) -> Vec<Element> {
        (0..self.n()).map(|j| self.generator(j)).collect()
    }

    pub fn zero(&self) -> Element {
        self.generator(0).mul_int(&Int::ZERO)
    }

    pub fn one(&self) -> Element {
        self.element_from_rational(&Rational::from_int(Int::ONE))
    }

    /// `element_from_rational(a)`.
    pub fn element_from_rational(&self, a: &Rational) -> Element {
        match self {
            Module::Sub(s) if !s.starts_with_unity() => s.parent.element_from_rational(a),
            _ => self.generator(0).mul_rational(a),
        }
    }

    pub fn represent(&self, elt: &Element) -> DomainMatrix {
        match self {
            Module::Sub(s) => s.represent(elt),
            Module::Power(_) if elt.module == *self && elt.denom.is_one() => elt.col.clone(),
            Module::Power(_) => closure_failure("Element not representable in ZZ[theta]."),
        }
    }

    /// `submodule_from_gens(gens, hnf, hnf_modulus)`.
    pub fn submodule_from_gens(&self, gens: &[Element], hnf: Hnf) -> Rc<Submodule> {
        if !gens.iter().all(|g| g.module == *self) {
            raise(
                ErrorKind::ValueError,
                "Generators must belong to this module.",
            );
        }
        let Some(first) = gens.first() else {
            raise(ErrorKind::ValueError, "Need at least one generator.");
        };
        let d = match gens {
            [g] => g.denom.clone(),
            _ => gens.iter().fold(Int::ONE, |d, g| d.lcm(&g.denom)),
        };
        let cols: Vec<DomainMatrix> = (gens.iter())
            .map(|g| times_int(&g.col, &floor(&d, &g.denom)))
            .collect();
        let cols: Vec<&DomainMatrix> = cols.iter().collect();
        let b = DomainMatrix::zeros((first.module.n(), 0), &Dom::ZZ).hstack(&cols);
        self.submodule_from_matrix(hnf.apply(b), d)
    }

    /// `submodule_from_matrix(B, denom)`.
    pub fn submodule_from_matrix(&self, b: DomainMatrix, denom: Int) -> Rc<Submodule> {
        if !b.domain().is_zz() {
            raise(ErrorKind::ValueError, "Matrix must be over ZZ.");
        }
        if b.shape().0 != self.n() {
            raise(
                ErrorKind::ValueError,
                "Matrix row count must match base module.",
            );
        }
        Rc::new(Submodule::new(self, b, denom, None))
    }

    pub fn whole_submodule(&self) -> Rc<Submodule> {
        let n = self.n();
        self.submodule_from_matrix(DomainMatrix::eye((n, n), &Dom::ZZ), Int::ONE)
    }
}

// ---------------------------------------------------------------------------
// elements

/// A `ModuleElement`. (Clones are the same object.)
#[derive(Clone)]
pub struct Element(Rc<ElementData>);

pub struct ElementData {
    pub module: Module,
    pub col: DomainMatrix,
    pub denom: Int,
    /// `col / denom`.
    pub qq_col: RefCell<Option<DomainMatrix>>,
    /// Whether it is a `PowerBasisElement`.
    pub power: bool,
}

impl std::ops::Deref for Element {
    type Target = ElementData;

    fn deref(&self) -> &ElementData {
        &self.0
    }
}

/// `a * b` where the two have a common ancestor.
fn product(a: &Element, b: &Element) -> Element {
    a.mul(b)
        .unwrap_or_else(|| raise(ErrorKind::TypeError, "elements of different fields"))
}

/// The same for `a + b`.
pub(super) fn sum(a: &Element, b: &Element) -> Element {
    a.add(b)
        .unwrap_or_else(|| raise(ErrorKind::TypeError, "elements of different fields"))
}

impl Element {
    pub fn new(module: &Module, col: DomainMatrix, denom: Int, power: bool) -> Element {
        Element(Rc::new(ElementData {
            module: module.clone(),
            col,
            denom,
            qq_col: RefCell::default(),
            power,
        }))
    }

    fn with(&self, col: DomainMatrix, denom: Int) -> Element {
        Element::new(&self.module, col, denom, self.power)
    }

    /// Where the object is, which tells it from equal ones.
    pub fn place(&self) -> *const () {
        Rc::as_ptr(&self.0).cast()
    }

    pub fn n(&self) -> usize {
        self.module.n()
    }

    pub fn coeffs(&self) -> Vec<Int> {
        flat(&self.col)
    }

    pub fn reduced(&self) -> Element {
        match common(&self.denom, &self.coeffs()) {
            None => self.clone(),
            Some(g) => self.with(
                over_int(&self.col, &g).convert_to(&Dom::ZZ),
                floor(&self.denom, &g),
            ),
        }
    }

    pub fn reduced_mod_p(&self, p: &Int) -> Element {
        let col = self.col.convert_to(&field(p)).convert_to(&Dom::ZZ);
        self.module.element(col, self.denom.clone())
    }

    pub fn qq_col(&self) -> DomainMatrix {
        let mut c = self.qq_col.borrow_mut();
        c.get_or_insert_with(|| over_int(&self.col, &self.denom).to_dense())
            .clone()
    }

    pub fn to_parent(&self) -> Element {
        let Module::Sub(s) = &self.module else {
            raise(ErrorKind::ValueError, "Not an element of a Submodule.");
        };
        (s.parent).element(s.matrix.times(&self.col), &s.denom * &self.denom)
    }

    pub fn to_ancestor(&self, ancestor: &Module) -> Element {
        match *ancestor == self.module {
            true => self.clone(),
            false => self.to_parent().to_ancestor(ancestor),
        }
    }

    pub fn over_power_basis(&self) -> Element {
        let mut e = self.clone();
        while matches!(e.module, Module::Sub(_)) {
            e = e.to_parent();
        }
        e
    }

    /// `is_compat(other)`.
    pub fn is_compat(&self, other: &Element) -> bool {
        other.module == self.module
    }

    /// `unify(other)`: the two in their nearest common ancestor.
    pub fn unify(&self, other: &Element) -> (Element, Element) {
        self.try_unify(other).unwrap_or_else(|| {
            raise(
                ErrorKind::UnificationFailed,
                format!("Cannot unify {self} with {other}"),
            )
        })
    }

    fn try_unify(&self, other: &Element) -> Option<(Element, Element)> {
        if self.module == other.module {
            return Some((self.clone(), other.clone()));
        }
        let nca = self.module.nearest_common_ancestor(&other.module)?;
        Some((self.to_ancestor(&nca), other.to_ancestor(&nca)))
    }

    pub fn equiv(&self, other: &Element) -> bool {
        self == other || {
            let (a, b) = self.unify(other);
            a == b
        }
    }

    pub fn equiv_rational(&self, q: &Rational) -> bool {
        if self.power {
            return *self == self.module.generator(0).mul_rational(q);
        }
        let e = self.over_power_basis();
        if !e.power {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        e.equiv_rational(q)
    }

    pub fn add(&self, other: &Element) -> Option<Element> {
        if !self.is_compat(other) {
            let (a, b) = self.try_unify(other)?;
            return a.add(&b);
        }
        let m = self.denom.lcm(&other.denom);
        let (u, v) = (floor(&m, &self.denom), floor(&m, &other.denom));
        let col: Vec<Int> = (self.coeffs().iter().zip(&other.coeffs()))
            .map(|(a, b)| &(&u * a) + &(&v * b))
            .collect();
        Some(self.with(to_col(&col), m).reduced())
    }

    pub fn add_rational(&self, q: &Rational) -> Option<Element> {
        self.add(&self.module.element_from_rational(q))
    }

    pub fn neg(&self) -> Element {
        self.mul_int(&-&Int::ONE)
    }

    pub fn mul(&self, other: &Element) -> Option<Element> {
        if !self.is_compat(other) {
            let (a, b) = self.try_unify(other)?;
            return a.mul(&b);
        }
        let tab = self.module.mult_tab();
        let (a, b) = (self.coeffs(), other.coeffs());
        let n = self.n();
        let mut c = vec![Int::ZERO; n];
        for u in 0..n {
            for v in u..n {
                let mut x = &a[u] * &b[v];
                if v > u {
                    x = &x + &(&a[v] * &b[u]);
                }
                if !x.is_zero() {
                    for (c, r) in c.iter_mut().zip(&tab[u][v - u]) {
                        *c = &*c + &(&x * r);
                    }
                }
            }
        }
        Some(self.with(to_col(&c), &self.denom * &other.denom))
    }

    pub fn mul_rational(&self, q: &Rational) -> Element {
        if q.is_integer() && q.numer().is_one() {
            return self.clone();
        }
        let col = times_int(&self.col, q.numer());
        (self.module)
            .element(col, &self.denom * q.denom())
            .reduced()
    }

    pub fn mul_int(&self, n: &Int) -> Element {
        self.mul_rational(&Rational::from_int(n.clone()))
    }

    /// `self // q`.
    pub fn div_rational(&self, q: &Rational) -> Element {
        match q.recip() {
            Ok(q) => self.mul_rational(&q),
            Err(_) => raise(ErrorKind::ZeroDivisionError, "division by zero"),
        }
    }

    /// `q // self`.
    pub fn rdiv_rational(&self, q: &Rational) -> Element {
        self.over_power_basis().inverse().mul_rational(q)
    }

    /// `self ** e`; `None` for a negative power outside of a power basis.
    pub fn pow(&self, e: i64) -> Option<Element> {
        match e {
            ..0 if self.power => self.inverse().pow(-e),
            ..0 => None,
            0 => Some(self.module.one()),
            _ => Some(power(self, e as u64, product)),
        }
    }

    /// `self % p`.
    pub fn rem_int(&self, p: &Int) -> Element {
        let whole = self.module.whole_submodule().mul_int(p);
        whole.reduce_element(self)
    }

    // ----- PowerBasisElement -----

    fn poly_t(&self) -> &Poly {
        &self.module.power_basis().t
    }

    /// `numerator(x)`.
    pub fn numerator(&self, x: Option<&Expr>) -> Poly {
        let x = x.unwrap_or(&self.poly_t().gens[0]);
        let c = self.coeffs().into_iter().rev().map(El::Int).collect();
        Poly::from_list(c, &Dom::ZZ, &Options::with_gens(std::slice::from_ref(x)))
    }

    /// `generator`: the alias of the field's generator, else `T.gen`.
    pub fn generator(&self) -> Expr {
        let p = self.module.power_basis();
        let alias = p.field.as_ref().and_then(|k| field_ext(k).alias);
        alias.unwrap_or_else(|| p.t.gens[0].clone())
    }

    /// `as_expr(x)`.
    pub fn as_expr(&self, x: Option<&Expr>) -> Expr {
        let x = x.cloned().unwrap_or_else(|| self.generator());
        self.poly(Some(&x)).as_expr()
    }

    /// `poly(x)`.
    pub fn poly(&self, x: Option<&Expr>) -> Poly {
        quo_int(&self.numerator(x), &self.denom)
    }

    pub fn is_rational(&self) -> bool {
        self.coeffs()[1..].iter().all(Int::is_zero)
    }

    /// `norm(T)`.
    pub fn norm(&self, t: Option<&Poly>) -> Expr {
        let t = t.unwrap_or(self.poly_t());
        let a = self.numerator(Some(&t.gens[0]));
        let d = Expr::integer(self.denom.pow(self.n() as u64));
        ops::floordiv(&t.resultant(&a).as_expr(), &d)
    }

    /// `to_ANP()`: the element and the polynomial of its field over QQ, as
    /// dense lists.
    pub fn to_anp(&self) -> (Vec<El>, Vec<El>) {
        let rep = self.qq_col().to_list().concat().into_iter().rev().collect();
        (rep, self.poly_t().rep.convert(&Dom::QQ).rep)
    }

    pub fn inverse(&self) -> Element {
        let inverse = self.poly(None).invert(self.poly_t(), true);
        self.module.power_basis().element_from_poly(&inverse)
    }
}

/// `x ** n` of `IntegerPowerable`, `n > 0`.
pub fn power<T: Clone>(x: &T, n: u64, mul: impl Fn(&T, &T) -> T) -> T {
    let bits = 64 - n.leading_zeros();
    let mut p = x.clone();
    let mut r: Option<T> = None;
    for i in 0..bits {
        if n >> i & 1 == 1 {
            r = Some(match r {
                None => p.clone(),
                Some(r) => mul(&r, &p),
            });
        }
        if i + 1 < bits {
            p = mul(&p, &p);
        }
    }
    r.expect("n > 0")
}

/// `f // n`.
pub(super) fn quo_int(f: &Poly, n: &Int) -> Poly {
    let n = f.dom().from_int(n);
    let g = Poly::from_list(vec![n], f.dom(), &Options::with_gens(&f.gens));
    f.quo(&g, true)
}

/// `FF(p)`.
pub(super) fn field(p: &Int) -> Dom {
    Dom::gf(p.clone(), true)
}

/// `a == b`; elements of different modules are not equal.
impl PartialEq for Element {
    fn eq(&self, other: &Element) -> bool {
        self.is_compat(other) && self.qq_col() == other.qq_col()
    }
}

impl fmt::Display for Element {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&ints_text(&self.coeffs()))?;
        over(f, &self.denom)
    }
}

// ---------------------------------------------------------------------------
// homomorphisms

/// `ModuleHomomorphism(domain, codomain, f).matrix(modulus)`, for a function
/// `f` that gives the coordinates in the codomain, which has `rows` of them.
pub fn hom_matrix(
    domain: &Module,
    rows: usize,
    f: impl Fn(&Element) -> DomainMatrix,
    modulus: Option<&Int>,
) -> DomainMatrix {
    let cols: Vec<DomainMatrix> = domain.basis_elements().iter().map(f).collect();
    let Some((first, rest)) = cols.split_first() else {
        return DomainMatrix::zeros((rows, 0), &Dom::ZZ).to_dense();
    };
    let m = first.hstack(&rest.iter().collect::<Vec<_>>());
    match modulus {
        Some(p) => m.convert_to(&field(p)),
        None => m,
    }
}

/// `ModuleHomomorphism(..).kernel(modulus)`.
pub fn hom_kernel(
    domain: &Module,
    rows: usize,
    f: impl Fn(&Element) -> DomainMatrix,
    modulus: Option<&Int>,
) -> Rc<Submodule> {
    let mut m = hom_matrix(domain, rows, f, modulus);
    if modulus.is_none() {
        m = m.convert_to(&Dom::QQ);
    }
    let k = m.nullspace(false).convert_to(&Dom::ZZ).transpose();
    domain.submodule_from_matrix(k, Int::ONE)
}

/// `ModuleEndomorphism(domain, f).kernel(modulus)`.
pub fn endo_kernel(
    domain: &Module,
    f: impl Fn(&Element) -> Element,
    modulus: Option<&Int>,
) -> Rc<Submodule> {
    hom_kernel(domain, domain.n(), |x| domain.represent(&f(x)), modulus)
}

/// `domain.endomorphism_ring().inner_endomorphism(x).matrix(modulus)`: the
/// multiplication by an element.
pub fn inner_matrix(domain: &Module, x: &Element, modulus: Option<&Int>) -> DomainMatrix {
    let f = |e: &Element| domain.represent(&product(x, e));
    hom_matrix(domain, domain.n(), f, modulus)
}

/// The same endomorphism in the endomorphism ring: its matrix as a column.
pub fn represent_inner(domain: &Module, x: &Element) -> DomainMatrix {
    let m = inner_matrix(domain, x, None);
    let n = m.shape().1;
    if n == 0 {
        return m;
    }
    let cols: Vec<DomainMatrix> = (0..n).map(|j| columns(&m, j, j + 1)).collect();
    cols[0].vstack(&cols[1..].iter().collect::<Vec<_>>())
}

/// `find_min_poly(alpha, domain, x, powers)`, and the powers of `alpha` that
/// it needed.
pub fn find_min_poly(
    alpha: &Element,
    domain: &Dom,
    x: Option<&Expr>,
) -> (Option<Poly>, Vec<Element>) {
    let r = &alpha.module;
    if !r.starts_with_unity() {
        raise(
            ErrorKind::MissingUnityError,
            "alpha must belong to finitely generated ring with unity.",
        );
    }
    let one = r.generator(0);
    let mut matrix = one.col.convert_to(domain);
    let mut powers = vec![one];
    let mut ak = alpha.clone();
    for _ in 0..r.n() {
        powers.push(ak.clone());
        let col = ak.col.convert_to(domain);
        match catch(|| matrix.solve(&col).0) {
            Err(e) if e.kind.is_subclass_of(ErrorKind::DMBadInputError) => {
                matrix = matrix.hstack(&[&col]);
                ak = product(&ak, alpha);
            }
            Err(e) => reraise(e),
            Ok(solution) => {
                let mut coeffs = vec![domain.one()];
                let all = solution.to_list().concat();
                coeffs.extend(all.iter().rev().map(|c| domain.neg(c)));
                let x = x.cloned().unwrap_or_else(|| dummy(Some("x"), &[]));
                let m = Poly::from_list(coeffs, domain, &Options::with_gens(&[x]));
                return (Some(m), powers);
            }
        }
    }
    (None, powers)
}
