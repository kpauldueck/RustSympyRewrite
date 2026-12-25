//! `sympy.polys.agca.homomorphisms`: homomorphisms of modules, by the images
//! of the generators.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;

use super::modules::{Arg, Data, Element, Item, Mod, Options, RingEl, coerced};

/// `FreeModuleHomomorphism` or, for a submodule as domain,
/// `SubModuleHomomorphism`.
#[derive(Clone)]
pub struct Homomorphism {
    pub domain: Mod,
    pub codomain: Mod,
    pub matrix: Vec<Element>,
    /// Whether it is a `SubModuleHomomorphism`.
    pub sub: bool,
    /// (known to its clones too, which stand for the same object)
    kernel: Rc<RefCell<Option<Mod>>>,
    image: Rc<RefCell<Option<Mod>>>,
}

fn value_error(what: String) -> ! {
    raise(ErrorKind::ValueError, what)
}

fn args(v: &[Element]) -> Vec<Arg> {
    v.iter().map(Arg::from).collect()
}

/// `sum(c*e for c, e in zip(v, m))`.
fn combination(v: &[RingEl], m: &[Element]) -> Arg {
    let mut sum = Arg::Zero;
    for (c, e) in v.iter().zip(m) {
        // (0 + e and then e + e: the element on the left has the class)
        let term = e.mul(&c.into());
        sum = Arg::Element(match &sum {
            Arg::Element(s) => s.add(&(&term).into()),
            sum => term.add(sum),
        });
    }
    sum
}

/// `homomorphism(domain, codomain, matrix)`.
pub fn homomorphism(domain: &Mod, codomain: &Mod, matrix: &[Arg]) -> Homomorphism {
    // SF, SS, SQ
    let presentation = |m: &Mod| -> (Mod, Mod, Mod) {
        let none = || m.submodule(&[], &Options::default());
        match m.sub() {
            None if m.is_free() => (m.clone(), m.clone(), none()),
            None => (m.base().clone(), m.base().clone(), m.killed().clone()),
            Some(_) if m.is_quotient() => {
                let base = m.base();
                let below = base.sub().expect("a submodule").container.clone();
                (below, base.clone(), m.killed().clone())
            }
            Some(sub) => (sub.container.clone(), m.clone(), none()),
        }
    };
    let (sf, ss, sq) = presentation(domain);
    let (tf, ts, tq) = presentation(codomain);
    let c = |x: &Arg| {
        let e = match codomain.sub() {
            Some(sub) => sub.container.convert(x),
            None => codomain.convert(x),
        };
        match &e.data {
            Data::Quotient(e) => Arg::Element((**e).clone()),
            Data::Vector(_) => Arg::Element(e),
        }
    };
    let matrix: Vec<Arg> = matrix.iter().map(c).collect();
    Homomorphism::new(&sf, &tf, &matrix, false)
        .restrict_domain(&ss)
        .restrict_codomain(&ts)
        .quotient_codomain(&tq)
        .quotient_domain(&sq)
}

impl Homomorphism {
    /// `cls(domain, codomain, matrix)`.
    pub fn new(domain: &Mod, codomain: &Mod, matrix: &[Arg], sub: bool) -> Homomorphism {
        if domain.ring != codomain.ring {
            value_error(format!(
                "Source and codomain must be over same ring, got {domain} != {codomain}"
            ));
        }
        if matrix.len() != domain.rank {
            value_error(format!(
                "Need to provide {} elements, got {}",
                domain.rank,
                matrix.len()
            ));
        }
        let to = codomain.sub().map_or(codomain, |s| &s.container);
        Homomorphism {
            domain: domain.clone(),
            codomain: codomain.clone(),
            matrix: matrix.iter().map(|x| to.convert(x)).collect(),
            sub,
            kernel: Rc::default(),
            image: Rc::default(),
        }
    }

    /// `self.__class__(domain, codomain, matrix)`.
    fn made(&self, domain: &Mod, codomain: &Mod, matrix: &[Element]) -> Homomorphism {
        Homomorphism::new(domain, codomain, &args(matrix), self.sub)
    }

    /// The kernel and the image, if they have been asked for.
    pub fn known(&self) -> (Option<Mod>, Option<Mod>) {
        (self.kernel.borrow().clone(), self.image.borrow().clone())
    }

    /// Sets what [`Homomorphism::known`] gives.
    pub fn set_computed(&self, kernel: Option<Mod>, image: Option<Mod>) {
        *self.kernel.borrow_mut() = kernel;
        *self.image.borrow_mut() = image;
    }

    pub fn image(&self) -> Mod {
        if let Some(m) = &*self.image.borrow() {
            return m.clone();
        }
        let gens = match (self.sub, self.domain.sub()) {
            (false, _) => args(&self.matrix),
            (true, Some(d)) => {
                let gens = d.gens.iter();
                gens.map(|x| Arg::Element(self.apply(&x.into()))).collect()
            }
            (true, None) => raise(ErrorKind::AttributeError, "gens"),
        };
        let m = self.codomain.submodule(&gens, &Options::default());
        *self.image.borrow_mut() = Some(m.clone());
        m
    }

    pub fn kernel(&self) -> Mod {
        if let Some(m) = &*self.kernel.borrow() {
            return m.clone();
        }
        let syz = self.image().syzygy_module(&Options::default());
        let syz = &syz.sub().expect("a submodule").gens;
        let gens: Vec<Arg> = match (self.sub, self.domain.sub()) {
            (false, _) => args(syz),
            (true, Some(d)) => {
                let gens = syz.iter();
                gens.map(|s| combination(s.vector(), &d.gens)).collect()
            }
            (true, None) => raise(ErrorKind::AttributeError, "gens"),
        };
        let m = self.domain.submodule(&gens, &Options::default());
        *self.kernel.borrow_mut() = Some(m.clone());
        m
    }

    pub fn restrict_domain(self, sm: &Mod) -> Homomorphism {
        if !self.domain.is_submodule(sm) {
            value_error(format!(
                "sm must be a submodule of {}, got {sm}",
                self.domain
            ));
        }
        if sm.py_eq(&self.domain) {
            return self;
        }
        Homomorphism::new(sm, &self.codomain, &args(&self.matrix), true)
    }

    pub fn restrict_codomain(self, sm: &Mod) -> Homomorphism {
        if !sm.is_submodule(&self.image()) {
            value_error(format!(
                "the image {} must contain sm, got {sm}",
                self.image()
            ));
        }
        if sm.py_eq(&self.codomain) {
            return self;
        }
        self.made(&self.domain, sm, &self.matrix)
    }

    pub fn quotient_domain(self, sm: &Mod) -> Homomorphism {
        if !self.kernel().is_submodule(sm) {
            value_error(format!(
                "kernel {} must contain sm, got {sm}",
                self.kernel()
            ));
        }
        if sm.is_zero() {
            return self;
        }
        let q = self.domain.quotient_module(sm, &Options::default());
        self.made(&q, &self.codomain, &self.matrix)
    }

    pub fn quotient_codomain(self, sm: &Mod) -> Homomorphism {
        if !self.codomain.is_submodule(sm) {
            value_error(format!(
                "sm must be a submodule of codomain {}, got {sm}",
                self.codomain
            ));
        }
        if sm.is_zero() {
            return self;
        }
        let q = self.codomain.quotient_module(sm, &Options::default());
        let to = match self.codomain.sub() {
            Some(_) => &q.sub().expect("a submodule").container,
            None => &q,
        };
        let matrix: Vec<Element> = self.matrix.iter().map(|x| to.convert(&x.into())).collect();
        // (SymPy makes it twice, and an element of the other one is compared)
        let q = self.codomain.quotient_module(sm, &Options::default());
        self.made(&self.domain, &q, &matrix)
    }

    /// `h(x)`.
    pub fn apply(&self, x: &Arg) -> Element {
        let x = self.domain.convert(x);
        let v = match &x.data {
            Data::Vector(v) => v,
            Data::Quotient(e) => match &e.data {
                Data::Vector(v) => v,
                Data::Quotient(_) => unreachable!("a quotient of a quotient"),
            },
        };
        self.codomain.convert(&combination(v, &self.matrix))
    }

    pub fn same_modules(&self, o: &Homomorphism) -> bool {
        o.domain.py_eq(&self.domain) && o.codomain.py_eq(&self.codomain)
    }

    /// `f + g`, `None` for `NotImplemented`.
    pub fn add(&self, g: &Homomorphism) -> Option<Homomorphism> {
        if !self.same_modules(g) {
            return None;
        }
        let sums = self.matrix.iter().zip(&g.matrix);
        let sums: Option<Vec<Element>> = sums.map(|(x, y)| coerced(|| x.add(&y.into()))).collect();
        let sums = sums.unwrap_or_else(|| raise(ErrorKind::TypeError, "unsupported operand"));
        Some(self.made(&self.domain, &self.codomain, &sums))
    }

    /// `f - g`.
    pub fn sub(&self, g: &Homomorphism) -> Option<Homomorphism> {
        if !self.same_modules(g) {
            return None;
        }
        self.add(&g.scale(&self.domain.ring.convert(&Item::Int(-1))))
    }

    /// `f._mul_scalar(c)`.
    pub fn scale(&self, c: &RingEl) -> Homomorphism {
        let matrix: Vec<Element> = self.matrix.iter().map(|x| x.mul(&c.into())).collect();
        self.made(&self.domain, &self.codomain, &matrix)
    }

    /// `f*g`: `g` first. `None` if the modules do not fit.
    pub fn compose(&self, g: &Homomorphism) -> Option<Homomorphism> {
        if !self.domain.py_eq(&g.codomain) {
            return None;
        }
        // g._compose(self)
        let matrix: Vec<Element> = g.matrix.iter().map(|x| self.apply(&x.into())).collect();
        Some(g.made(&g.domain, &self.codomain, &matrix))
    }

    pub fn is_injective(&self) -> bool {
        self.kernel().is_zero()
    }

    pub fn is_surjective(&self) -> bool {
        self.image().py_eq(&self.codomain)
    }

    pub fn is_zero(&self) -> bool {
        self.image().is_zero()
    }

    /// `f == g`.
    pub fn py_eq(&self, g: &Homomorphism) -> bool {
        let zero = || self.sub(g).is_some_and(|d| d.is_zero());
        catch_type_error(zero).unwrap_or(false)
    }

    /// The rows of `f._sympy_matrix()` before it is transposed.
    pub fn rows(&self) -> Vec<Vec<Expr>> {
        let ring = &self.domain.ring;
        let row = |x: &Element| {
            let v = match &x.data {
                Data::Vector(_) => x.vector(),
                Data::Quotient(e) => e.vector(),
            };
            v.iter().map(|y| ring.to_sympy(y)).collect()
        };
        self.matrix.iter().map(row).collect()
    }
}

fn catch_type_error<T>(f: impl FnOnce() -> T) -> Option<T> {
    crate::error::catch_any(&[ErrorKind::TypeError], f).ok()
}

/// `M.identity_hom()`.
pub fn identity(m: &Mod) -> Homomorphism {
    match m.sub() {
        Some(sub) => identity(&sub.container)
            .restrict_domain(m)
            .restrict_codomain(m),
        None if m.is_free() => homomorphism(m, m, &args(&m.basis())),
        None => identity(m.base())
            .quotient_codomain(m.killed())
            .quotient_domain(m.killed()),
    }
}

/// `M.inclusion_hom()`.
pub fn inclusion(m: &Mod) -> Homomorphism {
    match m.sub() {
        Some(sub) => identity(&sub.container).restrict_domain(m),
        None => raise(ErrorKind::AttributeError, "inclusion_hom"),
    }
}

/// `M.quotient_hom()`.
pub fn quotient(m: &Mod) -> Homomorphism {
    identity(m.base()).quotient_codomain(m.killed())
}
