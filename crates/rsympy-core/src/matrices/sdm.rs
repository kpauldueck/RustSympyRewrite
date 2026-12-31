//! The storage of an explicit matrix: a sparse `DomainMatrix` whose domain
//! is ZZ, QQ or EXRAW (`repmatrix.py`: "Domain should only be ZZ, QQ or
//! EXRAW"), with its entries read and written as expressions.
//!
//! As in SymPy a row is an insertion-ordered dict and zeros are not stored:
//! the order shows in `values()`, and the absence of zeros in `applyfunc`
//! and in products with infinities.

use rsympy_poly::{self as rp, El};

use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::polys::domains::{ex_el, exraw_domain, to_sympy};
use crate::polys::matrices::DomainMatrix;
use crate::polys::matrices::sdm::{Map, Row, Sdm as Rep};
use crate::py::PyDict;

/// The domain of a matrix's entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Dom {
    ZZ,
    QQ,
    /// Any expressions, never simplified.
    EXRAW,
}

/// A sparse matrix of expressions.
#[derive(Clone, Debug)]
pub struct Sdm {
    rep: Rep,
}

/// `bool(e)` of a matrix element.
pub fn nonzero(e: &Expr) -> bool {
    e.truthy()
}

/// What `M[i, j] = e` leaves there: a value that is false is not stored.
pub fn stored(e: Expr) -> Expr {
    if nonzero(&e) {
        e
    } else {
        crate::numbers::s::zero()
    }
}

/// `e == 0`: `Float(0.0)` is not equal to 0.
pub fn is_zero_value(e: &Expr) -> bool {
    e.is_cls(C::Zero)
}

/// `element == 0`, true for a zero `Poly` too.
fn equals_zero(e: &Expr) -> bool {
    is_zero_value(e) || crate::polys::poly::Poly::of(e).is_some_and(|p| p.rep.is_zero())
}

impl Dom {
    /// The domain `_dod_to_DomainMatrix` picks for elements of these types.
    pub fn of<'a>(elements: impl IntoIterator<Item = &'a Expr>) -> Dom {
        let mut dom = Dom::ZZ;
        for e in elements {
            if e.is_Integer() {
            } else if e.is_Rational() {
                dom = Dom::QQ;
            } else {
                return Dom::EXRAW;
            }
        }
        dom
    }

    fn domain(self) -> rp::Dom {
        match self {
            Dom::ZZ => rp::Dom::ZZ,
            Dom::QQ => rp::Dom::QQ,
            Dom::EXRAW => exraw_domain(),
        }
    }

    /// `K.from_sympy(e)` of an element that is known to be in it.
    fn element(self, e: &Expr) -> El {
        match self {
            Dom::ZZ => El::Int(e.p()),
            Dom::QQ => El::Rat(e.as_rational().expect("a Rational")),
            Dom::EXRAW => ex_el(e),
        }
    }
}

impl Sdm {
    /// The `DomainMatrix` as SymPy's matrices hold it: `_fromrep(rep)`.
    pub fn new(rep: &DomainMatrix) -> Sdm {
        let k = rep.domain();
        let rep = if k.is_zz() || k.is_qq() || k.is_exraw() {
            rep.to_sdm()
        } else {
            rep.to_sympy().to_sdm()
        };
        Sdm { rep }
    }

    /// `M._rep`.
    pub fn to_dm(&self) -> DomainMatrix {
        self.rep.clone().into()
    }

    pub fn rows(&self) -> usize {
        self.rep.shape.0
    }

    pub fn cols(&self) -> usize {
        self.rep.shape.1
    }

    pub fn dom(&self) -> Dom {
        match self.rep.domain {
            rp::Dom::ZZ => Dom::ZZ,
            rp::Dom::QQ => Dom::QQ,
            _ => Dom::EXRAW,
        }
    }

    pub fn zeros(rows: usize, cols: usize, dom: Dom) -> Sdm {
        Sdm {
            rep: Rep::zeros((rows, cols), &dom.domain()),
        }
    }

    pub fn eye(rows: usize, cols: usize) -> Sdm {
        Sdm {
            rep: Rep::eye((rows, cols), &rp::Dom::ZZ),
        }
    }

    /// The entries in the order given, zeros left out; the domain fits all
    /// of `items` (`_dod_to_DomainMatrix`).
    pub fn from_items(rows: usize, cols: usize, items: Vec<((usize, usize), Expr)>) -> Sdm {
        let dom = Dom::of(items.iter().map(|(_, e)| e));
        let mut map = Map::new();
        for ((i, j), e) in items {
            if !equals_zero(&e) {
                map.setdefault_with(i, PyDict::new)
                    .insert(j, dom.element(&e));
            }
        }
        Sdm {
            rep: Rep::new(map, (rows, cols), &dom.domain()),
        }
    }

    /// `_flat_list_to_DomainMatrix`.
    pub fn from_flat(rows: usize, cols: usize, flat: Vec<Expr>) -> Sdm {
        let items = flat
            .into_iter()
            .enumerate()
            .map(|(n, e)| ((n / cols, n % cols), e))
            .collect();
        Sdm::from_items(rows, cols, items)
    }

    fn expr(&self, e: &El) -> Expr {
        to_sympy(&self.rep.domain, e)
    }

    pub fn get(&self, i: usize, j: usize) -> Expr {
        rsympy_num::limit::tick();
        let e = self.rep.map.get(&i).and_then(|r| r.get(&j));
        e.map_or_else(s::zero, |e| self.expr(e))
    }

    /// `RepMatrix._unify_element_sympy` and `rep.setitem`.
    pub fn set(&mut self, i: usize, j: usize, e: Expr) {
        let e = self.unify_element(&e);
        self.rep.set(i, j, e);
    }

    /// `_unify_element_sympy(rep, element)`.
    fn unify_element(&mut self, e: &Expr) -> El {
        let dom = match self.dom() {
            Dom::EXRAW => Dom::EXRAW,
            dom => dom.max(Dom::of([e])),
        };
        self.convert_to(dom);
        dom.element(e)
    }

    /// `rep.convert_to(dom)`.
    pub fn convert_to(&mut self, dom: Dom) {
        if self.dom() != dom {
            self.rep = self.rep.convert_to(&dom.domain());
        }
    }

    /// `rep.iter_items()`.
    pub fn items(&self) -> impl Iterator<Item = ((usize, usize), Expr)> {
        let rows = self.rep.map.iter();
        rows.flat_map(|(i, r)| r.iter().map(|(j, e)| ((*i, *j), e)))
            .map(|(at, e)| (at, self.expr(e)))
    }

    pub fn nnz(&self) -> usize {
        self.rep.nnz()
    }

    pub fn to_flat(&self) -> Vec<Expr> {
        let cols = self.cols();
        rsympy_num::limit::room_of::<Expr>(self.rows().saturating_mul(cols));
        let mut flat = vec![s::zero(); self.rows() * cols];
        for ((i, j), e) in self.items() {
            flat[i * cols + j] = e;
        }
        flat
    }

    /// `rep.applyfunc(func)` in the same domain, without looking for zeros.
    pub fn applyfunc(&self, f: impl Fn(&Expr) -> Expr) -> Sdm {
        let dom = self.dom();
        let g = |e: &El| dom.element(&f(&self.expr(e)));
        let row = |r: &Row| r.iter().map(|(j, e)| (*j, g(e))).collect();
        let map = self.rep.map.iter().map(|(i, r)| (*i, row(r))).collect();
        Sdm {
            rep: Rep::new(map, self.rep.shape, &self.rep.domain),
        }
    }

    pub fn transpose(&self) -> Sdm {
        Sdm {
            rep: self.rep.transpose(),
        }
    }

    /// `A + B`.
    pub fn add(&self, other: &Sdm) -> Sdm {
        Sdm::new(&self.to_dm().plus(&other.to_dm()))
    }

    /// `A.unify(B)`.
    fn unify(&self, other: &Sdm) -> [DomainMatrix; 2] {
        let (a, b) = (self.to_dm(), other.to_dm());
        let v = DomainMatrix::unify_domain(&[&a, &b]);
        [0, 1].map(|i| v[i].clone().into_owned())
    }

    /// `A.mul_elementwise(B)` after `unify`.
    pub fn mul_elementwise(&self, other: &Sdm) -> Sdm {
        let [a, b] = self.unify(other);
        Sdm::new(&a.mul_elementwise(&b))
    }

    /// `A * B`.
    pub fn matmul(&self, other: &Sdm) -> Sdm {
        Sdm::new(&self.to_dm().times(&other.to_dm()))
    }

    /// `rep.scalarmul(e)`, or `rep.rscalarmul(e)` with `reverse`, after
    /// `_unify_element_sympy`.
    pub fn scalarmul(&self, e: &Expr, reverse: bool) -> Sdm {
        let mut a = self.clone();
        let e = a.unify_element(e);
        let a = a.to_dm();
        Sdm::new(&match reverse {
            true => a.rscalarmul(&e),
            false => a.scalarmul(&e),
        })
    }

    /// `rep.extract(rows, cols)`.
    pub fn extract(&self, rows: &[usize], cols: &[usize]) -> Sdm {
        let signed = |v: &[usize]| v.iter().map(|i| *i as i64).collect::<Vec<_>>();
        Sdm {
            rep: self.rep.extract(&signed(rows), &signed(cols)),
        }
    }

    pub fn hstack(&self, other: &Sdm) -> Sdm {
        rsympy_num::limit::check();
        let [a, b] = self.unify(other);
        Sdm::new(&a.hstack(&[&b]))
    }

    pub fn vstack(&self, other: &Sdm) -> Sdm {
        rsympy_num::limit::check();
        let [a, b] = self.unify(other);
        Sdm::new(&a.vstack(&[&b]))
    }

    /// `A.unify_eq(B)`.
    pub fn equal(&self, other: &Sdm) -> bool {
        self.to_dm().unify_eq(&other.to_dm())
    }

    /// The columns with an entry in row `i`, in the dict's order.
    pub fn row_keys(&self, i: usize) -> Vec<usize> {
        let row = self.rep.map.get(&i);
        row.map(|r| r.keys().copied().collect()).unwrap_or_default()
    }
}
