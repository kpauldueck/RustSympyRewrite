//! The storage of an explicit matrix: SymPy's `SDM` (a sparse dict of rows)
//! over one of the three domains a `RepMatrix` uses.
//!
//! SymPy's matrices hold a `DomainMatrix` whose domain is ZZ, QQ or EXRAW
//! (`repmatrix.py`: "Domain should only be ZZ, QQ or EXRAW"). Here an entry
//! is always an [`Expr`], and [`Dom`] says which of the three SymPy would
//! have: arithmetic on Integers and Rationals gives the same values in all
//! three. Everything outside this file goes through [`Sdm`]'s methods, so a
//! `DomainMatrix` over other domains can take its place.
//!
//! Like SymPy's, a row is an insertion-ordered dict and zeros are not
//! stored: the order shows in `values()`, and the absence of zeros in
//! `applyfunc` and in products with infinities.

use crate::ctx;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

/// The domain of a matrix's entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Dom {
    ZZ,
    QQ,
    /// Any expressions, never simplified.
    EXRAW,
}

type Row = PyDict<usize, Expr>;

/// A sparse matrix: `{i: {j: element}}` with a shape and a domain.
#[derive(Clone, Debug)]
pub struct Sdm {
    pub rows: usize,
    pub cols: usize,
    pub dom: Dom,
    map: PyDict<usize, Row>,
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
    /// Runs domain arithmetic: ZZ and QQ do not look at `evaluate(False)`.
    fn run<T>(self, f: impl FnOnce() -> T) -> T {
        if self == Dom::EXRAW || ctx::evaluate() {
            f()
        } else {
            ctx::with_evaluate(true, f)
        }
    }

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
}

/// The keys two dicts share. (SymPy intersects two sets of small ints,
/// which come out in ascending order.)
fn common<A, B>(a: &PyDict<usize, A>, b: &PyDict<usize, B>) -> Vec<usize> {
    let mut v: Vec<usize> = a.keys().copied().filter(|k| b.contains_key(k)).collect();
    v.sort_unstable();
    v
}

/// `set(a) - set(b)`.
fn minus<A, B>(a: &PyDict<usize, A>, b: &PyDict<usize, B>) -> Vec<usize> {
    let mut v: Vec<usize> = a.keys().copied().filter(|k| !b.contains_key(k)).collect();
    v.sort_unstable();
    v
}

type Add<'a> = &'a dyn Fn(&Expr, &Expr) -> Expr;

impl Sdm {
    pub fn zeros(rows: usize, cols: usize, dom: Dom) -> Sdm {
        Sdm {
            rows,
            cols,
            dom,
            map: PyDict::new(),
        }
    }

    /// The entries, no zeros among them, of a matrix over `dom`.
    pub fn with_domain(
        rows: usize,
        cols: usize,
        dom: Dom,
        items: Vec<((usize, usize), Expr)>,
    ) -> Sdm {
        let mut m = Sdm::zeros(rows, cols, dom);
        for ((i, j), e) in items {
            m.put(i, j, e);
        }
        m
    }

    pub fn eye(rows: usize, cols: usize) -> Sdm {
        let mut m = Sdm::zeros(rows, cols, Dom::ZZ);
        for i in 0..rows.min(cols) {
            m.put(i, i, s::one());
        }
        m
    }

    fn put(&mut self, i: usize, j: usize, e: Expr) {
        self.map.setdefault_with(i, PyDict::new).insert(j, e);
    }

    /// The entries in the order given, zeros left out; the domain fits all
    /// of `items` (`_dod_to_DomainMatrix`).
    pub fn from_items(rows: usize, cols: usize, items: Vec<((usize, usize), Expr)>) -> Sdm {
        let dom = Dom::of(items.iter().map(|(_, e)| e));
        let mut m = Sdm::zeros(rows, cols, dom);
        for ((i, j), e) in items {
            if !equals_zero(&e) {
                m.put(i, j, e);
            }
        }
        m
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

    pub fn get(&self, i: usize, j: usize) -> Expr {
        self.map
            .get(&i)
            .and_then(|r| r.get(&j))
            .cloned()
            .unwrap_or_else(s::zero)
    }

    /// `RepMatrix._unify_element_sympy` and `rep.setitem`.
    pub fn set(&mut self, i: usize, j: usize, e: Expr) {
        self.widen(&e);
        if nonzero(&e) {
            self.put(i, j, e);
        } else if let Some(row) = self.map.get_mut(&i)
            && row.remove(&j).is_some()
            && row.is_empty()
        {
            self.map.remove(&i);
        }
    }

    /// The domain that takes `e` too.
    fn widen(&mut self, e: &Expr) {
        if self.dom != Dom::EXRAW {
            self.dom = self.dom.max(Dom::of([e]));
        }
    }

    /// `rep.iter_items()`.
    pub fn items(&self) -> impl Iterator<Item = ((usize, usize), &Expr)> {
        self.map
            .iter()
            .flat_map(|(&i, r)| r.iter().map(move |(&j, e)| ((i, j), e)))
    }

    pub fn nnz(&self) -> usize {
        self.map.values().map(PyDict::len).sum()
    }

    pub fn to_flat(&self) -> Vec<Expr> {
        let mut flat = vec![s::zero(); self.rows * self.cols];
        for ((i, j), e) in self.items() {
            flat[i * self.cols + j] = e.clone();
        }
        flat
    }

    fn map_values(&self, dom: Dom, f: impl Fn(&Expr) -> Expr) -> Sdm {
        let mut m = Sdm::zeros(self.rows, self.cols, dom);
        dom.run(|| {
            for ((i, j), e) in self.items() {
                let v = f(e);
                if nonzero(&v) {
                    m.put(i, j, v);
                }
            }
        });
        m
    }

    /// `rep.applyfunc(func)` in the same domain, without looking for zeros.
    pub fn applyfunc(&self, f: impl Fn(&Expr) -> Expr) -> Sdm {
        let mut m = self.clone();
        self.dom.run(|| {
            for (_, row) in m.map.iter_mut() {
                for (_, e) in row.iter_mut() {
                    *e = f(e);
                }
            }
        });
        m
    }

    pub fn transpose(&self) -> Sdm {
        let mut m = Sdm::zeros(self.cols, self.rows, self.dom);
        for ((i, j), e) in self.items() {
            m.put(j, i, e.clone());
        }
        m
    }

    fn with_dom(&self, dom: Dom) -> Sdm {
        let mut m = self.clone();
        m.dom = dom;
        m
    }

    /// `A.unify(B)`.
    fn unify(&self, other: &Sdm) -> (Sdm, Sdm) {
        let dom = self.dom.max(other.dom);
        (self.with_dom(dom), other.with_dom(dom))
    }

    /// `A + B` (`binop_dict`).
    pub fn add(&self, other: &Sdm) -> Sdm {
        self.binop(other, Some(&|a: &Expr, b: &Expr| ops::add(a, b)))
    }

    /// `A.mul_elementwise(B)` after `unify`.
    pub fn mul_elementwise(&self, other: &Sdm) -> Sdm {
        self.binop(other, None)
    }

    fn binop(&self, other: &Sdm, add: Option<Add<'_>>) -> Sdm {
        let (a, b) = self.unify(other);
        let mut c = Sdm::zeros(a.rows, a.cols, a.dom);
        let store = |c: &mut Sdm, i, j, e: Expr| {
            if nonzero(&e) {
                c.put(i, j, e);
            }
        };
        a.dom.run(|| {
            for i in common(&a.map, &b.map) {
                let (ai, bi) = (&a.map.get(&i).unwrap(), &b.map.get(&i).unwrap());
                for j in common(ai, bi) {
                    let (x, y) = (ai.get(&j).unwrap(), bi.get(&j).unwrap());
                    let e = match add {
                        Some(f) => f(x, y),
                        None => ops::mul(x, y),
                    };
                    store(&mut c, i, j, e);
                }
                if add.is_some() {
                    for j in minus(ai, bi) {
                        store(&mut c, i, j, ai.get(&j).unwrap().clone());
                    }
                    for j in minus(bi, ai) {
                        store(&mut c, i, j, bi.get(&j).unwrap().clone());
                    }
                }
            }
            if add.is_some() {
                for (x, y) in [(&a, &b), (&b, &a)] {
                    for i in minus(&x.map, &y.map) {
                        for (&j, e) in x.map.get(&i).unwrap().iter() {
                            store(&mut c, i, j, e.clone());
                        }
                    }
                }
            }
        });
        c
    }

    /// `A * B` (`sdm_matmul`, `sdm_matmul_exraw`).
    pub fn matmul(&self, other: &Sdm) -> Sdm {
        let (a, b) = self.unify(other);
        let mut c = Sdm::zeros(a.rows, b.cols, a.dom);
        if a.dom == Dom::EXRAW {
            a.matmul_exraw(&b, &mut c);
            return c;
        }
        a.dom.run(|| {
            for (&i, ai) in a.map.iter() {
                let mut ci: Row = PyDict::new();
                for k in common(ai, &b.map) {
                    let aik = ai.get(&k).unwrap();
                    for (&j, bkj) in b.map.get(&k).unwrap().iter() {
                        let mut v = ops::mul(aik, bkj);
                        if let Some(old) = ci.get(&j) {
                            v = ops::add(old, &v);
                        }
                        if nonzero(&v) {
                            ci.insert(j, v);
                        } else {
                            ci.remove(&j);
                        }
                    }
                }
                if !ci.is_empty() {
                    c.map.insert(i, ci);
                }
            }
        });
        c
    }

    fn matmul_exraw(&self, b: &Sdm, c: &mut Sdm) {
        let zero = s::zero();
        // `zero * e == zero`: false for the infinities, nan and matrices
        let vanishes = |e: &Expr| is_zero_value(&ops::mul(&zero, e));
        for (&i, ai) in self.map.iter() {
            let mut lists: PyDict<usize, Vec<Expr>> = PyDict::new();
            for k in common(ai, &b.map) {
                let aik = ai.get(&k).unwrap();
                let bk = b.map.get(&k).unwrap();
                if vanishes(aik) {
                    for (&j, bkj) in bk.iter() {
                        lists.setdefault_with(j, Vec::new).push(ops::mul(aik, bkj));
                    }
                } else {
                    for j in 0..b.cols {
                        let bkj = bk.get(&j).unwrap_or(&zero);
                        lists.setdefault_with(j, Vec::new).push(ops::mul(aik, bkj));
                    }
                }
            }
            for k in minus(ai, &b.map) {
                let z = ops::mul(&zero, ai.get(&k).unwrap());
                if !is_zero_value(&z) {
                    for j in 0..b.cols {
                        lists.setdefault_with(j, Vec::new).push(z.clone());
                    }
                }
            }
            for (&j, list) in lists.iter() {
                let v = crate::add::add(list.clone());
                if nonzero(&v) {
                    c.put(i, j, v);
                }
            }
        }
        // zeros of A times entries of B that are not finite
        for ((k, j), bkj) in b.items() {
            if vanishes(bkj) {
                continue;
            }
            for i in 0..self.rows {
                let aik = self.get(i, k);
                if is_zero_value(&aik) {
                    let v = ops::add(&c.get(i, j), &ops::mul(&aik, bkj));
                    c.set(i, j, v);
                }
            }
        }
    }

    /// `rep.scalarmul(e)`, or `rep.rscalarmul(e)` with `reverse`, after
    /// `_unify_element_sympy`.
    pub fn scalarmul(&self, e: &Expr, reverse: bool) -> Sdm {
        let mut a = self.clone();
        a.widen(e);
        if is_zero_value(e) {
            return Sdm::zeros(a.rows, a.cols, a.dom);
        }
        if e.is_cls(C::One) {
            return a;
        }
        a.map_values(a.dom, |x| {
            if reverse {
                ops::mul(e, x)
            } else {
                ops::mul(x, e)
            }
        })
    }

    /// `rep.extract(rows, cols)`.
    pub fn extract(&self, rows: &[usize], cols: &[usize]) -> Sdm {
        let mut m = Sdm::zeros(rows.len(), cols.len(), self.dom);
        if self.map.is_empty() || rows.is_empty() || cols.is_empty() {
            return m;
        }
        let places = |v: &[usize]| {
            let mut d: PyDict<usize, Vec<usize>> = PyDict::new();
            for (new, &old) in v.iter().enumerate() {
                d.setdefault_with(old, Vec::new).push(new);
            }
            d
        };
        let (rowmap, colmap) = (places(rows), places(cols));
        for i1 in common(&rowmap, &self.map) {
            let row1 = self.map.get(&i1).unwrap();
            let mut row2: Row = PyDict::new();
            for j1 in common(&colmap, row1) {
                for &j2 in colmap.get(&j1).unwrap() {
                    row2.insert(j2, row1.get(&j1).unwrap().clone());
                }
            }
            if !row2.is_empty() {
                for &i2 in rowmap.get(&i1).unwrap() {
                    m.map.insert(i2, row2.clone());
                }
            }
        }
        m
    }

    pub fn hstack(&self, other: &Sdm) -> Sdm {
        let (mut a, b) = self.unify(other);
        for ((i, j), e) in b.items() {
            a.put(i, j + self.cols, e.clone());
        }
        a.cols += b.cols;
        a
    }

    pub fn vstack(&self, other: &Sdm) -> Sdm {
        let (mut a, b) = self.unify(other);
        for ((i, j), e) in b.items() {
            a.put(i + self.rows, j, e.clone());
        }
        a.rows += b.rows;
        a
    }

    /// `A.unify_eq(B)`.
    pub fn equal(&self, other: &Sdm) -> bool {
        self.rows == other.rows
            && self.cols == other.cols
            && self.nnz() == other.nnz()
            && self.items().all(|((i, j), e)| {
                other
                    .map
                    .get(&i)
                    .and_then(|r| r.get(&j))
                    .is_some_and(|x| x == e)
            })
    }

    /// The columns with an entry in row `i`, in the dict's order.
    pub fn row_keys(&self, i: usize) -> Vec<usize> {
        self.map
            .get(&i)
            .map(|r| r.keys().copied().collect())
            .unwrap_or_default()
    }
}
