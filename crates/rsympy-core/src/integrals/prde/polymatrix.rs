//! `sympy.polys.polymatrix.PolyMatrix`, as far as `prde` needs it: matrices
//! over a polynomial ring `K[gens]` with row reduction over `K`.
//!
//! SymPy keeps the entries in a sparse `DomainMatrix`. Here a row is an
//! ordered map from the column to a nonzero element, so the order of
//! SymPy's dicts is not kept (`==` of dicts does not look at it either).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use rsympy_poly::{Dom, El, PolyElem, PolyRing};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::polys::DMP;
use crate::polys::domains::{self, from_sympy, poly_as_expr, poly_ring, unwrap_all};
use crate::polys::options::Options;
use crate::polys::poly::Poly;
use crate::polys::polytools::parallel_poly_from_expr;

type Row<T> = BTreeMap<usize, T>;

/// `PolyMatrix`.
#[derive(Clone, Debug, PartialEq)]
pub struct PolyMatrix {
    pub rows: usize,
    pub cols: usize,
    ring: Arc<PolyRing>,
    /// One map for each row.
    data: Vec<Row<PolyElem>>,
}

fn ring_of(k: &Dom, gens: &[Expr]) -> Arc<PolyRing> {
    match poly_ring(k, gens) {
        Dom::Poly(r) => r,
        _ => unreachable!("a polynomial ring"),
    }
}

/// `convert_poly(p)`: `p` as an element of the ring.
fn element(p: &Poly, ring: &Arc<PolyRing>) -> PolyElem {
    let gens = unwrap_all(&ring.symbols);
    let zero = Poly::new(DMP::zero(gens.len() - 1, &ring.domain), gens);
    let (p, _) = p.unify(&zero);
    if p.rep.is_zero() && p.gens.len() == ring.symbols.len() {
        // (`ZZ(x)[t]` may be the ring of a zero from `QQ`: to unify `ZZ(x)`,
        // `QQ` and `ZZ[x]` one by one leads to a smaller domain than `QQ(x)`)
        return ring.zero();
    }
    if p.gens.len() != ring.symbols.len() || *p.dom() != ring.domain {
        not_ported("PolyMatrix: an entry outside the ring");
    }
    ring.from_dense(&p.rep.rep)
}

fn neg(a: &PolyElem) -> PolyElem {
    a.neg()
}

impl PolyMatrix {
    /// `PolyMatrix(rows, cols, items, *gens)`.
    pub fn new(rows: usize, cols: usize, items: &[Expr], gens: &[Expr]) -> PolyMatrix {
        if !items.is_empty() && items.iter().all(|e| Poly::of(e).is_some()) {
            let polys: Vec<Poly> = items.iter().filter_map(Poly::of).cloned().collect();
            return PolyMatrix::of_polys(rows, cols, &polys);
        }
        let opt = Options {
            field: Some(true),
            ..Options::with_gens(gens)
        };
        let (polys, opt) =
            parallel_poly_from_expr(items, &opt.done()).unwrap_or_else(|e| e.raise());
        let ring = ring_of(opt.dom(), &opt.gens);
        PolyMatrix::from_elements(rows, cols, &ring, &|k| element(&polys[k], &ring))
    }

    /// `PolyMatrix(rows, cols, polys)`: the ring is that of the polynomials.
    pub fn of_polys(rows: usize, cols: usize, polys: &[Poly]) -> PolyMatrix {
        let Some((first, rest)) = polys.split_first() else {
            not_ported("PolyMatrix without items or generators");
        };
        let p = rest.iter().fold(first.clone(), |p, q| p.unify(q).0);
        let ring = ring_of(p.dom(), &p.gens);
        PolyMatrix::from_elements(rows, cols, &ring, &|k| element(&polys[k], &ring))
    }

    /// `PolyMatrix(rows, cols, items, ring=ring)`.
    pub fn in_ring(rows: usize, cols: usize, items: &[Expr], ring: &Dom) -> PolyMatrix {
        let Dom::Poly(r) = ring else {
            raise(ErrorKind::AttributeError, "a polynomial ring is needed");
        };
        let polys = !items.is_empty() && items.iter().all(|e| Poly::of(e).is_some());
        PolyMatrix::from_elements(rows, cols, r, &|k| match Poly::of(&items[k]) {
            Some(p) if polys => element(p, r),
            Some(p) => domains::ring_from_expr(r, &p.as_expr()),
            None => domains::ring_from_expr(r, &items[k]),
        })
    }

    fn from_elements(
        rows: usize,
        cols: usize,
        ring: &Arc<PolyRing>,
        item: &dyn Fn(usize) -> PolyElem,
    ) -> PolyMatrix {
        let row = |i: usize| (0..cols).map(move |j| (j, item(i * cols + j)));
        PolyMatrix {
            rows,
            cols,
            ring: ring.clone(),
            data: (0..rows)
                .map(|i| row(i).filter(|(_, e)| !e.is_zero()).collect())
                .collect(),
        }
    }

    /// The matrix with these rows of nonzero elements.
    pub fn from_rows(cols: usize, ring: &Dom, data: Vec<Row<PolyElem>>) -> PolyMatrix {
        let Dom::Poly(r) = ring else {
            not_ported("a PolyMatrix over a domain that is no polynomial ring");
        };
        PolyMatrix {
            rows: data.len(),
            cols,
            ring: r.clone(),
            data,
        }
    }

    pub fn row_maps(&self) -> &[Row<PolyElem>] {
        &self.data
    }

    /// `Matrix([polys])`: a single row.
    pub fn row_of(polys: &[Poly]) -> PolyMatrix {
        PolyMatrix::of_polys(1, polys.len(), polys)
    }

    /// `Matrix(rows, cols, lambda i, j: f(i, j), gens)`.
    pub fn tabulate(
        rows: usize,
        cols: usize,
        gens: &[Expr],
        f: impl Fn(usize, usize) -> Expr,
    ) -> PolyMatrix {
        let items: Vec<Expr> = (0..rows)
            .flat_map(|i| (0..cols).map(move |j| (i, j)))
            .map(|(i, j)| f(i, j))
            .collect();
        PolyMatrix::new(rows, cols, &items, gens)
    }

    /// `zeros(m, n, gen)`.
    pub fn zeros(rows: usize, cols: usize, generator: &Expr) -> PolyMatrix {
        PolyMatrix {
            rows,
            cols,
            ring: ring_of(&Dom::QQ, std::slice::from_ref(generator)),
            data: vec![Row::new(); rows],
        }
    }

    /// `eye(n, gen)`.
    pub fn eye(n: usize, generator: &Expr) -> PolyMatrix {
        let mut m = PolyMatrix::zeros(n, n, generator);
        let one = m.ring.one();
        for (i, row) in m.data.iter_mut().enumerate() {
            row.insert(i, one.clone());
        }
        m
    }

    /// `self.ring`.
    pub fn ring(&self) -> Dom {
        Dom::Poly(self.ring.clone())
    }

    /// `self.domain`.
    pub fn domain(&self) -> &Dom {
        &self.ring.domain
    }

    /// `self.gens`.
    pub fn gens(&self) -> Vec<Expr> {
        unwrap_all(&self.ring.symbols)
    }

    /// `not self`.
    pub fn is_empty(&self) -> bool {
        self.rows * self.cols == 0
    }

    pub fn len(&self) -> usize {
        self.rows * self.cols
    }

    fn poly(&self, e: Option<&PolyElem>) -> Poly {
        let terms = match e {
            Some(e) => e.d.clone(),
            None => self.ring.zero().d,
        };
        Poly::from_terms(terms, self.domain(), &self.gens())
    }

    /// `self[i, j]`.
    pub fn get(&self, i: usize, j: usize) -> Poly {
        self.poly(self.data[i].get(&j))
    }

    /// `self[k]`.
    pub fn at(&self, k: usize) -> Poly {
        if self.cols == 0 {
            raise(
                ErrorKind::ZeroDivisionError,
                "integer division or modulo by zero",
            );
        }
        if k >= self.len() {
            raise(ErrorKind::IndexError, "index out of range");
        }
        self.get(k / self.cols, k % self.cols)
    }

    /// `self[:]`.
    pub fn flat(&self) -> Vec<Poly> {
        (0..self.len()).map(|k| self.at(k)).collect()
    }

    fn with(&self, rows: usize, cols: usize, data: Vec<Row<PolyElem>>) -> PolyMatrix {
        PolyMatrix {
            rows,
            cols,
            ring: self.ring.clone(),
            data,
        }
    }

    /// `self[i, :]`.
    pub fn row(&self, i: usize) -> PolyMatrix {
        self.with(1, self.cols, vec![self.data[i].clone()])
    }

    /// `self[a:b, c:d]`.
    pub fn block(&self, rows: std::ops::Range<usize>, cols: std::ops::Range<usize>) -> PolyMatrix {
        let cut = |r: &Row<PolyElem>| {
            r.range(cols.clone())
                .map(|(j, e)| (j - cols.start, e.clone()))
                .collect()
        };
        let data = self.data[rows.clone()].iter().map(cut).collect();
        self.with(rows.len(), cols.len(), data)
    }

    /// `self[:, j]`.
    pub fn col(&self, j: usize) -> PolyMatrix {
        self.block(0..self.rows, j..j + 1)
    }

    fn converted(&self, ring: &Dom) -> PolyMatrix {
        let own = self.ring();
        if own == *ring {
            return self.clone();
        }
        let Dom::Poly(r) = ring else {
            not_ported("PolyMatrix: matrices over rings that have no common ring");
        };
        let one = |e: &PolyElem| match ring.convert_from(&El::Poly(Box::new(e.clone())), &own) {
            El::Poly(p) => *p,
            _ => unreachable!("an element of the ring"),
        };
        let row = |r: &Row<PolyElem>| {
            r.iter()
                .map(|(j, e)| (*j, one(e)))
                .filter(|(_, e)| !e.is_zero())
                .collect()
        };
        PolyMatrix {
            rows: self.rows,
            cols: self.cols,
            ring: r.clone(),
            data: self.data.iter().map(row).collect(),
        }
    }

    /// `A.unify(B)`.
    fn unify(&self, other: &PolyMatrix) -> (PolyMatrix, PolyMatrix) {
        let (a, b) = (self.ring(), other.ring());
        if a == b {
            return (self.clone(), other.clone());
        }
        let ring = a.unify(&b);
        (self.converted(&ring), other.converted(&ring))
    }

    /// `self.row_join(other)`.
    pub fn row_join(&self, other: &PolyMatrix) -> PolyMatrix {
        let (mut a, b) = self.unify(other);
        if a.rows != b.rows {
            raise(ErrorKind::AssertionError, "");
        }
        for (r, more) in a.data.iter_mut().zip(b.data) {
            r.extend(more.into_iter().map(|(j, e)| (j + a.cols, e)));
        }
        a.cols += b.cols;
        a
    }

    /// `self.col_join(other)`.
    pub fn col_join(&self, other: &PolyMatrix) -> PolyMatrix {
        let (mut a, b) = self.unify(other);
        if a.cols != b.cols {
            raise(ErrorKind::AssertionError, "");
        }
        a.data.extend(b.data);
        a.rows += b.rows;
        a
    }

    fn zip(&self, other: &PolyMatrix, minus: bool) -> PolyMatrix {
        let (mut a, b) = self.unify(other);
        if (a.rows, a.cols) != (b.rows, b.cols) {
            raise(ErrorKind::DMShapeError, "Shape mismatch");
        }
        for (r, more) in a.data.iter_mut().zip(b.data) {
            for (j, e) in more {
                let new = match (r.get(&j), minus) {
                    (Some(x), false) => x.add(&e),
                    (Some(x), true) => x.sub(&e),
                    (None, false) => e,
                    (None, true) => e.neg(),
                };
                put(r, j, new);
            }
        }
        a
    }

    pub fn add(&self, other: &PolyMatrix) -> PolyMatrix {
        self.zip(other, false)
    }

    pub fn sub(&self, other: &PolyMatrix) -> PolyMatrix {
        self.zip(other, true)
    }

    pub fn neg(&self) -> PolyMatrix {
        self.map(neg)
    }

    fn map(&self, f: impl Fn(&PolyElem) -> PolyElem) -> PolyMatrix {
        let row = |r: &Row<PolyElem>| {
            r.iter()
                .map(|(j, e)| (*j, f(e)))
                .filter(|(_, e)| !e.is_zero())
                .collect()
        };
        self.with(self.rows, self.cols, self.data.iter().map(row).collect())
    }

    /// `self*other`.
    pub fn mul(&self, other: &PolyMatrix) -> PolyMatrix {
        let (a, b) = self.unify(other);
        if a.cols != b.rows {
            raise(ErrorKind::DMShapeError, "Shape mismatch");
        }
        let product = |r: &Row<PolyElem>| {
            let mut out: Row<PolyElem> = Row::new();
            for (k, x) in r {
                for (j, y) in &b.data[*k] {
                    let t = x.mul(y);
                    let new = match out.get(j) {
                        Some(c) => c.add(&t),
                        None => t,
                    };
                    put(&mut out, *j, new);
                }
            }
            out
        };
        a.with(a.rows, b.cols, a.data.iter().map(product).collect())
    }

    /// `self/p`.
    pub fn truediv(&self, p: &Expr) -> PolyMatrix {
        let p = Poly::of(p).map_or_else(|| p.clone(), Poly::as_expr);
        let k = self.domain();
        let inverse = k.truediv(&k.one(), &from_sympy(k, &p));
        self.map(|e| e.mul_ground(&inverse))
    }

    /// `self.to_Matrix()`, row by row.
    pub fn to_exprs(&self) -> Vec<Expr> {
        let zero = s::zero();
        (0..self.rows)
            .flat_map(|i| (0..self.cols).map(move |j| (i, j)))
            .map(|(i, j)| match self.data[i].get(&j) {
                Some(e) => poly_as_expr(e, None),
                None => zero.clone(),
            })
            .collect()
    }

    /// `self.applyfunc(f)`.
    pub fn applyfunc(&self, f: impl Fn(&Expr) -> Expr) -> PolyMatrix {
        let items: Vec<Expr> = self.to_exprs().iter().map(f).collect();
        PolyMatrix::new(self.rows, self.cols, &items, &self.gens())
    }

    /// `self.set_gens(gen)`.
    pub fn set_gens(&self, generator: &Expr) -> PolyMatrix {
        PolyMatrix::new(
            self.rows,
            self.cols,
            &self.to_exprs(),
            std::slice::from_ref(generator),
        )
    }

    /// The entries as elements of the field `K`, for `rref` and `nullspace`.
    fn ground(&self, what: &str) -> Vec<Row<El>> {
        let only = || -> ! {
            raise(
                ErrorKind::ValueError,
                format!("PolyMatrix {what} is only for ground field elements"),
            )
        };
        if !self.domain().is_field() {
            only()
        }
        // for p in self: self[0], self[1], ...
        if self.cols == 0 {
            raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
        }
        if !self
            .data
            .iter()
            .flat_map(Row::values)
            .all(|e| e.is_ground())
        {
            only()
        }
        let row = |r: &Row<PolyElem>| r.iter().map(|(j, e)| (*j, e.constant())).collect();
        self.data.iter().map(row).collect()
    }

    fn lift(&self, rows: usize, cols: usize, data: Vec<Row<El>>) -> PolyMatrix {
        let row = |r: Row<El>| {
            r.into_iter()
                .map(|(j, e)| (j, self.ring.ground_new(e)))
                .collect()
        };
        self.with(rows, cols, data.into_iter().map(row).collect())
    }

    /// `self.rref()`.
    pub fn rref(&self) -> (PolyMatrix, Vec<usize>) {
        let (mut m, pivots) = irref(self.domain(), self.cols, self.ground("rref"));
        m.resize_with(self.rows, Row::new);
        (self.lift(self.rows, self.cols, m), pivots)
    }

    /// `self.nullspace()`: column vectors.
    pub fn nullspace(&self) -> Vec<PolyMatrix> {
        let k = self.domain();
        let (m, pivots) = irref(k, self.cols, self.ground("nullspace"));
        (0..self.cols)
            .filter(|j| !pivots.contains(j))
            .map(|j| {
                let mut v = vec![Row::new(); self.cols];
                v[j].insert(0, k.one());
                for (row, p) in m.iter().zip(&pivots) {
                    if let Some(e) = row.get(&j) {
                        v[*p].insert(0, k.neg(e));
                    }
                }
                self.lift(self.cols, 1, v)
            })
            .collect()
    }

    /// `self.rank()`.
    pub fn rank(&self) -> usize {
        self.cols - self.nullspace().len()
    }

    /// `self*e` for a SymPy expression.
    pub fn mul_expr(&self, e: &Expr) -> PolyMatrix {
        let ring = self.ring();
        let kinds = [ErrorKind::CoercionFailed, ErrorKind::ValueError];
        match crate::error::catch_any(&kinds, || domains::ring_from_expr(&self.ring, e)) {
            Ok(c) => self.map(|x| x.mul(&c)),
            Err(_) => {
                let (k, v) = crate::polys::constructor::construct_domain(
                    std::slice::from_ref(e),
                    &Options::default(),
                );
                let both = ring.unify(&k);
                let a = self.converted(&both);
                let c = both.convert_from(&v[0], &k);
                a.map(|x| x.mul(c.as_poly()))
            }
        }
    }
}

fn put(r: &mut Row<PolyElem>, j: usize, e: PolyElem) {
    if e.is_zero() {
        r.remove(&j);
    } else {
        r.insert(j, e);
    }
}

/// `sdm_irref(A)`, or `ddm_irref(A)` for floating point numbers: the nonzero
/// rows of the reduced row echelon form and the pivots.
fn irref(k: &Dom, cols: usize, rows: Vec<Row<El>>) -> (Vec<Row<El>>, Vec<usize>) {
    if k.is_rr() || k.is_cc() {
        let r = crate::polys::solvers::ddm_irref(&rows, cols, k);
        return (r.rows, r.pivots);
    }
    let lead = |r: &Row<El>| *r.keys().next().expect("a nonzero row");
    let mut rows: Vec<Row<El>> = rows.into_iter().filter(|r| !r.is_empty()).collect();
    rows.sort_by_key(lead);

    // a - b*c, or -b*c where there is no a
    let minus = |a: Option<&El>, b: &El, c: &El| match a {
        Some(a) => k.sub(a, &k.mul(b, c)),
        None => k.mul(&k.neg(b), c),
    };
    // r := r - r[j]*p, where p[j] = 1
    let cancel = |r: &mut Row<El>, j: usize, p: &Row<El>| {
        let c = r.remove(&j).expect("a nonzero entry");
        for (l, e) in p.iter().filter(|(l, _)| **l != j) {
            let old = r.get(l);
            let kept = old.is_some();
            let new = minus(old, &c, e);
            if kept && !new.truthy() {
                r.remove(l);
            } else {
                r.insert(*l, new);
            }
        }
    };

    let mut done: BTreeMap<usize, Row<El>> = BTreeMap::new();
    while let Some(mut r) = rows.pop() {
        // (the pivots among the columns of the row before it changes)
        let reduced = |p: usize, d: &BTreeMap<usize, Row<El>>| d[&p].len() == 1;
        r.retain(|j, _| !(done.contains_key(j) && reduced(*j, &done)));
        let hit: BTreeSet<usize> = r.keys().copied().filter(|j| done.contains_key(j)).collect();
        for j in hit {
            cancel(&mut r, j, &done[&j]);
        }
        if r.is_empty() {
            continue;
        }
        let j = lead(&r);
        let inverse = k.pow(&r[&j], -1);
        for e in r.values_mut() {
            *e = k.mul(e, &inverse);
        }
        for other in done.values_mut().filter(|o| o.contains_key(&j)) {
            cancel(other, j, &r);
        }
        done.insert(j, r);
    }
    let pivots = done.keys().copied().collect();
    (done.into_values().collect(), pivots)
}
