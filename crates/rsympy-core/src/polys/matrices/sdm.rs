//! `sympy.polys.matrices.sdm`: the sparse matrix `SDM`, a dict of rows that
//! are dicts, and the algorithms on such dicts.
//!
//! What the dicts are filled in is part of the result (`values()` of a
//! `Matrix` shows it), so the loops here run over the same dicts and sets
//! as SymPy's, in the same order ([`super::keys`]).

use rsympy_poly::{Dom, El};

use super::ddm::DDM;
use super::is_truthy;
use super::keys::{self, Keys};
use crate::error::{ErrorKind, raise};
use crate::polys::domains::{ex, ex_el};
use crate::py::{PyDict, PyIntSet};

/// `{column: element}`.
pub type Row = PyDict<usize, El>;
/// `{row: {column: element}}`.
pub type Rows = PyDict<usize, Row>;

/// The sparse matrix.
#[derive(Clone, Debug)]
pub struct SDM {
    pub rows: usize,
    pub cols: usize,
    pub domain: Dom,
    pub map: Rows,
}

/// `x == y` as Python has it for an `int` and a `PythonMPQ`.
pub(super) fn same(x: &El, y: &El) -> bool {
    match (x, y) {
        (El::Int(n), El::Rat(q)) | (El::Rat(q), El::Int(n)) => q.is_integer() && q.numer() == n,
        _ => x == y,
    }
}

impl PartialEq for SDM {
    /// `dict.__eq__`: neither the shape nor the domain is compared.
    fn eq(&self, other: &SDM) -> bool {
        self.map.len() == other.map.len()
            && self.map.iter().all(|(i, a)| {
                other.map.get(i).is_some_and(|b| {
                    a.len() == b.len()
                        && a.iter().all(|(j, x)| b.get(j).is_some_and(|y| same(x, y)))
                })
            })
    }
}

/// A row or column number as Python takes it (`-m <= i < m`).
pub(super) fn position(i: i64, m: usize, what: &str) -> usize {
    let n = m as i64;
    if !(-n..n).contains(&i) {
        raise(ErrorKind::IndexError, format!("{what} out of range"));
    }
    i.rem_euclid(n) as usize
}

fn put(map: &mut Rows, i: usize, j: usize, e: El) {
    map.setdefault_with(i, Row::new).insert(j, e);
}

fn put_row(map: &mut Rows, i: usize, row: Row) {
    if !row.is_empty() {
        map.insert(i, row);
    }
}

impl SDM {
    /// `SDM(elemsdict, shape, domain)`.
    pub fn new(map: Rows, shape: (usize, usize), domain: &Dom) -> SDM {
        if map.keys().any(|r| *r >= shape.0) {
            raise(ErrorKind::DMBadInputError, "Row out of range");
        }
        if map.values().any(|row| row.keys().any(|c| *c >= shape.1)) {
            raise(ErrorKind::DMBadInputError, "Column out of range");
        }
        SDM {
            rows: shape.0,
            cols: shape.1,
            domain: domain.clone(),
            map,
        }
    }

    pub fn shape(&self) -> (usize, usize) {
        (self.rows, self.cols)
    }

    fn like(&self, map: Rows) -> SDM {
        SDM {
            map,
            domain: self.domain.clone(),
            ..*self
        }
    }

    fn truthy(&self, e: &El) -> bool {
        is_truthy(&self.domain, e)
    }

    /// The entry in range.
    pub fn at(&self, i: usize, j: usize) -> Option<&El> {
        self.map.get(&i)?.get(&j)
    }

    pub fn getitem(&self, i: i64, j: i64) -> El {
        let (i, j) = (
            position(i, self.rows, "index"),
            position(j, self.cols, "index"),
        );
        self.at(i, j).cloned().unwrap_or_else(|| self.domain.zero())
    }

    pub fn setitem(&mut self, i: i64, j: i64, value: El) {
        let (i, j) = (
            position(i, self.rows, "index"),
            position(j, self.cols, "index"),
        );
        if self.truthy(&value) {
            put(&mut self.map, i, j, value);
        } else if let Some(row) = self.map.get_mut(&i)
            && row.remove(&j).is_some()
            && row.is_empty()
        {
            self.map.remove(&i);
        }
    }

    /// `self.extract_slice(...)` with the rows and columns the slices give.
    pub fn extract_slice(&self, ri: &[usize], ci: &[usize]) -> SDM {
        let mut map = Rows::new();
        for (i, row) in self.map.iter() {
            let Some(i2) = ri.iter().position(|r| r == i) else {
                continue;
            };
            let mut new = Row::new();
            for (j, e) in row.iter() {
                if let Some(j2) = ci.iter().position(|c| c == j) {
                    new.insert(j2, e.clone());
                }
            }
            put_row(&mut map, i2, new);
        }
        SDM {
            rows: ri.len(),
            cols: ci.len(),
            domain: self.domain.clone(),
            map,
        }
    }

    pub fn extract(&self, rows: &[i64], cols: &[i64]) -> SDM {
        let mut out = SDM::zeros((rows.len(), cols.len()), &self.domain);
        if self.map.is_empty() || rows.is_empty() || cols.is_empty() {
            return out;
        }
        let places = |v: &[i64], n: usize, what: &str| {
            let mut d: PyDict<usize, Vec<usize>> = PyDict::new();
            for i in v {
                position(*i, n, what);
            }
            for (new, old) in v.iter().enumerate() {
                d.setdefault_with(old.rem_euclid(n as i64) as usize, Vec::new)
                    .push(new);
            }
            d
        };
        let rowmap = places(rows, self.rows, "Row index");
        let colmap = places(cols, self.cols, "Column index");
        let all = |d: &PyDict<usize, Vec<usize>>| {
            Keys::new(d.keys().copied().collect::<Vec<_>>().into_iter())
        };
        let (rowset, colset) = (all(&rowmap), all(&colmap));
        for i1 in rowset.and_keys(&self.map).list() {
            let row1 = self.map.get(&i1).expect("a row");
            let mut row2 = Row::new();
            for j1 in colset.and_keys(row1).list() {
                for j2 in colmap.get(&j1).expect("a column") {
                    row2.insert(*j2, row1.get(&j1).expect("an entry").clone());
                }
            }
            if !row2.is_empty() {
                for i2 in rowmap.get(&i1).expect("a row") {
                    out.map.insert(*i2, row2.clone());
                }
            }
        }
        out
    }

    /// `str(self)`.
    pub fn text(&self, item: &dyn Fn(&El) -> String) -> String {
        let rows: Vec<String> = (self.map.iter())
            .map(|(i, row)| {
                let v: Vec<String> = (row.iter())
                    .map(|(j, e)| format!("{j}: {}", item(e)))
                    .collect();
                format!("{i}: {{{}}}", v.join(", "))
            })
            .collect();
        format!("{{{}}}", rows.join(", "))
    }

    pub fn from_ddm(d: &DDM) -> SDM {
        let mut map = Rows::new();
        for (i, r) in d.list.iter().enumerate() {
            let mut row = Row::new();
            for (j, e) in r.iter().enumerate() {
                if is_truthy(&d.domain, e) {
                    row.insert(j, e.clone());
                }
            }
            put_row(&mut map, i, row);
        }
        SDM {
            rows: d.rows,
            cols: d.cols,
            domain: d.domain.clone(),
            map,
        }
    }

    pub fn to_list(&self) -> Vec<Vec<El>> {
        let mut m = vec![vec![self.domain.zero(); self.cols]; self.rows];
        for ((i, j), e) in self.iter_items() {
            m[i][j] = e.clone();
        }
        m
    }

    pub fn to_ddm(&self) -> DDM {
        DDM::new(self.to_list(), self.shape(), &self.domain)
    }

    pub fn from_dod(dod: &Rows, shape: (usize, usize), domain: &Dom) -> SDM {
        SDM::from_dok(
            dod.iter()
                .flat_map(|(i, row)| row.iter().map(move |(j, e)| ((*i, *j), e.clone()))),
            shape,
            domain,
        )
    }

    pub fn from_dok(
        dok: impl IntoIterator<Item = ((usize, usize), El)>,
        shape: (usize, usize),
        domain: &Dom,
    ) -> SDM {
        let mut map = Rows::new();
        for ((i, j), e) in dok {
            if is_truthy(domain, &e) {
                put(&mut map, i, j, e);
            }
        }
        SDM::new(map, shape, domain)
    }

    pub fn iter_items(&self) -> impl Iterator<Item = ((usize, usize), &El)> {
        self.map
            .iter()
            .flat_map(|(i, row)| row.iter().map(move |(j, e)| ((*i, *j), e)))
    }

    pub fn zeros(shape: (usize, usize), domain: &Dom) -> SDM {
        SDM {
            rows: shape.0,
            cols: shape.1,
            domain: domain.clone(),
            map: Rows::new(),
        }
    }

    pub fn eye(shape: (usize, usize), domain: &Dom) -> SDM {
        let ones = vec![domain.one(); shape.0.min(shape.1)];
        SDM::diag(&ones, domain, shape)
    }

    pub fn diag(diagonal: &[El], domain: &Dom, shape: (usize, usize)) -> SDM {
        let mut map = Rows::new();
        for (i, v) in diagonal.iter().enumerate() {
            if is_truthy(domain, v) {
                put(&mut map, i, i, v.clone());
            }
        }
        SDM::new(map, shape, domain)
    }

    /// `sdm_transpose(M)`.
    pub fn transpose(&self) -> SDM {
        let mut map = Rows::new();
        for ((i, j), e) in self.iter_items() {
            put(&mut map, j, i, e.clone());
        }
        SDM {
            rows: self.cols,
            cols: self.rows,
            domain: self.domain.clone(),
            map,
        }
    }

    pub fn matmul(&self, b: &SDM) -> SDM {
        if self.domain != b.domain {
            raise(ErrorKind::DMDomainError, "");
        }
        if self.cols != b.rows {
            raise(ErrorKind::DMShapeError, "");
        }
        let map = sdm_matmul(&self.map, &b.map, &self.domain, self.rows, b.cols);
        SDM {
            cols: b.cols,
            ..self.like(map)
        }
    }

    pub fn mul(&self, b: &El) -> SDM {
        self.unop(&self.domain, |e| self.domain.mul(e, b))
    }

    pub fn rmul(&self, b: &El) -> SDM {
        self.unop(&self.domain, |e| self.domain.mul(b, e))
    }

    pub fn mul_elementwise(&self, b: &SDM) -> SDM {
        if self.domain != b.domain {
            raise(ErrorKind::DMDomainError, "");
        }
        if self.shape() != b.shape() {
            raise(ErrorKind::DMShapeError, "");
        }
        let k = &self.domain;
        let zero = |_: &El| k.zero();
        self.like(binop_dict(
            &self.map,
            &b.map,
            k,
            |x, y| k.mul(x, y),
            zero,
            zero,
        ))
    }

    pub fn add(&self, b: &SDM) -> SDM {
        let k = &self.domain;
        let pos = |e: &El| pos(k, e);
        self.like(binop_dict(
            &self.map,
            &b.map,
            k,
            |x, y| k.add(x, y),
            pos,
            pos,
        ))
    }

    pub fn sub(&self, b: &SDM) -> SDM {
        let k = &self.domain;
        self.like(binop_dict(
            &self.map,
            &b.map,
            k,
            |x, y| k.sub(x, y),
            |e| pos(k, e),
            |e| k.neg(e),
        ))
    }

    pub fn neg(&self) -> SDM {
        self.unop(&self.domain, |e| self.domain.neg(e))
    }

    /// `unop_dict(A, f)` as a matrix over `k`.
    fn unop(&self, k: &Dom, f: impl Fn(&El) -> El) -> SDM {
        let mut map = Rows::new();
        for (i, row) in self.map.iter() {
            let mut new = Row::new();
            for (j, e) in row.iter() {
                let v = f(e);
                if is_truthy(k, &v) {
                    new.insert(*j, v);
                }
            }
            put_row(&mut map, *i, new);
        }
        SDM {
            domain: k.clone(),
            map,
            ..*self
        }
    }

    pub fn convert_to(&self, k: &Dom) -> SDM {
        if *k == self.domain {
            return self.clone();
        }
        self.unop(k, |e| k.convert_from(e, &self.domain))
    }

    pub fn nnz(&self) -> usize {
        self.map.values().map(PyDict::len).sum()
    }

    pub fn scc(&self) -> Vec<Vec<usize>> {
        assert_eq!(self.rows, self.cols);
        let edges: Vec<Vec<usize>> = (0..self.rows)
            .map(|v| {
                self.map
                    .get(&v)
                    .map_or_else(Vec::new, |r| r.keys().copied().collect())
            })
            .collect();
        crate::matrices::properties::scc(self.rows, &edges)
    }

    pub fn rref(&self) -> (SDM, Vec<usize>) {
        let (map, pivots, _) = sdm_irref(&self.map, &self.domain);
        (self.like(map), pivots)
    }

    pub fn rref_den(&self) -> (SDM, El, Vec<usize>) {
        let (map, denom, pivots) = sdm_rref_den(&self.map, &self.domain);
        (self.like(map), denom, pivots)
    }

    pub fn nullspace(&self) -> (SDM, Vec<usize>) {
        let (b, pivots, nzcols) = sdm_irref(&self.map, &self.domain);
        let (rows, nonpivots) =
            sdm_nullspace_from_rref(&b, &self.domain, self.cols, &pivots, &nzcols);
        let n = rows.len();
        let mut map = Rows::new();
        for (i, row) in rows.into_iter().enumerate() {
            map.insert(i, row);
        }
        (
            SDM {
                rows: n,
                ..self.like(map)
            },
            nonpivots,
        )
    }

    pub fn nullspace_from_rref(&self, pivots: Option<&[usize]>) -> (SDM, Vec<usize>) {
        let (n, k) = (self.cols, &self.domain);
        let found: Vec<usize>;
        let pivots = match pivots {
            Some(p) => p,
            None => {
                let mut v: Vec<usize> = self.map.values().map(first_column).collect();
                v.sort_unstable();
                found = v;
                &found
            }
        };
        if pivots.is_empty() {
            return (SDM::eye((n, n), k), (0..n).collect());
        }
        if pivots.len() == n {
            return (SDM::zeros((0, n), k), vec![]);
        }
        // the pivots are the same in all rows
        let Some(pivot_val) = self.at(0, pivots[0]).cloned() else {
            raise(ErrorKind::KeyError, "no pivot in the first row")
        };
        assert!(!k.is_zero(&pivot_val));
        let mut nonzero_cols: PyDict<usize, Vec<(usize, &El)>> = PyDict::new();
        for ((i, j), e) in self.iter_items() {
            nonzero_cols.setdefault_with(j, Vec::new).push((i, e));
        }
        let mut map = Rows::new();
        let mut nonpivots = Vec::new();
        for j in 0..n {
            if pivots.contains(&j) {
                continue;
            }
            let mut vec = Row::new();
            vec.insert(j, pivot_val.clone());
            for (ip, e) in nonzero_cols.get(&j).into_iter().flatten() {
                vec.insert(pivots[*ip], k.neg(e));
            }
            map.insert(nonpivots.len(), vec);
            nonpivots.push(j);
        }
        (
            SDM {
                rows: nonpivots.len(),
                ..self.like(map)
            },
            nonpivots,
        )
    }

    pub fn particular(&self) -> SDM {
        let (b, pivots, _) = sdm_irref(&self.map, &self.domain);
        let p = sdm_particular_from_rref(&b, &self.domain, self.cols, &pivots);
        let mut map = Rows::new();
        put_row(&mut map, 0, p);
        SDM::new(map, (1, self.cols - 1), &self.domain)
    }

    pub fn hstack(&self, others: &[&SDM]) -> SDM {
        let mut a = self.clone();
        for b in others {
            assert_eq!(b.rows, a.rows);
            assert!(b.domain == a.domain);
            for (i, row) in b.map.iter() {
                let ai = a.map.setdefault_with(*i, Row::new);
                for (j, e) in row.iter() {
                    ai.insert(j + a.cols, e.clone());
                }
            }
            a.cols += b.cols;
        }
        a
    }

    pub fn vstack(&self, others: &[&SDM]) -> SDM {
        let mut a = self.clone();
        for b in others {
            assert_eq!(b.cols, a.cols);
            assert!(b.domain == a.domain);
            for (i, row) in b.map.iter() {
                a.map.insert(i + a.rows, row.clone());
            }
            a.rows += b.rows;
        }
        a
    }

    pub fn applyfunc(&self, f: &mut dyn FnMut(&El) -> El, domain: &Dom) -> SDM {
        let mut a = self.clone();
        for (_, row) in a.map.iter_mut() {
            for (_, e) in row.iter_mut() {
                *e = f(e);
            }
        }
        a.domain = domain.clone();
        a
    }

    pub fn charpoly(&self) -> Vec<El> {
        let n = self.rows;
        let mut list = vec![self.domain.zero(); n + 1];
        for (i, e) in sdm_berk(&self.map, n, &self.domain).iter() {
            list[*i] = e.clone();
        }
        list
    }

    pub fn is_upper(&self) -> bool {
        self.iter_items().all(|((i, j), _)| i <= j)
    }

    pub fn is_lower(&self) -> bool {
        self.iter_items().all(|((i, j), _)| i >= j)
    }

    pub fn is_diagonal(&self) -> bool {
        self.iter_items().all(|((i, j), _)| i == j)
    }

    /// `self.diagonal()`: of the rows that are stored, in their order.
    pub fn diagonal(&self) -> Vec<El> {
        self.map
            .iter()
            .filter(|(i, _)| **i < self.cols)
            .map(|(i, row)| row.get(i).cloned().unwrap_or_else(|| self.domain.zero()))
            .collect()
    }
}

/// `min(row)`.
fn first_column(row: &Row) -> usize {
    *row.keys()
        .min()
        .unwrap_or_else(|| raise(ErrorKind::ValueError, "min() iterable argument is empty"))
}

/// `+e`, which Expression, the element of EX, does not have.
fn pos(k: &Dom, e: &El) -> El {
    if k.is_ex() {
        raise(
            ErrorKind::TypeError,
            "bad operand type for unary +: 'Expression'",
        );
    }
    e.clone()
}

fn binop_dict(
    a: &Rows,
    b: &Rows,
    k: &Dom,
    fab: impl Fn(&El, &El) -> El,
    fa: impl Fn(&El) -> El,
    fb: impl Fn(&El) -> El,
) -> Rows {
    // (an SDM is no plain dict)
    let set = |m: &Rows| Keys::new(m.keys().copied().collect::<Vec<_>>().into_iter());
    let (anz, bnz) = (set(a), set(b));
    let mut c = Rows::new();
    let store = |ci: &mut Row, j: usize, e: El| {
        if is_truthy(k, &e) {
            ci.insert(j, e);
        }
    };
    for i in anz.and(&bnz) {
        let (ai, bi) = (a.get(&i).expect("a row"), b.get(&i).expect("a row"));
        let (anzi, bnzi) = (Keys::of(ai), Keys::of(bi));
        let mut ci = Row::new();
        for j in anzi.and(&bnzi) {
            store(&mut ci, j, fab(&ai[&j], &bi[&j]));
        }
        for j in anzi.minus(&bnzi) {
            store(&mut ci, j, fa(&ai[&j]));
        }
        for j in bnzi.minus(&anzi) {
            store(&mut ci, j, fb(&bi[&j]));
        }
        put_row(&mut c, i, ci);
    }
    let mut rest = |nz: Vec<usize>, m: &Rows, f: &dyn Fn(&El) -> El| {
        for i in nz {
            let mut ci = Row::new();
            for (j, e) in m.get(&i).expect("a row").iter() {
                store(&mut ci, *j, f(e));
            }
            put_row(&mut c, i, ci);
        }
    };
    rest(anz.minus(&bnz), a, &fa);
    rest(bnz.minus(&anz), b, &fb);
    c
}

/// `sdm_dotvec(A, B, K)`.
fn sdm_dotvec(a: &Row, b: &Row, k: &Dom) -> El {
    let v: Vec<El> = Keys::both(a, b)
        .list()
        .into_iter()
        .map(|j| k.mul(&a[&j], &b[&j]))
        .collect();
    super::sum(k, v)
}

/// `sdm_matvecmul(A, B, K)`.
fn sdm_matvecmul(a: &Rows, b: &Row, k: &Dom) -> Row {
    let mut c = Row::new();
    for (i, ai) in a.iter() {
        let ci = sdm_dotvec(ai, b, k);
        if is_truthy(k, &ci) {
            c.insert(*i, ci);
        }
    }
    c
}

/// `sdm_matmul(A, B, K, m, o)`.
fn sdm_matmul(a: &Rows, b: &Rows, k: &Dom, m: usize, o: usize) -> Rows {
    if k.is_exraw() {
        return sdm_matmul_exraw(a, b, k, m, o);
    }
    let mut c = Rows::new();
    let b_knz = Keys::new(b.keys().copied().collect::<Vec<_>>().into_iter());
    for (i, ai) in a.iter() {
        let mut ci = Row::new();
        for l in Keys::of(ai).and(&b_knz) {
            let aik = &ai[&l];
            for (j, bkj) in b[&l].iter() {
                let mut v = k.mul(aik, bkj);
                if let Some(old) = ci.get(j) {
                    v = k.add(old, &v);
                    if !is_truthy(k, &v) {
                        ci.remove(j);
                        continue;
                    }
                } else if !is_truthy(k, &v) {
                    continue;
                }
                ci.insert(*j, v);
            }
        }
        put_row(&mut c, *i, ci);
    }
    c
}

/// `sdm_matmul_exraw(A, B, K, m, o)`: `0*x` is not 0 for the infinities.
fn sdm_matmul_exraw(a: &Rows, b: &Rows, k: &Dom, m: usize, o: usize) -> Rows {
    let zero = k.zero();
    let vanishes = |e: &El| k.mul(&zero, e) == zero;
    let mut c = Rows::new();
    let b_knz = Keys::new(b.keys().copied().collect::<Vec<_>>().into_iter());
    for (i, ai) in a.iter() {
        let mut lists: PyDict<usize, Vec<El>> = PyDict::new();
        let ai_knz = Keys::of(ai);
        for l in ai_knz.and(&b_knz) {
            let (aik, bk) = (&ai[&l], &b[&l]);
            if vanishes(aik) {
                for (j, bkj) in bk.iter() {
                    lists.setdefault_with(*j, Vec::new).push(k.mul(aik, bkj));
                }
            } else {
                for j in 0..o {
                    let bkj = bk.get(&j).unwrap_or(&zero);
                    lists.setdefault_with(j, Vec::new).push(k.mul(aik, bkj));
                }
            }
        }
        for l in ai_knz.minus(&b_knz) {
            let z = k.mul(&zero, &ai[&l]);
            if z != zero {
                for j in 0..o {
                    lists.setdefault_with(j, Vec::new).push(z.clone());
                }
            }
        }
        let mut ci = Row::new();
        for (j, list) in lists.iter() {
            let v = super::sum(k, list.clone());
            if is_truthy(k, &v) {
                ci.insert(*j, v);
            }
        }
        put_row(&mut c, *i, ci);
    }
    for (l, bk) in b.iter() {
        for (j, bkj) in bk.iter() {
            if vanishes(bkj) {
                continue;
            }
            for i in 0..m {
                let aik = a.get(&i).and_then(|r| r.get(l)).unwrap_or(&zero);
                if *aik != zero {
                    continue;
                }
                let mut ci = c.get(&i).cloned().unwrap_or_default();
                let old = ci.get(j).unwrap_or(&zero);
                let v = k.add(old, &k.mul(aik, bkj));
                if v != zero {
                    ci.insert(*j, v);
                    c.insert(i, ci);
                } else {
                    ci.remove(j);
                    if ci.is_empty() {
                        c.remove(&i);
                    } else {
                        c.insert(i, ci);
                    }
                }
            }
        }
    }
    c
}

/// `sdm_irref(A)`: the reduced rows, the pivots, and for each column the
/// rows that are not zero there.
pub fn sdm_irref(a: &Rows, k: &Dom) -> (Rows, Vec<usize>, PyDict<usize, PyIntSet>) {
    let mut arows: Vec<Row> = a.values().cloned().collect();
    arows.sort_by_key(first_column);
    let mut pivot_row_map: PyDict<usize, Row> = PyDict::new();
    let mut reduced = PyIntSet::new();
    let mut nonreduced = PyIntSet::new();
    let mut nonzero_columns: PyDict<usize, PyIntSet> = PyDict::new();
    let is_reduced = |s: &PyIntSet, j: usize| s.contains(&rsympy_num::Int::from(j as i64));
    while let Some(row) = arows.pop() {
        let mut ai = Row::new();
        for (j, e) in row.iter() {
            if !is_reduced(&reduced, *j) {
                ai.insert(*j, e.clone());
            }
        }
        for j in keys::grown_and(&nonreduced, &Keys::of(&ai)) {
            let aj = &pivot_row_map[&j];
            let aij = ai[&j].clone();
            let mut ainz = Keys::of(&ai);
            let ajnz = Keys::of(aj);
            for l in ajnz.minus(&ainz) {
                ai.insert(l, k.mul(&k.neg(&aij), &aj[&l]));
            }
            ai.remove(&j);
            ainz.remove(j);
            for l in ajnz.and(&ainz) {
                let v = k.sub(&ai[&l], &k.mul(&aij, &aj[&l]));
                if is_truthy(k, &v) {
                    ai.insert(l, v);
                } else {
                    ai.remove(&l);
                }
            }
        }
        if ai.is_empty() {
            continue;
        }
        let j = first_column(&ai);
        let ainz = Keys::of(&ai);
        let inv = super::pivot_inverse(k, &ai[&j]);
        for (_, e) in ai.iter_mut() {
            *e = k.mul(e, &inv);
        }
        for l in nonzero_columns
            .remove(&j)
            .map(|s| keys::list(&s))
            .unwrap_or_default()
        {
            let ak = pivot_row_map.get_mut(&l).expect("a pivot row");
            let akj = ak[&j].clone();
            let mut aknz = Keys::of(ak);
            for c in ainz.minus(&aknz) {
                ak.insert(c, k.mul(&k.neg(&akj), &ai[&c]));
                keys::add(nonzero_columns.setdefault_with(c, PyIntSet::new), l);
            }
            ak.remove(&j);
            aknz.remove(j);
            for c in ainz.and(&aknz) {
                let v = k.sub(&ak[&c], &k.mul(&akj, &ai[&c]));
                if is_truthy(k, &v) {
                    ak.insert(c, v);
                } else {
                    ak.remove(&c);
                    if c != j {
                        keys::remove(nonzero_columns.setdefault_with(c, PyIntSet::new), l);
                    }
                }
            }
            if ak.len() == 1 {
                keys::add(&mut reduced, l);
                keys::remove(&mut nonreduced, l);
            }
        }
        if ai.len() == 1 {
            keys::add(&mut reduced, j);
        } else {
            keys::add(&mut nonreduced, j);
            for c in ai.keys().filter(|c| **c != j) {
                keys::add(nonzero_columns.setdefault_with(*c, PyIntSet::new), j);
            }
        }
        pivot_row_map.insert(j, ai);
    }
    let mut pivots = keys::list(&reduced);
    pivots.extend(keys::list(&nonreduced));
    pivots.sort_unstable();
    let row_of = |p: usize| pivots.binary_search(&p).expect("a pivot");
    let mut columns = PyDict::new();
    for (c, s) in nonzero_columns.iter() {
        let mut t = PyIntSet::new();
        for p in keys::list(s) {
            keys::add(&mut t, row_of(p));
        }
        columns.insert(*c, t);
    }
    let mut rref = Rows::new();
    for (n, p) in pivots.iter().enumerate() {
        rref.insert(n, pivot_row_map[p].clone());
    }
    (rref, pivots, columns)
}

/// `sdm_rref_den(A, K)`: `(A_rref, denom, pivots)` without divisions.
pub fn sdm_rref_den(a: &Rows, k: &Dom) -> (Rows, El, Vec<usize>) {
    if a.is_empty() {
        return (Rows::new(), k.one(), vec![]);
    }
    if a.len() == 1 {
        let ai = a.values().next().expect("one row");
        let j = first_column(ai);
        let mut out = Rows::new();
        out.insert(0, ai.clone());
        return (out, ai[&j].clone(), vec![j]);
    }
    let exact = k.is_exact();
    let exquo = |x: &El, y: &El| if exact { k.exquo(x, y) } else { k.quo(x, y) };
    let mut a_rows: Vec<(usize, &Row)> = a.iter().map(|(i, r)| (*i, r)).collect();
    a_rows.sort_by_key(|(i, _)| *i);
    a_rows.sort_by_key(|(_, r)| first_column(r));
    let mut col_to_row_reduced: PyDict<usize, usize> = PyDict::new();
    let mut col_to_row_unreduced: PyDict<usize, usize> = PyDict::new();
    let mut rref_rows: Vec<Row> = Vec::new();
    let mut denom: Option<El> = None;
    let mut divisor: Option<El> = None;
    for (_, row) in a_rows {
        let mut ai = Row::new();
        for (j, e) in row.iter() {
            if !col_to_row_reduced.contains_key(j) {
                ai.insert(*j, e.clone());
            }
        }
        let mut cancel = Row::new();
        for j in Keys::both(&col_to_row_unreduced, &ai).list() {
            let aij = ai.remove(&j).expect("an entry");
            for (l, ajk) in rref_rows[col_to_row_unreduced[&j]].iter() {
                let mut v = k.mul(&aij, ajk);
                if let Some(old) = cancel.get(l) {
                    v = k.add(old, &v);
                    if !is_truthy(k, &v) {
                        cancel.remove(l);
                        continue;
                    }
                }
                cancel.insert(*l, v);
            }
        }
        let (ai_nz, cancel_nz) = (Keys::of(&ai), Keys::of(&cancel));
        let d = match &denom {
            Some(d) if is_truthy(k, d) => d.clone(),
            _ => k.one(),
        };
        for l in cancel_nz.minus(&ai_nz) {
            ai.insert(l, k.neg(&cancel[&l]));
        }
        for l in ai_nz.minus(&cancel_nz) {
            let v = k.mul(&ai[&l], &d);
            ai.insert(l, v);
        }
        for l in cancel_nz.and(&ai_nz) {
            let v = k.sub(&k.mul(&ai[&l], &d), &cancel[&l]);
            if is_truthy(k, &v) {
                ai.insert(l, v);
            } else {
                ai.remove(&l);
            }
        }
        if ai.is_empty() {
            continue;
        }
        let j = first_column(&ai);
        let aij = ai.remove(&j).expect("the pivot");
        let divide = |v: El| match &divisor {
            Some(d) => exquo(&v, d),
            None => v,
        };
        let unreduced: Vec<(usize, usize)> =
            col_to_row_unreduced.iter().map(|(a, b)| (*a, *b)).collect();
        for (pk, r) in unreduced {
            let ak = &mut rref_rows[r];
            let Some(akj) = ak.remove(&j) else {
                for (_, e) in ak.iter_mut() {
                    *e = divide(k.mul(e, &aij));
                }
                continue;
            };
            let (ai_nz, ak_nz) = (Keys::of(&ai), Keys::of(ak));
            for l in ai_nz.minus(&ak_nz) {
                ak.insert(l, divide(k.mul(&k.neg(&akj), &ai[&l])));
            }
            for l in ak_nz.minus(&ai_nz) {
                let v = divide(k.mul(&aij, &ak[&l]));
                ak.insert(l, v);
            }
            for l in ai_nz.and(&ak_nz) {
                let v = k.sub(&k.mul(&aij, &ak[&l]), &k.mul(&akj, &ai[&l]));
                if is_truthy(k, &v) {
                    ak.insert(l, divide(v));
                } else {
                    ak.remove(&l);
                }
            }
            if ak.is_empty() {
                col_to_row_unreduced.remove(&pk);
                col_to_row_reduced.insert(pk, r);
            }
        }
        let i = rref_rows.len();
        if ai.is_empty() {
            col_to_row_reduced.insert(j, i);
        } else {
            col_to_row_unreduced.insert(j, i);
        }
        rref_rows.push(ai);
        if !k.is_one(&aij) {
            denom = Some(match denom {
                None => aij,
                Some(d) => k.mul(&d, &aij),
            });
        }
        if let Some(div) = &divisor {
            // (a divisor is a denominator of before)
            denom = denom.map(|d| exquo(&d, div));
        }
        divisor.clone_from(&denom);
    }
    let denom = denom.unwrap_or_else(|| k.one());
    let mut rows: Vec<(usize, Row)> = Vec::new();
    for (i, row) in rref_rows.into_iter().enumerate() {
        let of = |m: &PyDict<usize, usize>| m.iter().find(|(_, r)| **r == i).map(|(j, _)| *j);
        let j = of(&col_to_row_unreduced).or_else(|| of(&col_to_row_reduced));
        rows.push((j.expect("a pivot"), row));
    }
    rows.sort_by_key(|(j, _)| *j);
    let mut out = Rows::new();
    let mut pivots = Vec::new();
    for (i, (j, mut row)) in rows.into_iter().enumerate() {
        row.insert(j, denom.clone());
        out.insert(i, row);
        pivots.push(j);
    }
    (out, denom, pivots)
}

/// `sdm_nullspace_from_rref(A, one, ncols, pivots, nonzero_cols)`.
pub fn sdm_nullspace_from_rref(
    a: &Rows,
    k: &Dom,
    ncols: usize,
    pivots: &[usize],
    nonzero_cols: &PyDict<usize, PyIntSet>,
) -> (Vec<Row>, Vec<usize>) {
    let nonpivots: Vec<usize> = (0..ncols).filter(|j| !pivots.contains(j)).collect();
    let rows = nonpivots
        .iter()
        .map(|j| {
            let mut row = Row::new();
            row.insert(*j, k.one());
            for i in nonzero_cols.get(j).map(keys::list).unwrap_or_default() {
                row.insert(pivots[i], k.neg(&a[&i][j]));
            }
            row
        })
        .collect();
    (rows, nonpivots)
}

/// `sdm_particular_from_rref(A, ncols, pivots)`.
pub fn sdm_particular_from_rref(a: &Rows, k: &Dom, ncols: usize, pivots: &[usize]) -> Row {
    let mut p = Row::new();
    for (i, j) in pivots.iter().enumerate() {
        if let Some(e) = a[&i].get(&(ncols - 1)) {
            p.insert(*j, k.truediv(e, &a[&i][j]));
        }
    }
    p
}

/// `sdm_berk(M, n, K)`: Berkowitz' characteristic polynomial, `{i: c}` with
/// the leading coefficient at 0.
fn sdm_berk(m: &Rows, n: usize, k: &Dom) -> Row {
    let one = k.one();
    if n == 0 {
        let mut p = Row::new();
        p.insert(0, one);
        return p;
    }
    // (for n == 1 SymPy makes the same dict here and goes on)
    let mut a = k.zero();
    let (mut r, mut c, mut sub) = (Row::new(), Row::new(), Rows::new());
    for (i, mi) in m.iter() {
        for (j, e) in mi.iter() {
            match (*i, *j) {
                (0, 0) => a = e.clone(),
                (0, j) => {
                    r.insert(j - 1, e.clone());
                }
                (i, 0) => {
                    c.insert(i - 1, e.clone());
                }
                (i, j) => put(&mut sub, i - 1, j - 1, e.clone()),
            }
        }
    }
    let rc = sdm_dotvec(&r, &c, k);
    let mut anc = c;
    let mut tvals = vec![one, k.neg(&a), k.neg(&rc)];
    for _ in 3..=n {
        anc = sdm_matvecmul(&sub, &anc, k);
        if anc.is_empty() {
            break;
        }
        tvals.push(k.neg(&sdm_dotvec(&r, &anc, k)));
    }
    while tvals.last().is_some_and(|t| !is_truthy(k, t)) {
        tvals.pop();
    }
    let q = sdm_berk(&sub, n - 1, k);
    tvals.reverse();
    let (lo, hi) = (
        *q.keys().min().expect("a leading coefficient"),
        *q.keys().max().expect("a leading coefficient"),
    );
    let mut tq = Row::new();
    for i in lo..(hi + tvals.len()).min(n + 1) {
        // Ti = dict(enumerate(Tvals, i - len(Tvals) + 1)); no entry of q
        // stands at a negative number, but the order of the products counts
        let mut ti: Vec<(i64, &El)> = Vec::new();
        for (at, t) in tvals.iter().enumerate() {
            ti.push((i as i64 - tvals.len() as i64 + 1 + at as i64, t));
        }
        let has = |j: i64| usize::try_from(j).ok().and_then(|j| q.get(&j));
        let at = |j: usize| ti.iter().find(|(l, _)| *l == j as i64).map(|(_, t)| *t);
        let shared: Vec<usize> = if q.len() > ti.len() {
            ti.iter()
                .filter(|(j, _)| has(*j).is_some())
                .map(|(j, _)| *j as usize)
                .collect()
        } else {
            q.keys().copied().filter(|j| at(*j).is_some()).collect()
        };
        let items = Keys::new(shared.into_iter())
            .list()
            .into_iter()
            .map(|j| k.mul(at(j).expect("shared"), &q[&j]))
            .collect();
        let v = super::sum(k, items);
        if is_truthy(k, &v) {
            tq.insert(i, v);
        }
    }
    tq
}

/// `EXRAW`'s elements as expressions.
pub(super) fn exraw_sum(items: &[El]) -> El {
    ex_el(&crate::add::add(items.iter().map(ex).collect()))
}
