//! `sympy/polys/matrices/sdm.py`: sparse matrices over a domain, a dict of
//! the rows that are not zero.
//!
//! The rows and columns keep the order Python's dicts have. Where SymPy walks
//! a set of indices, this goes in ascending order, which is Python's for
//! sets of small ints. (Two such dicts are equal in any order.)

use std::collections::{BTreeMap, BTreeSet};

use rsympy_num::{Int, Rational};
use rsympy_poly::matrices::{Entries, sparse_rref_den};
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Data;
use crate::polys::domains::{Sym, truthy, wrap};
use crate::py::PyDict;

use super::ddm::{Ddm, Rows};
use super::{Shape, elements_differ, shape_text, tolerated};

pub type Row = PyDict<usize, El>;
/// `{i: {j: element}}`.
pub type Map = PyDict<usize, Row>;

/// `SDM`.
#[derive(Clone, Debug)]
pub struct Sdm {
    pub map: Map,
    pub shape: Shape,
    pub domain: Dom,
}

impl PartialEq for Sdm {
    /// `dict.__eq__`: neither the shape nor the domain counts.
    fn eq(&self, other: &Sdm) -> bool {
        self.map == other.map
    }
}

fn sorted_keys<T>(m: &PyDict<usize, T>) -> Vec<usize> {
    let mut v: Vec<usize> = m.keys().copied().collect();
    v.sort_unstable();
    v
}

/// `set(a) & set(b)`.
fn common<A, B>(a: &PyDict<usize, A>, b: &PyDict<usize, B>) -> Vec<usize> {
    let mut v = sorted_keys(a);
    v.retain(|k| b.contains_key(k));
    v
}

/// `set(a) - set(b)`.
fn minus<A, B>(a: &PyDict<usize, A>, b: &PyDict<usize, B>) -> Vec<usize> {
    let mut v = sorted_keys(a);
    v.retain(|k| !b.contains_key(k));
    v
}

fn insert_nonzero(k: &Dom, row: &mut Row, j: usize, e: El) {
    if truthy(k, &e) {
        row.insert(j, e);
    }
}

fn insert_row(m: &mut Map, i: usize, row: Row) {
    if !row.is_empty() {
        m.insert(i, row);
    }
}

/// `min(row)`.
fn first(row: &Row) -> usize {
    match row.keys().min() {
        Some(j) => *j,
        None => raise(ErrorKind::ValueError, "min() iterable argument is empty"),
    }
}

/// `dict(enumerate(rows))`.
fn enumerate(rows: Vec<Row>) -> Map {
    rows.into_iter().enumerate().collect()
}

impl Sdm {
    /// `SDM(elemsdict, shape, domain)`.
    pub fn new(map: Map, shape: Shape, domain: &Dom) -> Sdm {
        if map.keys().any(|i| *i >= shape.0) {
            raise(ErrorKind::DMBadInputError, "Row out of range");
        }
        if map.values().any(|r| r.keys().any(|j| *j >= shape.1)) {
            raise(ErrorKind::DMBadInputError, "Column out of range");
        }
        Sdm {
            map,
            shape,
            domain: domain.clone(),
        }
    }

    fn with(&self, map: Map) -> Sdm {
        Sdm::new(map, self.shape, &self.domain)
    }

    pub fn from_list(rows: &[Vec<El>], shape: Shape, domain: &Dom) -> Sdm {
        if rows.len() != shape.0 || rows.iter().any(|r| r.len() != shape.1) {
            raise(ErrorKind::DMBadInputError, "Inconsistent row-list/shape");
        }
        let mut map = Map::new();
        for (i, r) in rows.iter().enumerate() {
            let row = r
                .iter()
                .enumerate()
                .filter(|(_, e)| truthy(domain, e))
                .map(|(j, e)| (j, e.clone()))
                .collect();
            insert_row(&mut map, i, row);
        }
        Sdm::new(map, shape, domain)
    }

    pub fn to_list(&self) -> Rows {
        let mut rows = vec![vec![self.domain.zero(); self.shape.1]; self.shape.0];
        for (i, row) in self.map.iter() {
            for (j, e) in row.iter() {
                rows[*i][*j] = e.clone();
            }
        }
        rows
    }

    pub fn from_list_flat(elements: &[El], shape: Shape, domain: &Dom) -> Sdm {
        if elements.len() != shape.0 * shape.1 {
            raise(ErrorKind::DMBadInputError, "Inconsistent flat-list shape");
        }
        let n = shape.1.max(1);
        let items = elements.iter().enumerate();
        Sdm::from_dok(
            items.map(|(at, e)| ((at / n, at % n), e.clone())),
            shape,
            domain,
        )
    }

    /// `from_dok`, and with its items `from_dod`.
    pub fn from_dok(
        dok: impl IntoIterator<Item = ((usize, usize), El)>,
        shape: Shape,
        domain: &Dom,
    ) -> Sdm {
        let mut map = Map::new();
        for ((i, j), e) in dok {
            if !truthy(domain, &e) {
                continue;
            }
            match map.get_mut(&i) {
                Some(row) => {
                    row.insert(j, e);
                }
                None => {
                    map.insert(i, [(j, e)].into_iter().collect());
                }
            }
        }
        Sdm::new(map, shape, domain)
    }

    /// `iter_items`.
    pub fn items(&self) -> Vec<((usize, usize), El)> {
        let row = |(i, r): (&usize, &Row)| {
            let i = *i;
            r.iter()
                .map(move |(j, e)| ((i, *j), e.clone()))
                .collect::<Vec<_>>()
        };
        self.map.iter().flat_map(row).collect()
    }

    pub fn to_ddm(&self) -> Ddm {
        Ddm::new(self.to_list(), self.shape, &self.domain)
    }

    pub fn zeros(shape: Shape, domain: &Dom) -> Sdm {
        Sdm::new(Map::new(), shape, domain)
    }

    pub fn ones(shape: Shape, domain: &Dom) -> Sdm {
        let row: Row = (0..shape.1).map(|j| (j, domain.one())).collect();
        Sdm::new(
            (0..shape.0).map(|i| (i, row.clone())).collect(),
            shape,
            domain,
        )
    }

    pub fn eye(shape: Shape, domain: &Dom) -> Sdm {
        let n = shape.0.min(shape.1);
        Sdm::diag(&vec![domain.one(); n], domain, Some(shape))
    }

    pub fn diag(diagonal: &[El], domain: &Dom, shape: Option<Shape>) -> Sdm {
        let shape = shape.unwrap_or((diagonal.len(), diagonal.len()));
        let map = diagonal
            .iter()
            .enumerate()
            .filter(|(_, e)| truthy(domain, e))
            .map(|(i, e)| (i, [(i, e.clone())].into_iter().collect()))
            .collect();
        Sdm::new(map, shape, domain)
    }

    pub fn get(&self, i: usize, j: usize) -> El {
        let e = self.map.get(&i).and_then(|r| r.get(&j));
        e.cloned().unwrap_or_else(|| self.domain.zero())
    }

    pub fn set(&mut self, i: usize, j: usize, value: El) {
        if truthy(&self.domain, &value) {
            match self.map.get_mut(&i) {
                Some(row) => {
                    row.insert(j, value);
                }
                None => {
                    self.map.insert(i, [(j, value)].into_iter().collect());
                }
            }
        } else if let Some(row) = self.map.get_mut(&i)
            && row.remove(&j).is_some()
            && row.is_empty()
        {
            self.map.remove(&i);
        }
    }

    /// `extract_slice`: the rows and columns at these places, each at most
    /// once.
    pub fn extract_slice(&self, rows: &[usize], cols: &[usize]) -> Sdm {
        let place = |v: &[usize]| -> BTreeMap<usize, usize> {
            v.iter().enumerate().map(|(n, i)| (*i, n)).collect()
        };
        let (ri, ci) = (place(rows), place(cols));
        let mut map = Map::new();
        for (i, row) in self.map.iter() {
            if let Some(i) = ri.get(i) {
                let row = row
                    .iter()
                    .filter_map(|(j, e)| Some((*ci.get(j)?, e.clone())))
                    .collect();
                insert_row(&mut map, *i, row);
            }
        }
        Sdm::new(map, (rows.len(), cols.len()), &self.domain)
    }

    /// `extract(rows, cols)`: a negative index counts from the end.
    pub fn extract(&self, rows: &[i64], cols: &[i64]) -> Sdm {
        let shape = (rows.len(), cols.len());
        if self.map.is_empty() || rows.is_empty() || cols.is_empty() {
            return Sdm::zeros(shape, &self.domain);
        }
        let place = |v: &[i64], n: usize, what: &str| {
            let mut m: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
            for (new, old) in v.iter().enumerate() {
                let old = super::place(*old, n).unwrap_or_else(|| {
                    raise(ErrorKind::IndexError, format!("{what} index out of range"))
                });
                m.entry(old).or_default().push(new);
            }
            m
        };
        let rowmap = place(rows, self.shape.0, "Row");
        let colmap = place(cols, self.shape.1, "Column");
        let mut map = Map::new();
        for (i1, i2s) in &rowmap {
            let Some(row1) = self.map.get(i1) else {
                continue;
            };
            let mut row2 = Row::new();
            for (j1, j2s) in &colmap {
                if let Some(e) = row1.get(j1) {
                    row2.extend(j2s.iter().map(|j2| (*j2, e.clone())));
                }
            }
            for i2 in i2s {
                insert_row(&mut map, *i2, row2.clone());
            }
        }
        Sdm::new(map, shape, &self.domain)
    }

    pub fn transpose(&self) -> Sdm {
        let mut map = Map::new();
        for (i, row) in self.map.iter() {
            for (j, e) in row.iter() {
                match map.get_mut(j) {
                    Some(r) => {
                        r.insert(*i, e.clone());
                    }
                    None => {
                        map.insert(*j, [(*i, e.clone())].into_iter().collect());
                    }
                }
            }
        }
        Sdm::new(map, (self.shape.1, self.shape.0), &self.domain)
    }

    /// `unop_dict`: `f` of every element that is there, in the domain `k`.
    pub(super) fn map(&self, k: &Dom, f: impl Fn(&El) -> El) -> Map {
        let mut out = Map::new();
        for (i, row) in self.map.iter() {
            let mut new = Row::new();
            for (j, e) in row.iter() {
                insert_nonzero(k, &mut new, *j, f(e));
            }
            insert_row(&mut out, *i, new);
        }
        out
    }

    pub fn convert_to(&self, k: &Dom) -> Sdm {
        if *k == self.domain {
            return self.clone();
        }
        Sdm::new(
            self.map(k, |e| k.convert_from(e, &self.domain)),
            self.shape,
            k,
        )
    }

    pub fn neg(&self) -> Sdm {
        self.with(self.map(&self.domain, |e| self.domain.neg(e)))
    }

    pub fn mul(&self, b: &El) -> Sdm {
        self.with(self.map(&self.domain, |e| self.domain.mul(e, b)))
    }

    pub fn rmul(&self, b: &El) -> Sdm {
        self.with(self.map(&self.domain, |e| self.domain.mul(b, e)))
    }

    /// `binop_dict(A, B, fab, fa, fb)`.
    fn combine(
        &self,
        other: &Sdm,
        fab: impl Fn(&El, &El) -> El,
        fa: impl Fn(&El) -> El,
        fb: impl Fn(&El) -> El,
    ) -> Sdm {
        if self.domain != other.domain {
            not_ported("SDMs over two domains in one operation");
        }
        let (a, b) = (&self.map, &other.map);
        let mut out = Map::new();
        for i in common(a, b) {
            let (ai, bi) = (&a[&i], &b[&i]);
            let mut row = Row::new();
            for j in common(ai, bi) {
                insert_nonzero(&self.domain, &mut row, j, fab(&ai[&j], &bi[&j]));
            }
            for j in minus(ai, bi) {
                insert_nonzero(&self.domain, &mut row, j, fa(&ai[&j]));
            }
            for j in minus(bi, ai) {
                insert_nonzero(&self.domain, &mut row, j, fb(&bi[&j]));
            }
            insert_row(&mut out, i, row);
        }
        let mut alone = |keys: Vec<usize>, m: &Map, f: &dyn Fn(&El) -> El| {
            for i in keys {
                let mut row = Row::new();
                for (j, e) in m[&i].iter() {
                    insert_nonzero(&self.domain, &mut row, *j, f(e));
                }
                insert_row(&mut out, i, row);
            }
        };
        alone(minus(a, b), a, &fa);
        alone(minus(b, a), b, &fb);
        self.with(out)
    }

    pub fn add(&self, b: &Sdm) -> Sdm {
        self.combine(b, |x, y| self.domain.add(x, y), El::clone, El::clone)
    }

    pub fn sub(&self, b: &Sdm) -> Sdm {
        let k = &self.domain;
        self.combine(b, |x, y| k.sub(x, y), El::clone, |y| k.neg(y))
    }

    /// `A + B` and `A - B`.
    pub fn check_same_shape(&self, op: &str, b: &Sdm) {
        if self.shape != b.shape {
            raise(
                ErrorKind::DMShapeError,
                format!(
                    "Matrix size mismatch: {} {op} {}",
                    shape_text(self.shape),
                    shape_text(b.shape)
                ),
            );
        }
    }

    pub fn mul_elementwise(&self, b: &Sdm) -> Sdm {
        if self.domain != b.domain {
            raise(ErrorKind::DMDomainError, "");
        }
        if self.shape != b.shape {
            raise(ErrorKind::DMShapeError, "");
        }
        let k = &self.domain;
        self.combine(b, |x, y| k.mul(x, y), |_| k.zero(), |_| k.zero())
    }

    pub fn matmul(&self, b: &Sdm) -> Sdm {
        if self.domain != b.domain {
            raise(ErrorKind::DMDomainError, "");
        }
        if self.shape.1 != b.shape.0 {
            raise(ErrorKind::DMShapeError, "");
        }
        let (m, o) = (self.shape.0, b.shape.1);
        let k = &self.domain;
        let map = if k.is_exraw() {
            matmul_exraw(&self.map, &b.map, k, m, o)
        } else {
            matmul(&self.map, &b.map, k)
        };
        Sdm::new(map, (m, o), k)
    }

    pub fn nnz(&self) -> usize {
        self.map.values().map(PyDict::len).sum()
    }

    /// `scc()`: the strongly connected components.
    pub fn scc(&self) -> Vec<Vec<usize>> {
        let (rows, cols) = self.shape;
        if rows != cols {
            raise(ErrorKind::AssertionError, "");
        }
        let edges: Vec<Vec<usize>> = (0..rows)
            .map(|v| {
                self.map
                    .get(&v)
                    .map_or(vec![], |r| r.keys().copied().collect())
            })
            .collect();
        crate::parsing::utilities::iterables::strongly_connected(&edges)
    }

    pub fn rref(&self) -> (Sdm, Vec<usize>) {
        let (b, pivots, _) = irref(&self.map, &self.domain);
        (self.with(b), pivots)
    }

    pub fn rref_den(&self) -> (Sdm, El, Vec<usize>) {
        let (b, den, pivots) = rref_den(&self.map, &self.domain);
        (self.with(b), den, pivots)
    }

    pub fn nullspace(&self) -> (Sdm, Vec<usize>) {
        let n = self.shape.1;
        let k = &self.domain;
        let (b, pivots, nzcols) = irref(&self.map, k);
        let (rows, nonpivots) = nullspace_from_rref(&b, k, n, &pivots, &nzcols);
        let shape = (rows.len(), n);
        (Sdm::new(enumerate(rows), shape, k), nonpivots)
    }

    pub fn nullspace_from_rref(&self, pivots: Option<&[usize]>) -> (Sdm, Vec<usize>) {
        let n = self.shape.1;
        let k = &self.domain;
        let mut found: Vec<usize>;
        let pivots = match pivots {
            Some(p) => p,
            None => {
                found = self.map.values().map(first).collect();
                found.sort_unstable();
                &found
            }
        };
        if pivots.is_empty() {
            return (Sdm::eye((n, n), k), (0..n).collect());
        }
        if pivots.len() == n {
            return (Sdm::zeros((0, n), k), vec![]);
        }
        let pivot = match self.map.get(&0).and_then(|r| r.get(&pivots[0])) {
            Some(p) => p.clone(),
            None => raise(ErrorKind::KeyError, "0"),
        };
        if k.is_zero(&pivot) {
            raise(ErrorKind::AssertionError, "");
        }
        let mut columns: BTreeMap<usize, Vec<(usize, &El)>> = BTreeMap::new();
        for (i, row) in self.map.iter() {
            for (j, e) in row.iter() {
                columns.entry(*j).or_default().push((*i, e));
            }
        }
        let mut basis = vec![];
        let mut nonpivots = vec![];
        for j in (0..n).filter(|j| !pivots.contains(j)) {
            nonpivots.push(j);
            let mut vec: Row = [(j, pivot.clone())].into_iter().collect();
            for (ip, e) in columns.get(&j).into_iter().flatten() {
                vec.insert(pivots[*ip], k.neg(e));
            }
            basis.push(vec);
        }
        let shape = (basis.len(), n);
        (Sdm::new(enumerate(basis), shape, k), nonpivots)
    }

    pub fn particular(&self) -> Sdm {
        let n = self.shape.1;
        let (b, pivots, _) = irref(&self.map, &self.domain);
        let p = particular_from_rref(&b, &self.domain, n, &pivots);
        let mut map = Map::new();
        insert_row(&mut map, 0, p);
        let Some(cols) = n.checked_sub(1) else {
            not_ported("SDM.particular of a matrix without columns");
        };
        Sdm::new(map, (1, cols), &self.domain)
    }

    pub fn hstack(&self, others: &[&Sdm]) -> Sdm {
        let mut out = self.clone();
        for b in others {
            if b.shape.0 != out.shape.0 || b.domain != out.domain {
                raise(ErrorKind::AssertionError, "");
            }
            let cols = out.shape.1;
            for (i, row) in b.map.iter() {
                let more = row.iter().map(|(j, e)| (j + cols, e.clone()));
                match out.map.get_mut(i) {
                    Some(r) => r.extend(more),
                    None => {
                        out.map.insert(*i, more.collect());
                    }
                }
            }
            out.shape.1 += b.shape.1;
        }
        out
    }

    pub fn vstack(&self, others: &[&Sdm]) -> Sdm {
        let mut out = self.clone();
        for b in others {
            if b.shape.1 != out.shape.1 || b.domain != out.domain {
                raise(ErrorKind::AssertionError, "");
            }
            let rows = out.shape.0;
            out.map
                .extend(b.map.iter().map(|(i, r)| (i + rows, r.clone())));
            out.shape.0 += b.shape.0;
        }
        out
    }

    pub fn charpoly(&self) -> Vec<El> {
        if self.shape.0 == self.shape.1
            && self.domain.is_zz()
            && let Some(f) = rsympy_poly::matrices::charpoly(&self.to_list(), &self.domain)
        {
            return f;
        }
        if self.shape.0 == self.shape.1
            && matches!(self.domain, Dom::Poly(_))
            && let Some(f) = crate::matrices::detpoly::charpoly(&self.to_list())
        {
            return f;
        }
        let n = self.shape.0;
        let mut out = vec![self.domain.zero(); n + 1];
        for (i, e) in berk(&self.map, n, &self.domain).iter() {
            out[*i] = e.clone();
        }
        out
    }

    fn all_places(&self, at: impl Fn(usize, usize) -> bool) -> bool {
        self.map
            .iter()
            .all(|(i, row)| row.keys().all(|j| at(*i, *j)))
    }

    pub fn is_upper(&self) -> bool {
        self.all_places(|i, j| i <= j)
    }

    pub fn is_lower(&self) -> bool {
        self.all_places(|i, j| i >= j)
    }

    pub fn is_diagonal(&self) -> bool {
        self.all_places(|i, j| i == j)
    }

    /// `diagonal()`, which leaves out the rows that are zero.
    pub fn diagonal(&self) -> Vec<El> {
        self.map
            .iter()
            .filter(|(i, _)| **i < self.shape.1)
            .map(|(i, r)| r.get(i).cloned().unwrap_or_else(|| self.domain.zero()))
            .collect()
    }
}

/// `sdm_dotvec(A, B, K)`.
fn dotvec(a: &Row, b: &Row, k: &Dom) -> El {
    let items: Vec<El> = common(a, b).iter().map(|j| k.mul(&a[j], &b[j])).collect();
    k.sum(&items)
}

/// A matrix over ZZ or QQ without zeros, as `ints / den`, to multiply by
/// without a dict for each row.
struct FullRows {
    ints: Vec<Vec<Int>>,
    den: Int,
    over_qq: bool,
}

impl FullRows {
    /// `None` if there is a zero, or if the common denominator is so large
    /// that fractions are better.
    fn of(m: &Map, k: &Dom) -> Option<FullRows> {
        if !matches!(k, Dom::ZZ | Dom::QQ) || m.len() < 3 {
            return None;
        }
        let cols = m.values().next()?.len();
        let mut rows = vec![None; m.len()];
        let mut den = Int::ONE;
        for (i, row) in m.iter() {
            let in_order = row.keys().enumerate().all(|(n, j)| n == *j);
            if row.len() != cols || !in_order {
                return None;
            }
            den = common_den(row.values(), den)?;
            *rows.get_mut(*i)? = Some(row);
        }
        let ints = rows
            .into_iter()
            .map(|row| row?.values().map(|e| times_den(e, &den)).collect())
            .collect::<Option<_>>()?;
        Some(FullRows {
            ints,
            den,
            over_qq: matches!(k, Dom::QQ),
        })
    }

    /// The row times this matrix. `None` where a sum is zero on the way: then
    /// the dict that SymPy makes loses a column and may take it again, behind
    /// the others.
    fn times_row(&self, a: &Row) -> Option<Row> {
        let den = common_den(a.values(), Int::ONE)?;
        let mut sums: Vec<Int> = Vec::new();
        for r in sorted_keys(a) {
            let (x, b) = (times_den(&a[&r], &den)?, self.ints.get(r)?);
            if sums.is_empty() {
                sums = b.iter().map(|y| &x * y).collect();
                continue;
            }
            for (sum, y) in sums.iter_mut().zip(b) {
                sum.add_in_place(&(&x * y));
                if sum.is_zero() {
                    return None;
                }
            }
        }
        if sums.is_empty() {
            return None;
        }
        let den = &den * &self.den;
        let element = |n| match self.over_qq {
            true => El::Rat(Rational::new(n, den.clone()).expect("a denominator")),
            false => El::Int(n),
        };
        Some(sums.into_iter().map(element).enumerate().collect())
    }
}

/// The least common multiple of `den` and the denominators of the elements,
/// if none is zero and it stays small.
fn common_den<'a>(elements: impl Iterator<Item = &'a El>, mut den: Int) -> Option<Int> {
    for e in elements {
        match e {
            El::Int(n) if !n.is_zero() => {}
            El::Rat(q) if !q.is_zero() => {
                if !q.denom().is_one() && den != *q.denom() {
                    den = den.lcm(q.denom());
                    if den.bit_length() > 512 {
                        return None;
                    }
                }
            }
            _ => return None,
        }
    }
    Some(den)
}

/// `e * den`, an integer.
fn times_den(e: &El, den: &Int) -> Option<Int> {
    match e {
        El::Int(n) => Some(n.clone()),
        El::Rat(q) if q.denom() == den => Some(q.numer().clone()),
        El::Rat(q) => Some(q.numer() * &den.div_exact(q.denom())),
        _ => None,
    }
}

/// The rows of a matrix over ZZ or QQ as `words / den`.
struct WordRows {
    rows: Vec<(usize, Vec<(usize, i64)>)>,
    den: Int,
    /// No word has more bits.
    bits: u32,
    cols: usize,
}

impl WordRows {
    fn of(m: &Map) -> Option<WordRows> {
        let mut den = Int::ONE;
        for row in m.values() {
            den = common_den(row.values(), den)?;
            den.as_i64()?;
        }
        let (mut most, mut cols) = (0, 0);
        let mut rows = Vec::with_capacity(m.len());
        for (i, row) in m.iter() {
            let mut words = Vec::with_capacity(row.len());
            for (j, e) in row.iter() {
                let word = match e {
                    El::Int(n) => n.as_i64()?,
                    _ => times_den(e, &den)?.as_i64()?,
                };
                most |= word.unsigned_abs();
                cols = cols.max(j + 1);
                words.push((*j, word));
            }
            rows.push((*i, words));
        }
        Some(WordRows {
            rows,
            den,
            bits: u64::BITS - most.leading_zeros(),
            cols,
        })
    }
}

/// [`matmul`] over ZZ or QQ with sums that fit machine words.
fn matmul_words(a: &Map, b: &Map, k: &Dom) -> Option<Map> {
    if !matches!(k, Dom::ZZ | Dom::QQ) || a.len() < 3 || b.len() < 3 {
        return None;
    }
    let (a, b) = (WordRows::of(a)?, WordRows::of(b)?);
    let bits = a.bits + b.bits + usize::BITS - b.rows.len().leading_zeros();
    if bits < 63 {
        Some(words_product::<i64>(a, &b, k))
    } else if bits < 127 {
        Some(words_product::<i128>(a, &b, k))
    } else {
        None
    }
}

fn words_product<T>(mut a: WordRows, b: &WordRows, k: &Dom) -> Map
where
    T: Copy + Default + PartialEq + From<i64> + std::ops::Mul<Output = T> + std::ops::AddAssign,
    Int: From<T>,
{
    let den = &a.den * &b.den;
    let element = |n: T| match k {
        Dom::ZZ => El::Int(Int::from(n)),
        _ if den.is_one() => El::Rat(Rational::from_int(Int::from(n))),
        _ => El::Rat(Rational::new(Int::from(n), den.clone()).expect("a denominator")),
    };
    let mut place = vec![None; b.rows.iter().map(|r| r.0 + 1).max().unwrap_or(0)];
    for (i, row) in &b.rows {
        place[*i] = Some(&row[..]);
    }
    let zero = T::default();
    let mut sums = vec![zero; b.cols];
    // when a column came into the dict of the row, which loses it where its
    // sum is 0: a later one puts it behind the others
    let mut since = vec![0_usize; b.cols];
    let mut order: Vec<usize> = Vec::with_capacity(b.cols);
    let mut out = Map::with_capacity(a.rows.len());
    for (i, ai) in &mut a.rows {
        rsympy_num::limit::check();
        ai.sort_unstable_by_key(|t| t.0);
        for &(r, x) in &*ai {
            let Some(Some(row)) = place.get(r) else {
                continue;
            };
            let x = T::from(x);
            for &(j, y) in *row {
                let sum = &mut sums[j];
                if *sum == zero {
                    since[j] = order.len();
                    order.push(j);
                }
                *sum += x * T::from(y);
            }
        }
        let mut ci = Row::with_capacity(order.len().min(b.cols));
        for (at, j) in order.drain(..).enumerate() {
            if since[j] == at && sums[j] != zero {
                ci.insert(j, element(sums[j]));
                sums[j] = zero;
            }
        }
        insert_row(&mut out, *i, ci);
    }
    out
}

/// `sdm_matmul`, for a domain whose zero times anything is zero.
fn matmul(a: &Map, b: &Map, k: &Dom) -> Map {
    if let Some(out) = matmul_words(a, b, k) {
        return out;
    }
    let full = FullRows::of(b, k);
    let mut out = Map::new();
    for (i, ai) in a.iter() {
        if let Some(ci) = full.as_ref().and_then(|b| b.times_row(ai)) {
            out.insert(*i, ci);
            continue;
        }
        let mut ci = Row::new();
        for r in common(ai, b) {
            for (j, brj) in b[&r].iter() {
                let p = k.mul(&ai[&r], brj);
                match ci.get_mut(j) {
                    Some(c) => {
                        *c = k.add(c, &p);
                        if !truthy(k, c) {
                            ci.remove(j);
                        }
                    }
                    None => insert_nonzero(k, &mut ci, *j, p),
                }
            }
        }
        insert_row(&mut out, *i, ci);
    }
    out
}

/// The number of an entry whose sums and products the processor calculates as
/// `Float`s of 15 digits do, and whether it is a `Float`. `None` for others,
/// and where a result could leave the range of the processor's numbers.
fn double(e: &El) -> Option<(f64, bool)> {
    let El::Ex(o) = e else {
        return None;
    };
    let e = &o.0.as_any().downcast_ref::<Sym>()?.0;
    let (x, is_float) = match e.data() {
        Data::Float(f) if f.1 == 53 && f.0.bc <= 53 => (rsympy_mpf::pynum::to_f64(&f.0), true),
        Data::Int(n) => {
            let n = n.as_i64().filter(|n| n.unsigned_abs() < 1 << 53)?;
            (n as f64, false)
        }
        _ => return None,
    };
    // (2**400; a sum of products is a multiple of 2**-904 then)
    let fits = x == 0.0 || (1e-120..1e120).contains(&x.abs());
    fits.then_some((x, is_float))
}

/// A row: the columns, the numbers, and which are `Float`s.
type Doubles = Vec<(usize, f64, bool)>;

/// The rows of a matrix of [`double`]s, and whether all are `Float`s.
fn doubles(a: &Map) -> Option<(Vec<Doubles>, bool)> {
    let mut all = true;
    let mut rows = vec![];
    for row in a.values() {
        let mut out = Vec::with_capacity(row.len());
        for (j, e) in row.iter() {
            let (x, is_float) = double(e)?;
            all &= is_float;
            out.push((*j, x, is_float));
        }
        rows.push(out);
    }
    Some((rows, all))
}

/// [`matmul_exraw`] of `Float`s with `Float`s or integers, calculated by the
/// processor. (Numbers of 53 bits are rounded to the nearest one, and to the
/// even one of two, in both.)
fn matmul_doubles(a: &Map, b: &Map, o: usize) -> Option<Map> {
    let ((a_rows, a_floats), (b_rows, b_floats)) = (doubles(a)?, doubles(b)?);
    // products of integers are Integers, and so are their sums
    let mixed = !a_floats && !b_floats;
    let is_exact = |x: f64| x.abs() < 9e15;
    let place: PyDict<usize, usize> = b.keys().copied().zip(0..).collect();
    let mut out = Map::new();
    for ((i, ai), mut entries) in a.iter().zip(a_rows) {
        rsympy_num::limit::check();
        entries.retain(|e| b.contains_key(&e.0));
        entries.sort_unstable_by_key(|e| e.0);
        let mut sums = vec![0.0; o];
        // the columns in the order in which they get something
        let mut order = Vec::with_capacity(o);
        let mut seen = vec![false; o];
        let mut is_float = vec![!mixed; o];
        for (r, x, x_float) in entries {
            debug_assert!(ai.contains_key(&r));
            for (j, y, y_float) in &b_rows[*place.get(&r)?] {
                let product = x * y;
                if mixed && product != 0.0 {
                    let float = x_float || *y_float;
                    // (a sum of Floats that is 0 is the Integer)
                    is_float[*j] = float || is_float[*j] && sums[*j] != 0.0;
                    if !float && !is_exact(product) {
                        return None;
                    }
                }
                sums[*j] += product;
                if !is_float[*j] && !is_exact(sums[*j]) {
                    return None;
                }
                if !std::mem::replace(&mut seen[*j], true) {
                    order.push(*j);
                }
            }
        }
        let mut ci = Row::new();
        for j in order {
            if sums[j] != 0.0 && !is_float[j] {
                ci.insert(j, El::Ex(wrap(&crate::expr::Expr::integer(sums[j] as i64))));
            } else if sums[j] != 0.0 {
                let m = rsympy_mpf::from_float(sums[j], 53, rsympy_mpf::Rnd::Nearest);
                ci.insert(j, El::Ex(wrap(&crate::numbers::float_new(m, 53, true))));
            }
        }
        insert_row(&mut out, *i, ci);
    }
    Some(out)
}

/// `sdm_matmul_exraw`: `0*oo` is `nan`.
fn matmul_exraw(a: &Map, b: &Map, k: &Dom, m: usize, o: usize) -> Map {
    if let Some(product) = matmul_doubles(a, b, o) {
        return product;
    }
    matmul_one_by_one(a, b, k, m, o)
}

fn matmul_one_by_one(a: &Map, b: &Map, k: &Dom, m: usize, o: usize) -> Map {
    let zero = k.zero();
    let mut out = Map::new();
    for (i, ai) in a.iter() {
        let mut lists: PyDict<usize, Vec<El>> = PyDict::new();
        let mut push = |j: usize, e: El| match lists.get_mut(&j) {
            Some(l) => l.push(e),
            None => {
                lists.insert(j, vec![e]);
            }
        };
        for r in common(ai, b) {
            let (air, br) = (&ai[&r], &b[&r]);
            if k.mul(&zero, air) == zero {
                for (j, brj) in br.iter() {
                    push(*j, k.mul(air, brj));
                }
            } else {
                for j in 0..o {
                    push(j, k.mul(air, br.get(&j).unwrap_or(&zero)));
                }
            }
        }
        for r in minus(ai, b) {
            let z = k.mul(&zero, &ai[&r]);
            if z != zero {
                for j in 0..o {
                    push(j, z.clone());
                }
            }
        }
        let mut ci = Row::new();
        for (j, l) in lists.iter() {
            insert_nonzero(k, &mut ci, *j, k.sum(l));
        }
        insert_row(&mut out, *i, ci);
    }
    for (r, br) in b.iter() {
        for (j, brj) in br.iter() {
            if k.mul(&zero, brj) == zero {
                continue;
            }
            for i in 0..m {
                let air = a.get(&i).and_then(|row| row.get(r)).unwrap_or(&zero);
                if *air != zero {
                    continue;
                }
                let mut ci = out.get(&i).cloned().unwrap_or_default();
                let old = ci.get(j).cloned().unwrap_or_else(|| zero.clone());
                let new = k.add(&old, &k.mul(air, brj));
                if new != zero {
                    ci.insert(*j, new);
                } else {
                    ci.remove(j);
                }
                if ci.is_empty() {
                    out.remove(&i);
                } else {
                    out.insert(i, ci);
                }
            }
        }
    }
    out
}

/// `{column: rows}` of the elements outside the pivot columns.
pub type Columns = PyDict<usize, BTreeSet<usize>>;

fn column(m: &mut Columns, j: usize) -> &mut BTreeSet<usize> {
    if !m.contains_key(&j) {
        m.insert(j, BTreeSet::new());
    }
    m.get_mut(&j).expect("just added")
}

/// `row -= row[j]*by`, where `by[j]` is 1, without the entries that are then
/// 0. Tells of each entry that is new (`true`) or gone, but for that at `j`.
fn cancel_column(row: &mut Row, by: &Row, j: usize, k: &Dom, mut told: impl FnMut(usize, bool)) {
    let factor = row[&j].clone();
    let new = minus(by, row);
    let mut gone = vec![];
    for (l, y) in by.iter().filter(|(l, _)| **l != j) {
        if let Some(x) = row.get_mut(l) {
            *x = k.sub(x, &k.mul(&factor, y));
            if !truthy(k, x) {
                gone.push(*l);
            }
        }
    }
    let factor = k.neg(&factor);
    for l in new {
        row.insert(l, k.mul(&factor, &by[&l]));
        told(l, true);
    }
    row.remove(&j);
    for l in gone {
        row.remove(&l);
        told(l, false);
    }
}

/// `sdm_irref(A)`: the reduced row echelon form, the pivots, and the rows of
/// the nonzero elements of the other columns.
pub fn irref(a: &Map, k: &Dom) -> (Map, Vec<usize>, Columns) {
    let mut todo: Vec<Row> = a.values().cloned().collect();
    todo.sort_by_key(first);
    let mut pivot_rows: BTreeMap<usize, Row> = BTreeMap::new();
    let mut reduced: BTreeSet<usize> = BTreeSet::new();
    let mut nonreduced: BTreeSet<usize> = BTreeSet::new();
    let mut columns = Columns::new();
    while let Some(ai) = todo.pop() {
        rsympy_num::limit::tick();
        let mut ai: Row = ai
            .iter()
            .filter(|(j, _)| !reduced.contains(j))
            .map(|(j, e)| (*j, e.clone()))
            .collect();
        let cancel: Vec<usize> = nonreduced
            .iter()
            .copied()
            .filter(|j| ai.contains_key(j))
            .collect();
        for j in cancel {
            cancel_column(&mut ai, &pivot_rows[&j], j, k, |_, _| {});
        }
        if ai.is_empty() {
            continue;
        }
        let j = first(&ai);
        let inv = k.pow(&ai[&j], -1);
        let ai: Row = ai.iter().map(|(l, e)| (*l, k.mul(e, &inv))).collect();
        // use the new pivot to cancel its column in the rows before
        for r in columns.remove(&j).unwrap_or_default() {
            let ar = pivot_rows.get_mut(&r).expect("a pivot row");
            cancel_column(ar, &ai, j, k, |l, new| {
                let rows = column(&mut columns, l);
                if new {
                    rows.insert(r);
                } else {
                    rows.remove(&r);
                }
            });
            if ar.len() == 1 {
                reduced.insert(r);
                nonreduced.remove(&r);
            }
        }
        if ai.len() == 1 {
            reduced.insert(j);
        } else {
            nonreduced.insert(j);
            for l in ai.keys().filter(|l| **l != j) {
                column(&mut columns, *l).insert(j);
            }
        }
        pivot_rows.insert(j, ai);
    }
    let pivots: Vec<usize> = pivot_rows.keys().copied().collect();
    let place: BTreeMap<usize, usize> = pivots.iter().enumerate().map(|(n, p)| (*p, n)).collect();
    let columns = columns
        .iter()
        .map(|(c, s)| (*c, s.iter().map(|p| place[p]).collect()))
        .collect();
    (
        enumerate(pivot_rows.into_values().collect()),
        pivots,
        columns,
    )
}

/// `sdm_rref_den(A, K)`: fraction-free; `(A_rref, denom, pivots)`.
pub fn rref_den(a: &Map, k: &Dom) -> (Map, El, Vec<usize>) {
    if k.is_zz() && a.len() >= 5 {
        let order = in_order(a);
        let rows: Vec<Entries> = order
            .iter()
            .map(|r| r.iter().map(|(j, e)| (*j, e.clone())).collect())
            .collect();
        let cols = 1 + rows.iter().flatten().map(|(j, _)| *j).max().unwrap_or(0);
        let rows: Vec<&Entries> = rows.iter().collect();
        if let Some((rows, den, pivots)) = sparse_rref_den(&rows, cols) {
            let rows = rows.into_iter().zip(&pivots).map(|(row, j)| {
                let mut row: Row = row.into_iter().collect();
                row.insert(*j, den.clone());
                row
            });
            return (enumerate(rows.collect()), den.clone(), pivots);
        }
    }
    rref_den_plain(a, k)
}

/// The rows by their first columns.
fn in_order(a: &Map) -> Vec<&Row> {
    let mut order: Vec<&Row> = sorted_keys(a).iter().map(|i| &a[i]).collect();
    order.sort_by_key(|r| first(r));
    order
}

fn rref_den_plain(a: &Map, k: &Dom) -> (Map, El, Vec<usize>) {
    if a.is_empty() {
        return (Map::new(), k.one(), vec![]);
    }
    if a.len() == 1 {
        let ai = a.values().next().expect("one row");
        let j = first(ai);
        return (enumerate(vec![ai.clone()]), ai[&j].clone(), vec![j]);
    }
    let exact = k.is_exact();
    let exquo = |a: &El, b: &El| if exact { k.exquo(a, b) } else { k.quo(a, b) };
    let mut reduced: PyDict<usize, usize> = PyDict::new();
    let mut unreduced: PyDict<usize, usize> = PyDict::new();
    let mut rows: Vec<Row> = vec![];
    let mut denom: Option<El> = None;
    let mut divisor: Option<El> = None;
    for ai in in_order(a) {
        let mut ai: Row = ai
            .iter()
            .filter(|(j, _)| !reduced.contains_key(j))
            .map(|(j, e)| (*j, e.clone()))
            .collect();
        let mut cancel = Row::new();
        for j in common(&unreduced, &ai) {
            let aij = ai.remove(&j).expect("it is there");
            for (c, ajc) in rows[unreduced[&j]].iter() {
                let p = k.mul(&aij, ajc);
                match cancel.get_mut(c) {
                    None => {
                        cancel.insert(*c, p);
                    }
                    Some(e) => {
                        *e = k.add(e, &p);
                        if !truthy(k, e) {
                            cancel.remove(c);
                        }
                    }
                }
            }
        }
        // (`denom or K.one`)
        let d = denom
            .clone()
            .filter(|d| truthy(k, d))
            .unwrap_or_else(|| k.one());
        let (new, old, both) = (
            minus(&cancel, &ai),
            minus(&ai, &cancel),
            common(&cancel, &ai),
        );
        for c in new {
            ai.insert(c, k.neg(&cancel[&c]));
        }
        for c in old {
            let e = k.mul(&ai[&c], &d);
            ai.insert(c, e);
        }
        for c in both {
            let e = k.sub(&k.mul(&ai[&c], &d), &cancel[&c]);
            if truthy(k, &e) {
                ai.insert(c, e);
            } else {
                ai.remove(&c);
            }
        }
        if ai.is_empty() {
            continue;
        }
        let j = first(&ai);
        let aij = ai.remove(&j).expect("the pivot");
        let divide = |e: El| match &divisor {
            Some(d) => exquo(&e, d),
            None => e,
        };
        let before: Vec<(usize, usize)> = unreduced.iter().map(|(p, r)| (*p, *r)).collect();
        for (pk, r) in before {
            let ar = &mut rows[r];
            let Some(arj) = ar.remove(&j) else {
                let keys: Vec<usize> = ar.keys().copied().collect();
                for l in keys {
                    let e = divide(k.mul(&ar[&l], &aij));
                    ar.insert(l, e);
                }
                continue;
            };
            let (new, old, both) = (minus(&ai, ar), minus(ar, &ai), common(&ai, ar));
            for l in new {
                ar.insert(l, divide(k.mul(&k.neg(&arj), &ai[&l])));
            }
            for l in old {
                let e = divide(k.mul(&aij, &ar[&l]));
                ar.insert(l, e);
            }
            for l in both {
                let e = k.sub(&k.mul(&aij, &ar[&l]), &k.mul(&arj, &ai[&l]));
                if truthy(k, &e) {
                    ar.insert(l, divide(e));
                } else {
                    ar.remove(&l);
                }
            }
            if ar.is_empty() {
                unreduced.remove(&pk);
                reduced.insert(pk, r);
            }
        }
        if ai.is_empty() {
            reduced.insert(j, rows.len());
        } else {
            unreduced.insert(j, rows.len());
        }
        rows.push(ai);
        if !k.is_one(&aij) {
            denom = Some(match &denom {
                None => aij,
                Some(d) => k.mul(d, &aij),
            });
        }
        if let Some(by) = &divisor {
            denom = denom.map(|d| exquo(&d, by));
        }
        divisor = denom.clone();
    }
    let denom = denom.unwrap_or_else(|| k.one());
    let mut place: Vec<(usize, usize)> = reduced
        .iter()
        .chain(unreduced.iter())
        .map(|(j, i)| (*j, *i))
        .collect();
    if place.is_empty() {
        // `pivots, A_rref = zip(*[])`
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2, got 0)",
        );
    }
    place.sort_unstable();
    let pivots: Vec<usize> = place.iter().map(|(j, _)| *j).collect();
    let rows = place
        .iter()
        .map(|(j, i)| {
            let mut row = std::mem::take(&mut rows[*i]);
            row.insert(*j, denom.clone());
            row
        })
        .collect();
    (enumerate(rows), denom, pivots)
}

/// `sdm_nullspace_from_rref(A, one, ncols, pivots, nonzero_cols)`.
pub fn nullspace_from_rref(
    a: &Map,
    k: &Dom,
    ncols: usize,
    pivots: &[usize],
    columns: &Columns,
) -> (Vec<Row>, Vec<usize>) {
    let nonpivots: Vec<usize> = (0..ncols).filter(|j| !pivots.contains(j)).collect();
    let rows = nonpivots
        .iter()
        .map(|j| {
            let mut row: Row = [(*j, k.one())].into_iter().collect();
            for i in columns.get(j).into_iter().flatten() {
                let Some(pivot) = pivots.get(*i) else {
                    raise(ErrorKind::IndexError, "list index out of range");
                };
                row.insert(*pivot, k.neg(&a[i][j]));
            }
            row
        })
        .collect();
    (rows, nonpivots)
}

/// `sdm_particular_from_rref(A, ncols, pivots)`.
pub fn particular_from_rref(a: &Map, k: &Dom, ncols: usize, pivots: &[usize]) -> Row {
    let mut p = Row::new();
    for (i, j) in pivots.iter().enumerate() {
        if let Some(last) = ncols.checked_sub(1).and_then(|n| a[&i].get(&n)) {
            p.insert(*j, k.truediv(last, &a[&i][j]));
        }
    }
    p
}

/// `sdm_berk(M, n, K)`: `{i: coefficient}` of the characteristic polynomial.
pub fn berk(m: &Map, n: usize, k: &Dom) -> Row {
    let one = k.one();
    if n == 0 {
        return [(0, one)].into_iter().collect();
    }
    // (for n == 1 SymPy goes on too, and gets the same)
    let mut a = k.zero();
    let (mut r, mut c, mut rest) = (Row::new(), Row::new(), Map::new());
    for (i, row) in m.iter() {
        let mut below = Row::new();
        for (j, e) in row.iter() {
            match (*i, *j) {
                (0, 0) => a = e.clone(),
                (0, j) => {
                    r.insert(j - 1, e.clone());
                }
                (i, 0) => {
                    c.insert(i - 1, e.clone());
                }
                (_, j) => {
                    below.insert(j - 1, e.clone());
                }
            }
        }
        if *i > 0 {
            insert_row(&mut rest, i - 1, below);
        }
    }
    let mut anc = c.clone();
    let mut t = vec![one, k.neg(&a), k.neg(&dotvec(&r, &c, k))];
    for _ in 3..=n {
        let mut next = Row::new();
        for (i, row) in rest.iter() {
            insert_nonzero(k, &mut next, *i, dotvec(row, &anc, k));
        }
        anc = next;
        if anc.is_empty() {
            break;
        }
        t.push(k.neg(&dotvec(&r, &anc, k)));
    }
    while t.last().is_some_and(|e| !truthy(k, e)) {
        t.pop();
    }
    let q = berk(&rest, n - 1, k);
    // a Toeplitz matrix with the column t, times q
    let (low, high) = (first(&q), *q.keys().max().expect("one coefficient"));
    let mut out = Row::new();
    for i in low..(high + t.len()).min(n + 1) {
        let row: Row = t
            .iter()
            .enumerate()
            .rev()
            .filter(|(d, _)| *d <= i)
            .map(|(d, e)| (i - d, e.clone()))
            .collect();
        insert_nonzero(k, &mut out, i, dotvec(&row, &q, k));
    }
    out
}

/// Raises `NotPortedYet` for elements that are not of the domain, or are
/// zero: SymPy computes with whatever the dicts hold.
pub fn check_elements(m: &Map, k: &Dom) {
    let foreign = |e: &El| elements_differ(e, k) && !tolerated(e, k);
    if m.values().any(|r| r.values().any(foreign)) {
        not_ported("an SDM with elements of another domain");
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// The products of `matmul`, and the order of their columns, against sums
    /// of the products of elements.
    pub(crate) fn products_of_full_rows() {
        let mut seed = 5u64;
        let mut next = |n: u64| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            ((seed >> 33) % n) as i64
        };
        let (mut fast, mut words) = (0, 0);
        for case in 0..3000 {
            let k = if case % 2 == 0 { Dom::ZZ } else { Dom::QQ };
            let zeros = next(3);
            let mut matrix = |rows: usize, cols: usize| -> Map {
                let mut m = Map::new();
                for i in 0..rows {
                    let mut row = Row::new();
                    for j in 0..cols {
                        let n = if next(8) < zeros { 0 } else { next(9) - 3 };
                        let n =
                            Int::from(n) * Int::from(10).pow(if case % 7 == 0 { 30 } else { 0 });
                        let e = match k {
                            Dom::ZZ => El::Int(n),
                            _ => El::Rat(Rational::new(n, Int::from(1 + next(5))).unwrap()),
                        };
                        insert_nonzero(&k, &mut row, j, e);
                    }
                    insert_row(&mut m, i, row);
                }
                m
            };
            let (a, b) = (matrix(3, 4), matrix(4, 3));
            let c = matmul(&a, &b, &k);
            fast += usize::from(FullRows::of(&b, &k).is_some());
            words += usize::from(matmul_words(&a, &b, &k).is_some());
            for i in 0..3 {
                let mut by_dict = Row::new();
                for r in 0..4 {
                    let (Some(x), Some(row)) = (a.get(&i).and_then(|a| a.get(&r)), b.get(&r))
                    else {
                        continue;
                    };
                    for (j, y) in row.iter() {
                        let sum = k.add(by_dict.get(j).unwrap_or(&k.zero()), &k.mul(x, y));
                        if truthy(&k, &sum) {
                            by_dict.insert(*j, sum);
                        } else {
                            by_dict.remove(j);
                        }
                    }
                }
                let empty = Row::new();
                let row = c.get(&i).unwrap_or(&empty);
                assert!(row.iter().eq(by_dict.iter()), "{a:?} * {b:?}: {row:?}");
            }
        }
        assert!(fast > 300 && words > 1000);
    }

    /// The modular echelon form has the rows, the denominator and the order
    /// of the entries of SymPy's loop.
    pub(crate) fn rref_den_modulo_primes() {
        let mut s = 0x1234_5678_9abc_def1u64;
        let mut dice = |n: u64| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s % n
        };
        for round in 0..400 {
            let (m, n) = (5 + dice(5) as usize, 5 + dice(8) as usize);
            let size = [3, 50, 1 << 40][round % 3];
            let mut a = Map::new();
            for i in 0..m {
                let mut row = Row::new();
                for _ in 0..n {
                    let c = Int::from(dice(size) as i64 - size as i64 / 2);
                    if !c.is_zero() && dice(3) > 0 {
                        row.insert(dice(n as u64) as usize, El::Int(c));
                    }
                }
                if i > 2 && dice(4) == 0 {
                    row = a[&dice(i as u64 - 1).try_into().expect("small")].clone();
                }
                if row.is_empty() {
                    row.insert(0, El::Int(Int::ONE));
                }
                a.insert(i, row);
            }
            let list = |(m, d, p): (Map, El, Vec<usize>)| {
                let row = |(i, r): (&usize, &Row)| {
                    let items = r.iter().map(|(j, e)| (*j, e.clone()));
                    (*i, items.collect::<Vec<_>>())
                };
                (m.iter().map(row).collect::<Vec<_>>(), d, p)
            };
            let (got, want) = (rref_den(&a, &Dom::ZZ), rref_den_plain(&a, &Dom::ZZ));
            assert_eq!(list(got), list(want), "{a:?}");
        }
    }

    /// The processor's products of `Float`s against `Float`'s own.
    pub(crate) fn products_of_floats() {
        let mut seed = 5u64;
        let mut random = move |below: u64| {
            seed = (seed.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        let exraw = crate::polys::domains::exraw_domain();
        let mut done = 0;
        for round in 0..200 {
            let mut entry = |floats: bool| {
                let floats = floats && round % 3 > 0;
                let n = random(2001) as i64 - 1000;
                match random(8) {
                    0 => None,
                    1 => Some(crate::numbers::float_new(rsympy_mpf::FZERO, 53, false)),
                    2..=5 if !floats => Some(crate::expr::Expr::integer(n | 1)),
                    // (halves, whose sums are often 0 or 1)
                    3 | 4 => Some(crate::evalf::evalf(
                        &crate::expr::Expr::rational(n % 4 * 2 + 1, 2),
                        15,
                    )),
                    _ => {
                        let q = crate::expr::Expr::rational(n | 1, 1 + random(997) as i64);
                        let q = crate::ops::mul(
                            &q,
                            &crate::expr::Expr::integer(10).powi(random(41) as i64 - 20),
                        );
                        Some(crate::evalf::evalf(&q, 15))
                    }
                }
            };
            let size = 1 + round % 9;
            let mut matrix = |floats: bool| {
                let mut rows = Map::new();
                for i in 0..size {
                    let entries =
                        (0..size).filter_map(|j| Some((j, El::Ex(wrap(&entry(floats)?)))));
                    insert_row(&mut rows, i, entries.collect());
                }
                rows
            };
            let (a, b) = (matrix(round % 2 == 0), matrix(round % 2 == 1));
            if let Some(new) = matmul_doubles(&a, &b, size) {
                done += 1;
                let usual = matmul_one_by_one(&a, &b, &exraw, size, size);
                assert_eq!(format!("{new:?}"), format!("{usual:?}"), "{a:?} * {b:?}");
            }
        }
        assert!(done > 150, "{done}");
    }
}
