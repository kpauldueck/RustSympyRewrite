//! `sympy.polys.matrices.ddm`: the dense matrix `DDM`, a list of rows, and
//! the in-place algorithms of `dense.py` on such lists.

// The indices are those of the published algorithms.
#![allow(clippy::needless_range_loop)]

use rsympy_mpf as mpf;
use rsympy_poly::{Dom, El};

use super::is_truthy;
use super::sdm::SDM;
use crate::error::{ErrorKind, not_ported, raise};

/// The dense matrix.
#[derive(Clone, Debug)]
pub struct DDM {
    pub rows: usize,
    pub cols: usize,
    pub domain: Dom,
    pub list: Vec<Vec<El>>,
}

impl PartialEq for DDM {
    /// `DDM.__eq__`: the lists and the domains.
    fn eq(&self, other: &DDM) -> bool {
        let row = |(a, b): (&Vec<El>, &Vec<El>)| {
            a.len() == b.len() && a.iter().zip(b).all(|(x, y)| super::sdm::same(x, y))
        };
        self.domain == other.domain
            && self.list.len() == other.list.len()
            && self.list.iter().zip(&other.list).all(row)
    }
}

/// `a[i]` with Python's negative indices.
fn at(i: i64, n: usize) -> usize {
    super::sdm::position(i, n, "list index")
}

fn mismatch(what: &str, a: String, op: &str, b: String) -> String {
    format!("{what} mismatch: {a} {op} {b}")
}

impl DDM {
    /// `DDM(rowslist, shape, domain)`.
    pub fn new(list: Vec<Vec<El>>, shape: (usize, usize), domain: &Dom) -> DDM {
        if list.len() != shape.0 || list.iter().any(|r| r.len() != shape.1) {
            raise(ErrorKind::DMBadInputError, "Inconsistent row-list/shape");
        }
        DDM {
            rows: shape.0,
            cols: shape.1,
            domain: domain.clone(),
            list,
        }
    }

    pub fn shape(&self) -> (usize, usize) {
        (self.rows, self.cols)
    }

    fn like(&self, list: Vec<Vec<El>>) -> DDM {
        DDM {
            list,
            domain: self.domain.clone(),
            ..*self
        }
    }

    pub fn getitem(&self, i: i64, j: i64) -> El {
        let row = &self.list[at(i, self.rows)];
        row[at(j, self.cols)].clone()
    }

    pub fn setitem(&mut self, i: i64, j: i64, value: El) {
        self.list[at(i, self.rows)][at(j, self.cols)] = value;
    }

    /// The rows and columns the slices give.
    pub fn extract_slice(&self, ri: &[usize], ci: &[usize]) -> DDM {
        let list = ri
            .iter()
            .map(|i| ci.iter().map(|j| self.list[*i][*j].clone()).collect())
            .collect();
        DDM::new(list, (ri.len(), ci.len()), &self.domain)
    }

    pub fn extract(&self, rows: &[i64], cols: &[i64]) -> DDM {
        let list = rows
            .iter()
            .map(|i| {
                let row = &self.list[at(*i, self.rows)];
                cols.iter()
                    .map(|j| row[at(*j, self.cols)].clone())
                    .collect()
            })
            .collect();
        DDM::new(list, (rows.len(), cols.len()), &self.domain)
    }

    pub fn to_list_flat(&self) -> Vec<El> {
        self.list.concat()
    }

    pub fn from_list_flat(flat: &[El], shape: (usize, usize), domain: &Dom) -> DDM {
        if flat.len() != shape.0 * shape.1 {
            raise(ErrorKind::DMBadInputError, "Inconsistent flat-list shape");
        }
        let list = (0..shape.0)
            .map(|i| flat[i * shape.1..(i + 1) * shape.1].to_vec())
            .collect();
        DDM::new(list, shape, domain)
    }

    /// `DDM.from_dok`, also for what `from_dod` lists.
    pub fn from_dok(
        dok: impl IntoIterator<Item = ((usize, usize), El)>,
        shape: (usize, usize),
        domain: &Dom,
    ) -> DDM {
        let mut a = DDM::zeros(shape, domain);
        for ((i, j), e) in dok {
            if i >= shape.0 || j >= shape.1 {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            a.list[i][j] = e;
        }
        a
    }

    /// The entries that are not zero.
    pub fn iter_items(&self) -> impl Iterator<Item = ((usize, usize), &El)> {
        self.list.iter().enumerate().flat_map(move |(i, row)| {
            row.iter()
                .enumerate()
                .filter(|(_, e)| is_truthy(&self.domain, e))
                .map(move |(j, e)| ((i, j), e))
        })
    }

    pub fn convert_to(&self, k: &Dom) -> DDM {
        if *k == self.domain {
            return self.clone();
        }
        self.applyfunc(&mut |e| k.convert_from(e, &self.domain), k)
    }

    /// `str(self)`.
    pub fn text(&self, item: &dyn Fn(&El) -> String) -> String {
        let rows: Vec<String> = (self.list.iter())
            .map(|row| {
                let v: Vec<String> = row.iter().map(item).collect();
                format!("[{}]", v.join(", "))
            })
            .collect();
        format!("[{}]", rows.join(", "))
    }

    pub fn zeros(shape: (usize, usize), domain: &Dom) -> DDM {
        DDM::filled(shape, domain, domain.zero())
    }

    pub fn ones(shape: (usize, usize), domain: &Dom) -> DDM {
        DDM::filled(shape, domain, domain.one())
    }

    fn filled(shape: (usize, usize), domain: &Dom, e: El) -> DDM {
        DDM::new(vec![vec![e; shape.1]; shape.0], shape, domain)
    }

    pub fn eye(shape: (usize, usize), domain: &Dom) -> DDM {
        let mut a = DDM::zeros(shape, domain);
        for i in 0..shape.0.min(shape.1) {
            a.list[i][i] = domain.one();
        }
        a
    }

    pub fn transpose(&self) -> DDM {
        let list = (0..self.cols)
            .map(|j| self.list.iter().map(|row| row[j].clone()).collect())
            .collect();
        DDM::new(list, (self.cols, self.rows), &self.domain)
    }

    /// `cls._check(a, op, b, ashape, bshape)`.
    fn check(&self, op: &str, b: &DDM, same: bool) {
        if self.domain != b.domain {
            let name = crate::polys::domains::name;
            raise(
                ErrorKind::DMDomainError,
                mismatch("Domain", name(&self.domain), op, name(&b.domain)),
            );
        }
        if !same {
            let text = |a: &DDM| format!("{:?}", a.shape());
            raise(
                ErrorKind::DMShapeError,
                mismatch("Shape", text(self), op, text(b)),
            );
        }
    }

    fn zip(&self, b: &DDM, f: impl Fn(&El, &El) -> El) -> DDM {
        let row = |(x, y): (&Vec<El>, &Vec<El>)| x.iter().zip(y).map(|(x, y)| f(x, y)).collect();
        self.like(self.list.iter().zip(&b.list).map(row).collect())
    }

    pub fn add(&self, b: &DDM) -> DDM {
        self.check("+", b, self.shape() == b.shape());
        self.zip(b, |x, y| self.domain.add(x, y))
    }

    pub fn sub(&self, b: &DDM) -> DDM {
        self.check("-", b, self.shape() == b.shape());
        self.zip(b, |x, y| self.domain.sub(x, y))
    }

    pub fn neg(&self) -> DDM {
        self.applyfunc(&mut |e| self.domain.neg(e), &self.domain)
    }

    pub fn mul(&self, b: &El) -> DDM {
        self.applyfunc(&mut |e| self.domain.mul(e, b), &self.domain)
    }

    pub fn rmul(&self, b: &El) -> DDM {
        self.applyfunc(&mut |e| self.domain.mul(b, e), &self.domain)
    }

    pub fn matmul(&self, b: &DDM) -> DDM {
        self.check("*", b, self.cols == b.rows);
        DDM::new(
            matmul(&self.list, &b.list, b.cols, &self.domain),
            (self.rows, b.cols),
            &self.domain,
        )
    }

    pub fn mul_elementwise(&self, b: &DDM) -> DDM {
        assert_eq!(self.shape(), b.shape());
        assert!(self.domain == b.domain);
        self.zip(b, |x, y| self.domain.mul(x, y))
    }

    pub fn hstack(&self, others: &[&DDM]) -> DDM {
        let mut a = self.clone();
        for b in others {
            assert_eq!(b.rows, a.rows);
            assert!(b.domain == a.domain);
            for (x, y) in a.list.iter_mut().zip(&b.list) {
                x.extend(y.iter().cloned());
            }
            a.cols += b.cols;
        }
        a
    }

    pub fn vstack(&self, others: &[&DDM]) -> DDM {
        let mut a = self.clone();
        for b in others {
            assert_eq!(b.cols, a.cols);
            assert!(b.domain == a.domain);
            a.list.extend(b.list.iter().cloned());
            a.rows += b.rows;
        }
        a
    }

    pub fn applyfunc(&self, f: &mut dyn FnMut(&El) -> El, domain: &Dom) -> DDM {
        let list = self
            .list
            .iter()
            .map(|row| row.iter().map(&mut *f).collect())
            .collect();
        DDM::new(list, self.shape(), domain)
    }

    pub fn nnz(&self) -> usize {
        self.iter_items().count()
    }

    pub fn rref(&self) -> (DDM, Vec<usize>) {
        let mut b = self.clone();
        let partial_pivot = self.domain.is_rr() || self.domain.is_cc();
        let pivots = irref(&mut b.list, partial_pivot, &self.domain);
        (b, pivots)
    }

    pub fn rref_den(&self) -> (DDM, El, Vec<usize>) {
        let mut b = self.clone();
        let (denom, pivots) = irref_den(&mut b.list, &self.domain);
        (b, denom, pivots)
    }

    pub fn nullspace(&self) -> (DDM, Vec<usize>) {
        let (rref, pivots) = self.rref();
        rref.nullspace_from_rref(Some(&pivots))
    }

    pub fn nullspace_from_rref(&self, pivots: Option<&[usize]>) -> (DDM, Vec<usize>) {
        let (n, k) = (self.cols, &self.domain);
        let mut found = Vec::new();
        let pivots = pivots.unwrap_or_else(|| {
            let mut next = 0;
            for row in &self.list {
                if let Some(j) = (next..n).find(|j| is_truthy(k, &row[*j])) {
                    next = j + 1;
                    found.push(j);
                }
            }
            &found
        });
        if pivots.is_empty() {
            return (DDM::eye((n, n), k), (0..n).collect());
        }
        // the pivots are the same in all rows
        let pivot_val = &self.list[0][pivots[0]];
        let (mut basis, mut nonpivots) = (Vec::new(), Vec::new());
        for i in (0..n).filter(|i| !pivots.contains(i)) {
            nonpivots.push(i);
            let mut vec = vec![k.zero(); n];
            vec[i] = pivot_val.clone();
            for (row, j) in self.list.iter().zip(pivots) {
                vec[*j] = k.sub(&vec[*j], &row[i]);
            }
            basis.push(vec);
        }
        (DDM::new(basis, (nonpivots.len(), n), k), nonpivots)
    }

    pub fn particular(&self) -> DDM {
        SDM::from_ddm(self).particular().to_ddm()
    }

    fn check_square(&self, what: &str) {
        if self.rows != self.cols {
            raise(
                ErrorKind::DMNonSquareMatrixError,
                format!("{what} of non-square matrix"),
            );
        }
    }

    pub fn det(&self) -> El {
        self.check_square("Determinant");
        idet(&mut self.list.clone(), &self.domain)
    }

    pub fn inv(&self) -> DDM {
        self.check_square("Determinant");
        let (n, k) = (self.rows, &self.domain);
        if !k.is_field() {
            raise(ErrorKind::DMDomainError, "Not a field");
        }
        let mut aug = self.hstack(&[&DDM::eye((n, n), k)]).list;
        let pivots = irref(&mut aug, false, k);
        if n > 0 && !pivots.iter().copied().eq(0..n) {
            raise(
                ErrorKind::DMNonInvertibleMatrixError,
                "Matrix det == 0; not invertible.",
            );
        }
        self.like(aug.into_iter().map(|mut row| row.split_off(n)).collect())
    }

    /// `(L, U, swaps)`.
    pub fn lu(&self) -> (DDM, DDM, Vec<(usize, usize)>) {
        let (m, k) = (self.rows, &self.domain);
        let mut u = self.clone();
        let mut l = DDM::eye((m, m), k);
        let swaps = ilu_split(&mut l.list, &mut u.list, k);
        (l, u, swaps)
    }

    /// `self._fflu()`: the fraction-free LU decomposition in one matrix, and
    /// the permutation of the rows.
    fn fflu_packed(&self) -> (Vec<Vec<El>>, Vec<usize>) {
        let (rows, cols, k) = (self.rows, self.cols, &self.domain);
        let zero = k.zero();
        let mut lu = self.list.clone();
        let mut perm: Vec<usize> = (0..rows).collect();
        let mut rank = 0;
        for j in 0..rows.min(cols) {
            let Some(pivot_row) = (rank..rows).find(|i| lu[*i][j] != zero) else {
                continue;
            };
            if pivot_row != rank {
                lu.swap(rank, pivot_row);
                perm.swap(rank, pivot_row);
            }
            let pivot = lu[rank][j].clone();
            let denominator = match rank {
                0 => k.one(),
                r => lu[r - 1][r - 1].clone(),
            };
            for i in rank + 1..rows {
                let multiplier = lu[i][j].clone();
                for c in j + 1..cols {
                    let v = k.sub(&k.mul(&pivot, &lu[i][c]), &k.mul(&lu[rank][c], &multiplier));
                    lu[i][c] = k.exquo(&v, &denominator);
                }
            }
            rank += 1;
        }
        (lu, perm)
    }

    /// `(P, L, D, U)`.
    pub fn fflu(&self) -> [DDM; 4] {
        let (rows, cols, k) = (self.rows, self.cols, &self.domain);
        let (mut u, perm) = self.fflu_packed();
        let mut p = DDM::zeros((rows, rows), k);
        for (i, pi) in perm.iter().enumerate() {
            p.list[i][*pi] = k.one();
        }
        let mut l = DDM::zeros((rows, rows), k);
        let (mut i, mut j) = (0, 0);
        while i < rows && j < cols {
            if u[i][j] != k.zero() {
                l.list[i][i] = u[i][j].clone();
                for r in i + 1..rows {
                    l.list[r][i] = std::mem::replace(&mut u[r][j], k.zero());
                }
                i += 1;
            }
            j += 1;
        }
        for i in i..rows {
            l.list[i][i] = k.one();
        }
        let mut d = DDM::zeros((rows, rows), k);
        if rows >= 1 {
            d.list[0][0] = l.list[0][0].clone();
        }
        for i in 1..rows {
            d.list[i][i] = k.mul(&l.list[i - 1][i - 1], &l.list[i][i]);
        }
        [p, l, d, self.like(u)]
    }

    pub fn qr(&self) -> (DDM, DDM) {
        let (rows, cols, k) = (self.rows, self.cols, &self.domain);
        let zero = k.zero();
        let mut q = self.list.clone();
        let n = rows.min(cols);
        let mut r = DDM::zeros((n, cols), k);
        if !k.is_field() {
            raise(
                ErrorKind::DMDomainError,
                "QR decomposition requires a field (e.g. QQ).",
            );
        }
        let dot = |q: &[Vec<El>], i: usize, j: usize| {
            super::sum(k, q.iter().map(|row| k.mul(&row[i], &row[j])).collect())
        };
        for j in 0..cols {
            for i in 0..j.min(rows) {
                let dot_ii = dot(&q, i, i);
                if dot_ii != zero {
                    let rij = k.truediv(&dot(&q, i, j), &dot_ii);
                    for row in &mut q {
                        row[j] = k.sub(&row[j], &k.mul(&rij, &row[i]));
                    }
                    r.list[i][j] = rij;
                }
            }
            if j < rows && dot(&q, j, j) != zero {
                r.list[j][j] = k.one();
            }
        }
        for row in &mut q {
            row.truncate(n);
        }
        (DDM::new(q, (rows, n), k), r)
    }

    pub fn lu_solve(&self, b: &DDM) -> DDM {
        self.check("lu_solve", b, self.rows == b.rows);
        if !self.domain.is_field() {
            raise(ErrorKind::DMDomainError, "lu_solve requires a field");
        }
        let (l, u, swaps) = self.lu();
        ilu_solve(&l, &u, &swaps, b)
    }

    pub fn charpoly(&self) -> Vec<El> {
        self.check_square("Charpoly");
        berk(&self.list, &self.domain)
    }

    pub fn is_zero_matrix(&self) -> bool {
        self.zeros_where(|_, _| true)
    }

    pub fn is_upper(&self) -> bool {
        self.zeros_where(|i, j| j < i)
    }

    pub fn is_lower(&self) -> bool {
        self.zeros_where(|i, j| j > i)
    }

    /// Whether the entries at these places are zero.
    fn zeros_where(&self, here: impl Fn(usize, usize) -> bool) -> bool {
        let zero = self.domain.zero();
        self.list.iter().enumerate().all(|(i, row)| {
            row.iter()
                .enumerate()
                .all(|(j, e)| !here(i, j) || *e == zero)
        })
    }

    pub fn diagonal(&self) -> Vec<El> {
        (0..self.rows.min(self.cols))
            .map(|i| self.list[i][i].clone())
            .collect()
    }
}

/// `ddm_imatmul` into zeros: the product with a matrix of `n` columns.
fn matmul(b: &[Vec<El>], c: &[Vec<El>], n: usize, k: &Dom) -> Vec<Vec<El>> {
    b.iter()
        .map(|bi| {
            (0..n)
                .map(|j| {
                    bi.iter()
                        .zip(c)
                        .fold(k.zero(), |s, (x, row)| k.add(&s, &k.mul(x, &row[j])))
                })
                .collect()
        })
        .collect()
}

/// `abs(x) < abs(y)` in RR or CC.
fn smaller(k: &Dom, x: &El, y: &El) -> bool {
    let size = |e: &El| match (k, e) {
        (Dom::RR(p), El::Real(x)) => mpf::mpf_abs(x, *p, mpf::Rnd::Nearest),
        (Dom::CC(p), El::Cplx(z)) => mpf::mpc_abs(z, *p, mpf::Rnd::Nearest),
        _ => not_ported("a partial pivot outside RR and CC"),
    };
    mpf::mpf_lt(&size(x), &size(y))
}

/// The first row from `i` on with an entry in column `j` goes to row `i`.
fn find_pivot(a: &mut [Vec<El>], i: usize, j: usize, k: &Dom) -> bool {
    match (i..a.len()).find(|ip| is_truthy(k, &a[*ip][j])) {
        Some(ip) => {
            if ip != i {
                a.swap(i, ip);
            }
            true
        }
        None => false,
    }
}

/// `ddm_irref(a, _partial_pivot)`.
pub(crate) fn irref(a: &mut [Vec<El>], partial_pivot: bool, k: &Dom) -> Vec<usize> {
    let m = a.len();
    let mut pivots = Vec::new();
    if m == 0 {
        return pivots;
    }
    let n = a[0].len();
    let mut i = 0;
    for j in 0..n {
        if partial_pivot {
            let ip = (i + 1..m).fold(i, |ip, r| {
                if smaller(k, &a[ip][j], &a[r][j]) {
                    r
                } else {
                    ip
                }
            });
            a.swap(i, ip);
        }
        if !find_pivot(a, i, j, k) {
            continue;
        }
        let inv = super::pivot_inverse(k, &a[i][j]);
        for e in &mut a[i][j..] {
            *e = k.mul(e, &inv);
        }
        let ai = a[i].clone();
        for (r, ak) in a.iter_mut().enumerate() {
            if r == i || !is_truthy(k, &ak[j]) {
                continue;
            }
            let akj = ak[j].clone();
            ak[j] = k.sub(&akj, &akj);
            for l in j + 1..n {
                ak[l] = k.sub(&ak[l], &k.mul(&akj, &ai[l]));
            }
        }
        pivots.push(j);
        i += 1;
        if i >= m {
            break;
        }
    }
    pivots
}

/// `ddm_irref_den(a, K)`: `(denom, pivots)`.
pub(crate) fn irref_den(a: &mut [Vec<El>], k: &Dom) -> (El, Vec<usize>) {
    let m = a.len();
    if m == 0 {
        return (k.one(), vec![]);
    }
    let n = a[0].len();
    let mut d: Option<El> = None;
    let mut pivots: Vec<usize> = Vec::new();
    let mut no_pivots: Vec<usize> = Vec::new();
    let mut i = 0;
    for j in 0..n {
        if !find_pivot(a, i, j, k) {
            no_pivots.push(j);
            continue;
        }
        let aij = a[i][j].clone();
        let divide = |v: El| match &d {
            Some(d) => k.exquo(&v, d),
            None => v,
        };
        if let Some(p) = pivots.first() {
            let pivot_val = divide(k.mul(&aij, &a[0][*p]));
            for (ip, jp) in pivots.iter().enumerate() {
                a[ip][*jp] = pivot_val.clone();
            }
        }
        for jnp in &no_pivots {
            for row in &mut a[..i] {
                if is_truthy(k, &row[*jnp]) {
                    row[*jnp] = divide(k.mul(&row[*jnp], &aij));
                }
            }
        }
        let ai = a[i].clone();
        for (jp, aj) in a.iter_mut().enumerate() {
            if jp == i {
                continue;
            }
            for kp in j + 1..n {
                aj[kp] = divide(k.sub(&k.mul(&aij, &aj[kp]), &k.mul(&aj[j], &ai[kp])));
            }
            aj[j] = k.zero();
        }
        pivots.push(j);
        i += 1;
        if i >= m {
            break;
        }
        d = (!k.is_one(&aij)).then_some(aij);
    }
    let denom = match pivots.first() {
        None => k.one(),
        Some(p) => a[0][*p].clone(),
    };
    (denom, pivots)
}

/// `ddm_idet(a, K)`.
pub(crate) fn idet(a: &mut [Vec<El>], k: &Dom) -> El {
    if a.is_empty() {
        return k.one();
    }
    let n = a[0].len();
    let mut uf = k.one();
    for c in 0..n - 1 {
        if !is_truthy(k, &a[c][c]) {
            let Some(i) = (c + 1..n).find(|i| is_truthy(k, &a[*i][c])) else {
                return k.zero();
            };
            a.swap(c, i);
            uf = k.neg(&uf);
        }
        let before = match c {
            0 => k.one(),
            c => a[c - 1][c - 1].clone(),
        };
        for i in c + 1..n {
            for j in c + 1..n {
                let v = k.sub(&k.mul(&a[i][j], &a[c][c]), &k.mul(&a[i][c], &a[c][j]));
                a[i][j] = k.exquo(&v, &before);
            }
        }
    }
    k.mul(&uf, &a[n - 1][n - 1])
}

/// `ddm_ilu_split(L, U, K)`: the swaps.
pub(crate) fn ilu_split(l: &mut [Vec<El>], u: &mut [Vec<El>], k: &Dom) -> Vec<(usize, usize)> {
    let n = u.first().map_or(0, Vec::len);
    let swaps = ilu(u, k);
    for i in 1..u.len() {
        for j in 0..i.min(n) {
            l[i][j] = std::mem::replace(&mut u[i][j], k.zero());
        }
    }
    swaps
}

/// `ddm_ilu(a)`: the swaps.
pub(crate) fn ilu(a: &mut [Vec<El>], k: &Dom) -> Vec<(usize, usize)> {
    let m = a.len();
    let mut swaps = Vec::new();
    if m == 0 {
        return swaps;
    }
    let n = a[0].len();
    for i in 0..m.min(n) {
        if !is_truthy(k, &a[i][i]) {
            let Some(ip) = (i + 1..m).find(|ip| is_truthy(k, &a[*ip][i])) else {
                continue;
            };
            swaps.push((i, ip));
            a.swap(i, ip);
        }
        for j in i + 1..m {
            let l = k.truediv(&a[j][i], &a[i][i]);
            for c in i + 1..n {
                a[j][c] = k.sub(&a[j][c], &k.mul(&l, &a[i][c]));
            }
            a[j][i] = l;
        }
    }
    swaps
}

/// `ddm_ilu_solve(x, L, U, swaps, b)`: `x`.
pub(crate) fn ilu_solve(l: &DDM, u: &DDM, swaps: &[(usize, usize)], b: &DDM) -> DDM {
    let (m, n, o, k) = (u.rows, u.cols, b.cols, &u.domain);
    let mut x = DDM::zeros((n, o), k);
    if m == 0 {
        return x;
    }
    if b.list.len() != m {
        raise(ErrorKind::DMShapeError, "Shape mismtch");
    }
    if m < n {
        raise(ErrorKind::NotImplementedError, "Underdetermined");
    }
    let mut b = b.list.clone();
    for (i, j) in swaps {
        b.swap(*i, *j);
    }
    let mut y = b;
    for c in 0..o {
        for i in 0..m {
            let mut rhs = y[i][c].clone();
            for j in 0..i {
                rhs = k.sub(&rhs, &k.mul(&l.list[i][j], &y[j][c]));
            }
            y[i][c] = rhs;
        }
    }
    let singular = || -> ! { raise(ErrorKind::DMNonInvertibleMatrixError, "") };
    if y.iter().skip(n).flatten().any(|e| is_truthy(k, e)) {
        singular();
    }
    for c in 0..o {
        for i in (0..n).rev() {
            if !is_truthy(k, &u.list[i][i]) {
                singular();
            }
            let mut rhs = y[i][c].clone();
            for j in i + 1..n {
                rhs = k.sub(&rhs, &k.mul(&u.list[i][j], &x.list[j][c]));
            }
            x.list[i][c] = k.truediv(&rhs, &u.list[i][i]);
        }
    }
    x
}

/// `ddm_berk(M, K)` as one column.
pub(crate) fn berk(m: &[Vec<El>], k: &Dom) -> Vec<El> {
    let n = m.len();
    if n > 0 && m[0].len() != n {
        raise(ErrorKind::DMShapeError, "Not square");
    }
    match n {
        0 => return vec![k.one()],
        1 => return vec![k.one(), k.neg(&m[0][0])],
        _ => {}
    }
    let a = &m[0][0];
    let r = vec![m[0][1..].to_vec()];
    let c: Vec<Vec<El>> = m[1..].iter().map(|row| vec![row[0].clone()]).collect();
    let sub: Vec<Vec<El>> = m[1..].iter().map(|row| row[1..].to_vec()).collect();
    let q: Vec<Vec<El>> = berk(&sub, k).into_iter().map(|e| vec![e]).collect();
    let mut t = vec![vec![k.zero(); n]; n + 1];
    for i in 0..n {
        t[i][i] = k.one();
        t[i + 1][i] = k.neg(a);
    }
    let mut anc = c;
    for i in 2..=n {
        if i > 2 {
            anc = matmul(&sub, &anc, 1, k);
        }
        let ranc = matmul(&r, &anc, 1, k);
        let e = k.neg(&ranc[0][0]);
        for j in 0..=n - i {
            t[i + j][j] = e.clone();
        }
    }
    matmul(&t, &q, 1, k).into_iter().flatten().collect()
}
