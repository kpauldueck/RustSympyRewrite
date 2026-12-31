//! `sympy/polys/matrices/ddm.py` and `dense.py`: dense matrices over a
//! domain, a list of rows.

use rsympy_poly::matrices as kernels;
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, not_ported, raise};
use crate::polys::domains::truthy;

use super::sdm::Sdm;
use super::{Shape, check, elements_differ, shape_text, tolerated};

/// The rows of a dense matrix.
pub type Rows = Vec<Vec<El>>;

/// `DDM`.
#[derive(Clone, Debug)]
pub struct Ddm {
    pub rows: Rows,
    pub shape: Shape,
    pub domain: Dom,
}

impl PartialEq for Ddm {
    fn eq(&self, other: &Ddm) -> bool {
        self.rows == other.rows && self.domain == other.domain
    }
}

impl Ddm {
    /// `DDM(rows, shape, domain)`.
    pub fn new(rows: Rows, shape: Shape, domain: &Dom) -> Ddm {
        if rows.len() != shape.0 || rows.iter().any(|r| r.len() != shape.1) {
            raise(
                ErrorKind::DMBadInputError,
                "Inconsistent row-list/shape".to_string(),
            );
        }
        Ddm {
            rows,
            shape,
            domain: domain.clone(),
        }
    }

    pub fn from_list_flat(flat: &[El], shape: Shape, domain: &Dom) -> Ddm {
        let (m, n) = shape;
        if flat.len() != m * n {
            raise(
                ErrorKind::DMBadInputError,
                "Inconsistent flat-list shape".to_string(),
            );
        }
        let rows = (0..m).map(|i| flat[i * n..(i + 1) * n].to_vec()).collect();
        Ddm::new(rows, shape, domain)
    }

    pub fn to_list_flat(&self) -> Vec<El> {
        self.rows.concat()
    }

    fn filled(shape: Shape, domain: &Dom, e: El) -> Ddm {
        Ddm {
            rows: vec![vec![e; shape.1]; shape.0],
            shape,
            domain: domain.clone(),
        }
    }

    pub fn zeros(shape: Shape, domain: &Dom) -> Ddm {
        Ddm::filled(shape, domain, domain.zero())
    }

    pub fn ones(shape: Shape, domain: &Dom) -> Ddm {
        Ddm::filled(shape, domain, domain.one())
    }

    pub fn eye(shape: Shape, domain: &Dom) -> Ddm {
        let mut m = Ddm::zeros(shape, domain);
        for i in 0..shape.0.min(shape.1) {
            m.rows[i][i] = domain.one();
        }
        m
    }

    /// `DDM(rows, self.shape, self.domain)`.
    fn with(&self, rows: Rows) -> Ddm {
        Ddm::new(rows, self.shape, &self.domain)
    }

    pub(super) fn map(&self, f: impl Fn(&El) -> El) -> Ddm {
        self.with(
            self.rows
                .iter()
                .map(|r| r.iter().map(&f).collect())
                .collect(),
        )
    }

    pub fn to_sdm(&self) -> Sdm {
        Sdm::from_list(&self.rows, self.shape, &self.domain)
    }

    pub fn convert_to(&self, k: &Dom) -> Ddm {
        if *k == self.domain {
            return self.clone();
        }
        let mut m = self.map(|e| k.convert_from(e, &self.domain));
        m.domain = k.clone();
        m
    }

    /// The rows and columns at these places.
    pub fn select(&self, rows: &[usize], cols: &[usize]) -> Ddm {
        let of = |i: &usize| cols.iter().map(|j| self.rows[*i][*j].clone()).collect();
        Ddm::new(
            rows.iter().map(of).collect(),
            (rows.len(), cols.len()),
            &self.domain,
        )
    }

    /// `extract(rows, cols)`: a negative index counts from the end.
    pub fn extract(&self, rows: &[i64], cols: &[i64]) -> Ddm {
        let at = |i: i64, n: usize| {
            super::place(i, n)
                .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
        };
        let rows: Vec<usize> = rows.iter().map(|i| at(*i, self.shape.0)).collect();
        // (no row is looked at: no column is)
        if rows.is_empty() {
            return Ddm::new(vec![], (0, cols.len()), &self.domain);
        }
        let cols: Vec<usize> = cols.iter().map(|j| at(*j, self.shape.1)).collect();
        self.select(&rows, &cols)
    }

    pub fn transpose(&self) -> Ddm {
        let (m, n) = self.shape;
        let rows = (0..n)
            .map(|j| (0..m).map(|i| self.rows[i][j].clone()).collect())
            .collect();
        Ddm::new(rows, (n, m), &self.domain)
    }

    fn zip(&self, other: &Ddm, f: impl Fn(&El, &El) -> El) -> Ddm {
        let row = |(a, b): (&Vec<El>, &Vec<El>)| a.iter().zip(b).map(|(a, b)| f(a, b)).collect();
        self.with(self.rows.iter().zip(&other.rows).map(row).collect())
    }

    fn check(&self, op: &str, b: &Ddm, same: bool) {
        let shape = |s| shape_text(s);
        check(&self.domain, op, &b.domain, same, || {
            (shape(self.shape), shape(b.shape))
        });
    }

    pub fn add(&self, b: &Ddm) -> Ddm {
        self.check("+", b, self.shape == b.shape);
        self.zip(b, |x, y| self.domain.add(x, y))
    }

    pub fn sub(&self, b: &Ddm) -> Ddm {
        self.check("-", b, self.shape == b.shape);
        self.zip(b, |x, y| self.domain.sub(x, y))
    }

    pub fn neg(&self) -> Ddm {
        self.map(|x| self.domain.neg(x))
    }

    pub fn mul(&self, b: &El) -> Ddm {
        self.map(|x| self.domain.mul(x, b))
    }

    pub fn rmul(&self, b: &El) -> Ddm {
        self.map(|x| self.domain.mul(b, x))
    }

    pub fn mul_elementwise(&self, b: &Ddm) -> Ddm {
        if self.shape != b.shape || self.domain != b.domain {
            raise(ErrorKind::AssertionError, "");
        }
        self.zip(b, |x, y| self.domain.mul(x, y))
    }

    pub fn matmul(&self, b: &Ddm) -> Ddm {
        self.check("*", b, self.shape.1 == b.shape.0);
        let shape = (self.shape.0, b.shape.1);
        if let Some(rows) = kernels::mul(&self.rows, &b.rows, &self.domain) {
            return Ddm::new(rows, shape, &self.domain);
        }
        let mut c = Ddm::zeros(shape, &self.domain);
        imatmul(&mut c.rows, &self.rows, &b.rows, &self.domain);
        c
    }

    pub fn hstack(&self, others: &[&Ddm]) -> Ddm {
        let mut out = self.clone();
        for b in others {
            if b.shape.0 != out.shape.0 || b.domain != out.domain {
                raise(ErrorKind::AssertionError, "");
            }
            out.shape.1 += b.shape.1;
            for (row, more) in out.rows.iter_mut().zip(&b.rows) {
                row.extend(more.iter().cloned());
            }
        }
        out
    }

    pub fn vstack(&self, others: &[&Ddm]) -> Ddm {
        let mut out = self.clone();
        for b in others {
            if b.shape.1 != out.shape.1 || b.domain != out.domain {
                raise(ErrorKind::AssertionError, "");
            }
            out.shape.0 += b.shape.0;
            out.rows.extend(b.rows.iter().cloned());
        }
        out
    }

    pub fn nnz(&self) -> usize {
        self.rows
            .iter()
            .flatten()
            .filter(|e| truthy(&self.domain, e))
            .count()
    }

    pub fn rref(&self) -> (Ddm, Vec<usize>) {
        if let Some((rows, pivots)) = kernels::rref(&self.rows, &self.domain) {
            return (self.with(rows), pivots);
        }
        let mut b = self.clone();
        let k = &self.domain;
        let pivots = irref(&mut b.rows, k, k.is_rr() || k.is_cc());
        (b, pivots)
    }

    pub fn rref_den(&self) -> (Ddm, El, Vec<usize>) {
        if let Some((rows, den, pivots)) = kernels::rref_den(&self.rows, &self.domain) {
            return (self.with(rows), den, pivots);
        }
        let mut b = self.clone();
        let (den, pivots) = irref_den(&mut b.rows, &self.domain);
        (b, den, pivots)
    }

    pub fn nullspace_from_rref(&self, pivots: Option<&[usize]>) -> (Ddm, Vec<usize>) {
        let (_, n) = self.shape;
        let k = &self.domain;
        let found;
        let pivots = match pivots {
            Some(p) => p,
            None => {
                let mut v: Vec<usize> = Vec::new();
                for row in &self.rows {
                    let from = v.last().map_or(0, |p| p + 1);
                    v.extend((from..n).find(|j| row[*j].truthy()));
                }
                found = v;
                &found
            }
        };
        if pivots.is_empty() {
            return (Ddm::eye((n, n), k), (0..n).collect());
        }
        let pivot = self.rows[0][pivots[0]].clone();
        let nonpivots: Vec<usize> = (0..n).filter(|i| !pivots.contains(i)).collect();
        let basis: Rows = nonpivots
            .iter()
            .map(|&i| {
                let mut vec = vec![k.zero(); n];
                vec[i] = pivot.clone();
                for (ii, &jj) in pivots.iter().enumerate() {
                    vec[jj] = k.sub(&vec[jj], &self.rows[ii][i]);
                }
                vec
            })
            .collect();
        (Ddm::new(basis.clone(), (basis.len(), n), k), nonpivots)
    }

    pub fn nullspace(&self) -> (Ddm, Vec<usize>) {
        let (rref, pivots) = self.rref();
        rref.nullspace_from_rref(Some(&pivots))
    }

    pub fn det(&self) -> El {
        self.square("Determinant of non-square matrix");
        if let Some(d) = kernels::det(&self.rows, &self.domain) {
            return d;
        }
        idet(&mut self.rows.clone(), &self.domain)
    }

    fn square(&self, message: &str) {
        if self.shape.0 != self.shape.1 {
            raise(ErrorKind::DMNonSquareMatrixError, message.to_string());
        }
    }

    pub fn inv(&self) -> Ddm {
        self.square("Determinant of non-square matrix");
        match iinv(&self.rows, &self.domain) {
            Some(rows) => self.with(rows),
            None => self.clone(),
        }
    }

    pub fn lu(&self) -> (Ddm, Ddm, Vec<(usize, usize)>) {
        let m = self.shape.0;
        let mut u = self.clone();
        let mut l = Ddm::eye((m, m), &self.domain);
        let swaps = ilu_split(&mut l.rows, &mut u.rows, &self.domain);
        (l, u, swaps)
    }

    fn fflu_steps(&self) -> (Rows, Vec<usize>) {
        let (rows, cols) = self.shape;
        let k = &self.domain;
        let zero = k.zero();
        let mut lu = self.rows.clone();
        let mut perm: Vec<usize> = (0..rows).collect();
        let mut rank = 0;
        for j in 0..rows.min(cols) {
            let Some(pivot_row) = (rank..rows).find(|&i| lu[i][j] != zero) else {
                continue;
            };
            lu.swap(rank, pivot_row);
            perm.swap(rank, pivot_row);
            let pivot = lu[rank][j].clone();
            let denominator = match rank {
                0 => k.one(),
                r => lu[r - 1][r - 1].clone(),
            };
            for i in rank + 1..rows {
                let multiplier = lu[i][j].clone();
                for c in j + 1..cols {
                    let n = k.sub(&k.mul(&pivot, &lu[i][c]), &k.mul(&lu[rank][c], &multiplier));
                    lu[i][c] = k.exquo(&n, &denominator);
                }
            }
            rank += 1;
        }
        (lu, perm)
    }

    /// `(P, L, D, U)`.
    pub fn fflu(&self) -> [Ddm; 4] {
        let (rows, cols) = self.shape;
        let k = &self.domain;
        let zero = k.zero();
        let (mut u, perm) = self.fflu_steps();
        let square = || Ddm::zeros((rows, rows), k);
        let mut p = square();
        for (i, pi) in perm.iter().enumerate() {
            p.rows[i][*pi] = k.one();
        }
        let mut l = square();
        let (mut i, mut j) = (0, 0);
        while i < rows && j < cols {
            if u[i][j] != zero {
                l.rows[i][i] = u[i][j].clone();
                for r in i + 1..rows {
                    l.rows[r][i] = std::mem::replace(&mut u[r][j], k.zero());
                }
                i += 1;
            }
            j += 1;
        }
        for i in i..rows {
            l.rows[i][i] = k.one();
        }
        let mut d = square();
        if rows >= 1 {
            d.rows[0][0] = l.rows[0][0].clone();
        }
        for i in 1..rows {
            d.rows[i][i] = k.mul(&l.rows[i - 1][i - 1], &l.rows[i][i]);
        }
        [p, l, d, self.with(u)]
    }

    pub fn qr(&self) -> (Ddm, Ddm) {
        let (rows, cols) = self.shape;
        let k = &self.domain;
        let small = rows.min(cols);
        let mut q = self.clone();
        let mut r = Ddm::zeros((small, cols), k);
        if !k.is_field() {
            raise(
                ErrorKind::DMDomainError,
                "QR decomposition requires a field (e.g. QQ).",
            );
        }
        let dot = |q: &Ddm, i: usize, j: usize| {
            let items: Vec<El> = q.rows.iter().map(|r| k.mul(&r[i], &r[j])).collect();
            k.sum(&items)
        };
        let zero = k.zero();
        for j in 0..cols {
            for i in 0..j.min(rows) {
                let dot_ii = dot(&q, i, i);
                if dot_ii != zero {
                    r.rows[i][j] = k.truediv(&dot(&q, i, j), &dot_ii);
                    for row in &mut q.rows {
                        row[j] = k.sub(&row[j], &k.mul(&r.rows[i][j], &row[i]));
                    }
                }
            }
            if j < rows && dot(&q, j, j) != zero {
                r.rows[j][j] = k.one();
            }
        }
        let all: Vec<usize> = (0..rows).collect();
        (q.select(&all, &all[..small]), r)
    }

    pub fn lu_solve(&self, b: &Ddm) -> Ddm {
        self.check("lu_solve", b, self.shape.0 == b.shape.0);
        if !self.domain.is_field() {
            raise(ErrorKind::DMDomainError, "lu_solve requires a field");
        }
        let (l, u, swaps) = self.lu();
        let mut x = Ddm::zeros((self.shape.1, b.shape.1), &self.domain);
        ilu_solve(&mut x.rows, &l.rows, &u.rows, &swaps, &b.rows, &self.domain);
        x
    }

    pub fn charpoly(&self) -> Vec<El> {
        self.square("Charpoly of non-square matrix");
        if let Some(f) = kernels::charpoly(&self.rows, &self.domain) {
            return f;
        }
        if let Some(f) = crate::matrices::detpoly::charpoly(&self.rows) {
            return f;
        }
        let v = berk(&self.rows, &self.domain);
        v.into_iter().map(|mut r| r.remove(0)).collect()
    }

    fn zero_where(&self, at: impl Fn(usize, usize) -> bool) -> bool {
        let zero = self.domain.zero();
        let row =
            |(i, r): (usize, &Vec<El>)| r.iter().enumerate().all(|(j, e)| !at(i, j) || *e == zero);
        self.rows.iter().enumerate().all(row)
    }

    pub fn is_zero_matrix(&self) -> bool {
        self.zero_where(|_, _| true)
    }

    pub fn is_upper(&self) -> bool {
        self.zero_where(|i, j| j < i)
    }

    pub fn is_lower(&self) -> bool {
        self.zero_where(|i, j| j > i)
    }

    pub fn diagonal(&self) -> Vec<El> {
        let n = self.shape.0.min(self.shape.1);
        (0..n).map(|i| self.rows[i][i].clone()).collect()
    }
}

/// `a / b` in the way of Python; `int / int` is a float there.
fn div(k: &Dom, a: &El, b: &El) -> El {
    k.truediv(a, b)
}

/// `ddm_transpose`: `list(map(list, zip(*matrix)))`.
pub fn transpose(a: &[Vec<El>]) -> Rows {
    let n = a.iter().map(Vec::len).min().unwrap_or(0);
    (0..n)
        .map(|j| a.iter().map(|r| r[j].clone()).collect())
        .collect()
}

/// `ddm_imatmul`: `a += b*c`.
pub fn imatmul(a: &mut [Vec<El>], b: &[Vec<El>], c: &[Vec<El>], k: &Dom) {
    let ct = transpose(c);
    for (bi, ai) in b.iter().zip(a) {
        for (j, ctj) in ct.iter().enumerate() {
            let s = std::mem::replace(&mut ai[j], El::Int(rsympy_num::Int::ZERO));
            ai[j] = k.add_products(s, bi.iter().zip(ctj));
        }
    }
}

/// `ddm_irref`: the reduced row echelon form in place; the pivots.
pub fn irref(a: &mut [Vec<El>], k: &Dom, partial_pivot: bool) -> Vec<usize> {
    let m = a.len();
    if m == 0 {
        return vec![];
    }
    let n = a[0].len();
    let mut i = 0;
    let mut pivots = vec![];
    for j in 0..n {
        if partial_pivot {
            let size = |ip: usize| match (k, &a[ip][j]) {
                (Dom::CC(p), El::Cplx(z)) => {
                    let abs = rsympy_mpf::mpc_abs(z, *p, rsympy_mpf::Rnd::Nearest);
                    El::real(abs)
                }
                (_, e) => k.abs(e),
            };
            let real = match k {
                Dom::CC(p) => Dom::RR(*p),
                k => k.clone(),
            };
            let (mut best, mut top) = (i, size(i));
            for ip in i + 1..m {
                let s = size(ip);
                if real.cmp(&s, &top).is_gt() {
                    (best, top) = (ip, s);
                }
            }
            a.swap(i, best);
        }
        if !truthy(k, &a[i][j]) {
            match (i + 1..m).find(|&ip| truthy(k, &a[ip][j])) {
                Some(ip) => a.swap(i, ip),
                None => continue,
            }
        }
        let inv = k.pow(&a[i][j], -1);
        for e in &mut a[i][j..] {
            *e = k.mul(e, &inv);
        }
        let ai = a[i].clone();
        for (r, ak) in a.iter_mut().enumerate() {
            if r == i || !truthy(k, &ak[j]) {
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

/// `ddm_irref_den`: fraction-free; `(denom, pivots)`.
pub fn irref_den(a: &mut [Vec<El>], k: &Dom) -> (El, Vec<usize>) {
    let m = a.len();
    if m == 0 {
        return (k.one(), vec![]);
    }
    let n = a[0].len();
    let mut d: Option<El> = None;
    let divide = |e: El, d: &Option<El>| match d {
        Some(d) => k.exquo(&e, d),
        None => e,
    };
    let mut pivots: Vec<usize> = vec![];
    let mut no_pivots: Vec<usize> = vec![];
    let mut i = 0;
    for j in 0..n {
        if !truthy(k, &a[i][j]) {
            match (i + 1..m).find(|&ip| truthy(k, &a[ip][j])) {
                Some(ip) => a.swap(i, ip),
                None => {
                    no_pivots.push(j);
                    continue;
                }
            }
        }
        let aij = a[i][j].clone();
        if let Some(&first) = pivots.first() {
            let v = divide(k.mul(&aij, &a[0][first]), &d);
            for (ip, &jp) in pivots.iter().enumerate() {
                a[ip][jp] = v.clone();
            }
        }
        for &jnp in &no_pivots {
            for row in &mut a[..i] {
                if truthy(k, &row[jnp]) {
                    row[jnp] = divide(k.mul(&row[jnp], &aij), &d);
                }
            }
        }
        let ai = a[i].clone();
        for (jp, aj) in a.iter_mut().enumerate() {
            if jp == i {
                continue;
            }
            let ajj = aj[j].clone();
            for kp in j + 1..n {
                let e = k.sub(&k.mul(&aij, &aj[kp]), &k.mul(&ajj, &ai[kp]));
                aj[kp] = divide(e, &d);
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
        Some(&p) => a[0][p].clone(),
    };
    (denom, pivots)
}

/// `ddm_idet`: the determinant by Bareiss' method.
pub fn idet(a: &mut [Vec<El>], k: &Dom) -> El {
    let m = a.len();
    if m == 0 {
        return k.one();
    }
    let n = a[0].len();
    let mut uf = k.one();
    for c in 0..n.saturating_sub(1) {
        if !truthy(k, &a[c][c]) {
            match (c + 1..n).find(|&i| truthy(k, &a[i][c])) {
                Some(i) => {
                    a.swap(c, i);
                    uf = k.neg(&uf);
                }
                None => return k.zero(),
            }
        }
        let last = match c {
            0 => k.one(),
            c => a[c - 1][c - 1].clone(),
        };
        for i in c + 1..n {
            for j in c + 1..n {
                let e = k.sub(&k.mul(&a[i][j], &a[c][c]), &k.mul(&a[i][c], &a[c][j]));
                a[i][j] = k.exquo(&e, &last);
            }
        }
    }
    let last = a[m - 1].last().expect("a column").clone();
    k.mul(&uf, &last)
}

/// `ddm_iinv`: the inverse; `None` for a matrix without rows.
pub fn iinv(a: &[Vec<El>], k: &Dom) -> Option<Rows> {
    if !k.is_field() {
        raise(ErrorKind::DMDomainError, "Not a field");
    }
    let m = a.len();
    if m == 0 {
        return None;
    }
    let n = a[0].len();
    if m != n {
        raise(ErrorKind::DMNonSquareMatrixError, "");
    }
    let mut aug: Rows = a.to_vec();
    for (i, row) in aug.iter_mut().enumerate() {
        row.extend((0..n).map(|j| if i == j { k.one() } else { k.zero() }));
    }
    let pivots = match kernels::rref(&aug, k) {
        Some((rows, pivots)) => {
            aug = rows;
            pivots
        }
        None => irref(&mut aug, k, false),
    };
    if !pivots.into_iter().eq(0..n) {
        raise(
            ErrorKind::DMNonInvertibleMatrixError,
            "Matrix det == 0; not invertible.",
        );
    }
    Some(aug.into_iter().map(|mut r| r.split_off(n)).collect())
}

/// `ddm_ilu_split(L, U, K)`.
pub fn ilu_split(l: &mut [Vec<El>], u: &mut [Vec<El>], k: &Dom) -> Vec<(usize, usize)> {
    let m = u.len();
    if m == 0 {
        return vec![];
    }
    let n = u[0].len();
    let swaps = ilu(u, k);
    for i in 1..m {
        for j in 0..i.min(n) {
            l[i][j] = std::mem::replace(&mut u[i][j], k.zero());
        }
    }
    swaps
}

/// `ddm_ilu(a)`.
pub fn ilu(a: &mut [Vec<El>], k: &Dom) -> Vec<(usize, usize)> {
    let m = a.len();
    if m == 0 {
        return vec![];
    }
    let n = a[0].len();
    let mut swaps = vec![];
    for i in 0..m.min(n) {
        if !truthy(k, &a[i][i]) {
            match (i + 1..m).find(|&ip| truthy(k, &a[ip][i])) {
                Some(ip) => {
                    swaps.push((i, ip));
                    a.swap(i, ip);
                }
                None => continue,
            }
        }
        for j in i + 1..m {
            let l = div(k, &a[j][i], &a[i][i]);
            for c in i + 1..n {
                a[j][c] = k.sub(&a[j][c], &k.mul(&l, &a[i][c]));
            }
            a[j][i] = l;
        }
    }
    swaps
}

/// `ddm_ilu_solve(x, L, U, swaps, b)`.
pub fn ilu_solve(
    x: &mut [Vec<El>],
    l: &[Vec<El>],
    u: &[Vec<El>],
    swaps: &[(usize, usize)],
    b: &[Vec<El>],
    k: &Dom,
) {
    let m = u.len();
    if m == 0 {
        return;
    }
    let n = u[0].len();
    if b.len() != m {
        raise(ErrorKind::DMShapeError, "Shape mismtch");
    }
    let o = b[0].len();
    if m < n {
        raise(ErrorKind::NotImplementedError, "Underdetermined");
    }
    let mut b = b.to_vec();
    for &(i1, i2) in swaps {
        b.swap(i1, i2);
    }
    // Ly = b
    let mut y = vec![vec![k.zero(); o]; m];
    for c in 0..o {
        for i in 0..m {
            let mut rhs = b[i][c].clone();
            for j in 0..i {
                rhs = k.sub(&rhs, &k.mul(&l[i][j], &y[j][c]));
            }
            y[i][c] = rhs;
        }
    }
    let singular = || -> ! { raise(ErrorKind::DMNonInvertibleMatrixError, "") };
    if y[n..].iter().flatten().any(El::truthy) {
        singular();
    }
    // Ux = y
    for c in 0..o {
        for i in (0..n).rev() {
            if !truthy(k, &u[i][i]) {
                singular();
            }
            let mut rhs = y[i][c].clone();
            for j in i + 1..n {
                rhs = k.sub(&rhs, &k.mul(&u[i][j], &x[j][c]));
            }
            x[i][c] = div(k, &rhs, &u[i][i]);
        }
    }
}

/// `ddm_berk(M, K)`: the characteristic polynomial as a column.
pub fn berk(mat: &[Vec<El>], k: &Dom) -> Rows {
    let m = mat.len();
    if m == 0 {
        return vec![vec![k.one()]];
    }
    let n = mat[0].len();
    if m != n {
        raise(ErrorKind::DMShapeError, "Not square");
    }
    if n == 1 {
        return vec![vec![k.one()], vec![k.neg(&mat[0][0])]];
    }
    let minus_a = k.neg(&mat[0][0]);
    let r = vec![mat[0][1..].to_vec()];
    let c: Rows = mat[1..].iter().map(|row| vec![row[0].clone()]).collect();
    let a: Rows = mat[1..].iter().map(|row| row[1..].to_vec()).collect();
    let q = berk(&a, k);
    let mut t = vec![vec![k.zero(); n]; n + 1];
    for i in 0..n {
        t[i][i] = k.one();
        t[i + 1][i] = minus_a.clone();
    }
    let mut anc = c;
    for i in 2..=n {
        if i > 2 {
            let mut next = vec![vec![k.zero()]; anc.len()];
            imatmul(&mut next, &a, &anc, k);
            anc = next;
        }
        let mut ranc = vec![vec![k.zero()]];
        imatmul(&mut ranc, &r, &anc, k);
        for j in 0..=n - i {
            t[i + j][j] = k.neg(&ranc[0][0]);
        }
    }
    let mut out = vec![vec![k.zero()]; n + 1];
    imatmul(&mut out, &t, &q, k);
    out
}

/// Raises `NotPortedYet` for elements that are not of the domain: SymPy
/// computes with whatever the lists hold.
pub fn check_elements(rows: &[Vec<El>], k: &Dom) {
    if rows
        .iter()
        .flatten()
        .any(|e| elements_differ(e, k) && !tolerated(e, k))
    {
        not_ported("a DDM with elements of another domain");
    }
}
