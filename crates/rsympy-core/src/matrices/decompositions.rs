//! `matrices/decompositions.py`.

// The loops go over row and column numbers, as SymPy's do.
#![allow(clippy::needless_range_loop)]

use super::determinant::{IsZero, Pivot, Simp, find_reasonable_pivot_naive};
use super::reductions::SIMPLIFY;
use super::sdm::stored;
use super::{Mat, MatClass, simp, special};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::{self, misc::sqrt};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

type Rows = Vec<Vec<Expr>>;

fn from_rows(cls: MatClass, rows: usize, cols: usize, v: Rows) -> Mat {
    // The dense matrix they are collected in chooses the domain
    Mat::new(
        MatClass::Dense,
        rows,
        cols,
        v.into_iter().flatten().collect(),
    )
    .convert(cls)
}

/// `sum(terms)`, Python's.
fn sum(terms: impl Iterator<Item = Expr>) -> Expr {
    super::py_sum(terms)
}

/// `a*conjugate(b)`, or `a*b`.
fn times_conj(a: &Expr, b: &Expr, hermitian: bool) -> Expr {
    if hermitian {
        ops::mul(a, &b.conjugate())
    } else {
        ops::mul(a, b)
    }
}

fn not_positive() -> ! {
    raise(
        ErrorKind::NonPositiveDefiniteMatrixError,
        "Matrix must be positive-definite",
    )
}

impl Mat {
    /// `self.rank_decomposition()`.
    pub fn rank_decomposition(&self) -> (Mat, Mat) {
        self.rank_decomposition_with(&simp::iszero, SIMPLIFY)
    }

    /// `self.rank_decomposition(iszerofunc, simplify)`.
    pub fn rank_decomposition_with(&self, iszero: IsZero, simpfunc: Simp) -> (Mat, Mat) {
        let (f, pivots) = self.rref(iszero, simpfunc, true);
        let c = self.extract(&(0..self.rows()).collect::<Vec<_>>(), &pivots);
        (c, f.block(0..pivots.len(), 0..f.cols()))
    }

    /// `self.liupc()`: the sparsity pattern and the elimination tree.
    pub fn liupc(&self) -> (Vec<Vec<usize>>, Vec<usize>) {
        let n = self.rows();
        let mut r = vec![Vec::new(); n];
        for (i, c, _) in self.row_list() {
            if c <= i {
                r[i].push(c);
            }
        }
        let mut parent = vec![n; n];
        let mut virt = vec![n; n];
        for (i, row) in r.iter().enumerate() {
            for c in &row[..row.len().saturating_sub(1)] {
                let mut c = *c;
                while virt[c] < i {
                    c = std::mem::replace(&mut virt[c], i);
                }
                if virt[c] == n {
                    virt[c] = i;
                    parent[c] = i;
                }
            }
        }
        (r, parent)
    }

    /// `self.row_structure_symbolic_cholesky()`.
    pub fn row_structure_symbolic_cholesky(&self) -> Vec<Vec<usize>> {
        let (r, parent) = self.liupc();
        let n = r.len();
        let mut lrow = r.clone();
        for k in 0..n {
            for start in &r[k] {
                let mut j = *start;
                while j != n && j != k {
                    lrow[k].push(j);
                    j = parent[j];
                }
            }
            lrow[k].sort_unstable();
            lrow[k].dedup();
        }
        lrow
    }

    fn check_hermitian(&self, hermitian: bool) {
        if !self.is_square() {
            raise(ErrorKind::NonSquareMatrixError, "Matrix must be square.");
        }
        if hermitian && self.is_hermitian() != Some(true) {
            raise(ErrorKind::ValueError, "Matrix must be Hermitian.");
        }
        if !hermitian && !self.is_symmetric(true) {
            raise(ErrorKind::ValueError, "Matrix must be symmetric.");
        }
    }

    /// `self.cholesky(hermitian)`.
    pub fn cholesky(&self, hermitian: bool) -> Mat {
        self.check_hermitian(hermitian);
        let n = self.rows();
        let mut l: Rows = vec![vec![s::zero(); n]; n];
        if self.cls.is_sparse() {
            let rows = self.row_structure_symbolic_cholesky();
            for i in 0..n {
                for &j in &rows[i] {
                    let mut summ = s::zero();
                    if i != j {
                        l[i][j] = stored(self.get(i, j));
                        'outer: for &p1 in &rows[i] {
                            if p1 < j {
                                for &p2 in &rows[j] {
                                    if p2 >= j {
                                        continue 'outer;
                                    }
                                    if p1 == p2 {
                                        let t = times_conj(&l[i][p1], &l[j][p1], hermitian);
                                        summ = ops::add(&summ, &t);
                                    }
                                }
                                break;
                            }
                        }
                        let e = ops::div(&ops::sub(&l[i][j], &summ), &l[j][j]);
                        l[i][j] = stored(simp::dps_expand(&e));
                    } else {
                        for &k in rows[j].iter().take_while(|k| **k < j) {
                            let t = if hermitian {
                                times_conj(&l[j][k], &l[j][k], true)
                            } else {
                                l[j][k].powi(2)
                            };
                            summ = ops::add(&summ, &t);
                        }
                        let c = simp::dps_expand(&ops::sub(&self.get(j, j), &summ));
                        if hermitian && c.is_positive() == Some(false) {
                            not_positive();
                        }
                        l[j][j] = stored(sqrt(&c, None));
                    }
                }
            }
            return from_rows(self.cls, n, n, l);
        }
        for i in 0..n {
            for j in 0..i {
                let t = sum((0..j).map(|k| times_conj(&l[i][k], &l[j][k], hermitian)));
                l[i][j] = stored(ops::mul(
                    &simp::invert(&l[j][j]),
                    &ops::sub(&self.get(i, j), &t),
                ));
            }
            let t = sum((0..i).map(|k| {
                if hermitian {
                    times_conj(&l[i][k], &l[i][k], true)
                } else {
                    l[i][k].powi(2)
                }
            }));
            let lii2 = ops::sub(&self.get(i, i), &t);
            if hermitian && lii2.is_positive() == Some(false) {
                not_positive();
            }
            l[i][i] = stored(sqrt(&lii2, None));
        }
        from_rows(self.cls, n, n, l)
    }

    /// `self.LDLdecomposition(hermitian)`.
    pub fn ldl(&self, hermitian: bool) -> (Mat, Mat) {
        self.check_hermitian(hermitian);
        let n = self.rows();
        let mut l: Rows = special::eye(MatClass::Dense, n, n).tolist();
        let mut d: Rows = vec![vec![s::zero(); n]; n];
        let square = |x: &Expr, dk: &Expr| {
            if hermitian {
                ops::mul(&times_conj(x, x, true), dk)
            } else {
                ops::mul(&x.powi(2), dk)
            }
        };
        if self.cls.is_sparse() {
            let rows = self.row_structure_symbolic_cholesky();
            for i in 0..n {
                for &j in &rows[i] {
                    let mut summ = s::zero();
                    if i != j {
                        l[i][j] = stored(self.get(i, j));
                        for &p1 in rows[i].iter().take_while(|p| **p < j) {
                            for &p2 in rows[j].iter().take_while(|p| **p < j) {
                                if p1 == p2 {
                                    let t = times_conj(&l[i][p1], &l[j][p1], hermitian);
                                    summ = ops::add(&summ, &ops::mul(&t, &d[p1][p1]));
                                }
                            }
                        }
                        let e = ops::div(&ops::sub(&l[i][j], &summ), &d[j][j]);
                        l[i][j] = stored(simp::dps_expand(&e));
                    } else {
                        for &k in rows[i].iter().take_while(|k| **k < i) {
                            summ = ops::add(&summ, &square(&l[i][k], &d[k][k]));
                        }
                        d[i][i] = stored(simp::dps_expand(&ops::sub(&self.get(i, i), &summ)));
                        if hermitian && d[i][i].is_positive() == Some(false) {
                            not_positive();
                        }
                    }
                }
            }
        } else {
            for i in 0..n {
                for j in 0..i {
                    let t = sum((0..j)
                        .map(|k| ops::mul(&times_conj(&l[i][k], &l[j][k], hermitian), &d[k][k])));
                    l[i][j] = stored(ops::mul(
                        &simp::invert(&d[j][j]),
                        &ops::sub(&self.get(i, j), &t),
                    ));
                }
                let t = sum((0..i).map(|k| square(&l[i][k], &d[k][k])));
                d[i][i] = stored(ops::sub(&self.get(i, i), &t));
                if hermitian && d[i][i].is_positive() == Some(false) {
                    not_positive();
                }
            }
        }
        (from_rows(self.cls, n, n, l), from_rows(self.cls, n, n, d))
    }

    /// `self.LUdecomposition()`: L, U and the swaps.
    pub fn lu(
        &self,
        iszero: IsZero,
        simpfunc: Option<Simp>,
        rankcheck: bool,
    ) -> (Mat, Mat, Vec<(usize, usize)>) {
        let (combined, p) = self.lu_simple(iszero, simpfunc, rankcheck);
        let (rows, cols) = combined.shape();
        let l = self.like(rows, rows, |i, j| {
            if i == j {
                s::one()
            } else if i > j && j < cols {
                combined.get(i, j)
            } else {
                s::zero()
            }
        });
        let u = self.like(rows, cols, |i, j| {
            if i > j { s::zero() } else { combined.get(i, j) }
        });
        (l, u, p)
    }

    /// `self.LUdecomposition_Simple()`.
    pub fn lu_simple(
        &self,
        iszero: IsZero,
        simpfunc: Option<Simp>,
        rankcheck: bool,
    ) -> (Mat, Vec<(usize, usize)>) {
        let rank_error = || {
            raise(
                ErrorKind::ValueError,
                "Rank of matrix is strictly less than number of rows or columns. Pass keyword \
                 argument rankcheck=False to compute the LU decomposition of this matrix.",
            )
        };
        let (rows, cols) = self.shape();
        if rows == 0 || cols == 0 {
            return (special::zeros(self.cls, rows, cols), Vec::new());
        }
        let mut lu = self.tolist();
        let mut swaps = Vec::new();
        let done = |lu: Rows, swaps| (from_rows(self.cls.mutable(), rows, cols, lu), swaps);
        let mut pc = 0;
        for pr in 0..rows - 1 {
            let mut found = Default::default();
            while pc != cols {
                let col: Vec<Expr> = lu[pr..].iter().map(|r| r[pc].clone()).collect();
                found = find_reasonable_pivot_naive(&col, iszero, simpfunc);
                if found.at.is_some() {
                    break;
                }
                pc += 1;
            }
            if rankcheck && pc != pr {
                rank_error();
            }
            let Pivot {
                at,
                newly_determined,
                ..
            } = found;
            let Some((offset, _)) = at else {
                return done(lu, swaps);
            };
            for (i, val) in newly_determined {
                lu[pr + i][pc] = stored(val);
            }
            if offset != 0 {
                let other = pr + offset;
                swaps.push((pr, other));
                let (a, b) = lu.split_at_mut(other);
                let (a, b) = (&mut a[pr], &mut b[0]);
                a[..pr].swap_with_slice(&mut b[..pr]);
                a[pc..].swap_with_slice(&mut b[pc..]);
            }
            for row in pr + 1..rows {
                let f = simp::dps(ops::div(&lu[row][pc], &lu[pr][pc]));
                lu[row][pr] = stored(f.clone());
                for c in pc + 1..cols {
                    lu[row][c] =
                        stored(simp::dps(ops::sub(&lu[row][c], &ops::mul(&f, &lu[pr][c]))));
                }
            }
            if pr != pc {
                for row in &mut lu[pr + 1..] {
                    row[pc] = s::zero();
                }
            }
            pc += 1;
            if pc == cols {
                return done(lu, swaps);
            }
        }
        if rankcheck {
            let n = rows.min(cols) - 1;
            if iszero(&lu[n][n]) == Some(true) {
                rank_error();
            }
        }
        done(lu, swaps)
    }

    /// `self.LUdecompositionFF()`: P, L, DD and U.
    pub fn lu_ff(&self) -> [Mat; 4] {
        let (n, m) = self.shape();
        let mut u = self.tolist();
        let eye = || special::eye(MatClass::Sparse, n, n).tolist();
        let (mut l, mut p) = (eye(), eye());
        let mut dd = vec![vec![s::zero(); n]; n];
        let mut old = s::one();
        for k in 0..n.saturating_sub(1) {
            if k >= m {
                raise(
                    ErrorKind::IndexError,
                    format!("Index out of range: a[{k}]"),
                );
            }
            if super::sdm::is_zero_value(&u[k][k]) {
                let Some(kp) = (k + 1..n).find(|kp| super::sdm::nonzero(&u[*kp][k])) else {
                    raise(ErrorKind::ValueError, "Matrix is not full rank");
                };
                for (a, r) in [(&mut u, k..m), (&mut l, 0..k), (&mut p, 0..n)] {
                    let (x, y) = a.split_at_mut(kp);
                    x[k][r.clone()].swap_with_slice(&mut y[0][r]);
                }
            }
            let ukk = u[k][k].clone();
            l[k][k] = stored(ukk.clone());
            dd[k][k] = stored(ops::mul(&old, &ukk));
            for i in k + 1..n {
                let uik = u[i][k].clone();
                l[i][k] = stored(uik.clone());
                for j in k + 1..m {
                    let e = ops::sub(&ops::mul(&ukk, &u[i][j]), &ops::mul(&u[k][j], &uik));
                    u[i][j] = stored(ops::div(&e, &old));
                }
                u[i][k] = s::zero();
            }
            old = ukk;
        }
        if n == 0 {
            raise(ErrorKind::IndexError, "Index out of range: a[-1]");
        }
        dd[n - 1][n - 1] = stored(old);
        let sparse = |v| from_rows(MatClass::Sparse, n, n, v);
        [
            sparse(p),
            sparse(l),
            sparse(dd),
            from_rows(self.cls.mutable(), n, m, u),
        ]
    }

    /// `_QRdecomposition_optional(M, normalize)`.
    pub fn qr(&self, normalize: bool) -> (Mat, Mat) {
        let (rows, cols) = self.shape();
        let mut a = self.as_mutable();
        let mut r = vec![vec![s::zero(); cols]; cols];
        let mut ranked = Vec::new();
        let set_col = |a: &mut Mat, j: usize, v: &Mat| {
            for i in 0..rows {
                a.set(i, j, v.get(i, 0));
            }
        };
        for j in 0..cols {
            for i in 0..j {
                let qi = a.col(i);
                if qi.is_zero_matrix() == Some(true) {
                    continue;
                }
                let e = ops::div(&qi.dot(&a.col(j), Some(true)), &qi.dot(&qi, Some(true)));
                r[i][j] = stored(simp::dps_expand(&e));
                let v = a.col(j).sub(&qi.scalar_mul(&r[i][j]));
                set_col(&mut a, j, &v);
            }
            let mut v = a.col(j);
            if !simp::intermediate(false) {
                v = v.applyfunc(&mut simp::expand_mul);
            }
            set_col(&mut a, j, &v);
            if v.is_zero_matrix() != Some(true) {
                ranked.push(j);
                r[j][j] = s::one();
            }
        }
        let mut q = a.extract(&(0..rows).collect::<Vec<_>>(), &ranked);
        let mut r: Rows = ranked.iter().map(|i| r[*i].clone()).collect();
        if normalize {
            for (i, row) in r.iter_mut().enumerate() {
                let c = q.col(i);
                let norm = c.norm(super::properties::Ord::None);
                set_col(&mut q, i, &c.scalar_div(&norm));
                for e in row {
                    *e = ops::mul(e, &norm);
                }
            }
        }
        (
            q.convert(self.cls),
            from_rows(self.cls, ranked.len(), cols, r),
        )
    }

    /// `self.upper_hessenberg_decomposition()`.
    pub fn upper_hessenberg_decomposition(&self) -> (Mat, Mat) {
        if !self.is_square() {
            raise(ErrorKind::NonSquareMatrixError, "Matrix must be square.");
        }
        let n = self.cols();
        let mut h = self.as_mutable();
        let mut p = special::eye(h.cls, n, n);
        let two = Expr::integer(2);
        for j in 0..n.saturating_sub(2) {
            let mut u = h.block(j + 1..n, j..j + 1);
            if u.block(1..u.rows(), 0..1).is_zero_matrix() == Some(true) {
                continue;
            }
            let u0 = u.nth(0);
            let sign = functions::call(C::Sign, vec![u0.clone()]);
            let norm = u.norm(super::properties::Ord::None);
            let u0 = if super::sdm::is_zero_value(&sign) {
                ops::add(&u0, &norm)
            } else {
                ops::add(&u0, &ops::mul(&sign, &norm))
            };
            u.set(0, 0, u0);
            let v = u.scalar_div(&u.norm(super::properties::Ord::None));
            let vh = v.adjoint();
            let low = h.block(j + 1..n, 0..n);
            let t = v.scalar_rmul(&two).matmul(&vh.matmul(&low));
            h.copyin(j + 1, 0, &low.sub(&t));
            let v2 = v.scalar_rmul(&two);
            for m in [&mut h, &mut p] {
                let right = m.block(0..n, j + 1..n);
                let t = right.matmul(&v2).matmul(&vh);
                m.copyin(0, j + 1, &right.sub(&t));
            }
        }
        (h, p)
    }
}
