//! `matrices/solvers.py`.

// The loops go over row and column numbers, as SymPy's do.
#![allow(clippy::needless_range_loop)]

use std::cell::RefCell;

use rsympy_poly::{Dom as K, El};

use super::determinant::IsZero;
use super::reductions::{ISZERO, SIMPLIFY};
use super::{Dom, Mat, MatClass, non_invertible, py_sum, sdm, simp, special};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::polys::domains::to_sympy;

fn size_mismatch(what: &str) -> ! {
    raise(ErrorKind::ShapeError, what)
}

impl Mat {
    /// `self.diagonal_solve(rhs)`.
    pub fn diagonal_solve(&self, rhs: &Mat) -> Mat {
        if self.is_diagonal() != Some(true) {
            raise(ErrorKind::TypeError, "Matrix should be diagonal");
        }
        if rhs.rows() != self.rows() {
            raise(ErrorKind::TypeError, "Size mismatch");
        }
        self.like(rhs.rows(), rhs.cols(), |i, j| {
            ops::div(&rhs.get(i, j), &self.get(i, i))
        })
    }

    fn check_triangular(&self, rhs: &Mat, lower: bool) {
        if !self.is_square() {
            raise(ErrorKind::NonSquareMatrixError, "Matrix must be square.");
        }
        if rhs.rows() != self.rows() {
            size_mismatch("Matrix size mismatch.");
        }
        if lower && !self.is_lower() {
            raise(ErrorKind::ValueError, "Matrix must be lower triangular.");
        }
        if !lower && !self.is_upper() {
            raise(ErrorKind::TypeError, "Matrix is not upper triangular.");
        }
    }

    /// `self.lower_triangular_solve(rhs)`, or upper.
    pub fn triangular_solve(&self, rhs: &Mat, lower: bool) -> Mat {
        self.check_triangular(rhs, lower);
        let n = self.rows();
        let order: Vec<usize> = if lower {
            (0..n).collect()
        } else {
            (0..n).rev().collect()
        };
        let sparse = self.cls.is_sparse();
        let entries = self.row_list();
        let mut x = if sparse {
            rhs.as_mutable()
        } else {
            special::zeros(MatClass::Dense, n, rhs.cols())
        };
        for j in 0..rhs.cols() {
            for &i in &order {
                let d = self.get(i, i);
                if sparse {
                    let mut row: Vec<_> = entries
                        .iter()
                        .filter(|(r, c, _)| *r == i && if lower { r > c } else { r < c })
                        .collect();
                    if !lower {
                        row.reverse();
                    }
                    for (_, u, v) in row {
                        let e = ops::sub(&x.get(i, j), &ops::mul(v, &x.get(*u, j)));
                        x.set(i, j, e);
                    }
                    let e = simp::dps(ops::div(&x.get(i, j), &d));
                    x.set(i, j, e);
                    continue;
                }
                if sdm::is_zero_value(&d) {
                    let kind = if lower {
                        ErrorKind::TypeError
                    } else {
                        ErrorKind::ValueError
                    };
                    raise(kind, "Matrix must be non-singular.");
                }
                let ks = if lower { 0..i } else { i + 1..n };
                let sum = py_sum(ks.map(|k| ops::mul(&self.get(i, k), &x.get(k, j))));
                let e = simp::dps(ops::div(&ops::sub(&rhs.get(i, j), &sum), &d));
                x.set(i, j, e);
            }
        }
        x.convert(self.cls)
    }

    /// The start of `_cholesky_solve` and `_LDLsolve`: the matrix, the right
    /// hand side and `hermitian`.
    fn positive_system(&self, rhs: &Mat) -> (Mat, Mat, bool) {
        if self.rows() < self.cols() {
            raise(
                ErrorKind::NotImplementedError,
                "Under-determined System. Try M.gauss_jordan_solve(rhs)",
            );
        }
        let mut hermitian = true;
        let mut reform = false;
        if self.is_symmetric(true) {
            hermitian = false;
        } else if self.is_hermitian() != Some(true) {
            reform = true;
        }
        if reform || self.fuzzy_positive_definite() == Some(false) {
            let h = self.adjoint();
            let m = h.matmul(self);
            let hermitian = !m.is_symmetric(true);
            return (m, h.matmul(rhs), hermitian);
        }
        (self.clone(), rhs.clone(), hermitian)
    }

    fn upper_of(&self, hermitian: bool) -> Mat {
        if hermitian {
            self.adjoint()
        } else {
            self.transpose()
        }
    }

    /// `self.cholesky_solve(rhs)`.
    pub fn cholesky_solve(&self, rhs: &Mat) -> Mat {
        let (m, rhs, hermitian) = self.positive_system(rhs);
        let l = m.cholesky(hermitian);
        let y = l.triangular_solve(&rhs, true);
        l.upper_of(hermitian).triangular_solve(&y, false)
    }

    /// The solution of a system of rational numbers with exactly one, which
    /// is the same however it is found: modulo primes, if that is less work.
    /// Also whether no leading minor is 0. `steps` counts what the way with
    /// fractions has to do for a row whose first entry is so far before the
    /// diagonal.
    fn solve_by_primes(&self, rhs: &Mat, steps: impl Fn(f64) -> f64) -> Option<(Mat, bool)> {
        let n = self.rows();
        let plain = |m: &Mat| !matches!(m.rep.dom(), Dom::EXRAW);
        if n < 8 || !self.is_square() || rhs.rows() != n || !plain(self) || !plain(rhs) {
            return None;
        }
        let mut rows = self.tolist();
        let widths = rows.iter().enumerate().map(|(i, r)| {
            let first = r.iter().position(|e| e.is_zero() != Some(true));
            i.saturating_sub(first.unwrap_or(i)) as f64
        });
        let other = widths.map(steps).sum();
        for (row, right) in rows.iter_mut().zip(rhs.tolist()) {
            row.extend(right);
        }
        let number = |e: &Expr| e.as_rational().map(El::Rat);
        let rows: Option<Vec<Vec<El>>> = rows
            .iter()
            .map(|r| r.iter().map(number).collect())
            .collect();
        let (x, leading) = rsympy_poly::matrices::solve(&rows?, other)?;
        let x = x.iter().flatten().map(|e| to_sympy(&K::QQ, e)).collect();
        Some((Mat::new(rhs.cls, n, rhs.cols(), x), leading))
    }

    /// `self.LDLsolve(rhs)`.
    pub fn ldl_solve(&self, rhs: &Mat) -> Mat {
        let (m, rhs, hermitian) = self.positive_system(rhs);
        let cols = rhs.cols() as f64;
        // (else a pivot is 0, by which SymPy divides: also one that a sparse
        // matrix starts without)
        let whole = |i: usize| !m.cls.is_sparse() || m.get(i, i).is_zero() != Some(true);
        if (0..m.rows()).all(whole)
            && let Some((x, true)) = m.solve_by_primes(&rhs, |w| 2.0 * cols * w)
        {
            return x.convert(m.cls);
        }
        let (l, d) = m.ldl(hermitian);
        let y = l.triangular_solve(&rhs, true);
        l.upper_of(hermitian)
            .triangular_solve(&d.diagonal_solve(&y), false)
    }

    /// `self.LUsolve(rhs)`.
    pub fn lu_solve(&self, rhs: &Mat) -> Mat {
        self.lu_solve_with(rhs, ISZERO)
    }

    /// `self.LUsolve(rhs, iszerofunc)`.
    pub fn lu_solve_with(&self, rhs: &Mat, iszero: IsZero) -> Mat {
        if rhs.rows() != self.rows() {
            size_mismatch("``M`` and ``rhs`` must have the same number of rows.");
        }
        let (m, n) = self.shape();
        if m < n {
            raise(
                ErrorKind::NotImplementedError,
                "Underdetermined systems not supported.",
            );
        }
        let cols = rhs.cols() as f64;
        if let Some((x, _)) = self.solve_by_primes(rhs, |w| w * w + cols * w) {
            return x;
        }
        let Some((a, perm)) =
            catch_kind(ErrorKind::ValueError, || self.lu_simple(iszero, None, true))
        else {
            non_invertible();
        };
        let mut b = rhs.tolist();
        for (i, j) in perm {
            b.swap(i, j);
        }
        let eliminate = |b: &mut Vec<Vec<Expr>>, i: usize, j: usize| {
            let scale = a.get(i, j);
            for k in 0..rhs.cols() {
                b[i][k] = sdm::stored(simp::dps(ops::sub(&b[i][k], &ops::mul(&scale, &b[j][k]))));
            }
        };
        for i in 0..m {
            for j in 0..i.min(n) {
                eliminate(&mut b, i, j);
            }
        }
        if m > n {
            if b[n..].iter().flatten().any(|e| e.is_zero() != Some(true)) {
                raise(ErrorKind::ValueError, "The system is inconsistent.");
            }
            b.truncate(n);
        }
        for i in (0..n).rev() {
            for j in i + 1..n {
                eliminate(&mut b, i, j);
            }
            let scale = a.get(i, i).powi(-1);
            for e in &mut b[i] {
                *e = simp::dps(ops::mul(&scale, e));
            }
        }
        let flat = b.into_iter().flatten().collect();
        Mat::new(rhs.cls, n, rhs.cols(), flat)
    }

    /// `self.QRsolve(b)`.
    pub fn qr_solve(&self, b: &Mat) -> Mat {
        let (q, r) = self.qr(true);
        let y = q.transpose().matmul(b);
        let n = r.rows();
        let mut x: Vec<Mat> = Vec::new();
        for j in (0..n).rev() {
            let mut tmp = y.row(j);
            for k in j + 1..n {
                let rjk = r.get(j, k);
                if rjk.is_cls(C::NaN) {
                    // nan times a matrix is nan, and that is no matrix
                    raise(ErrorKind::TypeError, "unsupported operand type(s) for +");
                }
                tmp = tmp.sub(&x[n - 1 - k].scalar_rmul(&rjk));
            }
            if !simp::intermediate(false) {
                tmp = tmp.applyfunc(&mut simp::expand_mul);
            }
            x.push(tmp.scalar_div(&r.get(j, j)));
        }
        x.reverse();
        let x = Mat::vstack(self.cls, &x);
        if n == 0 || simp::intermediate(false) {
            return x;
        }
        // (expand_mul gives immutable matrices)
        let cls = if y.cls.is_sparse() {
            MatClass::ImmutableSparse
        } else {
            MatClass::ImmutableDense
        };
        x.convert(cls)
    }

    /// `self.gauss_jordan_solve(B, freevar=True)`.
    pub fn gauss_jordan_solve(&self, b: &Mat) -> (Mat, Mat, Vec<usize>) {
        let aug = Mat::hstack(self.cls, &[self.clone(), b.clone()]);
        let n = b.cols();
        if n == 0 {
            not_ported("gauss_jordan_solve without right hand sides");
        }
        let (row, all) = aug.shape();
        let col = all - n;
        let (a, pivots) = aug.rref(ISZERO, SIMPLIFY, true);
        let (a, v) = (a.block(0..row, 0..col), a.block(0..row, col..all));
        let pivots: Vec<usize> = pivots.into_iter().filter(|p| *p < col).collect();
        let rank = pivots.len();
        let free: Vec<usize> = (0..col).filter(|c| !pivots.contains(c)).collect();
        if v.block(rank..row, 0..n).is_zero_matrix() != Some(true) {
            raise(ErrorKind::ValueError, "Linear system has no solution");
        }
        // uniquely_named_symbol('tau', [aug], compare=without the digits)
        let mut name = "tau".to_string();
        let used: Vec<String> = aug
            .free_symbols()
            .iter()
            .map(|x| {
                let x = crate::printing::str::sstr(x);
                x.trim_end_matches(|c: char| c.is_ascii_digit()).to_string()
            })
            .collect();
        while used.contains(&name) {
            name.insert(0, '_');
        }
        let tau = (0..(col - rank) * n)
            .map(|k| crate::symbol::symbol(&format!("{name}{k}")))
            .collect();
        let tau = Mat::new(MatClass::Dense, col - rank, n, tau);
        let vv = a.extract(&(0..rank).collect::<Vec<_>>(), &free);
        let vt = v.block(0..rank, 0..n);
        let sol = Mat::vstack(MatClass::Dense, &[vt.sub(&vv.matmul(&tau)), tau.clone()]);
        let mut out = vec![Vec::new(); col];
        for (k, to) in pivots.iter().chain(&free).enumerate() {
            out[*to] = sol.row(k).flat();
        }
        let out = Mat::new(MatClass::Dense, col, n, out.into_iter().flatten().collect());
        (out.convert(self.cls), tau.convert(self.cls), free)
    }

    /// `self.pinv_solve(B, arbitrary_matrix)`.
    pub fn pinv_solve(&self, b: &Mat, arbitrary: &Mat) -> Mat {
        let pinv = self.pinv("RD");
        let n = self.cols();
        let e = special::eye(MatClass::Dense, n, n);
        pinv.matmul(b)
            .add(&e.sub(&pinv.matmul(self)).matmul(arbitrary))
    }

    /// The matrix of `Dummy` symbols that `pinv_solve(B)` takes.
    pub fn arbitrary_matrix(&self, b: &Mat) -> Mat {
        // symbols('w:{}_:{}'.format(rows, cols), cls=Dummy)
        let (rows, cols) = (self.cols(), b.cols());
        let mut w = Vec::new();
        for r in 0..rows {
            for c in 0..cols {
                w.push(crate::symbol::dummy(Some(&format!("w{r}_{c}")), &[]));
            }
        }
        self.like(rows, cols, |i, j| w[j * rows + i].clone())
    }

    /// `self.cramer_solve(rhs, det_method)`.
    pub fn cramer_solve(&self, rhs: &Mat, det_method: &str) -> Mat {
        // (the matrices differ in one column, and share many submatrices)
        let known = RefCell::new(super::determinant::Minors::default());
        self.cramer_solve_with(rhs, &|m| match det_method {
            "bird" => m.det_bird(),
            "laplace" => m.det_laplace_with(&mut known.borrow_mut()),
            other => m.det(other),
        })
    }

    /// `self.cramer_solve(rhs, det)` for a function.
    pub fn cramer_solve_with(&self, rhs: &Mat, det: &dyn Fn(Mat) -> Expr) -> Mat {
        let d = det(self.clone());
        let mut x = special::zeros(MatClass::Dense, rhs.rows(), rhs.cols());
        for sol in 0..rhs.cols() {
            for col in 0..rhs.rows() {
                let m = self.like(self.rows(), self.cols(), |i, j| {
                    if j == col {
                        rhs.get(i, sol)
                    } else {
                        self.get(i, j)
                    }
                });
                x.set(col, sol, ops::div(&det(m), &d));
            }
        }
        x.convert(self.cls)
    }

    /// `self.solve(rhs, method)`; `None` is the class's own default.
    pub fn solve(&self, rhs: &Mat, method: Option<&str>) -> Mat {
        if self.cls.is_sparse() {
            if !self.is_square() {
                raise(
                    ErrorKind::ValueError,
                    if self.rows() < self.cols() {
                        "Under-determined system."
                    } else {
                        "For over-determined system, M, having more rows than columns, try \
                         M.solve_least_squares(rhs)."
                    },
                );
            }
            return self.inv(Some(method.unwrap_or("LDL")), false).matmul(rhs);
        }
        match method.unwrap_or("GJ") {
            "GJ" | "GE" => {
                let solved = catch_kind(ErrorKind::ValueError, || self.gauss_jordan_solve(rhs));
                match solved {
                    Some((x, tau, _)) if tau.is_empty() => x,
                    Some(_) => raise(
                        ErrorKind::NonInvertibleMatrixError,
                        "Matrix det == 0; not invertible. Try ``M.gauss_jordan_solve(rhs)`` to \
                         obtain a parametric solution.",
                    ),
                    None => non_invertible(),
                }
            }
            "LU" => self.lu_solve(rhs),
            "CH" => self.cholesky_solve(rhs),
            "QR" => self.qr_solve(rhs),
            "LDL" => self.ldl_solve(rhs),
            "PINV" => self.pinv_solve(rhs, &self.arbitrary_matrix(rhs)),
            "CRAMER" => self.cramer_solve(rhs, "laplace"),
            m => self.inv(Some(m), false).matmul(rhs),
        }
    }

    /// `self.solve_least_squares(rhs, method)`.
    pub fn solve_least_squares(&self, rhs: &Mat, method: Option<&str>) -> Mat {
        if self.cls.is_sparse() {
            let t = self.transpose();
            let inv = t.matmul(self).inv(Some(method.unwrap_or("LDL")), false);
            return inv.matmul(&t).matmul(rhs);
        }
        match method.unwrap_or("CH") {
            "CH" => self.cholesky_solve(rhs),
            "QR" => self.qr_solve(rhs),
            "LDL" => self.ldl_solve(rhs),
            "PINV" => self.pinv_solve(rhs, &self.arbitrary_matrix(rhs)),
            m => {
                let t = self.adjoint();
                t.matmul(self).solve(&t.matmul(rhs), Some(m))
            }
        }
    }

    /// `self.berkowitz()`: the tuples of coefficients.
    pub fn berkowitz(&self) -> Vec<Vec<Expr>> {
        let mut out = vec![vec![s::one()]];
        if self.is_empty() {
            return out;
        }
        if !self.is_square() {
            super::non_square();
        }
        let big = self.rows();
        let mut a = self.clone();
        let mut transforms = Vec::new();
        for n in (2..=big).rev() {
            let k = n - 1;
            let r = a.block(k..n, 0..k).neg();
            let c = a.block(0..k, k..n);
            let corner = ops::neg(&a.get(k, k));
            a = a.block(0..k, 0..k);
            let mut items = vec![c];
            for i in 0..n - 2 {
                items.push(a.matmul(&items[i]));
            }
            let mut col = vec![s::one(), corner];
            col.extend(items.iter().map(|b| r.matmul(b).get(0, 0)));
            transforms.push(Mat::from_fn(MatClass::Dense, n + 1, n, |i, j| {
                if i < j { s::zero() } else { col[i - j].clone() }
            }));
        }
        transforms.reverse();
        let mut poly = Mat::new(self.cls, 2, 1, vec![s::one(), ops::neg(&a.get(0, 0))]);
        out.push(poly.flat());
        for t in transforms {
            poly = t.matmul(&poly);
            out.push(poly.flat());
        }
        out
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// The solutions modulo primes are those with fractions.
    pub(crate) fn by_primes_as_with_fractions() {
        let mut seed = 11_u64;
        let mut next = |n: i64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as i64 % n
        };
        let mut done = [0; 2];
        for round in 0..60_usize {
            let n = 8 + round % 5;
            let cls = [MatClass::Dense, MatClass::Sparse][round % 2];
            let mut m = vec![vec![s::zero(); n]; n];
            for i in 0..n {
                for j in 0..=i {
                    if i - j < 1 + round % 6 {
                        let e = ops::div(&Expr::integer(next(9) - 4), &Expr::integer(1 + next(3)));
                        (m[i][j], m[j][i]) = (e.clone(), e);
                    }
                }
                if round % 3 == 0 {
                    m[i][n - 1 - i] = Expr::integer(next(5));
                }
            }
            let m = Mat::new(cls, n, n, m.into_iter().flatten().collect());
            let b: Vec<Expr> = (0..2 * n).map(|_| Expr::integer(next(7))).collect();
            let b = Mat::new(cls, n, 2, b);
            let same = |x: &Mat, a: &Mat| a.matmul(x).flat() == b.flat();
            // (each way is asked for more work than it would cost)
            if let Some((x, leading)) = m.solve_by_primes(&b, |_| 1e9) {
                assert!(same(&x, &m), "{:?}", m.flat());
                assert_eq!(m.lu_solve(&b).flat(), x.flat());
                done[0] += 1;
                if leading && m.is_symmetric(true) && (0..n).all(|i| m.get(i, i) != s::zero()) {
                    let (l, d) = m.ldl(false);
                    let y = l.triangular_solve(&b, true);
                    let y = l.transpose().triangular_solve(&d.diagonal_solve(&y), false);
                    assert_eq!(y.flat(), x.flat(), "{:?}", m.flat());
                    done[1] += 1;
                }
            }
        }
        assert!(done[0] > 30 && done[1] > 10, "{done:?}");
    }
}
