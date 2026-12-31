//! What `matrices/eigen.py` finds out without eigenvalues: positive and
//! negative definiteness, and bidiagonal forms by Householder reflections.

use super::determinant::find_reasonable_pivot;
use super::reductions::{ISZERO, SIMPLIFY};
use super::{Mat, special};
use crate::assume::fuzzy_and;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::misc::sqrt;
use crate::matrices::properties::Ord;
use crate::numbers::s;
use crate::ops;

impl Mat {
    /// `M`, or `M + M.H` if `M` is not known to be hermitian; `None` if it
    /// is not square.
    fn hermitian_part(&self) -> Option<Mat> {
        if self.is_hermitian() == Some(true) {
            return Some(self.clone());
        }
        self.is_square().then(|| self.add(&self.adjoint()))
    }

    /// `self.is_positive_definite`.
    pub fn is_positive_definite(&self) -> Option<bool> {
        let Some(m) = self.hermitian_part() else {
            return Some(false);
        };
        m.fuzzy_positive_definite()
            .or_else(|| m.is_positive_definite_ge())
    }

    /// `_is_positive_definite_GE(M)`.
    pub fn is_positive_definite_ge(&self) -> Option<bool> {
        let mut m = self.as_mutable();
        let size = m.rows();
        for i in 0..size {
            let positive = m.get(i, i).is_positive();
            if positive != Some(true) {
                return positive;
            }
            for j in i + 1..size {
                let by = m.get(j, i);
                for k in i + 1..m.cols() {
                    let a = ops::mul(&m.get(i, i), &m.get(j, k));
                    let e = ops::sub(&a, &ops::mul(&by, &m.get(i, k)));
                    m.set(j, k, e);
                }
            }
        }
        Some(true)
    }

    /// `self.is_positive_semidefinite`.
    pub fn is_positive_semidefinite(&self) -> Option<bool> {
        let Some(m) = self.hermitian_part() else {
            return Some(false);
        };
        let diagonal = fuzzy_and((0..m.rows()).map(|i| m.get(i, i).is_nonnegative()));
        if diagonal == Some(false) {
            return Some(false);
        }
        if diagonal == Some(true) && m.is_diagonally_dominant(false) == Some(true) {
            return Some(true);
        }
        m.is_positive_semidefinite_cholesky()
    }

    /// `_is_positive_semidefinite_cholesky(M)`.
    pub fn is_positive_semidefinite_cholesky(&self) -> Option<bool> {
        let mut m = self.as_mutable();
        let (rows, cols) = m.shape();
        for k in 0..rows {
            let diags: Vec<Expr> = (k..rows).map(|i| m.get(i, i)).collect();
            let found = find_reasonable_pivot(&diags, ISZERO, SIMPLIFY);
            if found.assumed_nonzero {
                return None;
            }
            let Some((pivot, val)) = found.at else {
                for i in k + 1..rows {
                    for j in k..cols {
                        let zero = m.get(i, j).is_zero();
                        if zero != Some(true) {
                            return zero;
                        }
                    }
                }
                return Some(true);
            };
            let first = m.get(k, k);
            if first.is_negative() == Some(true) || val.is_negative() == Some(true) {
                return Some(false);
            }
            if first.is_nonnegative() != Some(true) || val.is_nonnegative() != Some(true) {
                return None;
            }
            if pivot > 0 {
                m.col_swap(k, k + pivot);
                m.row_swap(k, k + pivot);
            }
            let root = sqrt(&m.get(k, k), None);
            m.set(k, k, root.clone());
            let row = m.block(k..k + 1, k + 1..cols).scalar_div(&root);
            m.copyin(k, k + 1, &row);
            let rest = m.block(k + 1..rows, k + 1..cols);
            m.copyin(k + 1, k + 1, &rest.sub(&row.adjoint().matmul(&row)));
        }
        if rows == 0 || cols == 0 {
            raise(ErrorKind::IndexError, "Index out of range: a[-1]");
        }
        m.get(rows - 1, cols - 1).is_nonnegative()
    }

    /// `_householder_vector(x)`.
    fn householder_vector(&self) -> (Mat, Expr) {
        if self.cols() != 1 {
            raise(ErrorKind::ValueError, "Input must be a column matrix");
        }
        let mut v = self.clone();
        let x = self.get(0, 0);
        let q = ops::div(&x, &ops::abs(&x));
        let norm = |m: &Mat| m.norm(Ord::None);
        let by = ops::mul(&q, &norm(self));
        if super::sdm::is_zero_value(&norm(&self.block(1..self.rows(), 0..1))) {
            v.set(0, 0, s::one());
            return (v, s::zero());
        }
        let (mut plus, mut minus) = (self.clone(), self.clone());
        plus.set(0, 0, ops::add(&x, &by));
        minus.set(0, 0, ops::sub(&x, &by));
        let v = if ops::le(&norm(&plus), &norm(&minus)).truthy() {
            plus
        } else {
            minus
        };
        let v = v.scalar_div(&v.nth(0));
        let two = Expr::integer(2);
        let bet = ops::div(&two, &ops::pow(&norm(&v), &two));
        (v, bet)
    }

    /// `A.eye(n) - bet*v*v.H` for the Householder vector of `x`.
    fn reflection(x: &Mat) -> Mat {
        let (v, bet) = x.householder_vector();
        let n = x.rows();
        let square = v.scalar_rmul(&bet).matmul(&v.adjoint());
        special::eye(x.cls, n, n).sub(&square)
    }

    /// `_bidiagonal_decmp_hholder(M)`, and `_eval_bidiag_hholder(M)` in the
    /// middle.
    fn bidiagonal(&self, transforms: bool) -> [Mat; 3] {
        let (m, n) = self.shape();
        let mut a = self.as_mutable();
        let (mut u, mut v) = (special::eye(a.cls, m, m), special::eye(a.cls, n, n));
        let grown = |small: &Mat, size: usize, at: usize| {
            let mut big = special::eye(small.cls, size, size);
            big.copyin(at, at, small);
            big
        };
        for i in 0..m.min(n) {
            let h = Mat::reflection(&a.block(i..m, i..i + 1));
            let part = h.matmul(&a.block(i..m, i..n));
            a.copyin(i, i, &part);
            if transforms {
                u = u.matmul(&grown(&h, m, i));
            }
            if i + 3 <= n {
                let h = Mat::reflection(&a.block(i..i + 1, i + 1..n).transpose());
                let part = a.block(i..m, i + 1..n).matmul(&h);
                a.copyin(i, i + 1, &part);
                if transforms {
                    v = grown(&h, n, i + 1).matmul(&v);
                }
            }
        }
        [u, a, v]
    }

    /// `self.bidiagonal_decomposition(upper)`.
    pub fn bidiagonal_decomposition(&self, upper: bool) -> [Mat; 3] {
        if upper {
            return self.bidiagonal(true);
        }
        let [u, b, v] = self.adjoint().bidiagonal(true);
        [v.adjoint(), b.adjoint(), u.adjoint()]
    }

    /// `self.bidiagonalize(upper)`.
    pub fn bidiagonalize(&self, upper: bool) -> Mat {
        if upper {
            let [_, b, _] = self.bidiagonal(false);
            return b;
        }
        let [_, b, _] = self.adjoint().bidiagonal(false);
        b.adjoint()
    }
}
