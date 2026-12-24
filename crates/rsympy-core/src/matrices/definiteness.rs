//! Definiteness: `_is_positive_definite` and its relatives of
//! `matrices/eigen.py`.

use super::Mat;
use super::determinant::find_reasonable_pivot;
use super::simp;
use crate::assume::fuzzy_and;
use crate::radsimp::sqrt;

impl Mat {
    /// `self._has_positive_diagonals()`.
    fn has_positive_diagonals(&self) -> Option<bool> {
        fuzzy_and((0..self.rows()).map(|i| self.get(i, i).is_positive()))
    }

    /// `self._has_nonnegative_diagonals()`.
    fn has_nonnegative_diagonals(&self) -> Option<bool> {
        fuzzy_and((0..self.rows()).map(|i| self.get(i, i).is_nonnegative()))
    }

    /// `_fuzzy_positive_definite(M)`.
    fn fuzzy_positive_definite(&self) -> Option<bool> {
        match self.has_positive_diagonals() {
            Some(true) if self.is_diagonally_dominant(true) == Some(true) => Some(true),
            Some(false) => Some(false),
            _ => None,
        }
    }

    /// `_fuzzy_positive_semidefinite(M)`.
    fn fuzzy_positive_semidefinite(&self) -> Option<bool> {
        match self.has_nonnegative_diagonals() {
            Some(true) if self.is_diagonally_dominant(false) == Some(true) => Some(true),
            Some(false) => Some(false),
            _ => None,
        }
    }

    /// The hermitian matrix that decides the definiteness of this one: itself
    /// or `M + M.H`. `None` if it is not square.
    fn hermitian_part(&self) -> Option<Mat> {
        if self.is_hermitian() == Some(true) {
            Some(self.clone())
        } else if self.is_square() {
            Some(self.add(&self.adjoint()))
        } else {
            None
        }
    }

    /// `self.is_positive_definite`.
    pub fn is_positive_definite(&self) -> Option<bool> {
        let Some(m) = self.hermitian_part() else {
            return Some(false);
        };
        m.fuzzy_positive_definite()
            .or_else(|| m.is_positive_definite_ge())
    }

    /// `self.is_positive_semidefinite`.
    pub fn is_positive_semidefinite(&self) -> Option<bool> {
        let Some(m) = self.hermitian_part() else {
            return Some(false);
        };
        m.fuzzy_positive_semidefinite()
            .or_else(|| m.is_positive_semidefinite_cholesky())
    }

    /// `self.is_negative_definite`.
    pub fn is_negative_definite(&self) -> Option<bool> {
        self.neg().is_positive_definite()
    }

    /// `self.is_negative_semidefinite`.
    pub fn is_negative_semidefinite(&self) -> Option<bool> {
        self.neg().is_positive_semidefinite()
    }

    /// `_is_positive_definite_GE(M)`: a division-free gaussian elimination.
    pub fn is_positive_definite_ge(&self) -> Option<bool> {
        let mut m = self.as_mutable();
        let size = m.rows();
        for i in 0..size {
            let pivot = m.get(i, i);
            let positive = pivot.is_positive();
            if positive != Some(true) {
                return positive;
            }
            for j in i + 1..size {
                let rest = |m: &Mat, row: usize| m.block(row..row + 1, i + 1..m.cols());
                let row = rest(&m, j)
                    .scalar_rmul(&pivot)
                    .sub(&rest(&m, i).scalar_rmul(&m.get(j, i)));
                m.copyin(j, i + 1, &row);
            }
        }
        Some(true)
    }

    /// `_is_positive_semidefinite_cholesky(M)`: a Cholesky factorization with
    /// complete pivoting.
    pub fn is_positive_semidefinite_cholesky(&self) -> Option<bool> {
        let mut m = self.as_mutable();
        let size = m.rows();
        for k in 0..size {
            let diags: Vec<_> = (k..size).map(|i| m.get(i, i)).collect();
            let pivot = find_reasonable_pivot(&diags, &simp::iszero, &simp::simplify);
            if pivot.assumed_nonzero {
                return None;
            }
            let Some((pivot, pivot_val)) = pivot.at else {
                for i in k + 1..size {
                    for j in k..m.cols() {
                        match m.get(i, j).is_zero() {
                            Some(true) => {}
                            Some(false) => return Some(false),
                            None => return None,
                        }
                    }
                }
                return Some(true);
            };

            let corner = m.get(k, k);
            if corner.is_negative() == Some(true) || pivot_val.is_negative() == Some(true) {
                return Some(false);
            }
            if corner.is_nonnegative() != Some(true) || pivot_val.is_nonnegative() != Some(true) {
                return None;
            }
            if pivot > 0 {
                m.col_swap(k, k + pivot);
                m.row_swap(k, k + pivot);
            }

            let root = sqrt(&m.get(k, k));
            m.set(k, k, root.clone());
            if k + 1 < size {
                let row = m.block(k..k + 1, k + 1..size).scalar_div(&root);
                m.copyin(k, k + 1, &row);
                let product = row.adjoint().matmul(&row);
                let rest = m.block(k + 1..size, k + 1..size).sub(&product);
                m.copyin(k + 1, k + 1, &rest);
            }
        }
        m.get(size - 1, size - 1).is_nonnegative()
    }
}
