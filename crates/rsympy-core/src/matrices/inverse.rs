//! `matrices/inverse.py`.

use super::determinant::IsZero;
use super::reductions::{ISZERO, SIMPLIFY};
use super::{Mat, MatClass, non_invertible, simp, special};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use rsympy_num::Rational;

fn not_square() -> ! {
    raise(
        ErrorKind::NonSquareMatrixError,
        "A Matrix must be square to invert.",
    )
}

impl Mat {
    /// `self.inv(method, try_block_diag=...)`.
    pub fn inv(&self, method: Option<&str>, try_block_diag: bool) -> Mat {
        self.inv_by(method, try_block_diag, None)
    }

    /// `self.inv(method, iszerofunc, try_block_diag)` for a function that
    /// is not `_iszero`.
    pub fn inv_with(&self, method: Option<&str>, try_block_diag: bool, iszero: IsZero) -> Mat {
        self.inv_by(method, try_block_diag, Some(iszero))
    }

    fn inv_by(&self, method: Option<&str>, try_block_diag: bool, given: Option<IsZero>) -> Mat {
        if !self.is_square() {
            not_square();
        }
        if try_block_diag {
            let blocks: Vec<Mat> = self
                .get_diag_blocks()
                .iter()
                .map(|b| b.inv_by(method, false, given))
                .collect();
            return special::block_diag(MatClass::Dense, &blocks);
        }
        let default = if self.cls.is_sparse() { "LDL" } else { "GE" };
        let method = method.or(given.map(|_| default));
        let iszero = given.unwrap_or(ISZERO);
        let rv = match method {
            None => match self.rationals() {
                Some(_) => self.inv_dm(),
                // SymPy finds a polynomial domain for the entries
                None => not_ported("Matrix.inv: DomainMatrix over other domains"),
            },
            Some("DM" | "DMNC") => {
                if self.rationals().is_none() {
                    not_ported("Matrix.inv: DomainMatrix over other domains");
                }
                self.inv_dm()
            }
            Some("GE") => self.inv_ge(iszero),
            Some("LU") => self.inv_lu(iszero),
            Some("ADJ") => {
                let d = self.verify_invertible(iszero);
                self.adjugate("berkowitz").scalar_div(&d)
            }
            Some("CH") => {
                self.verify_invertible(iszero);
                self.cholesky_solve(&self.eye_like())
            }
            Some("LDL") => {
                self.verify_invertible(iszero);
                self.ldl_solve(&self.eye_like())
            }
            Some("QR") => {
                self.verify_invertible(iszero);
                self.qr_solve(&self.eye_like())
            }
            Some("BLOCK") => self.inv_block(),
            Some(_) => raise(ErrorKind::ValueError, "Inversion method unrecognized"),
        };
        rv.convert(self.cls)
    }

    fn eye_like(&self) -> Mat {
        special::eye(self.cls, self.rows(), self.rows())
    }

    /// `_verify_invertible(M)`: the determinant.
    fn verify_invertible(&self, iszero: IsZero) -> Expr {
        if !self.is_square() {
            not_square();
        }
        let d = self.det("berkowitz");
        let zero = simp::equals(&d, &s::zero()).unwrap_or_else(|| {
            let ok = self.rref(ISZERO, SIMPLIFY, true).0;
            (0..ok.rows()).any(|j| iszero(&ok.get(j, j)) == Some(true))
        });
        if zero {
            non_invertible();
        }
        d
    }

    /// `_inv_DM(dM)` over ZZ or QQ.
    fn inv_dm(&self) -> Mat {
        let n = self.rows();
        let big = Mat::hstack(MatClass::Dense, &[self.clone(), self.eye_like()]);
        let (red, pivots) = big.rref(ISZERO, SIMPLIFY, true);
        if pivots.iter().take(n).enumerate().any(|(i, p)| i != *p) || pivots.len() < n {
            non_invertible();
        }
        let v: Vec<Vec<Rational>> = red.block(0..n, n..2 * n).rationals().expect("Rationals");
        Mat::from_rationals(MatClass::Dense, n, n, &v)
    }

    /// `_inv_GE(M)`.
    pub fn inv_ge(&self, iszero: IsZero) -> Mat {
        if !self.is_square() {
            not_square();
        }
        let n = self.rows();
        let big = Mat::hstack(
            MatClass::Dense,
            &[self.as_mutable(), special::eye(MatClass::Dense, n, n)],
        );
        let red = big.rref(iszero, SIMPLIFY, true).0;
        if (0..n).any(|j| iszero(&red.get(j, j)) == Some(true)) {
            non_invertible();
        }
        red.block(0..n, n..2 * n)
    }

    /// `_inv_LU(M)`.
    pub fn inv_lu(&self, iszero: IsZero) -> Mat {
        if !self.is_square() {
            not_square();
        }
        if !self.free_symbols().is_empty() {
            self.verify_invertible(iszero);
        }
        self.lu_solve(&self.eye_like())
    }

    /// `_inv_block(M)`.
    pub fn inv_block(&self) -> Mat {
        let i = self.rows();
        let lu = || self.inv(Some("LU"), false);
        if i <= 20 {
            return lu();
        }
        let h = i / 2;
        let a = self.block(0..h, 0..h);
        let b = self.block(0..h, h..i);
        let c = self.block(h..i, 0..h);
        let d = self.block(h..i, h..i);
        let attempt = |m: &Mat| {
            crate::error::catch_kind(ErrorKind::NonInvertibleMatrixError, || m.inv_block())
        };
        let Some(d_inv) = attempt(&d) else {
            return lu();
        };
        let b_d_i = b.matmul(&d_inv);
        let Some(a_n) = attempt(&a.sub(&b_d_i.matmul(&c))) else {
            return lu();
        };
        let b_n = a_n.neg().matmul(&b_d_i);
        let dc = d_inv.matmul(&c);
        let c_n = dc.neg().matmul(&a_n);
        let d_n = d_inv.add(&dc.matmul(&b_n.neg()));
        a_n.row_join(&b_n).col_join(&c_n.row_join(&d_n))
    }

    fn pinv_full_rank(&self) -> Mat {
        if self.is_zero_matrix() == Some(true) {
            return self.adjoint();
        }
        let h = self.adjoint();
        if self.rows() >= self.cols() {
            h.matmul(self).inv(None, false).matmul(&h)
        } else {
            h.matmul(&self.matmul(&h).inv(None, false))
        }
    }

    /// `self.pinv(method)`.
    pub fn pinv(&self, method: &str) -> Mat {
        if self.is_zero_matrix() == Some(true) {
            return self.adjoint();
        }
        match method {
            "RD" => {
                let (b, c) = self.rank_decomposition();
                let bp = b.pinv_full_rank();
                c.pinv_full_rank().matmul(&bp)
            }
            "ED" => not_ported("Matrix.diagonalize"),
            _ => raise(
                ErrorKind::ValueError,
                format!("invalid pinv method '{method}'"),
            ),
        }
    }
}
