//! `matrices/inverse.py`.

use super::determinant::IsZero;
use super::domains::inv_dm;
use super::reductions::{ISZERO, SIMPLIFY};
use super::{Mat, MatClass, non_invertible, simp, special};
use crate::error::{ErrorKind, catch_any, raise};
use crate::expr::Expr;
use crate::numbers::s;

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
        // (`iszerofunc is _iszero` is asked for no method only)
        let dm = match method {
            None if given.is_none() => self.try_dm(false),
            Some("DM" | "DMNC") => self.try_dm(true),
            _ => None,
        };
        if let Some(dm) = dm {
            return inv_dm(&dm, method != Some("DMNC")).convert(self.cls);
        }
        let iszero = given.unwrap_or(ISZERO);
        // (`isinstance(M, SparseMatrix)`: an immutable one is none)
        let default = match self.cls {
            MatClass::Sparse => "LDL",
            _ => "GE",
        };
        let rv = match method.unwrap_or(default) {
            "GE" => self.inv_ge(iszero),
            "LU" => self.inv_lu(iszero),
            "ADJ" => {
                let d = self.verify_invertible(iszero);
                self.adjugate("berkowitz").scalar_div(&d)
            }
            "CH" => {
                self.verify_invertible(iszero);
                self.cholesky_solve(&self.eye_like())
            }
            "LDL" => {
                self.verify_invertible(iszero);
                self.ldl_solve(&self.eye_like())
            }
            "QR" => {
                self.verify_invertible(iszero);
                self.qr_solve(&self.eye_like())
            }
            "BLOCK" => self.inv_block(),
            _ => raise(ErrorKind::ValueError, "Inversion method unrecognized"),
        };
        rv.convert(self.cls)
    }

    /// `self._eval_inverse()`, which `self.inverse()` and `self.I` of an
    /// immutable matrix are.
    pub fn eval_inverse(&self) -> Mat {
        let method = if self.cls.is_sparse() { "LDL" } else { "GE" };
        self.inv(Some(method), false)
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

    /// `_pinv_diagonalization(M)`.
    fn pinv_diagonalization(&self) -> Mat {
        let h = self.adjoint();
        let tall = self.rows() >= self.cols();
        let found = catch_any(&[ErrorKind::MatrixError], || {
            let square = if tall {
                h.matmul(self)
            } else {
                self.matmul(&h)
            };
            let (p, d) = square.diagonalize(false, false, true);
            let d = d.applyfunc(&mut |x| {
                if x.is_zero() == Some(true) {
                    s::zero()
                } else {
                    simp::invert(x)
                }
            });
            if tall {
                p.matmul(&d).matmul(&p.adjoint()).matmul(&h)
            } else {
                h.matmul(&p).matmul(&d).matmul(&p.adjoint())
            }
        });
        found.unwrap_or_else(|_| {
            raise(
                ErrorKind::NotImplementedError,
                "pinv for rank-deficient matrices where diagonalization of A.H*A fails is not \
                 supported yet.",
            )
        })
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
            "ED" => self.pinv_diagonalization(),
            _ => raise(
                ErrorKind::ValueError,
                format!("invalid pinv method '{method}'"),
            ),
        }
    }
}
