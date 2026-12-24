//! `matrices/inverse.py`.

use super::reductions::{ISZERO, SIMPLIFY};
use super::{Mat, MatClass, non_invertible, simp, special};
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::parsing::domainmatrix;
use crate::polys::domains::{ex_domain, to_sympy};
use crate::polys::matrices::DomainMatrix;
use rsympy_num::{Int, Rational};

fn not_square() -> ! {
    raise(
        ErrorKind::NonSquareMatrixError,
        "A Matrix must be square to invert.",
    )
}

/// `_inv_DM(dM, cancel)`.
fn inv_dom(m: &DomainMatrix, cancel: bool) -> Mat {
    let k = m.domain();
    // RR[a, b, ...] is computed in QQ[a, b, ...]
    let exact = (!k.is_rr() && !k.is_cc() && !k.is_exact()).then(|| k.get_exact());
    let work = exact.as_ref().map(|k| m.convert_to(k));
    let work = work.as_ref().unwrap_or(m);
    let inverse = catch_any(&[ErrorKind::DMNonInvertibleMatrixError], || {
        work.inv_den(None)
    });
    let Ok((mut inverse, mut den)) = inverse else {
        non_invertible()
    };
    if let Some(exact) = &exact {
        inverse = inverse.convert_to(k);
        den = k.convert_from(&den, exact);
    }
    if cancel {
        let inverse = inverse.to_field();
        domainmatrix::to_matrix(&inverse.div(&den, k))
    } else {
        domainmatrix::to_matrix(&inverse).scalar_div(&to_sympy(k, &den))
    }
}

impl Mat {
    /// `self.inv(method, try_block_diag=...)`.
    pub fn inv(&self, method: Option<&str>, try_block_diag: bool) -> Mat {
        if !self.is_square() {
            not_square();
        }
        if try_block_diag {
            let blocks: Vec<Mat> = self
                .get_diag_blocks()
                .iter()
                .map(|b| b.inv(method, false))
                .collect();
            return special::block_diag(MatClass::Dense, &blocks);
        }
        let rv = match method {
            None => match self.rationals() {
                Some(_) => self.inv_dm(),
                None => {
                    let m = domainmatrix::to_dm(self, None, None);
                    if !m.domain().is_exraw() {
                        inv_dom(&m, true)
                    } else if self.cls.is_sparse() {
                        self.inv(Some("LDL"), false)
                    } else {
                        self.inv_ge()
                    }
                }
            },
            Some("DM") if self.rationals().is_some() => self.inv_dm(),
            Some("DM" | "DMNC") => {
                let mut m = domainmatrix::to_dm(self, None, None);
                if m.domain().is_exraw() {
                    m = m.convert_to(&ex_domain());
                }
                inv_dom(&m, method == Some("DM"))
            }
            Some("GE") => self.inv_ge(),
            Some("LU") => self.inv_lu(),
            Some("ADJ") => {
                let d = self.verify_invertible();
                self.adjugate("berkowitz").scalar_div(&d)
            }
            Some("CH") => {
                self.verify_invertible();
                self.cholesky_solve(&self.eye_like())
            }
            Some("LDL") => {
                self.verify_invertible();
                self.ldl_solve(&self.eye_like())
            }
            Some("QR") => {
                self.verify_invertible();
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
    fn verify_invertible(&self) -> Expr {
        if !self.is_square() {
            not_square();
        }
        let d = self.det("berkowitz");
        let zero = simp::equals(&d, &s::zero()).unwrap_or_else(|| {
            let ok = self.rref(ISZERO, SIMPLIFY, true).0;
            (0..ok.rows()).any(|j| ok.get(j, j).is_zero() == Some(true))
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
    pub fn inv_ge(&self) -> Mat {
        if !self.is_square() {
            not_square();
        }
        let n = self.rows();
        let big = Mat::hstack(
            MatClass::Dense,
            &[self.as_mutable(), special::eye(MatClass::Dense, n, n)],
        );
        let red = big.rref(ISZERO, SIMPLIFY, true).0;
        if (0..n).any(|j| red.get(j, j).is_zero() == Some(true)) {
            non_invertible();
        }
        red.block(0..n, n..2 * n)
    }

    /// `_inv_LU(M)`.
    pub fn inv_lu(&self) -> Mat {
        if !self.is_square() {
            not_square();
        }
        if !self.free_symbols().is_empty() {
            self.verify_invertible();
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

    /// `inv_mod(m)`, where `None` is a modulus that is no integer. SymPy
    /// inverts over `GF(m)`; the inverse is unique, so the adjugate over the
    /// integers gives the same one.
    pub fn inv_mod(&self, m: Option<&Int>) -> Mat {
        if !self.is_square() {
            super::non_square();
        }
        let Some(m) = m else {
            raise(
                ErrorKind::TypeError,
                "inv_mod: modulus m must be an integer",
            );
        };
        if !m.is_positive() {
            raise(ErrorKind::ValueError, "modulus must be a positive integer");
        }
        if m.is_one() || self.is_empty() || !self.flat().iter().all(|e| e.is_Integer()) {
            not_ported("inv_mod modulo 1, or of a matrix that is empty or not of integers");
        }
        let int = |e: &Expr| e.as_int().expect("integers make integers").clone();
        let adjugate = self.adjugate("berkowitz");
        let det = int(&self.det("berkowitz"));
        let Ok(inverse) = rsympy_ntheory::invert(&det, m) else {
            non_invertible();
        };
        // (dMi.to_Matrix() makes a Matrix for every class)
        let (rows, cols) = self.shape();
        Mat::from_fn(MatClass::Dense, rows, cols, |i, j| {
            let x = &int(&adjugate.get(i, j)) * &inverse;
            Expr::integer(x.py_mod(m).expect("a positive modulus"))
        })
    }
}
