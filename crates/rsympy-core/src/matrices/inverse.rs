//! `matrices/inverse.py`.

use super::reductions::{ISZERO, SIMPLIFY};
use super::{Mat, MatClass, non_invertible, simp, special};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::polys::constructor::construct_domain;
use crate::polys::domains;
use crate::polys::options::Options;
use rsympy_num::Rational;
use rsympy_poly::{Dom, El};

/// Gauss-Jordan elimination of the first `n` columns over a field: the
/// reduced rows and the determinant of the square part (then zero if the
/// elimination stopped).
fn eliminate(k: &Dom, mut rows: Vec<Vec<El>>, n: usize) -> (Vec<Vec<El>>, El) {
    let mut det = k.one();
    for c in 0..n {
        let Some(p) = (c..n).find(|&i| !k.is_zero(&rows[i][c])) else {
            return (rows, k.zero());
        };
        if p != c {
            rows.swap(p, c);
            det = k.neg(&det);
        }
        let pivot = rows[c][c].clone();
        det = k.mul(&det, &pivot);
        for x in &mut rows[c] {
            if !k.is_zero(x) {
                *x = k.truediv(x, &pivot);
            }
        }
        let by = rows[c].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            let factor = row[c].clone();
            if i == c || k.is_zero(&factor) {
                continue;
            }
            for (x, y) in row.iter_mut().zip(&by) {
                if !k.is_zero(y) {
                    *x = k.sub(x, &k.mul(&factor, y));
                }
            }
        }
    }
    (rows, det)
}

fn not_square() -> ! {
    raise(
        ErrorKind::NonSquareMatrixError,
        "A Matrix must be square to invert.",
    )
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
            None | Some("DM") if self.rationals().is_some() => self.inv_dm(),
            // `_try_DM` finds no domain but EX: LDL for a sparse matrix, GE
            None => match self.inv_domain() {
                Some(inverse) => inverse,
                None if self.cls.is_sparse() => {
                    self.verify_invertible();
                    self.ldl_solve(&self.eye_like())
                }
                None => self.inv_ge(),
            },
            Some("DM") => self
                .inv_domain()
                .unwrap_or_else(|| not_ported("Matrix.inv: DomainMatrix over EX")),
            Some("DMNC") if self.rationals().is_some() => self.inv_dm(),
            Some("DMNC") => not_ported("Matrix.inv: DMNC over other domains"),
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

    /// `_inv_DM(dM)` over the domain of the entries; `None` if that is EX.
    fn inv_domain(&self) -> Option<Mat> {
        let n = self.rows();
        let (k, rows) = self.over_field()?;
        let one = |i: usize, j: usize| if i == j { k.one() } else { k.zero() };
        let rows = rows
            .into_iter()
            .enumerate()
            .map(|(i, mut row)| {
                row.extend((0..n).map(|j| one(i, j)));
                row
            })
            .collect();
        let (rows, det) = eliminate(&k, rows, n);
        if k.is_zero(&det) {
            non_invertible();
        }
        let flat = rows.iter().flat_map(|r| &r[n..]);
        let flat = flat.map(|e| domains::to_sympy(&k, e)).collect();
        Some(Mat::new(MatClass::Dense, n, n, flat))
    }

    /// The entries in the field of the domain that SymPy finds for them;
    /// `None` if that is EX. Elements of these fields have one form, so it
    /// does not matter by which steps a result was computed.
    pub(super) fn over_field(&self) -> Option<(Dom, Vec<Vec<El>>)> {
        let rows = self.tolist();
        let entries: Vec<Expr> = self.todok().into_iter().map(|(_, e)| e).collect();
        let (domain, _) = construct_domain(&entries, &Options::default());
        if domain.is_ex() {
            return None;
        }
        if !domain.is_exact() {
            // (there the steps matter)
            not_ported("Matrix.inv: DomainMatrix over inexact domains");
        }
        let k = domain.get_field();
        let row = |r: &Vec<Expr>| r.iter().map(|e| domains::from_sympy(&k, e)).collect();
        Some((k.clone(), rows.iter().map(row).collect()))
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
}
