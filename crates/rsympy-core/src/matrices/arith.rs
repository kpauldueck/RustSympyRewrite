//! Arithmetic of explicit matrices (`MatrixBase.__add__`, `multiply`,
//! `pow`, ...).

use rsympy_num::Int;

use super::operators::Operand;
use super::{Mat, non_square, shape_error, simp};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;

/// `exp % 1 == 0` for a Number.
fn is_integral(exp: &Expr) -> bool {
    super::sdm::is_zero_value(&ops::rem(exp, &s::one()))
}

impl Mat {
    /// `_unify_with_other(self, other)` for two matrices.
    fn unify(&self, other: &Mat) -> (Mat, Mat) {
        let cls = self.cls.of(other.cls);
        let to = |m: &Mat| {
            if m.cls == cls {
                m.clone()
            } else {
                m.convert(cls)
            }
        };
        (to(self), to(other))
    }

    /// `self + other`.
    pub fn add(&self, other: &Mat) -> Mat {
        if self.shape() != other.shape() {
            shape_error(format!(
                "Matrix size mismatch: {:?} + {:?}.",
                self.shape(),
                other.shape()
            ));
        }
        let (a, b) = if self.cls == self.cls.of(other.cls) {
            (self, other)
        } else {
            (other, self)
        };
        // (classof once more: `Rep` and `Sparse` are of one priority)
        Mat::from_rep(a.cls.of(b.cls), a.rep.add(&b.rep))
    }

    /// `-self`.
    pub fn neg(&self) -> Mat {
        self.scalar_mul(&s::negative_one())
    }

    /// `self - other`.
    pub fn sub(&self, other: &Mat) -> Mat {
        self.add(&other.neg())
    }

    /// `self * other` for a matrix.
    pub fn matmul(&self, other: &Mat) -> Mat {
        let (a, b) = self.unify(other);
        if a.cols() != b.rows() {
            shape_error(format!(
                "Matrix size mismatch: {:?} * {:?}.",
                a.shape(),
                b.shape()
            ));
        }
        Mat::from_rep(a.cls, a.rep.matmul(&b.rep)).simplified_products()
    }

    /// What `multiply` does to a product with `dotprodsimp(True)`.
    pub fn simplified_products(self) -> Mat {
        if !simp::intermediate(false) {
            return self;
        }
        let flat = self.flat().iter().map(simp::dotprodsimp).collect();
        Mat::new(self.cls, self.rows(), self.cols(), flat)
    }

    /// `self._eval_scalar_mul(e)`: `self * e`.
    pub fn scalar_mul(&self, e: &Expr) -> Mat {
        Mat::from_rep(self.cls, self.rep.scalarmul(e, false))
    }

    /// `self._eval_scalar_rmul(e)`: `e * self`.
    pub fn scalar_rmul(&self, e: &Expr) -> Mat {
        Mat::from_rep(self.cls, self.rep.scalarmul(e, true))
    }

    /// `self / e`.
    pub fn scalar_div(&self, e: &Expr) -> Mat {
        self.scalar_mul(&ops::div(&s::one(), e))
    }

    /// `self.multiply_elementwise(other)`.
    pub fn multiply_elementwise(&self, other: &Mat) -> Mat {
        if self.shape() != other.shape() {
            shape_error("Matrix shapes must agree");
        }
        Mat::from_rep(self.cls.of(other.cls), self.rep.mul_elementwise(&other.rep))
    }

    /// `self.pow(exp, method)` where the result is an explicit matrix.
    pub fn pow(&self, exp: &Expr, method: Option<&str>) -> Mat {
        match self.pow_or_expr(exp, method) {
            Operand::Mat(m) => m,
            Operand::Expr(_) => not_ported("a symbolic power of an explicit matrix here"),
        }
    }

    /// `self.pow(exp, method)`: a matrix, or a `MatPow` for a symbolic
    /// power of a singular one.
    pub fn pow_or_expr(&self, exp: &Expr, method: Option<&str>) -> Operand {
        if let Some(m) = method
            && !["multiply", "mulsimp", "jordan", "cayley"].contains(&m)
        {
            raise(ErrorKind::TypeError, "No such method");
        }
        if !self.is_square() {
            non_square();
        }
        let n = self.rows();
        if exp.is_zero() == Some(true) {
            return Operand::Mat(self.like(n, n, |i, j| Expr::integer(i64::from(i == j))));
        }
        if *exp == s::one() {
            return Operand::Mat(self.clone());
        }
        if self.is_diagonal() == Some(true) {
            return Operand::Mat(self.like(n, n, |i, j| {
                if i == j {
                    ops::pow(&self.get(i, j), exp)
                } else {
                    s::zero()
                }
            }));
        }
        let mut a = self.clone();
        let mut exp = exp.clone();
        let integral = exp.is_Number() && is_integral(&exp);
        if integral {
            if n == 1 {
                let one = self.like(1, 1, |_, _| ops::pow(&self.get(0, 0), &exp));
                return Operand::Mat(one);
            }
            if crate::exprtools::py_lt(&exp, &s::zero()) {
                exp = ops::neg(&exp);
                a = a.inv(None, false);
            }
        }
        if let Some(m @ ("cayley" | "mulsimp" | "multiply")) = method
            && !integral
        {
            raise(
                ErrorKind::ValueError,
                format!("{m} method is only valid for integer powers"),
            );
        }
        if method == Some("jordan") {
            return Operand::Mat(a.pow_by_jordan_blocks(&exp));
        }
        if !integral {
            let found = crate::error::catch_any(&[ErrorKind::NonInvertibleMatrixError], || {
                a.pow_by_jordan_blocks(&exp)
            });
            return match found {
                Ok(m) => Operand::Mat(m),
                Err(e) => {
                    if exp.is_integer() == Some(false) || exp.is_nonnegative() == Some(false) {
                        crate::error::reraise(e);
                    }
                    Operand::Expr(super::expressions::mat_pow(&a.to_expr(), &exp))
                }
            };
        }
        let e = crate::numbers::number_int(&exp).expect("an integral Number");
        if method.is_none() && n == 2 && e > Int::from(100_000) {
            return Operand::Mat(a.pow_by_jordan_blocks(&Expr::integer(e)));
        }
        if method == Some("cayley") {
            return Operand::Mat(a.pow_by_cayley(&e));
        }
        let e = e
            .as_u64()
            .unwrap_or_else(|| not_ported("Matrix.pow with a huge exponent"));
        Operand::Mat(
            if method == Some("multiply") || method.is_none() && !simp::intermediate(true) {
                if method.is_none() && e > 10_000 {
                    return Operand::Mat(a.pow_by_cayley(&Int::from(e)));
                }
                a.pow_by_recursion(e)
            } else {
                a.pow_by_recursion_dotprodsimp(e, &mut vec![true; self.len()])
            },
        )
    }

    /// `_eval_pow_by_recursion`.
    pub fn pow_by_recursion(&self, num: u64) -> Mat {
        if num == 1 {
            return self.clone();
        }
        if num % 2 == 1 {
            self.matmul(&self.pow_by_recursion(num - 1))
        } else {
            let b = self.pow_by_recursion(num / 2);
            b.matmul(&b)
        }
    }

    /// `_eval_pow_by_recursion_dotprodsimp`.
    fn pow_by_recursion_dotprodsimp(&self, num: u64, prevsimp: &mut Vec<bool>) -> Mat {
        if num == 1 {
            return self.clone();
        }
        let m = if num % 2 == 1 {
            self.matmul(&self.pow_by_recursion_dotprodsimp(num - 1, prevsimp))
        } else {
            let b = self.pow_by_recursion_dotprodsimp(num / 2, prevsimp);
            b.matmul(&b)
        };
        let elems = m
            .flat()
            .iter()
            .zip(prevsimp)
            .map(|(e, simplify)| {
                if *simplify {
                    let (e, again) = simp::dotprodsimp_with(e);
                    *simplify = again;
                    e
                } else {
                    e.clone()
                }
            })
            .collect();
        Mat::new(m.cls, m.rows(), m.cols(), elems)
    }

    /// `self.dot(b)` for a matrix `b`; `conjugate_left` is what `hermitian`
    /// and `conjugate_convention` ask for.
    pub fn dot(&self, b: &Mat, conjugate_left: Option<bool>) -> Expr {
        let vector = |m: &Mat| m.rows() == 1 || m.cols() == 1;
        if !vector(self) || !vector(b) {
            shape_error("");
        }
        if self.len() != b.len() {
            shape_error("Dimensions incorrect for dot product");
        }
        let n = self.len();
        let mut mat = self.clone();
        let mut b = b.clone();
        if mat.shape() != (1, n) {
            mat = mat.reshape(1, n);
        }
        if b.shape() != (n, 1) {
            b = b.reshape(n, 1);
        }
        match conjugate_left {
            Some(true) => mat = mat.conjugate(),
            Some(false) => b = b.conjugate(),
            None => {}
        }
        mat.matmul(&b).nth(0)
    }

    /// `self.cross(b)`.
    pub fn cross(&self, b: &Mat) -> Mat {
        if self.len() != 3 || b.len() != 3 {
            shape_error("Dimensions incorrect for cross product");
        }
        let term = |i: usize, j: usize| {
            ops::sub(
                &ops::mul(&self.nth(i), &b.nth(j)),
                &ops::mul(&self.nth(j), &b.nth(i)),
            )
        };
        Mat::new(
            self.cls,
            self.rows(),
            self.cols(),
            vec![term(1, 2), term(2, 0), term(0, 1)],
        )
    }
}
