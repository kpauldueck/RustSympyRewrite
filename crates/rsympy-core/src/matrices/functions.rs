//! Functions of a square matrix from `matrixbase.py`: powers by Jordan
//! blocks and by the characteristic polynomial, `exp`, `log` and
//! `analytic_func`.

use rsympy_num::Int;

use super::eigen::EigenOptions;
use super::{Mat, MatClass, non_square, simp, special};
use crate::error::{ErrorKind, catch_any, raise};
use crate::expr::Expr;
use crate::functions::{self as f, Hints};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// `jordan_cell_power(jc, n)`.
fn jordan_cell_power(jc: &Mat, n: &Expr) -> Mat {
    let size = jc.rows();
    let l = jc.get(0, 0);
    let int = |i: usize| Expr::integer(i as i64);
    let yes = |b: Option<bool>| b == Some(true);
    let first: Vec<Expr> = if yes(l.is_zero()) {
        if size == 1 && yes(n.is_nonnegative()) {
            vec![ops::pow(&l, n)]
        } else if !(yes(n.is_integer()) && yes(n.is_nonnegative())) {
            raise(
                ErrorKind::NonInvertibleMatrixError,
                "Non-invertible matrix can only be raised to a nonnegative integer",
            );
        } else {
            let delta = |i| f::call(C::KroneckerDelta, vec![int(i), n.clone()]);
            (0..size).map(delta).collect()
        }
    } else {
        (0..size)
            .map(|i| {
                let mut bn = f::factorials::binomial(n, &int(i));
                if bn.is_cls(C::Binomial) {
                    bn = f::factorials::binomial_expand_func(&bn, &Hints::default());
                }
                ops::mul(&ops::pow(&l, &ops::sub(n, &int(i))), &bn)
            })
            .collect()
    };
    banded(MatClass::Dense, size, |i| first[i].clone())
}

/// `banded(size, {i: band(i)})`: the diagonal and those above it.
fn banded(cls: MatClass, size: usize, band: impl Fn(usize) -> Expr) -> Mat {
    let v: Vec<Expr> = (0..size).map(band).collect();
    Mat::from_fn(cls, size, size, |i, j| {
        if j >= i { v[j - i].clone() } else { s::zero() }
    })
}

impl Mat {
    /// `_matrix_pow_by_jordan_blocks(num)`.
    pub fn pow_by_jordan_blocks(&self, num: &Expr) -> Mat {
        let (p, j) = self.jordan_form();
        let cells: Vec<Mat> = j
            .get_diag_blocks()
            .iter()
            .map(|j| jordan_cell_power(j, num))
            .collect();
        let d = special::block_diag(MatClass::Dense, &cells);
        p.matmul(&d).matmul(&p.inv(None, false)).convert(self.cls)
    }

    /// `_eval_pow_by_cayley(exp)`.
    pub fn pow_by_cayley(&self, exp: &Int) -> Mat {
        let n = self.rows();
        let p = self.charpoly(&crate::symbol::symbol("lambda"), None).neg();
        let coeffs = p.all_coeffs().split_off(1);
        let coeffs = crate::discrete::recurrences::linrec_coeffs(&coeffs, exp);
        let mut power = special::eye(self.cls, n, n);
        let mut ans = special::zeros(self.cls, n, n);
        for c in coeffs.iter().take(n) {
            ans = ans.add(&power.scalar_rmul(c));
            power = power.matmul(self);
        }
        ans
    }

    /// `self[0, 0]`
    fn first_entry(&self) -> Expr {
        if self.rows() == 0 || self.cols() == 0 {
            raise(ErrorKind::IndexError, "Index out of range: a[0]");
        }
        self.get(0, 0)
    }

    /// `_eval_matrix_exp_jblock()`.
    pub fn exp_jblock(&self) -> Mat {
        let exp_l = f::exp(&self.first_entry());
        banded(self.cls, self.rows(), |i| {
            let n = Expr::integer(i as i64);
            ops::div(&exp_l, &f::call(C::Factorial, vec![n]))
        })
    }

    /// `_eval_matrix_log_jblock()`.
    pub fn log_jblock(&self) -> Mat {
        let l = self.first_entry();
        if l.is_zero() == Some(true) {
            raise(
                ErrorKind::MatrixError,
                format!(
                    "Could not take logarithm or reciprocal for the given eigenvalue {}",
                    crate::printing::str::sstr(&l)
                ),
            );
        }
        banded(self.cls, self.rows(), |i| {
            if i == 0 {
                return f::log(&l);
            }
            // -((-l)**-i) / i
            let i = Expr::integer(i as i64);
            let p = ops::pow(&ops::neg(&l), &ops::neg(&i));
            ops::div(&ops::neg(&p), &i)
        })
    }

    /// `self.exp()`.
    pub fn exp(&self) -> Mat {
        if !self.is_square() {
            raise(
                ErrorKind::NonSquareMatrixError,
                "Exponentiation is valid only for square matrices",
            );
        }
        let found = catch_any(&[ErrorKind::MatrixError], || {
            let (p, j) = self.jordan_form();
            let cells = j.get_diag_blocks();
            (p, cells)
        });
        let Ok((p, cells)) = found else {
            raise(
                ErrorKind::NotImplementedError,
                "Exponentiation is implemented only for matrices for which the Jordan normal \
                 form can be computed",
            );
        };
        let blocks: Vec<Mat> = cells.iter().map(Mat::exp_jblock).collect();
        let e = special::block_diag(MatClass::Dense, &blocks);
        let mut ret = p.matmul(&e).matmul(&p.inv(None, false));
        if self.values().iter().all(|v| v.is_real() == Some(true)) {
            ret = ret.applyfunc(&mut |e| f::call(C::Re, vec![e.clone()]));
        }
        ret.convert(self.cls)
    }

    /// `self.log(simplify)`; `simplify` acts on a matrix.
    pub fn log(&self, simplify: Option<&dyn Fn(&Mat) -> Mat>) -> Mat {
        if !self.is_square() {
            raise(
                ErrorKind::NonSquareMatrixError,
                "Logarithm is valid only for square matrices",
            );
        }
        let found = catch_any(&[ErrorKind::MatrixError], || {
            let (p, j) = match simplify {
                Some(g) => g(self).jordan_form(),
                None => self.jordan_form(),
            };
            let cells = j.get_diag_blocks();
            (p, cells)
        });
        let Ok((p, cells)) = found else {
            raise(
                ErrorKind::NotImplementedError,
                "Logarithm is implemented only for matrices for which the Jordan normal form \
                 can be computed",
            );
        };
        let blocks: Vec<Mat> = cells.iter().map(Mat::log_jblock).collect();
        let e = special::block_diag(MatClass::Dense, &blocks);
        let inv = p.inv(None, false);
        match simplify {
            Some(g) => g(&p.matmul(&e).matmul(&g(&inv))).convert(self.cls),
            None => p.matmul(&e).matmul(&inv),
        }
    }

    /// `self.analytic_func(f, x)`.
    pub fn analytic_func(&self, func: &Expr, x: &Expr) -> Mat {
        let text = crate::printing::str::sstr;
        let value_error = |m: String| -> ! { raise(ErrorKind::ValueError, m) };
        if !self.is_square() {
            non_square();
        }
        if !x.is_symbol() {
            value_error(format!("{} must be a symbol.", text(x)));
        }
        if !func.free_symbols().contains(x) {
            value_error(format!(
                "{} must be a parameter of {}.",
                text(x),
                text(func)
            ));
        }
        if self.free_symbols().contains(x) {
            value_error(format!(
                "{} must not be a parameter of {}.",
                text(x),
                text(&self.to_expr())
            ));
        }
        let eigen = self.eigenvals(&EigenOptions::default());
        let Some(max_mul) = eigen.values().max().copied() else {
            value_error("max() iterable argument is empty".into());
        };
        let mut derivative = vec![func.clone()];
        for _ in 1..max_mul {
            let last = derivative.last().expect("not empty");
            derivative.push(last.diff(x));
        }
        let n = self.rows();
        let mut r = special::zeros(self.cls, n, n);
        let mut f_val = special::zeros(self.cls, n, 1);
        // the value of a derivative at an eigenvalue
        let at = |k: usize, i: &Expr| {
            let v = derivative[k].subs(x, i);
            if v.is_number() && v.is_complex() != Some(true) {
                value_error(if k == 0 {
                    format!(
                        "Cannot evaluate the function because the function {} is not analytic \
                         at the given eigenvalue {}",
                        text(func),
                        text(&v)
                    )
                } else {
                    format!(
                        "Cannot evaluate the function because the derivative {} is not analytic \
                         at the given eigenvalue {}",
                        text(&derivative[k]),
                        text(&v)
                    )
                });
            }
            v
        };
        let mut row = 0;
        for (i, mul) in eigen.iter() {
            f_val.set(row, 0, at(0, i));
            let mut val = s::one();
            for a in 0..n {
                r.set(row, a, val.clone());
                val = ops::mul(&val, i);
            }
            let mut coe = vec![1_i64; n];
            for deri in 1..*mul as usize {
                row += 1;
                f_val.set(row, 0, at(deri, i));
                for (a, c) in coe.iter_mut().enumerate() {
                    if a < deri {
                        r.set(row, a, s::zero());
                        *c = 0;
                        continue;
                    }
                    *c *= (a - deri + 1) as i64;
                    let p = ops::pow(i, &Expr::integer((a - deri) as i64));
                    r.set(row, a, ops::mul(&Expr::integer(*c), &p));
                }
            }
            row += 1;
        }
        let c = r.solve(&f_val, None);
        let mut ans = special::zeros(self.cls, n, n);
        let mut pre = special::eye(self.cls, n, n);
        for i in 0..n {
            ans = ans.add(&pre.scalar_rmul(&c.get(i, 0)));
            pre = pre.matmul(self);
        }
        ans
    }

    /// `cancel(self)`, SymPy's default `simplify` of `log`: an immutable
    /// matrix.
    pub fn cancel(&self) -> Mat {
        let e = simp::cancel(&self.to_expr());
        e.as_mat().cloned().expect("a matrix")
    }
}
