//! The constructors of special matrices: `eye`, `diag`, `hessian`, ...

use super::{Mat, MatClass, Sdm, shape_error};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// `cls._eval_zeros(rows, cols)`.
pub fn zeros(cls: MatClass, rows: usize, cols: usize) -> Mat {
    Mat::from_rep(cls, Sdm::zeros(rows, cols, super::Dom::ZZ))
}

/// `cls._eval_eye(rows, cols)`.
pub fn eye(cls: MatClass, rows: usize, cols: usize) -> Mat {
    Mat::from_rep(cls, Sdm::eye(rows, cols))
}

/// `cls._eval_ones(rows, cols)`.
pub fn ones(cls: MatClass, rows: usize, cols: usize) -> Mat {
    Mat::from_fn(cls, rows, cols, |_, _| s::one())
}

/// `cls.diag(*blocks)`.
pub fn block_diag(cls: MatClass, blocks: &[Mat]) -> Mat {
    let (mut r, mut c) = (0, 0);
    let mut entries = Vec::new();
    for b in blocks {
        entries.extend(b.todok().into_iter().map(|((i, j), e)| ((i + r, j + c), e)));
        r += b.rows();
        c += b.cols();
    }
    rsympy_num::limit::room_of::<Expr>(r.saturating_mul(c));
    let mut out = vec![s::zero(); r * c];
    for ((i, j), e) in entries {
        out[i * c + j] = e;
    }
    Mat::new(cls, r, c, out)
}

/// `cls._eval_jordan_block(size, eigenvalue, band)`.
pub fn jordan_block(cls: MatClass, n: usize, eigenvalue: &Expr, lower: bool) -> Mat {
    Mat::from_fn(cls, n, n, |i, j| {
        if i == j {
            eigenvalue.clone()
        } else if (lower && j + 1 == i) || (!lower && i + 1 == j) {
            s::one()
        } else {
            s::zero()
        }
    })
}

/// `cls._eval_wilkinson(n)`.
pub fn wilkinson(cls: MatClass, n: usize) -> (Mat, Mat) {
    let size = 2 * n + 1;
    let d = Mat::from_fn(cls, size, size, |i, j| Expr::integer(i64::from(i + 1 == j)));
    let diag = Mat::from_fn(cls, size, size, |i, j| {
        Expr::integer(if i == j { i as i64 - n as i64 } else { 0 })
    });
    let t = d.transpose();
    (diag.add(&d).add(&t), diag.abs().add(&d).add(&t))
}

/// `rot_givens(i, j, theta, dim)`.
pub fn rot_givens(i: i64, j: i64, theta: &Expr, dim: i64) -> Mat {
    if dim < 2 {
        raise(
            ErrorKind::ValueError,
            format!("dim must be an integer biggen than one, got {dim}."),
        );
    }
    if i == j {
        raise(
            ErrorKind::ValueError,
            format!("i and j must be different, got ({i}, {j})"),
        );
    }
    if !(0..dim).contains(&i) || !(0..dim).contains(&j) {
        raise(
            ErrorKind::ValueError,
            format!(
                "i and j must be integers between 0 and {}, got i={i} and j={j}.",
                dim - 1
            ),
        );
    }
    let c = functions::call(C::Cos, vec![theta.clone()]);
    let si = functions::call(C::Sin, vec![theta.clone()]);
    let mut m = eye(MatClass::Dense, dim as usize, dim as usize);
    let (i, j) = (i as usize, j as usize);
    m.set(i, i, c.clone());
    m.set(j, j, c);
    m.set(i, j, si.clone());
    m.set(j, i, ops::neg(&si));
    m
}

/// `casoratian(seqs, n, zero)`.
pub fn casoratian(seqs: &[Expr], n: &Expr, zero: bool) -> Expr {
    let k = seqs.len();
    Mat::from_fn(MatClass::Dense, k, k, |i, j| {
        let i = Expr::integer(i as i64);
        let to = if zero { i } else { ops::add(n, &i) };
        seqs[j].subs(n, &to)
    })
    .det("bareiss")
}

/// `wronskian(functions, var, method)`.
pub fn wronskian(functions: &[Expr], var: &Expr, method: &str) -> Expr {
    let n = functions.len();
    if n == 0 {
        return s::one();
    }
    Mat::from_fn(MatClass::Dense, n, n, |i, j| {
        crate::derivative::diff(&functions[i], &[var.clone(), Expr::integer(j as i64)])
    })
    .det(method)
}

/// `hessian(f, varlist, constraints)`.
pub fn hessian(f: &Expr, vars: &[Expr], constraints: &[Expr]) -> Mat {
    if vars.is_empty() {
        shape_error("`len(varlist)` must not be zero.");
    }
    let (m, n) = (constraints.len(), vars.len());
    let mut out = zeros(MatClass::Dense, m + n, m + n);
    for (k, g) in constraints.iter().enumerate() {
        for (i, v) in vars.iter().enumerate() {
            out.set(k, i + m, g.diff(v));
        }
    }
    for i in 0..n {
        for j in i..n {
            out.set(i + m, j + m, f.diff(&vars[i]).diff(&vars[j]));
        }
    }
    for i in 0..m + n {
        for j in i + 1..m + n {
            let e = out.get(i, j);
            out.set(j, i, e);
        }
    }
    out
}

impl Mat {
    /// `self.jacobian(X)`.
    pub fn jacobian(&self, x: &Mat) -> Mat {
        let length = |m: &Mat, what: &str| {
            if m.rows() == 1 {
                m.cols()
            } else if m.cols() == 1 {
                m.rows()
            } else {
                raise(ErrorKind::TypeError, what)
            }
        };
        let m = length(self, "``self`` must be a row or a column matrix");
        let n = length(x, "X must be a row or a column matrix");
        self.like(m, n, |j, i| self.nth(j).diff(&x.nth(i)))
    }

    /// `cls.irregular(ntop, *matrices)`: the rows.
    pub fn irregular(cls: MatClass, ntop: usize, b: &[Mat]) -> Mat {
        if ntop > b.len() {
            raise(ErrorKind::IndexError, "pop from empty list");
        }
        let mut dat: Vec<i64> = b.iter().map(|m| m.rows() as i64).collect();
        let mut active: Vec<usize> = (0..ntop).collect();
        let mut q = ntop..b.len();
        let cols: usize = active.iter().map(|i| b[*i].cols()).sum();
        let mut flat = Vec::new();
        let mut rows = 0;
        while dat.iter().any(|n| *n != 0) {
            let mut n = 0;
            for a in &mut active {
                let j = *a;
                // `b[j][-dat[j], :]`: for a matrix that is used up, the first
                // row again and then the next ones
                let (i, end) = (-dat[j], b[j].rows() as i64);
                if i >= end {
                    raise(ErrorKind::IndexError, "Index out of range");
                }
                let r = b[j].row(if i < 0 { i + end } else { i } as usize).flat();
                n += r.len();
                flat.extend(r);
                dat[j] -= 1;
                if dat[j] == 0
                    && let Some(next) = q.next()
                {
                    *a = next;
                }
            }
            if n != cols {
                raise(
                    ErrorKind::ValueError,
                    "Matrices provided do not appear to fill the space completely.",
                );
            }
            rows += 1;
        }
        Mat::new(cls, rows, if rows == 0 { 0 } else { cols }, flat)
    }
}
