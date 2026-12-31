//! `matrices/determinant.py`: pivots, determinants and minors.

use rsympy_num::HashMap;
use rsympy_poly::{domain::Dom, el::El};

use super::{Mat, non_square, py_sum, sdm, simp};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::exprtools::py_lt;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// An `iszerofunc`.
pub type IsZero<'a> = &'a dyn Fn(&Expr) -> Option<bool>;
/// A `simpfunc`.
pub type Simp<'a> = &'a dyn Fn(&Expr) -> Expr;

/// What a pivot search returns.
#[derive(Default)]
pub struct Pivot {
    /// The offset and the value of the pivot, if there is one.
    pub at: Option<(usize, Expr)>,
    pub assumed_nonzero: bool,
    pub newly_determined: Vec<(usize, Expr)>,
}

/// `_find_reasonable_pivot(col, iszerofunc, simpfunc)`.
pub fn find_reasonable_pivot(col: &[Expr], iszero: IsZero, simpfunc: Simp) -> Pivot {
    let mut newly_determined = Vec::new();
    let is_float = |x: &Expr| x.is_cls(C::Float);
    if col.iter().all(|x| is_float(x) || x.is_Integer()) && col.iter().any(is_float) {
        let abs: Vec<Expr> = col.iter().map(ops::abs).collect();
        let mut index = 0;
        for (i, x) in abs.iter().enumerate() {
            if py_lt(&abs[index], x) {
                index = i;
            }
        }
        // `col_abs.index(max_value)`: the first equal one
        let index = abs.iter().position(|x| *x == abs[index]).unwrap_or(index);
        if iszero(&abs[index]) == Some(true) {
            if sdm::nonzero(&abs[index]) {
                newly_determined = col
                    .iter()
                    .enumerate()
                    .filter(|(_, x)| sdm::nonzero(x))
                    .map(|(i, _)| (i, s::zero()))
                    .collect();
            }
            return Pivot {
                newly_determined,
                ..Pivot::default()
            };
        }
        return Pivot {
            at: Some((index, col[index].clone())),
            ..Pivot::default()
        };
    }
    let mut possible_zeros = Vec::new();
    for (i, x) in col.iter().enumerate() {
        let z = iszero(x);
        if z == Some(false) {
            return Pivot {
                at: Some((i, x.clone())),
                ..Pivot::default()
            };
        }
        possible_zeros.push(z);
    }
    let all_zero = |p: &[Option<bool>]| p.iter().all(|z| *z == Some(true));
    if all_zero(&possible_zeros) {
        return Pivot::default();
    }
    for (i, x) in col.iter().enumerate() {
        if possible_zeros[i].is_some() {
            continue;
        }
        let simped = simpfunc(x);
        let z = iszero(&simped);
        if z.is_some() {
            newly_determined.push((i, simped.clone()));
        }
        if z == Some(false) {
            return Pivot {
                at: Some((i, simped)),
                assumed_nonzero: false,
                newly_determined,
            };
        }
        possible_zeros[i] = z;
    }
    if all_zero(&possible_zeros) {
        return Pivot {
            newly_determined,
            ..Pivot::default()
        };
    }
    for (i, x) in col.iter().enumerate() {
        if possible_zeros[i].is_none() && simp::equals(x, &s::zero()) == Some(true) {
            possible_zeros[i] = Some(true);
            newly_determined.push((i, s::zero()));
        }
    }
    let at = possible_zeros
        .iter()
        .position(Option::is_none)
        .map(|i| (i, col[i].clone()));
    Pivot {
        assumed_nonzero: at.is_some(),
        at,
        newly_determined,
    }
}

/// `_find_reasonable_pivot_naive(col, iszerofunc, simpfunc)`.
pub fn find_reasonable_pivot_naive(col: &[Expr], iszero: IsZero, simpfunc: Option<Simp>) -> Pivot {
    let mut unknown: Vec<(usize, Expr)> = Vec::new();
    for (i, x) in col.iter().enumerate() {
        match iszero(x) {
            Some(false) => {
                return Pivot {
                    at: Some((i, x.clone())),
                    ..Pivot::default()
                };
            }
            None => unknown.push((i, x.clone())),
            _ => {}
        }
    }
    let mut newly_determined = Vec::new();
    for (i, x) in &unknown {
        let Some(simpfunc) = simpfunc else {
            break;
        };
        let simped = simpfunc(x);
        // (`id(col_val) != id(tmp_col_val)`)
        if simped != *x {
            newly_determined.push((*i, simped.clone()));
            if iszero(&simped) == Some(false) {
                return Pivot {
                    at: Some((*i, simped)),
                    assumed_nonzero: false,
                    newly_determined,
                };
            }
        }
    }
    let first = unknown.into_iter().next();
    Pivot {
        assumed_nonzero: first.is_some(),
        at: first,
        newly_determined,
    }
}

/// The `method` of `det`, in lower case, by its own name.
pub fn det_method(lower: &str) -> &str {
    let method = match lower {
        "bareis" => "bareiss",
        "det_lu" => "lu",
        m => m,
    };
    if !["bareiss", "berkowitz", "lu", "domain-ge", "bird", "laplace"].contains(&method) {
        raise(
            ErrorKind::ValueError,
            format!("Determinant method '{method}' unrecognized"),
        );
    }
    method
}

/// Determinants of square matrices, by the entries.
pub(super) type Minors = HashMap<Vec<Expr>, Expr>;

impl Mat {
    fn e(&self, i: usize, j: usize) -> Expr {
        self.get(i, j)
    }

    /// `M[0, 0]*M[1, 1] - M[0, 1]*M[1, 0]`.
    fn det2(&self) -> Expr {
        ops::sub(
            &ops::mul(&self.e(0, 0), &self.e(1, 1)),
            &ops::mul(&self.e(0, 1), &self.e(1, 0)),
        )
    }

    /// `self.det(method)`.
    pub fn det(&self, method: &str) -> Expr {
        self.det_with(method, None)
    }

    /// `self.det(method, iszerofunc)`.
    pub fn det_with(&self, method: &str, iszero: Option<IsZero>) -> Expr {
        let lower = method.to_lowercase();
        let method = det_method(&lower);
        if self.is_square() {
            match self.rows() {
                0 => return s::one(),
                1 => return self.e(0, 0),
                2 => return simp::isimp(&self.det2()),
                3 => {
                    let t = |a: (usize, usize), b: (usize, usize), c: (usize, usize)| {
                        ops::mul(
                            &ops::mul(&self.e(a.0, a.1), &self.e(b.0, b.1)),
                            &self.e(c.0, c.1),
                        )
                    };
                    let mut m = t((0, 0), (1, 1), (2, 2));
                    m = ops::add(&m, &t((0, 1), (1, 2), (2, 0)));
                    m = ops::add(&m, &t((0, 2), (1, 0), (2, 1)));
                    m = ops::sub(&m, &t((0, 2), (1, 1), (2, 0)));
                    m = ops::sub(&m, &t((0, 0), (1, 2), (2, 1)));
                    m = ops::sub(&m, &t((0, 1), (1, 0), (2, 2)));
                    return simp::isimp(&m);
                }
                _ => {}
            }
        }
        if iszero.is_none()
            && self.is_square()
            && let Some(rows) = self.rationals()
        {
            let rows: Vec<Vec<El>> = rows
                .into_iter()
                .map(|row| row.into_iter().map(El::Rat).collect())
                .collect();
            if let Some(El::Rat(det)) = rsympy_poly::matrices::det(&rows, &Dom::QQ) {
                return Expr::from_rational(&det);
            }
        }
        let dets = self
            .strongly_connected_components()
            .iter()
            .map(|b| {
                let b = self.extract(b, b);
                match method {
                    "domain-ge" => b.det_dom(),
                    "bareiss" => match iszero {
                        Some(iszero) => b.det_bareiss_with(iszero),
                        None => b.det_bareiss(),
                    },
                    "berkowitz" => b.det_berkowitz(),
                    "lu" => b.det_lu_with(iszero.unwrap_or(&simp::iszero), None),
                    "bird" => b.det_bird(),
                    _ => b.det_laplace(),
                }
            })
            .collect();
        crate::mul::mul(dets)
    }

    fn check_square(&self) {
        if !self.is_square() {
            non_square();
        }
    }

    /// `_det_bareiss(M)`.
    pub fn det_bareiss(&self) -> Expr {
        self.check_square();
        if let Some(det) = super::detpoly::det(self) {
            return det;
        }
        self.det_bareiss_with(&simp::is_zero_after_expand_mul)
    }

    /// `_det_bareiss(M, iszerofunc)`.
    pub fn det_bareiss_with(&self, iszero: IsZero) -> Expr {
        fn bareiss(mat: &Mat, cumm: &Expr, iszero: IsZero) -> Expr {
            match mat.rows() {
                0 => return s::one(),
                1 => return mat.get(0, 0),
                _ => {}
            }
            let pivot = find_reasonable_pivot(&mat.col(0).flat(), iszero, &simp::simplify);
            let Some((pos, val)) = pivot.at else {
                return s::zero();
            };
            let sign = Expr::integer(if pos % 2 == 1 { -1 } else { 1 });
            let next = mat.minor_submatrix_at(Some(pos), None);
            let m = mat.like(mat.rows() - 1, mat.cols() - 1, |i, j| {
                let ret = ops::sub(
                    &ops::mul(&val, &next.get(i, j + 1)),
                    &ops::mul(&mat.get(pos, j + 1), &next.get(i, 0)),
                );
                let ret = ops::div(&ret, cumm);
                if !simp::intermediate(true) && !ret.is_Atom() {
                    return simp::cancel(&ret);
                }
                simp::isimp(&ret)
            });
            ops::reflected::mul(&sign, &bareiss(&m, &val, iszero))
        }
        self.check_square();
        bareiss(self, &s::one(), iszero)
    }

    /// `_berkowitz_vector(M)`.
    fn berkowitz_vector(&self) -> Mat {
        let n = self.rows();
        match n {
            0 => return self.like(1, 1, |_, _| s::one()),
            1 => {
                return Mat::new(self.cls, 2, 1, vec![s::one(), ops::neg(&self.e(0, 0))]);
            }
            _ => {}
        }
        let r = self.block(0..1, 1..n);
        let a = self.block(1..n, 1..n);
        let mut diags = vec![self.block(1..n, 0..1)];
        for i in 0..n - 2 {
            diags.push(a.matmul(&diags[i]));
        }
        let mut entries = vec![s::one(), ops::neg(&self.e(0, 0))];
        entries.extend(diags.iter().map(|d| r.neg().matmul(d).get(0, 0)));
        let toeplitz = self.like(n + 1, n, |i, j| {
            if j > i {
                s::zero()
            } else {
                entries[i - j].clone()
            }
        });
        toeplitz.matmul(&a.berkowitz_vector())
    }

    /// `_det_berkowitz(M)`.
    pub fn det_berkowitz(&self) -> Expr {
        self.check_square();
        if self.rows() == 0 {
            return s::one();
        }
        let v = self.berkowitz_vector();
        let sign = Expr::integer(if (v.len() - 1) % 2 == 1 { -1 } else { 1 });
        ops::reflected::mul(&sign, &v.nth(v.len() - 1))
    }

    /// `_det_LU(M, iszerofunc, simpfunc)`.
    pub fn det_lu_with(&self, iszero: IsZero, simpfunc: Option<Simp>) -> Expr {
        self.check_square();
        let n = self.rows();
        if n == 0 {
            return s::one();
        }
        let (lu, swaps) = self.lu_simple(iszero, simpfunc, false);
        if iszero(&lu.get(n - 1, n - 1)) == Some(true) {
            return s::zero();
        }
        let mut det = Expr::integer(if swaps.len() % 2 == 1 { -1 } else { 1 });
        for k in 0..n {
            det = ops::mul(&det, &lu.get(k, k));
        }
        det
    }

    /// `_det_laplace(M)`.
    pub fn det_laplace(&self) -> Expr {
        self.det_laplace_with(&mut HashMap::default())
    }

    /// `det_laplace`, which keeps the determinants of the submatrices, by
    /// their entries, as SymPy's cache does: without that the work grows with
    /// the factorial of the size.
    pub(super) fn det_laplace_with(&self, known: &mut Minors) -> Expr {
        self.check_square();
        let n = self.rows();
        if n <= 2 {
            return self.det_laplace_entries(known);
        }
        let key = self.flat();
        if let Some(det) = known.get(&key) {
            return det.clone();
        }
        let det = self.det_laplace_entries(known);
        known.insert(key, det.clone());
        det
    }

    fn det_laplace_entries(&self, known: &mut Minors) -> Expr {
        match self.rows() {
            0 => s::one(),
            1 => self.nth(0),
            2 => self.det2(),
            n => py_sum((0..n).map(|i| {
                let sign = Expr::integer(if i % 2 == 1 { -1 } else { 1 });
                let t = ops::reflected::mul(&sign, &self.e(0, i));
                let minor = self.minor_submatrix_at(Some(0), Some(i));
                ops::mul(&t, &minor.det_laplace_with(known))
            })),
        }
    }

    /// `_det_bird(M)`.
    pub fn det_bird(&self) -> Expr {
        let n = self.rows();
        if n == 0 {
            return s::one();
        }
        if n > 1 && !self.is_square() {
            raise(ErrorKind::DMShapeError, "incompatible matrix shapes");
        }
        let m = self.tolist();
        let mut f = m.clone();
        for _ in 0..n - 1 {
            // mu(F)
            let mut total = s::zero();
            let mut sums = vec![s::zero()];
            for i in (1..n).rev() {
                total = ops::sub(&total, &f[i][i]);
                sums.push(total.clone());
            }
            sums.reverse();
            for (i, row) in f.iter_mut().enumerate() {
                row[..i].fill(s::zero());
                row[i] = sums[i].clone();
            }
            // DDM.matmul
            f = f
                .iter()
                .map(|row| {
                    (0..n)
                        .map(|j| {
                            row.iter()
                                .zip(&m)
                                .fold(s::zero(), |acc, (a, r)| ops::add(&acc, &ops::mul(a, &r[j])))
                        })
                        .collect()
                })
                .collect();
        }
        let det = f[0][0].clone();
        if n.is_multiple_of(2) {
            ops::neg(&det)
        } else {
            det
        }
    }

    /// The matrix without a row and a column.
    fn minor_submatrix_at(&self, i: Option<usize>, j: Option<usize>) -> Mat {
        let without = |n, x: Option<usize>| (0..n).filter(|a| Some(*a) != x).collect::<Vec<_>>();
        self.extract(&without(self.rows(), i), &without(self.cols(), j))
    }

    /// `self.minor_submatrix(i, j)`.
    pub fn minor_submatrix(&self, i: i64, j: i64) -> Mat {
        let (rows, cols) = (self.rows() as i64, self.cols() as i64);
        let i = if i < 0 { i + rows } else { i };
        let j = if j < 0 { j + cols } else { j };
        if !(0..rows).contains(&i) || !(0..cols).contains(&j) {
            raise(
                ErrorKind::ValueError,
                "`i` and `j` must satisfy 0 <= i < ``M.rows`` and 0 <= j < ``M.cols``",
            );
        }
        self.minor_submatrix_at(Some(i as usize), Some(j as usize))
    }

    /// `self.minor(i, j, method)`.
    pub fn minor(&self, i: i64, j: i64, method: &str) -> Expr {
        self.check_square();
        self.minor_submatrix(i, j).det(method)
    }

    /// `self.cofactor(i, j, method)`.
    pub fn cofactor(&self, i: i64, j: i64, method: &str) -> Expr {
        let odd = Expr::integer((i + j).rem_euclid(2));
        self.signed_minor(&odd, i, j, method)
    }

    /// `S.NegativeOne**odd * self.minor(i, j, method)`.
    fn signed_minor(&self, odd: &Expr, i: i64, j: i64, method: &str) -> Expr {
        if self.rows() < 1 {
            non_square();
        }
        self.check_square();
        let sign = ops::pow(&s::negative_one(), odd);
        ops::mul(&sign, &self.minor(i, j, method))
    }

    /// `self.cofactor_matrix(method)`.
    pub fn cofactor_matrix(&self, method: &str) -> Mat {
        self.check_square();
        self.like(self.rows(), self.cols(), |i, j| {
            // the indices are Integers here (seen under `evaluate(False)`)
            let (i, j) = (i as i64, j as i64);
            let sum = ops::add(&Expr::integer(i), &Expr::integer(j));
            self.signed_minor(&ops::rem(&sum, &Expr::integer(2)), i, j, method)
        })
    }

    /// `self.adjugate(method)`.
    pub fn adjugate(&self, method: &str) -> Mat {
        self.cofactor_matrix(method).transpose()
    }

    /// `self.per()`.
    pub fn per(&self) -> Expr {
        let t;
        let m = if self.rows() > self.cols() {
            t = self.transpose();
            &t
        } else {
            self
        };
        let (rows, cols) = m.shape();
        let mut perm = s::zero();
        for size in 1..=rows {
            for subset in crate::logic::boolalg::combinations(cols, size) {
                let mut prod = s::one();
                for i in 0..rows {
                    prod = ops::mul(&prod, &py_sum(subset.iter().map(|j| m.get(i, *j))));
                }
                let sign = Expr::integer(if size % 2 == 1 { -1 } else { 1 });
                let choose = crate::functions::factorials::binomial(
                    &Expr::integer((cols - size) as i64),
                    &Expr::integer((rows - size) as i64),
                );
                perm = ops::add(&perm, &ops::mul(&ops::mul(&prod, &sign), &choose));
            }
        }
        let sign = Expr::integer(if rows % 2 == 1 { -1 } else { 1 });
        simp::simplify(&ops::mul(&perm, &sign))
    }
}
