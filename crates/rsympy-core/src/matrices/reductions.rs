//! `matrices/reductions.py` and `subspaces.py`: row reduction.

// The loops go over row and column numbers, as SymPy's do.
#![allow(clippy::needless_range_loop)]

use rsympy_num::Rational;

use super::determinant::{IsZero, Simp, find_reasonable_pivot};
use super::{Dom, Mat, MatClass, Sdm, simp};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// The options of `_row_reduce`.
#[derive(Clone, Copy)]
pub struct Reduce {
    pub normalize_last: bool,
    pub normalize: bool,
    pub zero_above: bool,
}

/// `simp::simplify` as a `simpfunc`.
pub const SIMPLIFY: Simp<'static> = &simp::simplify;
/// `_iszero` as an `iszerofunc`.
pub const ISZERO: IsZero<'static> = &simp::iszero;

impl Mat {
    /// The entries, if all are Rational (`_to_DM_ZZ_QQ`).
    pub fn rationals(&self) -> Option<Vec<Vec<Rational>>> {
        let ok = self
            .rep
            .items()
            .all(|(_, e)| e.is_Rational() && e.is_finite() != Some(false));
        ok.then(|| {
            self.tolist()
                .iter()
                .map(|r| {
                    r.iter()
                        .map(|e| e.as_rational().expect("Rational"))
                        .collect()
                })
                .collect()
        })
    }

    /// A matrix over QQ.
    pub fn from_rationals(cls: MatClass, rows: usize, cols: usize, v: &[Vec<Rational>]) -> Mat {
        let mut items = Vec::new();
        for (i, row) in v.iter().enumerate() {
            for (j, e) in row.iter().enumerate() {
                if !e.is_zero() {
                    items.push(((i, j), Expr::from_rational(e)));
                }
            }
        }
        let mut rep = Sdm::from_items(rows, cols, items);
        rep.convert_to(Dom::QQ);
        Mat::from_rep(cls, rep)
    }

    /// `_row_reduce(M, iszerofunc, simpfunc, ...)`: the matrix, the pivot
    /// columns and the swaps.
    pub fn row_reduce(
        &self,
        iszero: IsZero,
        simpfunc: Simp,
        how: Reduce,
    ) -> (Mat, Vec<usize>, Vec<(usize, usize)>) {
        let (rows, cols) = self.shape();
        let mut mat = self.tolist();
        let (mut pr, mut pc) = (0, 0);
        let mut pivots = Vec::new();
        let mut swaps = Vec::new();
        while pc < cols && pr < rows {
            let col: Vec<Expr> = mat[pr..].iter().map(|r| r[pc].clone()).collect();
            let pivot = find_reasonable_pivot(&col, iszero, simpfunc);
            for (offset, val) in pivot.newly_determined {
                mat[offset + pr][pc] = val;
            }
            let Some((offset, mut val)) = pivot.at else {
                pc += 1;
                continue;
            };
            pivots.push(pc);
            if offset != 0 {
                mat.swap(pr, offset + pr);
                swaps.push((pr, offset + pr));
            }
            let normalize = |row: &mut Vec<Expr>, c: usize, val: &Expr| {
                row[c] = s::one();
                for e in &mut row[c + 1..] {
                    *e = simp::isimp(&ops::div(e, val));
                }
            };
            if !how.normalize_last {
                normalize(&mut mat[pr], pc, &val);
                val = s::one();
            }
            for row in 0..rows {
                if row == pr || (!how.zero_above && row < pr) {
                    continue;
                }
                let v = mat[row][pc].clone();
                if iszero(&v) == Some(true) {
                    continue;
                }
                for p in 0..cols {
                    let e = ops::sub(&ops::mul(&val, &mat[row][p]), &ops::mul(&v, &mat[pr][p]));
                    mat[row][p] = simp::isimp(&e);
                }
            }
            pr += 1;
        }
        if how.normalize_last && how.normalize {
            for (i, c) in pivots.iter().enumerate() {
                let val = mat[i][*c].clone();
                mat[i][*c] = s::one();
                for e in &mut mat[i][c + 1..] {
                    *e = simp::isimp(&ops::div(e, &val));
                }
            }
        }
        let flat = mat.into_iter().flatten().collect();
        (Mat::new(self.cls, rows, cols, flat), pivots, swaps)
    }

    /// `self.rref(iszerofunc, simplify, normalize_last=...)`.
    pub fn rref(&self, iszero: IsZero, simpfunc: Simp, normalize_last: bool) -> (Mat, Vec<usize>) {
        if let Some(mut m) = self.rationals() {
            let (rows, cols) = self.shape();
            let pivots = rational_rref(&mut m, cols);
            return (Mat::from_rationals(MatClass::Dense, rows, cols, &m), pivots);
        }
        let how = Reduce {
            normalize_last,
            normalize: true,
            zero_above: true,
        };
        let (m, pivots, _) = self.row_reduce(iszero, simpfunc, how);
        (m, pivots)
    }

    /// `self.echelon_form(iszerofunc, simplify, with_pivots=True)`.
    pub fn echelon_form(&self, iszero: IsZero, simpfunc: Simp) -> (Mat, Vec<usize>) {
        let how = Reduce {
            normalize_last: true,
            normalize: false,
            zero_above: false,
        };
        let (m, pivots, _) = self.row_reduce(iszero, simpfunc, how);
        (m, pivots)
    }

    /// `self.rank(iszerofunc, simplify)`.
    pub fn rank(&self, iszero: IsZero, simpfunc: Simp) -> usize {
        let (rows, cols) = self.shape();
        if rows == 0 || cols == 0 {
            return 0;
        }
        let zeros: Vec<Option<bool>> = self.flat().iter().map(iszero).collect();
        let some_nonzero = zeros.contains(&Some(false));
        if (rows <= 1 || cols <= 1) && some_nonzero {
            return 1;
        }
        if rows == 2 && cols == 2 {
            if !some_nonzero && !zeros.contains(&None) {
                return 0;
            }
            let d = iszero(&self.det("bareiss"));
            if d == Some(true) && some_nonzero {
                return 1;
            }
            if d == Some(false) {
                return 2;
            }
        }
        // _permute_complexity_right
        let mut order: Vec<(usize, usize)> = (0..cols)
            .map(|j| {
                let unknown = self
                    .col(j)
                    .flat()
                    .iter()
                    .filter(|e| iszero(e).is_none())
                    .count();
                (unknown, j)
            })
            .collect();
        order.sort_unstable();
        let perm: Vec<usize> = order.into_iter().map(|(_, j)| j).collect();
        let m = self.extract(&(0..rows).collect::<Vec<_>>(), &perm);
        m.echelon_form(iszero, simpfunc).1.len()
    }

    /// `self.columnspace(simplify)`.
    pub fn columnspace(&self, simpfunc: Simp) -> Vec<Mat> {
        let (_, pivots) = self.echelon_form(ISZERO, simpfunc);
        pivots.into_iter().map(|i| self.col(i)).collect()
    }

    /// `self.rowspace(simplify)`.
    pub fn rowspace(&self, simpfunc: Simp) -> Vec<Mat> {
        let (reduced, pivots) = self.echelon_form(ISZERO, simpfunc);
        (0..pivots.len()).map(|i| reduced.row(i)).collect()
    }

    /// `self.nullspace(simplify, iszerofunc)`.
    pub fn nullspace(&self, iszero: IsZero, simpfunc: Simp) -> Vec<Mat> {
        let (reduced, pivots) = self.rref(iszero, simpfunc, true);
        let n = self.cols();
        (0..n)
            .filter(|i| !pivots.contains(i))
            .map(|free| {
                let mut vec = vec![s::zero(); n];
                vec[free] = s::one();
                for (row, col) in pivots.iter().enumerate() {
                    vec[*col] = ops::sub(&vec[*col], &reduced.get(row, free));
                }
                Mat::new(self.cls, n, 1, vec)
            })
            .collect()
    }

    /// `cls.orthogonalize(*vecs, normalize, rankcheck)`.
    pub fn orthogonalize(
        cls: MatClass,
        vecs: &[Mat],
        normalize: bool,
        rankcheck: bool,
    ) -> Vec<Mat> {
        let Some(first) = vecs.first() else {
            return Vec::new();
        };
        let all_row_vecs = first.rows() == 1;
        let cols: Vec<Mat> = vecs.iter().map(Mat::vec).collect();
        let (q, _) = Mat::hstack(cls, &cols).qr(normalize);
        if rankcheck && q.cols() < vecs.len() {
            crate::error::raise(
                crate::error::ErrorKind::ValueError,
                "GramSchmidt: vector set not linearly independent",
            );
        }
        (0..q.cols())
            .map(|i| {
                let c = q.col(i);
                if all_row_vecs { c.transpose() } else { c }.convert(cls)
            })
            .collect()
    }
}

/// The reduced row echelon form in place; gives the pivots.
fn rational_rref(m: &mut [Vec<Rational>], cols: usize) -> Vec<usize> {
    let mut pivots = Vec::new();
    for c in 0..cols {
        let r = pivots.len();
        let Some(p) = (r..m.len()).find(|i| !m[*i][c].is_zero()) else {
            continue;
        };
        m.swap(r, p);
        let inv = m[r][c].recip().expect("not zero");
        for e in &mut m[r][c..] {
            *e = &*e * &inv;
        }
        let row = m[r].clone();
        for (i, other) in m.iter_mut().enumerate() {
            if i != r && !other[c].is_zero() {
                let f = other[c].clone();
                for (e, x) in other[c..].iter_mut().zip(&row[c..]) {
                    if !x.is_zero() {
                        *e = &*e - &(&f * x);
                    }
                }
            }
        }
        pivots.push(c);
    }
    pivots
}

/// Whether an entry is a Float: such a matrix is over RR in a
/// `DomainMatrix`.
pub(super) fn has_float(m: &Mat) -> bool {
    m.rep.items().any(|(_, e)| e.is_cls(C::Float))
}
