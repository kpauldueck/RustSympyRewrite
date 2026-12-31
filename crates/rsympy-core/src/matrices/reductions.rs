//! `matrices/reductions.py` and `subspaces.py`: row reduction.

// The loops go over row and column numbers, as SymPy's do.
#![allow(clippy::needless_range_loop)]

use rsympy_num::{Int, Rational};
use rsympy_poly::el::El;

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

    /// `self.rank()` of a matrix of Rationals. (The usual way multiplies and
    /// never divides: the numbers double their length with each column.)
    pub fn rank_of_numbers(&self) -> Option<usize> {
        let rows = self.rationals()?;
        let rows: Vec<_> = rows.iter().map(|row| whole_row(row)).collect();
        Some(rsympy_poly::matrices::rank(&rows))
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
///
/// The form of a matrix is unique, so the way to it is free: rows of integers,
/// eliminated without fractions (Bareiss), whose entries are minors of the
/// matrix. Every pivot is the same number at the end, by which all is divided.
fn rational_rref(m: &mut [Vec<Rational>], cols: usize) -> Vec<usize> {
    let mut rows: Vec<Vec<Int>> = m.iter().map(|row| whole_row(row)).collect();
    if let Some(pivots) = modular_rref(m, &rows) {
        return pivots;
    }
    let mut pivots = Vec::new();
    let mut last = Int::ONE;
    for c in 0..cols {
        let r = pivots.len();
        // (a small pivot keeps the numbers small)
        let Some(p) = (r..rows.len())
            .filter(|i| !rows[*i][c].is_zero())
            .min_by_key(|i| rows[*i][c].bit_length())
        else {
            continue;
        };
        rows.swap(r, p);
        let row = std::mem::take(&mut rows[r]);
        let pivot = &row[c];
        for (i, other) in rows.iter_mut().enumerate() {
            if i == r {
                continue;
            }
            let f = std::mem::replace(&mut other[c], Int::ZERO);
            // left of `c` a row above has its own pivot, and is 0 elsewhere
            // but in the columns without one
            let from = if i < r { pivots[i] } else { c + 1 };
            for (k, (e, x)) in other.iter_mut().zip(&row).enumerate().skip(from) {
                if k == c {
                    continue;
                }
                let mut v = if e.is_zero() { Int::ZERO } else { &*e * pivot };
                if !x.is_zero() && !f.is_zero() {
                    v = v - &f * x;
                }
                *e = if last.is_one() { v } else { v.div_exact(&last) };
            }
        }
        last = pivot.clone();
        rows[r] = row;
        pivots.push(c);
    }
    for (i, (to, row)) in m.iter_mut().zip(rows).enumerate() {
        for (e, x) in to.iter_mut().zip(row) {
            *e = match i < pivots.len() && !x.is_zero() {
                true => Rational::new(x, last.clone()).expect("not zero"),
                false => Rational::ZERO,
            };
        }
    }
    pivots
}

/// [`rational_rref`] modulo primes, for matrices that are not small.
fn modular_rref(m: &mut [Vec<Rational>], rows: &[Vec<Int>]) -> Option<Vec<usize>> {
    if rows.len() < 8 || rows[0].len() < 8 {
        return None;
    }
    let rows: Vec<Vec<El>> = rows
        .iter()
        .map(|row| row.iter().cloned().map(El::Int).collect())
        .collect();
    let (rows, den, pivots) = rsympy_poly::matrices::rref_den(&rows, &rsympy_poly::Dom::ZZ)?;
    let El::Int(den) = den else { return None };
    for (to, row) in m.iter_mut().zip(rows) {
        for (e, x) in to.iter_mut().zip(row) {
            let El::Int(x) = x else { return None };
            *e = if x.is_zero() {
                Rational::ZERO
            } else {
                Rational::new(x, den.clone()).expect("not zero")
            };
        }
    }
    Some(pivots)
}

/// The row times a number that makes all of its entries integers.
fn whole_row(row: &[Rational]) -> Vec<Int> {
    let den = (row.iter()).fold(Int::ONE, |d, e| {
        if e.denom().is_one() {
            d
        } else {
            d.lcm(e.denom())
        }
    });
    row.iter()
        .map(|e| match den == *e.denom() {
            true => e.numer().clone(),
            false => e.numer() * &den.div_exact(e.denom()),
        })
        .collect()
}

/// Whether an entry is a Float: such a matrix is over RR in a
/// `DomainMatrix`.
pub(super) fn has_float(m: &Mat) -> bool {
    m.rep.items().any(|(_, e)| e.is_cls(C::Float))
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// Gauss and Jordan's way with fractions, for comparison.
    fn with_fractions(m: &mut [Vec<Rational>], cols: usize) -> Vec<usize> {
        let mut pivots = Vec::new();
        for c in 0..cols {
            let r = pivots.len();
            let Some(p) = (r..m.len()).find(|i| !m[*i][c].is_zero()) else {
                continue;
            };
            m.swap(r, p);
            let inv = m[r][c].recip().unwrap();
            let row: Vec<Rational> = m[r].iter().map(|e| e * &inv).collect();
            m[r] = row.clone();
            for (i, other) in m.iter_mut().enumerate() {
                let f = other[c].clone();
                if i != r {
                    for (e, x) in other.iter_mut().zip(&row) {
                        *e = &*e - &(&f * x);
                    }
                }
            }
            pivots.push(c);
        }
        pivots
    }

    pub(crate) fn rref_of_rationals() {
        let mut seed = 1u64;
        let mut next = |n: u64| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % n
        };
        for case in 0..2000 {
            let (rows, cols) = (1 + next(6) as usize, 1 + next(8) as usize);
            let zeros = next(9);
            let mut a: Vec<Vec<Rational>> = (0..rows)
                .map(|_| {
                    let entry = |_| {
                        if next(10) < zeros {
                            return Rational::ZERO;
                        }
                        let n = Int::from(next(19) as i64 - 9);
                        let n = if case % 5 == 0 {
                            n * Int::from(7).pow(40)
                        } else {
                            n
                        };
                        Rational::new(n, Int::from(1 + next(6) as i64)).unwrap()
                    };
                    (0..cols).map(entry).collect()
                })
                .collect();
            if rows > 1 && case % 3 == 0 {
                a[rows - 1] = a[0].clone();
            }
            let mut b = a.clone();
            assert_eq!(rational_rref(&mut a, cols), with_fractions(&mut b, cols));
            assert_eq!(a, b);
        }
    }
}
