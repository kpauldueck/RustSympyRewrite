//! `sympy.matrices.eigen`: eigenvalues and eigenvectors of matrices of
//! rational numbers. Other domains, and eigenvectors for irrational
//! eigenvalues (which SymPy finds over an extension of QQ), are not ported.

use rsympy_num::Rational;

use super::{Mat, reductions};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::polys::polyroots::{RootsOptions, multiple, roots_list};
use crate::py::PyDict;
use crate::univariate::rational_roots;

/// The entries of a square matrix over ZZ or QQ.
fn rationals(m: &Mat, what: &str) -> Vec<Vec<Rational>> {
    let entry = |i: usize, j: usize| match m.get(i, j).as_rational() {
        Some(r) => r,
        None => not_ported(format!("{what} of a matrix that is not rational")),
    };
    let row = |i: usize| (0..m.cols()).map(|j| entry(i, j)).collect();
    (0..m.rows()).map(row).collect()
}

/// `M.charpoly()`: the coefficients of `det(l - M)`, the constant term
/// first (by Faddeev and LeVerrier; the polynomial is the same).
fn charpoly(a: &[Vec<Rational>]) -> Vec<Rational> {
    let n = a.len();
    let zero = || Rational::from(0);
    let mut coeffs = vec![Rational::from(1)];
    let mut m = vec![vec![zero(); n]; n];
    for k in 1..=n {
        // M = A*M + c*I, c the last coefficient
        let mut next = vec![vec![zero(); n]; n];
        for (i, row) in a.iter().enumerate() {
            for (t, x) in row.iter().enumerate().filter(|(_, x)| !x.is_zero()) {
                for j in 0..n {
                    next[i][j] = &next[i][j] + &(x * &m[t][j]);
                }
            }
            next[i][i] = &next[i][i] + coeffs.last().expect("one");
        }
        m = next;
        // c = -trace(A*M)/k
        let mut trace = zero();
        for (i, row) in a.iter().enumerate() {
            for (j, x) in row.iter().enumerate() {
                trace = &trace + &(x * &m[j][i]);
            }
        }
        let k = Rational::from(k as i64);
        coeffs.push(-trace.div(&k).expect("not zero"));
    }
    coeffs.reverse();
    coeffs
}

/// `M.eigenvals(multiple=False)`: `_eigenvals_dict`, and for each block the
/// list `_eigenvals_list` makes.
fn eigenvals_of_blocks(m: &Mat) -> Vec<PyDict<Expr, i64>> {
    if m.is_empty() {
        return vec![];
    }
    if !m.is_square() {
        raise(
            ErrorKind::NonSquareMatrixError,
            "the matrix must be a square matrix.",
        );
    }
    let entries = rationals(m, "eigenvals");
    let blocks = m.strongly_connected_components();
    let eigenvals = |b: Vec<usize>| {
        // Fast path for a 1x1 block:
        if let [i] = b[..] {
            return [(m.get(i, i), 1)].into_iter().collect();
        }
        let row = |i: &usize| b.iter().map(|j| entries[*i][*j].clone()).collect();
        let block: Vec<Vec<Rational>> = b.iter().map(row).collect();
        let coeffs: Vec<Expr> = charpoly(&block)
            .into_iter()
            .rev()
            .map(|r| Expr::from_rational(&r))
            .collect();
        let eigs = roots_list(&coeffs, &RootsOptions::default());
        if eigs.iter().map(|(_, n)| *n).sum::<i64>() != b.len() as i64 {
            not_ported("eigenvals: charpoly.all_roots()");
        }
        eigs
    };
    blocks.into_iter().map(eigenvals).collect()
}

impl Mat {
    /// `self.eigenvals()`.
    pub fn eigenvals(&self) -> PyDict<Expr, i64> {
        let mut all_eigs: PyDict<Expr, i64> = PyDict::new();
        for eigs in eigenvals_of_blocks(self) {
            for (k, v) in eigs.iter() {
                let n = all_eigs.get(k).copied().unwrap_or(0);
                all_eigs.insert(k.clone(), n + v);
            }
        }
        all_eigs
    }

    /// `self.eigenvals(multiple=True)`.
    pub fn eigenvals_list(&self) -> Vec<Expr> {
        let blocks = eigenvals_of_blocks(self);
        blocks.iter().flat_map(multiple).collect()
    }

    /// `self.eigenvects()`: (eigenvalue, multiplicity, eigenvectors), by
    /// `_eigenvects_DOM`.
    pub fn eigenvects(&self) -> Vec<(Expr, i64, Vec<Mat>)> {
        if !self.is_square() {
            not_ported("eigenvects of a matrix that is not square");
        }
        let coeffs = charpoly(&rationals(self, "eigenvects"));
        let Some(roots) = rational_roots(&coeffs) else {
            not_ported("eigenvects for irrational eigenvalues");
        };
        let mut eigenvals: Vec<(Expr, i64)> = roots
            .into_iter()
            .map(|(r, n)| (Expr::from_rational(&r), n as i64))
            .collect();
        crate::compare::py_sort_by(&mut eigenvals, |a, b| {
            let key = |e: &Expr| crate::compare::default_sort_key(e, None);
            crate::compare::key_lt(&key(&a.0), &key(&b.0))
        });
        let eigenspace = |val: &Expr| {
            let mut m = self.clone();
            for i in 0..m.rows() {
                m.set(i, i, crate::ops::sub(&m.get(i, i), val));
            }
            m.nullspace(reductions::ISZERO)
        };
        let vects = |(val, n): (Expr, i64)| {
            let v = eigenspace(&val);
            (val, n, v)
        };
        eigenvals.into_iter().map(vects).collect()
    }
}
