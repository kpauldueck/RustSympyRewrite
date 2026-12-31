//! The few operations on dense matrices that the expansion uses, by
//! the arithmetic of [`crate::matrices`].

use crate::add::add;
use crate::expr::Expr;
use crate::matrices::{self, MatClass};
use crate::numbers::s;
use crate::ops;

/// A dense matrix of expressions, by rows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mat {
    pub rows: usize,
    pub cols: usize,
    pub entries: Vec<Expr>,
}

impl Mat {
    /// `Matrix(rows, cols, entries)`.
    pub fn new(rows: usize, cols: usize, entries: Vec<Expr>) -> Mat {
        assert_eq!(entries.len(), rows * cols, "a full matrix");
        Mat {
            rows,
            cols,
            entries,
        }
    }

    /// `Matrix(entries)`: one column.
    pub fn column(entries: Vec<Expr>) -> Mat {
        Mat::new(entries.len(), 1, entries)
    }

    /// `Matrix([entries])`: one row.
    pub fn row(entries: Vec<Expr>) -> Mat {
        Mat::new(1, entries.len(), entries)
    }

    /// `Matrix([[1] + [0]*(n - 1)])`.
    pub fn first_unit_row(n: usize) -> Mat {
        let mut m = Mat::new(1, n, vec![s::zero(); n]);
        m.entries[0] = s::one();
        m
    }

    /// `zeros(n)`.
    pub fn zeros(n: usize) -> Mat {
        Mat::new(n, n, vec![s::zero(); n * n])
    }

    /// `eye(n)`.
    pub fn eye(n: usize) -> Mat {
        let mut m = Mat::zeros(n);
        for i in 0..n {
            m.set(i, i, s::one());
        }
        m
    }

    /// `self[i, j]`.
    pub fn at(&self, i: usize, j: usize) -> &Expr {
        &self.entries[i * self.cols + j]
    }

    /// `self[i, j] = v`.
    pub fn set(&mut self, i: usize, j: usize, v: Expr) {
        self.entries[i * self.cols + j] = v;
    }

    /// `self.applyfunc(f)`.
    pub fn applyfunc(&self, f: impl Fn(&Expr) -> Expr) -> Mat {
        Mat {
            rows: self.rows,
            cols: self.cols,
            entries: self.entries.iter().map(f).collect(),
        }
    }

    /// `self.diff(x)`.
    pub fn diff(&self, x: &Expr) -> Mat {
        self.applyfunc(|e| e.diff(x))
    }

    /// The `MutableDenseMatrix`.
    pub fn to_matrix(&self) -> matrices::Mat {
        let entries = self.entries.clone();
        matrices::Mat::new(MatClass::Dense, self.rows, self.cols, entries)
    }

    /// A matrix object's entries.
    pub fn from_matrix(m: &matrices::Mat) -> Mat {
        Mat::new(m.rows(), m.cols(), m.flat())
    }

    /// `c*self` for a scalar `c`.
    pub fn scale(&self, c: &Expr) -> Mat {
        Mat::from_matrix(&self.to_matrix().scalar_rmul(c))
    }

    /// `self + other`.
    pub fn plus(&self, other: &Mat) -> Mat {
        Mat::from_matrix(&self.to_matrix().add(&other.to_matrix()))
    }

    /// `self*other`.
    pub fn times(&self, other: &Mat) -> Mat {
        Mat::from_matrix(&self.to_matrix().matmul(&other.to_matrix()))
    }

    /// `reduce(lambda s, m: s + m[0]*m[1], zip(self, other), S.Zero)`.
    pub fn dot(&self, other: &Mat) -> Expr {
        self.entries
            .iter()
            .zip(&other.entries)
            .fold(s::zero(), |acc, (a, b)| ops::add(&acc, &ops::mul(a, b)))
    }

    /// `Add(*c)` put at entry `i` of a row.
    pub(super) fn set_sum(&mut self, i: usize, terms: Vec<Expr>) {
        self.entries[i] = add(terms);
    }
}
