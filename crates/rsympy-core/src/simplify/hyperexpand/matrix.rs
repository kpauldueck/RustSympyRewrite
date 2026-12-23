//! The few operations on dense matrices that the expansion uses, entry by
//! entry as `sympy.matrices` does them (`DomainMatrix` over `EXRAW`).

use crate::add::add;
use crate::expr::Expr;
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

    /// `c*self` for a scalar `c`.
    pub fn scale(&self, c: &Expr) -> Mat {
        self.applyfunc(|e| ops::mul(c, e))
    }

    /// `self + other`.
    pub fn plus(&self, other: &Mat) -> Mat {
        assert_eq!((self.rows, self.cols), (other.rows, other.cols));
        let sums = self.entries.iter().zip(&other.entries);
        Mat::new(
            self.rows,
            self.cols,
            sums.map(|(a, b)| ops::add(a, b)).collect(),
        )
    }

    /// `self*other`: each entry is `sum(map(mul, row, column))`.
    pub fn times(&self, other: &Mat) -> Mat {
        assert_eq!(self.cols, other.rows);
        let mut out = Vec::with_capacity(self.rows * other.cols);
        for i in 0..self.rows {
            for j in 0..other.cols {
                out.push((0..self.cols).fold(s::zero(), |acc, k| {
                    ops::add(&acc, &ops::mul(self.at(i, k), other.at(k, j)))
                }));
            }
        }
        Mat::new(self.rows, other.cols, out)
    }

    /// `reduce(lambda s, m: s + m[0]*m[1], zip(self, other), S.Zero)`.
    pub fn dot(&self, other: &Mat) -> Expr {
        self.entries
            .iter()
            .zip(&other.entries)
            .fold(s::zero(), |acc, (a, b)| {
                ops::add(&acc, &ops::mul(a, b))
            })
    }

    /// `Add(*c)` put at entry `i` of a row.
    pub(super) fn set_sum(&mut self, i: usize, terms: Vec<Expr>) {
        self.entries[i] = add(terms);
    }
}
