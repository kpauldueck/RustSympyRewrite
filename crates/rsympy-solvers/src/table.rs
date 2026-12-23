//! A small table of expressions: what `simplex` and `recurr` need of
//! `Matrix`, without the domains and the sparse rows of
//! [`rsympy_core::matrices`], to and from which it converts at the ends.
//!
//! Only the constructor and the operators those modules call are here. They
//! give the elements that SymPy's `DomainMatrix` gives. Its rows are sparse, so
//! an element that is not stored is the Integer 0: the constructor stores what
//! is `!= 0`, which the Float 0.0 is, and the operators and `self[i, j] = e`
//! store what is truthy, which it is not. Division by a scalar multiplies with
//! its inverse, and `a - b` is `a + b*(-1)`, which matters for Floats.

use rsympy_core::add::add;
use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::numbers::py_eq;
use rsympy_core::matrices::{Mat, MatClass};
use rsympy_core::parsing::{Obj, matobj};
use rsympy_core::parsing::eval::{sympify_strict, type_name};
use rsympy_core::{ops, s};

/// A `Matrix`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Matrix {
    pub(crate) rows: usize,
    pub(crate) cols: usize,
    data: Vec<Expr>,
}

fn mismatched() -> ! {
    raise(ErrorKind::ValueError, "mismatched dimensions")
}

/// Whether the sparse representation has this element, given that a table
/// never holds a falsy one except the Float 0.0 of a constructor.
fn stored(e: &Expr) -> bool {
    !py_eq(e, &s::zero())
}

/// An element that an operator or an assignment gives.
fn element(e: Expr) -> Expr {
    if e.is_Number() && !e.truthy() {
        s::zero()
    } else {
        e
    }
}

impl Matrix {
    /// The result of an operator on the elements.
    fn result(rows: usize, cols: usize, flat: Vec<Expr>) -> Matrix {
        Matrix::new(rows, cols, flat.into_iter().map(element).collect())
    }

    /// `Matrix(rows, cols, flat)`
    pub(crate) fn new(rows: usize, cols: usize, flat: Vec<Expr>) -> Matrix {
        assert_eq!(flat.len(), rows * cols, "a full table");
        Matrix {
            rows,
            cols,
            data: flat,
        }
    }

    /// `Matrix(rows, cols, f)`
    pub(crate) fn from_fn(rows: usize, cols: usize, f: impl Fn(usize, usize) -> Expr) -> Matrix {
        let flat = (0..rows)
            .flat_map(|i| (0..cols).map(move |j| (i, j)))
            .map(|(i, j)| f(i, j))
            .collect();
        Matrix::new(rows, cols, flat)
    }

    /// `zeros(rows, cols)`
    pub(crate) fn zeros(rows: usize, cols: usize) -> Matrix {
        Matrix::new(rows, cols, vec![s::zero(); rows * cols])
    }

    /// `Matrix(items)` of a flat list: a column, or 0 by 0 when empty.
    pub(crate) fn column(items: Vec<Expr>) -> Matrix {
        let rows = items.len();
        Matrix::new(rows, usize::from(rows > 0), items)
    }

    /// `Matrix(lists)` of a list of rows.
    pub(crate) fn from_rows(lists: Vec<Vec<Expr>>) -> Matrix {
        let rows = lists.len();
        let cols = lists.first().map_or(0, Vec::len);
        if lists.iter().any(|r| r.len() != cols) {
            mismatched();
        }
        Matrix::new(rows, cols, lists.into_iter().flatten().collect())
    }

    /// The Python object: a `MutableDenseMatrix`.
    pub(crate) fn to_obj(&self) -> Obj {
        let m = Mat::new(MatClass::Dense, self.rows, self.cols, self.data.clone());
        matobj::wrap(m)
    }

    /// `Matrix(obj)`: a copy of a matrix, or the matrix of a list or tuple
    /// of numbers, or of lists of them.
    pub(crate) fn from_obj(o: &Obj) -> Matrix {
        if let Some(m) = matobj::matrix(o) {
            return Matrix::new(m.rows(), m.cols(), m.flat());
        }
        let sequence = |o: &Obj| match o {
            Obj::List(l) => Some(l.borrow().clone()),
            Obj::Tuple(t) => Some(t.to_vec()),
            Obj::None
            | Obj::Expr(_)
            | Obj::Int(_)
            | Obj::Float(_)
            | Obj::Bool(_)
            | Obj::Complex(..) => None,
            o => not_ported(format!("Matrix of a {}", type_name(o))),
        };
        let Some(dat) = sequence(o) else {
            match o {
                Obj::Expr(e) if !e.args().is_empty() => {
                    not_ported(format!("Matrix of a {}", e.class_name()))
                }
                _ => raise(
                    ErrorKind::TypeError,
                    "Data type not understood; expecting list of lists or lists of values.",
                ),
            }
        };
        let lists: Vec<Option<Vec<Obj>>> = dat.iter().map(sequence).collect();
        if lists.iter().all(Option::is_none) {
            return Matrix::column(dat.iter().map(sympify_strict).collect());
        }
        let lists: Vec<Vec<Expr>> = lists
            .into_iter()
            .map(|l| match l {
                Some(l) => l.iter().map(sympify_strict).collect(),
                None => raise(ErrorKind::ValueError, "expecting list of lists"),
            })
            .collect();
        Matrix::from_rows(lists)
    }

    /// `Matrix([[a, b], [c, d]])` for a table of matrices.
    pub(crate) fn blocks(table: &[&[&Matrix]]) -> Matrix {
        let mut out: Option<Matrix> = None;
        for row in table {
            // T = Matrix([i.T for i in row]), which puts them in a column
            let mut heights = row
                .iter()
                .filter(|m| m.rows > 0 || m.cols > 0)
                .map(|m| m.rows);
            let r = heights.next().unwrap_or(0);
            if heights.any(|h| h != r) {
                mismatched();
            }
            if r == 0 {
                raise(
                    ErrorKind::ZeroDivisionError,
                    "integer division or modulo by zero",
                );
            }
            let c = row.iter().map(|m| m.data.len()).sum::<usize>() / r;
            let flat: Vec<Expr> = (0..r)
                .flat_map(|i| row.iter().map(move |m| (i, m)))
                .filter(|(_, m)| m.rows > 0)
                .flat_map(|(i, m)| (0..m.cols).map(move |j| m.get(i, j).clone()))
                .collect();
            let part = Matrix::new(r, c, flat);
            out = Some(match out {
                None => part,
                Some(top) => {
                    if top.cols != part.cols {
                        mismatched();
                    }
                    top.stack(&part)
                }
            });
        }
        out.unwrap_or_else(|| Matrix::zeros(0, 0))
    }

    /// `bool(self)`: `len(self) != 0`.
    pub(crate) fn truthy(&self) -> bool {
        !self.data.is_empty()
    }

    /// `self[i, j]`
    pub(crate) fn get(&self, i: usize, j: usize) -> &Expr {
        assert!(j < self.cols, "a column of the table");
        &self.data[i * self.cols + j]
    }

    /// `self[i, j] = e`
    pub(crate) fn set(&mut self, i: usize, j: usize, e: Expr) {
        assert!(j < self.cols, "a column of the table");
        self.data[i * self.cols + j] = element(e);
    }

    /// `self[i]`, and iteration.
    pub(crate) fn flat(&self) -> &[Expr] {
        &self.data
    }

    /// `self.tolist()`
    pub(crate) fn tolist(&self) -> Vec<Vec<Expr>> {
        (0..self.rows)
            .map(|i| (0..self.cols).map(|j| self.get(i, j).clone()).collect())
            .collect()
    }

    /// `self[r0:r1, c0:c1]`
    pub(crate) fn slice(
        &self,
        rows: std::ops::Range<usize>,
        cols: std::ops::Range<usize>,
    ) -> Matrix {
        let (r0, c0) = (rows.start, cols.start);
        Matrix::from_fn(rows.len(), cols.len(), |i, j| {
            self.get(r0 + i, c0 + j).clone()
        })
    }

    /// `self.T`
    #[allow(non_snake_case)]
    pub(crate) fn T(&self) -> Matrix {
        Matrix::from_fn(self.cols, self.rows, |i, j| self.get(j, i).clone())
    }

    /// `self * b` for a number or expression `b`
    pub(crate) fn scale(&self, b: &Expr) -> Matrix {
        let one = |a: &Expr| {
            if stored(a) { ops::mul(a, b) } else { s::zero() }
        };
        Matrix::result(self.rows, self.cols, self.data.iter().map(one).collect())
    }

    /// `self / b`: `self * (1/b)`
    pub(crate) fn div(&self, b: &Expr) -> Matrix {
        self.scale(&ops::div(&s::one(), b))
    }

    /// `-self`
    pub(crate) fn neg(&self) -> Matrix {
        self.scale(&s::negative_one())
    }

    /// `self + other`
    pub(crate) fn add(&self, other: &Matrix) -> Matrix {
        if (self.rows, self.cols) != (other.rows, other.cols) {
            raise(ErrorKind::ShapeError, "Matrix size mismatch");
        }
        let one = |(a, b): (&Expr, &Expr)| match (stored(a), stored(b)) {
            (true, true) => ops::add(a, b),
            (true, false) => a.clone(),
            (false, _) => b.clone(),
        };
        let flat = self.data.iter().zip(&other.data).map(one).collect();
        Matrix::result(self.rows, self.cols, flat)
    }

    /// `self - other`
    pub(crate) fn sub(&self, other: &Matrix) -> Matrix {
        self.add(&other.neg())
    }

    /// `self * other` for a matrix `other` (`sdm_matmul_exraw`)
    pub(crate) fn mul(&self, other: &Matrix) -> Matrix {
        if self.cols != other.rows {
            raise(ErrorKind::ShapeError, "Matrix size mismatch");
        }
        let zero = s::zero();
        // 0*oo is nan, so only a finite factor skips zeros
        let finite = |e: &Expr| py_eq(&ops::mul(&zero, e), &zero);
        let one = |i: usize, j: usize| {
            let mut terms = Vec::new();
            for k in 0..self.cols {
                let (a, b) = (self.get(i, k), other.get(k, j));
                if stored(a) && (stored(b) || !finite(a)) {
                    terms.push(ops::mul(a, b));
                }
            }
            let mut sum = element(add(terms));
            for k in 0..self.cols {
                let (a, b) = (self.get(i, k), other.get(k, j));
                if !stored(a) && stored(b) && !finite(b) {
                    sum = ops::add(&sum, &ops::mul(a, b));
                }
            }
            sum
        };
        Matrix::from_fn(self.rows, other.cols, one)
    }

    /// The rows of `self` above those of `other`.
    fn stack(&self, other: &Matrix) -> Matrix {
        let mut data = self.data.clone();
        data.extend(other.data.iter().cloned());
        Matrix::new(self.rows + other.rows, self.cols, data)
    }

    /// `self.col_join(other)`
    pub(crate) fn col_join(&self, other: &Matrix) -> Matrix {
        if self.rows == 0 && self.cols != other.cols {
            return other.clone();
        }
        if self.cols != other.cols {
            raise(
                ErrorKind::ShapeError,
                "The matrices have incompatible number of columns",
            );
        }
        self.stack(other)
    }

    /// `self.row_join(other)`
    pub(crate) fn row_join(&self, other: &Matrix) -> Matrix {
        if self.cols == 0 && self.rows != other.rows {
            return other.clone();
        }
        if self.rows != other.rows {
            raise(
                ErrorKind::ShapeError,
                "The matrices have incompatible number of rows",
            );
        }
        Matrix::from_fn(self.rows, self.cols + other.cols, |i, j| {
            if j < self.cols {
                self.get(i, j).clone()
            } else {
                other.get(i, j - self.cols).clone()
            }
        })
    }
}
