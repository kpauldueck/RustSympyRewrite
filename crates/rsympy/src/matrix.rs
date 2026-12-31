//! Explicit matrices.

use std::fmt;

use rsympy_core::Expr;
use rsympy_core::matrices::{Mat, MatClass};
use rsympy_core::parsing::Obj;

use crate::error::{Error, Result};
use crate::value::{Value, call, call_method, operate};

/// SymPy's `Matrix`, but one that does not change: every method gives a new
/// one.
///
/// ```
/// use rsympy::Matrix;
///
/// let m = Matrix::new([[1, 2], [3, 4]])?;
/// assert_eq!(m.det()?, (-2).into());
/// assert_eq!(m.mul(&m.inverse()?)?, Matrix::identity(2)?);
/// assert_eq!(m.transpose()?.get(0, 1), Some(3.into()));
/// # Ok::<(), rsympy::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct Matrix(Mat);

impl Matrix {
    /// From its rows, which have to be of one length.
    pub fn new<R, E>(rows: impl IntoIterator<Item = R>) -> Result<Matrix>
    where
        R: IntoIterator<Item = E>,
        E: Into<Expr>,
    {
        let row = |r: R| Value::List(r.into_iter().map(|e| Value::Expr(e.into())).collect());
        let rows = Value::List(rows.into_iter().map(row).collect());
        call("Matrix", [rows])?.into_matrix()
    }

    /// A matrix with one column.
    pub fn column<E: Into<Expr>>(entries: impl IntoIterator<Item = E>) -> Result<Matrix> {
        Matrix::new(entries.into_iter().map(|e| [e]))
    }

    /// 1 on the diagonal, 0 elsewhere.
    pub fn identity(n: u32) -> Result<Matrix> {
        call("eye", [i64::from(n).into()])?.into_matrix()
    }

    /// 0 everywhere.
    pub fn zeros(rows: u32, columns: u32) -> Result<Matrix> {
        call("zeros", [i64::from(rows).into(), i64::from(columns).into()])?.into_matrix()
    }

    pub(crate) fn from_mat(m: Mat) -> Matrix {
        Matrix(m)
    }

    pub(crate) fn into_obj(self) -> Obj {
        Obj::Matrix(std::rc::Rc::new(std::cell::RefCell::new(self.0)))
    }

    /// How many rows it has.
    pub fn rows(&self) -> usize {
        self.0.rows()
    }

    /// How many columns it has.
    pub fn columns(&self) -> usize {
        self.0.cols()
    }

    /// The entry in a row and a column, both counted from 0.
    pub fn get(&self, row: usize, column: usize) -> Option<Expr> {
        (row < self.rows() && column < self.columns()).then(|| self.0.get(row, column))
    }

    /// Any method of SymPy's `Matrix`: `m.call("charpoly", [])`.
    pub fn call(&self, method: &str, args: impl IntoIterator<Item = Value>) -> Result<Value> {
        call_method(self.clone(), method, args)
    }

    /// `self + other`
    pub fn add(&self, other: &Matrix) -> Result<Matrix> {
        operate(self, "+", other)?.into_matrix()
    }

    /// `self - other`
    pub fn sub(&self, other: &Matrix) -> Result<Matrix> {
        operate(self, "-", other)?.into_matrix()
    }

    /// `self * other`
    pub fn mul(&self, other: &Matrix) -> Result<Matrix> {
        operate(self, "*", other)?.into_matrix()
    }

    /// Every entry times `factor`.
    pub fn scale(&self, factor: impl Into<Expr>) -> Result<Matrix> {
        operate(self, "*", factor.into())?.into_matrix()
    }

    /// `self ** n`
    pub fn pow(&self, n: i64) -> Result<Matrix> {
        operate(self, "**", n)?.into_matrix()
    }

    /// The rows as columns: `M.T`.
    pub fn transpose(&self) -> Result<Matrix> {
        self.call("transpose", [])?.into_matrix()
    }

    /// The determinant. Raises `NonSquareMatrixError` if there is none.
    pub fn det(&self) -> Result<Expr> {
        self.call("det", [])?.into_expr()
    }

    /// `M**-1`. Raises `NonInvertibleMatrixError` if there is none.
    pub fn inverse(&self) -> Result<Matrix> {
        self.call("inv", [])?.into_matrix()
    }

    /// How many of its rows are independent of each other.
    pub fn rank(&self) -> Result<usize> {
        self.call("rank", [])?.into_count()
    }

    /// The sum of the diagonal.
    pub fn trace(&self) -> Result<Expr> {
        self.call("trace", [])?.into_expr()
    }

    /// The reduced row echelon form and the columns with its pivots.
    pub fn rref(&self) -> Result<(Matrix, Vec<usize>)> {
        let [m, pivots] = self.call("rref", [])?.into_array()?;
        let pivots = pivots.into_items()?.into_iter().map(Value::into_count);
        Ok((m.into_matrix()?, pivots.collect::<Result<_>>()?))
    }

    /// The vectors that this matrix makes 0: a basis of them.
    pub fn nullspace(&self) -> Result<Vec<Matrix>> {
        matrices(self.call("nullspace", [])?)
    }

    /// `x` with `self * x = b` (`LUsolve`).
    pub fn solve(&self, b: &Matrix) -> Result<Matrix> {
        self.call("LUsolve", [b.into()])?.into_matrix()
    }

    /// The eigenvalues and how often each counts.
    ///
    /// ```
    /// # use rsympy::Matrix;
    /// let m = Matrix::new([[2, 0], [0, 2]])?;
    /// assert_eq!(m.eigenvalues()?, [(2.into(), 2)]);
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn eigenvalues(&self) -> Result<Vec<(Expr, usize)>> {
        match self.call("eigenvals", [])? {
            Value::Dict(pairs) => {
                let pair = |(k, v): (Value, Value)| Ok((k.into_expr()?, v.into_count()?));
                pairs.into_iter().map(pair).collect()
            }
            other => Err(other.unexpected()),
        }
    }

    /// The eigenvalues, how often each counts, and a basis of its vectors.
    pub fn eigenvectors(&self) -> Result<Vec<(Expr, usize, Vec<Matrix>)>> {
        let one = |v: Value| {
            let [value, count, vectors] = v.into_array()?;
            Ok((value.into_expr()?, count.into_count()?, matrices(vectors)?))
        };
        let all = self.call("eigenvects", [])?.into_items()?;
        all.into_iter().map(one).collect()
    }

    /// The derivatives of a column of expressions, one column for each of `by`.
    ///
    /// ```
    /// use rsympy::{Matrix, parse, symbols};
    ///
    /// let [x, y] = symbols(["x", "y"]);
    /// let m = Matrix::column([parse("x*y")?, parse("x**2")?])?;
    /// assert_eq!(m.jacobian([x, y])?.to_string(), "Matrix([\n[  y, x],\n[2*x, 0]])");
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn jacobian<E: Into<Expr>>(&self, by: impl IntoIterator<Item = E>) -> Result<Matrix> {
        let by = by.into_iter().map(|e| Value::Expr(e.into())).collect();
        self.call("jacobian", [Value::List(by)])?.into_matrix()
    }

    /// All entries, row by row.
    pub fn entries(&self) -> Vec<Expr> {
        let all = (0..self.rows()).flat_map(|r| (0..self.columns()).map(move |c| (r, c)));
        all.filter_map(|(r, c)| self.get(r, c)).collect()
    }

    /// `self.applyfunc(f)`: a matrix of `f` of each entry.
    ///
    /// ```
    /// # use rsympy::{Matrix, nsimplify, parse};
    /// let m = Matrix::new([[parse("0.5")?, 2.into()]])?;
    /// assert_eq!(m.map(nsimplify)?, Matrix::new([[parse("1/2")?, 2.into()]])?);
    /// # Ok::<(), rsympy::Error>(())
    /// ```
    pub fn map(&self, f: impl Fn(Expr) -> Result<Expr>) -> Result<Matrix> {
        let row = |i| (0..self.columns()).map(|j| f(self.0.get(i, j))).collect();
        let rows: Vec<Vec<Expr>> = (0..self.rows()).map(row).collect::<Result<_>>()?;
        if self.0.is_empty() {
            Ok(self.clone())
        } else {
            Matrix::new(rows)
        }
    }

    /// `self.dot(other)`, of vectors.
    pub fn dot(&self, other: &Matrix) -> Result<Expr> {
        self.call("dot", [other.into()])?.into_expr()
    }

    /// The length of a vector.
    pub fn norm(&self) -> Result<Expr> {
        self.call("norm", [])?.into_expr()
    }

    /// Every entry simplified.
    pub fn simplify(&self) -> Result<Matrix> {
        call("simplify", [self.into()])?.into_matrix()
    }

    /// `self.subs(old, new)`
    pub fn subs(&self, old: impl Into<Expr>, new: impl Into<Expr>) -> Result<Matrix> {
        self.call("subs", [old.into().into(), new.into().into()])?
            .into_matrix()
    }
}

fn matrices(v: Value) -> Result<Vec<Matrix>> {
    v.into_items()?
        .into_iter()
        .map(Value::into_matrix)
        .collect()
}

impl Value {
    /// The matrix that this is.
    pub fn into_matrix(self) -> Result<Matrix> {
        let found = match &self {
            Value::Matrix(m) => Some(&m.0),
            Value::Expr(e) => e.as_mat(),
            _ => None,
        };
        match found {
            Some(m) => Ok(Matrix(m.convert(MatClass::Dense))),
            None => Err(self.unexpected()),
        }
    }

    fn into_count(self) -> Result<usize> {
        match &self {
            Value::Int(n) => n.as_usize(),
            _ => None,
        }
        .ok_or_else(|| self.unexpected())
    }

    fn into_array<const N: usize>(self) -> Result<[Value; N]> {
        let items = self.into_items()?;
        let many = items.len();
        items
            .try_into()
            .map_err(|_| Error::OtherKind(format!("a tuple of {many}")))
    }
}

impl fmt::Display for Matrix {
    /// `str(self)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let printed = rsympy_core::printing::str::sstr_obj(
            &rsympy_core::printing::obj_from_py(&self.clone().into_obj()),
            Default::default(),
        );
        f.write_str(&printed)
    }
}
