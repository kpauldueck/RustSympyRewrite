//! The explicit matrices of `rsympy_core::matrices`, with the methods that
//! `ode/systems.rs` calls, named as in SymPy.
//!
//! The Jordan form and `Matrix.exp` are not in the core yet: they are called
//! as methods by their SymPy names, and work as soon as the core has them.

use rsympy_core::ClassId as C;
use rsympy_core::basic::Pattern;
use rsympy_core::derivative;
use rsympy_core::error::{ErrorKind, raise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::call;
use rsympy_core::matrices::{Mat, MatClass, special};
use rsympy_core::parsing::{Obj, dispatch, matobj};

use crate::solveset::linear_eq_to_rows;

const DENSE: MatClass = MatClass::Dense;

/// A `MatrixBase` (`MutableDenseMatrix` or `ImmutableDenseMatrix`).
#[derive(Clone, Debug)]
pub(crate) struct Matrix(Mat);

/// What makes a matrix.
impl Matrix {
    /// `Matrix(rows, cols, items)`
    pub(crate) fn new(rows: usize, cols: usize, items: Vec<Expr>) -> Matrix {
        Matrix(Mat::new(DENSE, rows, cols, items))
    }

    /// `Matrix(rows, cols, f)`
    pub(crate) fn from_fn(rows: usize, cols: usize, f: impl Fn(usize, usize) -> Expr) -> Matrix {
        Matrix(Mat::from_fn(DENSE, rows, cols, f))
    }

    /// `Matrix(items)`: a column
    pub(crate) fn column(items: Vec<Expr>) -> Matrix {
        Matrix::new(items.len(), 1, items)
    }

    /// `zeros(rows, cols)`
    pub(crate) fn zeros(rows: usize, cols: usize) -> Matrix {
        Matrix(special::zeros(DENSE, rows, cols))
    }

    /// `eye(n)`
    pub(crate) fn eye(n: usize) -> Matrix {
        Matrix(special::eye(DENSE, n, n))
    }

    /// `Matrix.diag(*blocks)`
    pub(crate) fn diag(blocks: &[Matrix]) -> Matrix {
        let blocks: Vec<Mat> = blocks.iter().map(|b| b.0.clone()).collect();
        Matrix(special::block_diag(DENSE, &blocks))
    }

    /// `Matrix.jordan_block(size, eigenvalue)`
    pub(crate) fn jordan_block(size: usize, eigenvalue: &Expr) -> Matrix {
        Matrix(special::jordan_block(DENSE, size, eigenvalue, false))
    }

    /// The `MatrixBase` that a Python object is; `None` for something else.
    pub(crate) fn from_obj(o: &Obj) -> Option<Matrix> {
        matobj::matrix(o).map(Matrix)
    }
}

impl Matrix {
    pub(crate) fn into_obj(self) -> Obj {
        matobj::wrap(self.0)
    }

    /// `M.shape`
    pub(crate) fn shape(&self) -> (usize, usize) {
        self.0.shape()
    }

    /// `M[i, j]`
    pub(crate) fn get(&self, i: usize, j: usize) -> Expr {
        self.0.get(i, j)
    }

    /// `list(M)`: the items, row by row
    pub(crate) fn flat(&self) -> Vec<Expr> {
        self.0.flat()
    }

    /// `M[:, j]`
    pub(crate) fn col(&self, j: usize) -> Matrix {
        Matrix(self.0.col(j))
    }

    pub(crate) fn is_zero_matrix(&self) -> Option<bool> {
        self.0.is_zero_matrix()
    }

    /// `M.is_Identity`
    pub(crate) fn is_identity(&self) -> bool {
        self.0.is_identity()
    }

    pub(crate) fn has(&self, e: &Expr) -> bool {
        self.0.has(&[Pattern::Expr(e.clone())])
    }

    /// `M == other`
    pub(crate) fn equals(&self, other: &Matrix) -> bool {
        self.0 == other.0
    }

    /// `M.atoms(exp)`
    pub(crate) fn atoms_exp(&self) -> Vec<Expr> {
        self.0.atoms(&[Pattern::Class(C::Exp)])
    }

    pub(crate) fn applyfunc(&self, f: impl Fn(&Expr) -> Expr) -> Matrix {
        Matrix(self.0.applyfunc(&mut |e| f(e)))
    }

    pub(crate) fn subs(&self, old: &Expr, new: &Expr) -> Matrix {
        self.applyfunc(|e| e.subs(old, new))
    }

    /// `f(sympify(M))`: an immutable matrix
    fn sympified(&self, f: impl Fn(&Expr) -> Expr) -> Matrix {
        Matrix(self.0.as_immutable()).applyfunc(f)
    }

    /// `simplify(M)`
    pub(crate) fn simplify(&self) -> Matrix {
        self.sympified(super::simplify)
    }

    /// `integrate(M, x)`
    pub(crate) fn integrate(&self, x: &Expr) -> Matrix {
        self.sympified(|e| super::integrate(e, x))
    }

    /// `M.diff(x, n)`
    pub(crate) fn diff(&self, x: &Expr, n: i64) -> Matrix {
        let wrt = [x.clone(), Expr::integer(n)];
        self.applyfunc(|e| derivative::diff(e, &wrt))
    }

    /// `re(M)`
    pub(crate) fn re(&self) -> Matrix {
        self.sympified(|e| call(C::Re, vec![e.clone()]))
    }

    /// `im(M)`
    pub(crate) fn im(&self) -> Matrix {
        self.sympified(|e| call(C::Im, vec![e.clone()]))
    }

    /// `-M`
    pub(crate) fn neg(&self) -> Matrix {
        Matrix(self.0.neg())
    }

    /// `M + other`
    pub(crate) fn add(&self, other: &Matrix) -> Matrix {
        Matrix(self.0.add(&other.0))
    }

    /// `M - other`
    pub(crate) fn sub(&self, other: &Matrix) -> Matrix {
        Matrix(self.0.sub(&other.0))
    }

    /// `M * other`
    pub(crate) fn mul(&self, other: &Matrix) -> Matrix {
        Matrix(self.0.matmul(&other.0))
    }

    /// `M * e`
    pub(crate) fn scale(&self, e: &Expr) -> Matrix {
        Matrix(self.0.scalar_mul(e))
    }

    /// `e * M`
    pub(crate) fn rscale(&self, e: &Expr) -> Matrix {
        Matrix(self.0.scalar_rmul(e))
    }

    /// `M / e`
    pub(crate) fn div(&self, e: &Expr) -> Matrix {
        Matrix(self.0.scalar_div(e))
    }

    pub(crate) fn inv(&self) -> Matrix {
        Matrix(self.0.inv(None, false))
    }

    /// `M.name()`, for a method that the core may not have yet
    fn method(&self, name: &str) -> Obj {
        dispatch::method(&self.clone().into_obj(), name, vec![], vec![])
    }

    pub(crate) fn exp(&self) -> Matrix {
        expect_matrix(&self.method("exp"))
    }

    /// `(P, blocks)`
    pub(crate) fn jordan_cells(&self) -> (Matrix, Vec<Matrix>) {
        let (p, j) = self.jordan_form();
        (p, j.0.get_diag_blocks().into_iter().map(Matrix).collect())
    }

    /// `(P, J)`
    pub(crate) fn jordan_form(&self) -> (Matrix, Matrix) {
        match &dispatch::iterate(&self.method("jordan_form"))[..] {
            [p, j] => (expect_matrix(p), expect_matrix(j)),
            _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
        }
    }
}

fn expect_matrix(o: &Obj) -> Matrix {
    Matrix::from_obj(o).unwrap_or_else(|| raise(ErrorKind::TypeError, "not a matrix"))
}

/// `linear_eq_to_matrix(eqs, symbols)` (`solveset.py`). Raises
/// `NonlinearError`.
pub(crate) fn linear_eq_to_matrix(eqs: &[Expr], symbols: &[Expr]) -> (Matrix, Matrix) {
    let (a, b) = linear_eq_to_rows(eqs, symbols);
    (
        Matrix::new(a.len(), symbols.len(), a.concat()),
        Matrix::column(b),
    )
}
