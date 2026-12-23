//! A placeholder for `Matrix`, with the methods that `ode/systems.rs`
//! calls, named as in SymPy. No value of the type exists: whatever makes
//! one raises `NotPortedYet`.

use std::convert::Infallible;

use rsympy_core::error::not_ported;
use rsympy_core::expr::Expr;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::type_name;

/// A `MatrixBase` (`MutableDenseMatrix` or `ImmutableDenseMatrix`).
#[derive(Clone, Debug)]
pub(crate) struct Matrix(Infallible);

fn missing() -> ! {
    not_ported("class Matrix")
}

/// What makes a matrix.
impl Matrix {
    /// `Matrix(rows, cols, items)`
    pub(crate) fn new(rows: usize, cols: usize, items: Vec<Expr>) -> Matrix {
        let _ = (rows, cols, items);
        missing()
    }

    /// `Matrix(rows, cols, f)`
    pub(crate) fn from_fn(rows: usize, cols: usize, f: impl Fn(usize, usize) -> Expr) -> Matrix {
        let _ = (rows, cols, f);
        missing()
    }

    /// `Matrix(items)`: a column
    pub(crate) fn column(items: Vec<Expr>) -> Matrix {
        Matrix::new(items.len(), 1, items)
    }

    /// `zeros(rows, cols)`
    pub(crate) fn zeros(rows: usize, cols: usize) -> Matrix {
        let _ = (rows, cols);
        missing()
    }

    /// `eye(n)`
    pub(crate) fn eye(n: usize) -> Matrix {
        let _ = n;
        missing()
    }

    /// `Matrix.diag(*blocks)`
    pub(crate) fn diag(blocks: &[Matrix]) -> Matrix {
        let _ = blocks;
        missing()
    }

    /// `Matrix.jordan_block(size, eigenvalue)`
    pub(crate) fn jordan_block(size: usize, eigenvalue: &Expr) -> Matrix {
        let _ = (size, eigenvalue);
        missing()
    }

    /// The matrix that a Python object is; `None` for something else.
    pub(crate) fn from_obj(o: &Obj) -> Option<Matrix> {
        match o {
            Obj::Expr(e) if e.is_Matrix() => missing(),
            Obj::Py(p) if p.class().starts_with("sympy.matrices.") => {
                not_ported(format!("a {} from another crate", type_name(o)))
            }
            _ => None,
        }
    }
}

#[allow(clippy::unused_self)]
impl Matrix {
    pub(crate) fn into_obj(self) -> Obj {
        match self.0 {}
    }

    /// `M.shape`
    pub(crate) fn shape(&self) -> (usize, usize) {
        match self.0 {}
    }

    /// `M[i, j]`
    pub(crate) fn get(&self, _i: usize, _j: usize) -> Expr {
        match self.0 {}
    }

    /// `list(M)`: the items, row by row
    pub(crate) fn flat(&self) -> Vec<Expr> {
        match self.0 {}
    }

    /// `M[:, j]`
    pub(crate) fn col(&self, _j: usize) -> Matrix {
        match self.0 {}
    }

    pub(crate) fn is_zero_matrix(&self) -> Option<bool> {
        match self.0 {}
    }

    /// `M.is_Identity`
    pub(crate) fn is_identity(&self) -> Option<bool> {
        match self.0 {}
    }

    pub(crate) fn has(&self, _e: &Expr) -> bool {
        match self.0 {}
    }

    /// `M == other`
    pub(crate) fn equals(&self, _other: &Matrix) -> bool {
        match self.0 {}
    }

    /// `M.atoms(exp)`
    pub(crate) fn atoms_exp(&self) -> Vec<Expr> {
        match self.0 {}
    }

    pub(crate) fn applyfunc(&self, _f: impl Fn(&Expr) -> Expr) -> Matrix {
        match self.0 {}
    }

    pub(crate) fn subs(&self, _old: &Expr, _new: &Expr) -> Matrix {
        match self.0 {}
    }

    /// `simplify(M)`
    pub(crate) fn simplify(&self) -> Matrix {
        match self.0 {}
    }

    /// `integrate(M, x)`
    pub(crate) fn integrate(&self, _x: &Expr) -> Matrix {
        match self.0 {}
    }

    /// `M.diff(x, n)`
    pub(crate) fn diff(&self, _x: &Expr, _n: i64) -> Matrix {
        match self.0 {}
    }

    /// `re(M)`
    pub(crate) fn re(&self) -> Matrix {
        match self.0 {}
    }

    /// `im(M)`
    pub(crate) fn im(&self) -> Matrix {
        match self.0 {}
    }

    /// `-M`
    pub(crate) fn neg(&self) -> Matrix {
        match self.0 {}
    }

    /// `M + other`
    pub(crate) fn add(&self, _other: &Matrix) -> Matrix {
        match self.0 {}
    }

    /// `M - other`
    pub(crate) fn sub(&self, _other: &Matrix) -> Matrix {
        match self.0 {}
    }

    /// `M * other`
    pub(crate) fn mul(&self, _other: &Matrix) -> Matrix {
        match self.0 {}
    }

    /// `M * e`
    pub(crate) fn scale(&self, _e: &Expr) -> Matrix {
        match self.0 {}
    }

    /// `e * M`
    pub(crate) fn rscale(&self, _e: &Expr) -> Matrix {
        match self.0 {}
    }

    /// `M / e`
    pub(crate) fn div(&self, _e: &Expr) -> Matrix {
        match self.0 {}
    }

    pub(crate) fn inv(&self) -> Matrix {
        match self.0 {}
    }

    pub(crate) fn exp(&self) -> Matrix {
        match self.0 {}
    }

    /// `(P, blocks)`
    pub(crate) fn jordan_cells(&self) -> (Matrix, Vec<Matrix>) {
        match self.0 {}
    }

    /// `(P, J)`
    pub(crate) fn jordan_form(&self) -> (Matrix, Matrix) {
        match self.0 {}
    }
}

/// `linear_eq_to_matrix(eqs, symbols)` (`solveset.py`). Raises
/// `NonlinearError`.
pub(crate) fn linear_eq_to_matrix(eqs: &[Expr], symbols: &[Expr]) -> (Matrix, Matrix) {
    let _ = (eqs, symbols);
    not_ported("linear_eq_to_matrix")
}
