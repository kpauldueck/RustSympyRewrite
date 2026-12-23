//! What `solvers.solvers` and `solvers.bivariate` need from polys, matrices,
//! simplify and other modules here.

use rsympy_core::Expr;
use rsympy_core::error::not_ported;
use rsympy_core::py::PyDict;

use super::Opts;

/// `nsimplify(e, rational=True)`
pub(crate) fn nsimplify_rational(e: &Expr) -> Expr {
    let _ = e;
    not_ported("nsimplify")
}

/// `nsimplify(e, constants)`
pub(crate) fn nsimplify_constants(e: &Expr, constants: &[Expr]) -> Expr {
    let _ = (e, constants);
    not_ported("nsimplify")
}

/// `minimal_polynomial(e)`; None for `NotAlgebraic`
pub(crate) fn minimal_polynomial(e: &Expr) -> Option<Expr> {
    let _ = e;
    not_ported("minimal_polynomial")
}

/// `factor(e, deep=True)`
pub(crate) fn factor_deep(e: &Expr) -> Expr {
    let _ = e;
    not_ported("factor")
}

/// `TR11(e, base)`
pub(crate) fn tr11_base(e: &Expr, base: &Expr) -> Expr {
    let _ = (e, base);
    not_ported("TR11")
}

/// `simplify(e, ratio=2, measure=lambda x: 1)` through `e._eval_simplify`,
/// for a Boolean
pub(crate) fn simplify_ratio2(e: &Expr) -> Expr {
    let _ = e;
    not_ported("Boolean._eval_simplify with another measure")
}

/// `M.as_explicit()`'s elements for a matrix expression; an `Expr` never
/// is a `Matrix` with elements yet
pub(crate) fn matrix_elements(m: &Expr) -> Vec<Expr> {
    let _ = m;
    not_ported("MatrixExpr.as_explicit")
}

/// `M.det(method=method)`, for a matrix given by its rows
pub(crate) fn matrix_det(rows: &[Vec<Expr>], method: Option<&str>) -> Expr {
    let _ = (rows, method);
    not_ported("Matrix.det")
}

/// `M.inv()`, by rows
pub(crate) fn matrix_inv(rows: &[Vec<Expr>]) -> Vec<Vec<Expr>> {
    let _ = rows;
    not_ported("Matrix.inv")
}

/// `A.LUsolve(b)` for a column `b`
pub(crate) fn matrix_lusolve(a: &[Vec<Expr>], b: &[Expr]) -> Vec<Expr> {
    let _ = (a, b);
    not_ported("Matrix.LUsolve")
}

/// `solve_lin_sys(*sympy_eqs_to_ring(eqs, symbols), _raw=False)`
pub(crate) fn solve_lin_sys_exprs(eqs: &[Expr], symbols: &[Expr]) -> Option<PyDict<Expr, Expr>> {
    let _ = (eqs, symbols);
    not_ported("solve_lin_sys")
}

/// The keywords of `Poly(e, *gens, **args)` that are used here.
#[derive(Clone, Copy, Default)]
pub(crate) struct PolyArgs {
    pub(crate) composite: Option<bool>,
    pub(crate) extension: Option<bool>,
}

/// What `Poly(...)` raises.
pub(crate) enum PolyError {
    /// `GeneratorsNeeded` (no subclass of `PolynomialError`)
    GeneratorsNeeded,
    /// `PolynomialError`, with its message
    Polynomial(String),
}

/// A `sympy.polys.polytools.Poly`. Nothing makes one yet, so its methods
/// cannot be reached.
#[derive(Clone)]
pub(crate) struct Poly(());

#[allow(clippy::unused_self)]
impl Poly {
    /// `Poly(e, *gens, **args)`
    pub(crate) fn new(e: &Expr, gens: &[Expr], args: PolyArgs) -> Result<Poly, PolyError> {
        let _ = (e, gens, args);
        not_ported("Poly")
    }

    /// `e.as_poly(*gens, **args)`
    pub(crate) fn as_poly(e: &Expr, gens: &[Expr], args: PolyArgs) -> Option<Poly> {
        let _ = (e, gens, args);
        not_ported("Expr.as_poly")
    }

    /// `p.gens`
    pub(crate) fn gens(&self) -> Vec<Expr> {
        not_ported("Poly.gens")
    }

    /// `p.gen`
    pub(crate) fn generator(&self) -> Expr {
        not_ported("Poly.generator")
    }

    /// `p.degree(gen)`: None is `-oo`
    pub(crate) fn degree(&self, generator: Option<&Expr>) -> Option<i64> {
        let _ = generator;
        not_ported("Poly.degree")
    }

    /// `p.as_expr()`
    pub(crate) fn as_expr(&self) -> Expr {
        not_ported("Poly.as_expr")
    }

    /// `p.is_linear`
    pub(crate) fn is_linear(&self) -> bool {
        not_ported("Poly.is_linear")
    }

    /// `p.terms()`
    pub(crate) fn terms(&self) -> Vec<(Vec<i64>, Expr)> {
        not_ported("Poly.terms")
    }

    /// `p.LC()`
    pub(crate) fn lc(&self) -> Expr {
        not_ported("Poly.lc")
    }

    /// `p.coeff_monomial(monom)`
    pub(crate) fn coeff_monomial(&self, monom: &Expr) -> Expr {
        let _ = monom;
        not_ported("Poly.coeff_monomial")
    }

    /// `p.free_symbols`
    pub(crate) fn free_symbols(&self) -> Vec<Expr> {
        not_ported("Poly.free_symbols")
    }

    /// `p.all_roots()` (may raise `NotImplementedError`)
    pub(crate) fn all_roots(&self) -> Vec<Expr> {
        not_ported("Poly.all_roots")
    }

    /// `roots(p, **opts)`
    pub(crate) fn roots(&self, opts: Opts) -> PyDict<Expr, usize> {
        let _ = opts;
        not_ported("Poly.roots")
    }
}

/// `reduce_inequalities(inequalities, symbols)`
pub(crate) fn reduce_inequalities(inequalities: &[Expr], symbols: &[Expr]) -> Expr {
    let _ = (inequalities, symbols);
    not_ported("reduce_inequalities")
}

/// `solve_poly_system(polys, *gens)`: None or a list of tuples. May raise
/// `NotImplementedError`.
pub(crate) fn solve_poly_system(polys: &[Poly], gens: &[Expr]) -> Option<Vec<Vec<Expr>>> {
    let _ = (polys, gens);
    not_ported("solve_poly_system")
}

/// The rows of `Matrix(...)`, if `obj` is one with elements.
pub(crate) fn matrix_rows(obj: &rsympy_core::parsing::Obj) -> Option<Vec<Vec<Expr>>> {
    let _ = obj;
    None
}

/// `Matrix(rows)`
pub(crate) fn matrix(rows: Vec<Vec<Expr>>) -> rsympy_core::parsing::Obj {
    let _ = rows;
    not_ported("Matrix")
}
