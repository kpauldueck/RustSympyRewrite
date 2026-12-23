//! What `solvers.solvers` and `solvers.bivariate` need from polys, matrices,
//! simplify and other modules here.

use rsympy_core::Expr;
use rsympy_core::error::{ErrorKind, catch, raise, reraise};
use rsympy_core::matrices::{self, Mat, MatClass};
use rsympy_core::parsing::eval::sympify_expr;
use rsympy_core::parsing::{Obj, dispatch, matobj};
use rsympy_core::polys::options::{Extension, Options};
use rsympy_core::polys::{domains, numberfields, poly, polyroots, polytools, solvers as linear};
use rsympy_core::py::PyDict;
use rsympy_core::symbol::dummy;

use super::Opts;

fn nsimplify_with(e: &Expr, kw: Vec<(String, Obj)>) -> Expr {
    sympify_expr(&super::call_by_name(
        "sympy.simplify.simplify.nsimplify",
        &[e],
        kw,
    ))
}

/// `nsimplify(e, rational=True)`
pub(crate) fn nsimplify_rational(e: &Expr) -> Expr {
    nsimplify_with(e, vec![("rational".into(), Obj::Bool(true))])
}

/// `nsimplify(e, constants)`
pub(crate) fn nsimplify_constants(e: &Expr, constants: &[Expr]) -> Expr {
    let constants = constants.iter().cloned().map(Obj::Expr).collect();
    nsimplify_with(e, vec![("constants".into(), Obj::list(constants))])
}

/// `minimal_polynomial(e)`; None for `NotAlgebraic`
pub(crate) fn minimal_polynomial(e: &Expr) -> Option<Expr> {
    let x = dummy(Some("x"), &[]);
    match catch(|| numberfields::minimal_polynomial(e, &x, true, None)) {
        Ok(p) => Some(p),
        Err(e) if e.kind == ErrorKind::NotAlgebraic => None,
        Err(e) => reraise(e),
    }
}

/// `factor(e, deep=True)`
pub(crate) fn factor_deep(e: &Expr) -> Expr {
    super::factor_gens(e, &[], &[("deep", true)])
}

/// `TR11(e, base)`
pub(crate) fn tr11_base(e: &Expr, base: &Expr) -> Expr {
    rsympy_core::fu::tr11(e, Some(base))
}

/// `simplify(e, ratio=2, measure=lambda x: 1)` through `e._eval_simplify`,
/// for a Boolean
pub(crate) fn simplify_ratio2(e: &Expr) -> Expr {
    rsympy_core::logic::simplify::simplify_unmeasured(e)
}

/// `list(M)` for a matrix or a matrix expression.
pub(crate) fn matrix_elements(m: &Expr) -> Vec<Expr> {
    match m.as_mat() {
        Some(m) => m.flat(),
        None => matrices::expressions::as_explicit(m).flat(),
    }
}

/// `Matrix(rows)`, where the number of columns is that of the first row.
fn dense(rows: &[Vec<Expr>]) -> Mat {
    let cols = rows.first().map_or(0, Vec::len);
    let flat = rows.iter().flatten().cloned().collect();
    Mat::new(MatClass::Dense, rows.len(), cols, flat)
}

/// `M.det(method=method)`, for a matrix given by its rows
pub(crate) fn matrix_det(rows: &[Vec<Expr>], method: Option<&str>) -> Expr {
    dense(rows).det(method.unwrap_or("bareiss"))
}

/// `M.inv()`, by rows
pub(crate) fn matrix_inv(rows: &[Vec<Expr>]) -> Vec<Vec<Expr>> {
    dense(rows).inv(None, false).tolist()
}

/// `A.LUsolve(b)` for a column `b`
pub(crate) fn matrix_lusolve(a: &[Vec<Expr>], b: &[Expr]) -> Vec<Expr> {
    let b = Mat::new(MatClass::Dense, b.len(), 1, b.to_vec());
    dense(a).lu_solve(&b).flat()
}

/// `solve_lin_sys(*sympy_eqs_to_ring(eqs, symbols), _raw=False)`
pub(crate) fn solve_lin_sys_exprs(eqs: &[Expr], symbols: &[Expr]) -> Option<PyDict<Expr, Expr>> {
    let gens = Options::with_gens(symbols);
    let opt = Options {
        field: Some(true),
        extension: Some(Extension::True),
        ..gens.clone()
    };
    let (ring, eqs, _) = match catch(|| polytools::sring(eqs, &opt.done())) {
        Ok(v) => v,
        // https://github.com/sympy/sympy/issues/18874
        Err(e) if e.kind == ErrorKind::NotInvertible => {
            let opt = Options {
                domain: Some(domains::ex_domain()),
                ..gens
            };
            polytools::sring(eqs, &opt.done())
        }
        Err(e) => reraise(e),
    };
    let k = &ring.domain;
    let gens = ring.gens();
    let solved = linear::solve_lin_sys(&eqs, &ring)?;
    let solved = solved.into_iter().map(|(i, v)| {
        let v = match v {
            linear::Value::Ground(c) => domains::to_sympy(k, &c),
            linear::Value::Poly(p) => domains::poly_as_expr(&p, None),
        };
        // Remove 1.0x
        let s = domains::poly_as_expr(&gens[i], None);
        if s.is_Mul() {
            let (c, s) = s.as_coeff_Mul(false);
            (s, v / c)
        } else {
            (s, v)
        }
    });
    Some(solved.collect())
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

/// A `sympy.polys.polytools.Poly`.
#[derive(Clone)]
pub(crate) struct Poly(pub(crate) poly::Poly);

impl Poly {
    /// `Poly(e, *gens, **args)`
    pub(crate) fn new(e: &Expr, gens: &[Expr], args: PolyArgs) -> Result<Poly, PolyError> {
        let given = [("composite", args.composite), ("extension", args.extension)];
        let flags: Vec<(&str, bool)> = given
            .into_iter()
            .filter_map(|(k, v)| v.map(|v| (k, v)))
            .collect();
        match catch(|| poly::Poly::from_basic(e, &super::options(gens, &flags))) {
            Ok(p) => Ok(Poly(p)),
            Err(e) if e.kind == ErrorKind::GeneratorsNeeded => Err(PolyError::GeneratorsNeeded),
            Err(e) if e.kind.is_subclass_of(ErrorKind::PolynomialError) => {
                Err(PolyError::Polynomial(e.message.to_string()))
            }
            Err(e) => reraise(e),
        }
    }

    /// `e.as_poly(*gens, **args)`
    pub(crate) fn as_poly(e: &Expr, gens: &[Expr], args: PolyArgs) -> Option<Poly> {
        Poly::new(e, gens, args).ok()
    }

    /// `p.gens`
    pub(crate) fn gens(&self) -> Vec<Expr> {
        self.0.gens.clone()
    }

    /// `p.gen`
    pub(crate) fn generator(&self) -> Expr {
        self.0.generator().clone()
    }

    /// `p.degree(gen)`: None is `-oo`
    pub(crate) fn degree(&self, generator: Option<&Expr>) -> Option<i64> {
        self.0.degree(generator.map_or(0, |g| self.0.level_of(g)))
    }

    /// `p.as_expr()`
    pub(crate) fn as_expr(&self) -> Expr {
        self.0.as_expr()
    }

    /// `p.is_linear`
    pub(crate) fn is_linear(&self) -> bool {
        self.0.rep.is_of_degree(1)
    }

    /// `p.terms()`
    pub(crate) fn terms(&self) -> Vec<(Vec<i64>, Expr)> {
        let terms = self.0.terms(None).into_iter();
        terms.map(|(m, c)| (m.to_vec(), c)).collect()
    }

    /// `p.LC()`
    pub(crate) fn lc(&self) -> Expr {
        self.0.lc()
    }

    /// `p.coeff_monomial(monom)`
    pub(crate) fn coeff_monomial(&self, monom: &Expr) -> Expr {
        // Monomial(monom, f.gens).exponents
        let p = poly::Poly::with_gens(monom, &self.0.gens);
        match p.terms(None).as_slice() {
            [(m, c)] if c.is_cls(rsympy_core::ClassId::One) => self.0.nth(m),
            _ => raise(
                ErrorKind::ValueError,
                format!("Expected a monomial got {monom}"),
            ),
        }
    }

    /// `p.free_symbols`
    pub(crate) fn free_symbols(&self) -> Vec<Expr> {
        self.0.free_symbols()
    }

    /// `p.all_roots()` (may raise `NotImplementedError`)
    pub(crate) fn all_roots(&self) -> Vec<Expr> {
        let p = Obj::Expr(self.0.expr());
        let v = dispatch::method(&p, "all_roots", vec![], vec![]);
        dispatch::iterate(&v).iter().map(sympify_expr).collect()
    }

    /// `roots(p, **opts)`
    pub(crate) fn roots(&self, opts: Opts) -> PyDict<Expr, usize> {
        let v = polyroots::roots(&self.0.expr(), &[], &super::roots_options(opts));
        v.iter().map(|(r, k)| (r.clone(), *k as usize)).collect()
    }
}

/// `reduce_inequalities(inequalities, symbols)`
pub(crate) fn reduce_inequalities(inequalities: &[Expr], symbols: &[Expr]) -> Expr {
    crate::inequalities::reduce_inequalities(inequalities, symbols)
}

/// `solve_poly_system(polys, *gens)`: None or a list of tuples. May raise
/// `NotImplementedError`.
pub(crate) fn solve_poly_system(polys: &[Poly], gens: &[Expr]) -> Option<Vec<Vec<Expr>>> {
    let polys: Vec<Expr> = polys.iter().map(|p| p.0.expr()).collect();
    crate::polysys::solve_poly_system(&polys, gens, false, &[])
}

/// The rows of `Matrix(...)`, if `obj` is one with elements.
pub(crate) fn matrix_rows(obj: &Obj) -> Option<Vec<Vec<Expr>>> {
    matobj::matrix(obj).map(|m| m.tolist())
}

/// `Matrix(rows)`
pub(crate) fn matrix(rows: Vec<Vec<Expr>>) -> Obj {
    matobj::wrap(dense(&rows))
}
