//! What the solvers call in packages that other people are porting: polys,
//! matrices, simplify, integrals, series.
//!
//! Every function here is a placeholder that raises `NotPortedYet`, with the
//! arguments of SymPy's function. When the real one lands, its body becomes
//! a call to it (or the callers are changed over and it goes away). No
//! algorithm is implemented here.

use rsympy_core::error::not_ported;
use rsympy_core::expr::Expr;
use rsympy_core::py::PyDict;

/// Hints or options, as `(name, value)`.
pub(crate) type Opts<'a> = &'a [(&'a str, bool)];

/// `simplify(e)`
pub(crate) fn simplify(e: &Expr) -> Expr {
    let _ = e;
    not_ported("simplify")
}

/// `together(e)`
pub(crate) fn together(e: &Expr) -> Expr {
    let _ = e;
    not_ported("together")
}

/// `cancel(e)`
pub(crate) fn cancel(e: &Expr) -> Expr {
    let _ = e;
    not_ported("cancel")
}

/// `factor(e)`
pub(crate) fn factor(e: &Expr) -> Expr {
    let _ = e;
    not_ported("factor")
}

/// `radsimp(e)`
pub(crate) fn radsimp(e: &Expr) -> Expr {
    let _ = e;
    not_ported("radsimp")
}

/// `ratsimp(e)`
pub(crate) fn ratsimp(e: &Expr) -> Expr {
    let _ = e;
    not_ported("ratsimp")
}

/// `nsimplify(e)`
pub(crate) fn nsimplify(e: &Expr) -> Expr {
    let _ = e;
    not_ported("nsimplify")
}

/// `sqrtdenest(e)`
pub(crate) fn sqrtdenest(e: &Expr) -> Expr {
    let _ = e;
    not_ported("sqrtdenest")
}

/// `besselsimp(e)`
pub(crate) fn besselsimp(e: &Expr) -> Expr {
    let _ = e;
    not_ported("besselsimp")
}

/// `hyperexpand(e)`
pub(crate) fn hyperexpand(e: &Expr) -> Expr {
    let _ = e;
    not_ported("hyperexpand")
}

/// `trigsimp(e)`
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    let _ = e;
    not_ported("trigsimp")
}

/// `TR1(e)`
pub(crate) fn tr1(e: &Expr) -> Expr {
    let _ = e;
    not_ported("TR1")
}

/// `TR2i(e)`
pub(crate) fn tr2i(e: &Expr) -> Expr {
    let _ = e;
    not_ported("TR2i")
}

/// `TR10(e)`
pub(crate) fn tr10(e: &Expr) -> Expr {
    let _ = e;
    not_ported("TR10")
}

/// `TR11(e)`
pub(crate) fn tr11(e: &Expr) -> Expr {
    let _ = e;
    not_ported("TR11")
}

/// `factor(e, *gens, **opts)`
pub(crate) fn factor_gens(e: &Expr, gens: &[Expr], opts: Opts) -> Expr {
    let _ = (e, gens, opts);
    not_ported("factor")
}

/// `powdenest(e, force=force)`
pub(crate) fn powdenest(e: &Expr, force: bool) -> Expr {
    let _ = (e, force);
    not_ported("powdenest")
}

/// `separatevars(e, symbols, dict, force)`
pub(crate) fn separatevars(
    e: &Expr,
    symbols: &[Expr],
    dict: bool,
    force: bool,
) -> Option<PyDict<Expr, Expr>> {
    let _ = (e, symbols, dict, force);
    not_ported("separatevars")
}

/// `separatevars(e, force=force)`
pub(crate) fn separatevars_expr(e: &Expr, force: bool) -> Expr {
    let _ = (e, force);
    not_ported("separatevars")
}

/// `posify(e)`
pub(crate) fn posify(e: &Expr) -> (Expr, PyDict<Expr, Expr>) {
    let _ = e;
    not_ported("posify")
}

/// `hypersimp(f, k)`
pub(crate) fn hypersimp(f: &Expr, k: &Expr) -> Option<Expr> {
    let _ = (f, k);
    not_ported("hypersimp")
}

/// `hypersimilar(f, g, k)`
pub(crate) fn hypersimilar(f: &Expr, g: &Expr, k: &Expr) -> bool {
    let _ = (f, g, k);
    not_ported("hypersimilar")
}

/// `roots(f, *gens, **opts)`
pub(crate) fn roots(f: &Expr, gens: &[Expr], opts: Opts) -> PyDict<Expr, usize> {
    let _ = (f, gens, opts);
    not_ported("roots")
}

/// `gcd(a, b)`
pub(crate) fn gcd(a: &Expr, b: &Expr) -> Expr {
    let _ = (a, b);
    not_ported("gcd")
}

/// `div(f, g, *gens)`
pub(crate) fn div(f: &Expr, g: &Expr, gens: &[Expr]) -> (Expr, Expr) {
    let _ = (f, g, gens);
    not_ported("div")
}

/// `integrate(f, x)`
pub(crate) fn integrate(f: &Expr, x: &Expr) -> Expr {
    let _ = (f, x);
    not_ported("integrate")
}

/// `limit(e, z, z0, dir)`
pub(crate) fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    let _ = (e, z, z0, dir);
    not_ported("limit")
}

/// `series(e, x, x0, n)`
pub(crate) fn series(e: &Expr, x: &Expr, x0: &Expr, n: i64) -> Expr {
    let _ = (e, x, x0, n);
    not_ported("series")
}

/// `factor_list(f, *gens)`
pub(crate) fn factor_list(f: &Expr, gens: &[Expr]) -> (Expr, Vec<(Expr, usize)>) {
    let _ = (f, gens);
    not_ported("factor_list")
}

// ---------------------------------------------------------------------------
// for solveset and decompogen

/// `Poly`: only the methods the solvers call.
#[derive(Clone, PartialEq)]
pub(crate) struct Poly(());

#[allow(clippy::unused_self)]
impl Poly {
    /// `Poly(f, *gens)`; the generators are found when none are given.
    pub(crate) fn new(f: &Expr, gens: &[Expr]) -> Poly {
        let _ = (f, gens);
        not_ported("Poly")
    }

    /// `Poly(f, gen, composite=True)`
    pub(crate) fn composite(f: &Expr, gen_: &Expr) -> Poly {
        let _ = (f, gen_);
        not_ported("Poly")
    }

    /// `f.as_poly(*gens, extension=True)`
    pub(crate) fn as_poly_extension(f: &Expr, gens: &[Expr]) -> Option<Poly> {
        let _ = (f, gens);
        not_ported("Expr.as_poly")
    }

    pub(crate) fn degree(&self) -> Expr {
        not_ported("Poly.degree")
    }

    pub(crate) fn gens(&self) -> Vec<Expr> {
        not_ported("Poly.gens")
    }

    pub(crate) fn all_coeffs(&self) -> Vec<Expr> {
        not_ported("Poly.all_coeffs")
    }

    pub(crate) fn all_roots(&self) -> Vec<Expr> {
        not_ported("Poly.all_roots")
    }

    pub(crate) fn as_expr(&self) -> Expr {
        not_ported("Poly.as_expr")
    }

    /// `self.domain.is_Exact`
    pub(crate) fn is_exact(&self) -> bool {
        not_ported("Poly.domain")
    }

    /// `poly(nsimplify(self, rational=True))`
    pub(crate) fn rationalized(&self) -> Poly {
        not_ported("nsimplify of a Poly")
    }
}

/// `GroebnerBasis`
pub(crate) struct GroebnerBasis(());

#[allow(clippy::unused_self)]
impl GroebnerBasis {
    pub(crate) fn exprs(&self) -> Vec<Expr> {
        not_ported("GroebnerBasis.exprs")
    }

    pub(crate) fn is_zero_dimensional(&self) -> bool {
        not_ported("GroebnerBasis.is_zero_dimensional")
    }

    pub(crate) fn fglm(&self, order: &str) -> GroebnerBasis {
        let _ = order;
        not_ported("GroebnerBasis.fglm")
    }
}

/// `groebner(polys, *gens, order=order)`
pub(crate) fn groebner(polys: &[Expr], gens: &[Expr], order: &str) -> GroebnerBasis {
    let _ = (polys, gens, order);
    not_ported("groebner")
}

/// `groebner(polys, *gens, order=order)` for `Poly`s
pub(crate) fn groebner_polys(polys: &[Poly], gens: &[Expr], order: &str) -> GroebnerBasis {
    let _ = (polys, gens, order);
    not_ported("groebner")
}

/// `degree(f, gen)`; `gen` None is `degree(f)`.
pub(crate) fn degree(f: &Expr, gen_: Option<&Expr>) -> Expr {
    let _ = (f, gen_);
    not_ported("degree")
}

/// `decompose(f)`
pub(crate) fn decompose(f: &Expr) -> Vec<Expr> {
    let _ = f;
    not_ported("decompose")
}

/// `roots(f, symbol, cubics=True, quartics=True, quintics=True, domain='EX')`
pub(crate) fn roots_ex(f: &Expr, symbol: &Expr) -> PyDict<Expr, usize> {
    let _ = (f, symbol);
    not_ported("roots")
}

/// `roots(poly, **opts)`
pub(crate) fn roots_poly(f: &Poly, opts: Opts) -> PyDict<Expr, usize> {
    let _ = (f, opts);
    not_ported("roots")
}

/// `lcm(list)`
pub(crate) fn lcm_list(l: &[Expr]) -> Expr {
    let _ = l;
    not_ported("lcm")
}

/// `gcd(list)`
pub(crate) fn gcd_list(l: &[Expr]) -> Expr {
    let _ = l;
    not_ported("gcd")
}

/// `sympy.polys.polytools.invert(f, g)`; answered here for two integers.
pub(crate) fn invert(f: &Expr, g: &Expr) -> Expr {
    if let (Some(a), Some(b)) = (f.as_int(), g.as_int())
        && b.is_positive()
        && let Ok(i) = rsympy_ntheory::invert(a, b)
    {
        return Expr::integer(i);
    }
    not_ported("polys.invert")
}

/// `together(e, deep=True)`
pub(crate) fn together_deep(e: &Expr) -> Expr {
    let _ = e;
    not_ported("together")
}

/// `nfloat(e)`
pub(crate) fn nfloat(e: &Expr) -> Expr {
    let _ = e;
    not_ported("nfloat")
}

/// `discrete_log(n, a, b)`
pub(crate) fn discrete_log(
    n: &rsympy_num::Int,
    a: &rsympy_num::Int,
    b: &rsympy_num::Int,
) -> rsympy_num::Int {
    let _ = (n, a, b);
    not_ported("discrete_log")
}

/// `nthroot_mod(a, n, p, all_roots=True)`
pub(crate) fn nthroot_mod_all(a: &Expr, n: &Expr, p: &Expr) -> Vec<Expr> {
    let _ = (a, n, p);
    not_ported("nthroot_mod")
}

/// `sympy.calculus.util.periodicity(f, symbol)`
pub(crate) fn periodicity(f: &Expr, symbol: &Expr) -> Option<Expr> {
    let _ = (f, symbol);
    not_ported("periodicity")
}

/// `sympy.calculus.util.continuous_domain(f, symbol, domain)`
pub(crate) fn continuous_domain(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let _ = (f, symbol, domain);
    not_ported("continuous_domain")
}

/// `sympy.calculus.util.function_range(f, symbol, domain)`
pub(crate) fn function_range(f: &Expr, symbol: &Expr, domain: &Expr) -> Expr {
    let _ = (f, symbol, domain);
    not_ported("function_range")
}

/// `sympy.polys.matrices.linsolve._linsolve(eqs, syms)`
pub(crate) fn linsolve_sparse(eqs: &[Expr], syms: &[Expr]) -> Option<PyDict<Expr, Expr>> {
    let _ = (eqs, syms);
    not_ported("polys.matrices.linsolve._linsolve")
}

/// `solve_lin_sys(*sympy_eqs_to_ring(eqs, symbols), _raw=False)`
pub(crate) fn solve_lin_sys(eqs: &[Expr], symbols: &[Expr]) -> Option<PyDict<Expr, Expr>> {
    let _ = (eqs, symbols);
    not_ported("polys.solvers.solve_lin_sys")
}

/// A dense matrix with `cols` columns, given by its rows, as the
/// `MutableDenseMatrix` that Python code sees.
pub(crate) fn matrix(rows: Vec<Vec<Expr>>, cols: usize) -> rsympy_core::parsing::Obj {
    let _ = (rows, cols);
    not_ported("objects of sympy.matrices.dense.MutableDenseMatrix")
}

// ---------------------------------------------------------------------------
// from the other solver modules

/// `solvers.checksol(f, sol)` for one or more `f` (all must be zero)
pub(crate) fn checksol(f: &[Expr], sol: &PyDict<Expr, Expr>, minimal: bool) -> Option<bool> {
    let _ = (f, sol, minimal);
    not_ported("solvers.checksol")
}

/// `solvers.denoms(eq, *symbols)` (a set)
pub(crate) fn denoms(eq: &Expr, symbols: &[Expr]) -> Vec<Expr> {
    let _ = (eq, symbols);
    not_ported("solvers.denoms")
}

/// `solvers._simple_dens(f, symbols)` (a set)
pub(crate) fn simple_dens(f: &Expr, symbols: &[Expr]) -> Vec<Expr> {
    let _ = (f, symbols);
    not_ported("solvers._simple_dens")
}

/// `solvers.unrad(eq, *syms)`: `(eq, cov)`, where `cov` is `[]` or
/// `[p, p**n - e]`
pub(crate) fn unrad(eq: &Expr, syms: &[Expr]) -> Option<(Expr, Vec<Expr>)> {
    let _ = (eq, syms);
    not_ported("solvers.unrad")
}

/// `solvers.recast_to_symbols(eqs, symbols)`: `(eqs, symbols, swap)`
pub(crate) fn recast_to_symbols(
    eqs: &[Expr],
    symbols: &[Expr],
) -> (Vec<Expr>, Vec<Expr>, PyDict<Expr, Expr>) {
    let _ = (eqs, symbols);
    not_ported("solvers.recast_to_symbols")
}

/// `inequalities.solve_univariate_inequality(expr, gen, relational=False,
/// domain=domain, continuous=continuous)`
pub(crate) fn solve_univariate_inequality(
    expr: &Expr,
    gen_: &Expr,
    domain: &Expr,
    continuous: bool,
) -> Expr {
    let _ = (expr, gen_, domain, continuous);
    not_ported("inequalities.solve_univariate_inequality")
}

/// `polysys.solve_poly_system(seq, *gens, strict=strict)`; None and an
/// empty list are both "no solution".
pub(crate) fn solve_poly_system(seq: &[Expr], gens: &[Expr], strict: bool) -> Vec<Vec<Expr>> {
    let _ = (seq, gens, strict);
    not_ported("polysys.solve_poly_system")
}
