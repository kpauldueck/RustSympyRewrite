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

pub(crate) mod matrix;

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

/// What `dsolve` returns: an equation, or a list of them.
pub(crate) enum DsolveResult {
    One(Expr),
    Many(Vec<Expr>),
}

/// `dsolve(eq, func, hint)` for a single equation
pub(crate) fn dsolve(eq: &Expr, func: Option<&Expr>, hint: &str) -> DsolveResult {
    let _ = (eq, func, hint);
    not_ported("dsolve")
}

/// `solve_ics(sols, funcs, constants, ics)` (`ode/ode.py`)
pub(crate) fn solve_ics(
    sols: &[Expr],
    funcs: &[Expr],
    constants: &[Expr],
    ics: &[(Expr, Expr)],
) -> PyDict<Expr, Expr> {
    let _ = (sols, funcs, constants, ics);
    not_ported("solve_ics")
}

/// `solveset(f, symbol)` over the complex numbers
pub(crate) fn solveset(f: &Expr, symbol: &Expr) -> Expr {
    let _ = (f, symbol);
    not_ported("solveset")
}

/// What the systems of ODEs read of a `Poly`: `coeffs()`, `monoms()` and
/// `gens`.
pub(crate) struct PolyTerms {
    pub(crate) coeffs: Vec<Expr>,
    pub(crate) monoms: Vec<Vec<i64>>,
    pub(crate) gens: Vec<Expr>,
}

/// `Poly(f, *gens, expand=expand)`
pub(crate) fn poly_terms(f: &Expr, gens: &[Expr], expand: bool) -> PolyTerms {
    let _ = (f, gens, expand);
    not_ported("Poly")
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

/// `cse(e)`: the replacements and the one reduced expression.
pub(crate) fn cse(e: &Expr) -> (Vec<(Expr, Expr)>, Expr) {
    let _ = e;
    not_ported("cse")
}

/// `terms_gcd(f, **args)`
pub(crate) fn terms_gcd(f: &Expr, opts: Opts) -> Expr {
    let _ = (f, opts);
    not_ported("terms_gcd")
}

/// `collect_const(e)`
pub(crate) fn collect_const(e: &Expr) -> Expr {
    let _ = e;
    not_ported("collect_const")
}

/// `lcm(f, g)`
pub(crate) fn lcm(f: &Expr, g: &Expr) -> Expr {
    let _ = (f, g);
    not_ported("lcm")
}

/// Flags of `solve`: SymPy's defaults are `Default`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SolveFlags {
    pub(crate) force: bool,
    /// `rational=True` (the default), `False` or `None`.
    pub(crate) rational: Option<bool>,
}

impl Default for SolveFlags {
    fn default() -> Self {
        SolveFlags {
            force: false,
            rational: Some(true),
        }
    }
}

/// `solve(f, symbol, **flags)` for one expression and one symbol (or
/// function, or derivative): the list of solutions.
pub(crate) fn solve_one(f: &Expr, symbol: &Expr, flags: SolveFlags) -> Vec<Expr> {
    let _ = (f, symbol, flags);
    not_ported("solve")
}

/// `solve([f1, f2, ...], symbols, dict=True)`: the solutions as dicts.
/// (Without `dict=True` SymPy returns one dict for a linear system, a list
/// of tuples for others; the callers here read either as dicts.)
pub(crate) fn solve_dicts(fs: &[Expr], symbols: &[Expr]) -> Vec<PyDict<Expr, Expr>> {
    let _ = (fs, symbols);
    not_ported("solve")
}

/// `checksol(f, sol)` with a dict
pub(crate) fn checksol(f: &Expr, sol: &PyDict<Expr, Expr>) -> Option<bool> {
    let _ = (f, sol);
    not_ported("checksol")
}

/// `dsolve_system(eqs, funcs, t, ics, doit)`
pub(crate) fn dsolve_system(
    eqs: &[Expr],
    funcs: Option<&[Expr]>,
    t: Option<&Expr>,
    ics: Option<&[(Expr, Expr)]>,
    doit: bool,
) -> Vec<Vec<Expr>> {
    let _ = (eqs, funcs, t, ics, doit);
    not_ported("dsolve_system")
}

/// `Poly(e, x).degree()`; `None` for `-oo`
pub(crate) fn poly_degree(e: &Expr, x: &Expr) -> Option<i64> {
    let _ = (e, x);
    not_ported("Poly.degree")
}

/// `Poly(e, x).as_dict()`
pub(crate) fn poly_as_dict(e: &Expr, x: &Expr) -> PyDict<i64, Expr> {
    let _ = (e, x);
    not_ported("Poly.as_dict")
}

/// `Poly([c1, c2, ...], x).as_dict()`
pub(crate) fn poly_from_list_as_dict(coeffs: &[Expr], x: &Expr) -> PyDict<i64, Expr> {
    let _ = (coeffs, x);
    not_ported("Poly.as_dict")
}
