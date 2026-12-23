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

use crate::recorded;

/// Hints or options, as `(name, value)`.
pub(crate) type Opts<'a> = &'a [(&'a str, bool)];

/// `simplify(e)`
pub(crate) fn simplify(e: &Expr) -> Expr {
    recorded::expr("simplify", &[e])
}

/// `together(e)`
pub(crate) fn together(e: &Expr) -> Expr {
    recorded::expr("together", &[e])
}

/// `cancel(e)`
pub(crate) fn cancel(e: &Expr) -> Expr {
    recorded::expr("cancel", &[e])
}

/// `factor(e)`
pub(crate) fn factor(e: &Expr) -> Expr {
    recorded::expr("factor", &[e])
}

/// `radsimp(e)`
pub(crate) fn radsimp(e: &Expr) -> Expr {
    recorded::expr("radsimp", &[e])
}

/// `ratsimp(e)`
pub(crate) fn ratsimp(e: &Expr) -> Expr {
    recorded::expr("ratsimp", &[e])
}

/// `nsimplify(e)`
pub(crate) fn nsimplify(e: &Expr) -> Expr {
    recorded::expr("nsimplify", &[e])
}

/// `sqrtdenest(e)`
pub(crate) fn sqrtdenest(e: &Expr) -> Expr {
    recorded::expr("sqrtdenest", &[e])
}

/// `besselsimp(e)`
pub(crate) fn besselsimp(e: &Expr) -> Expr {
    recorded::expr("besselsimp", &[e])
}

/// `hyperexpand(e)`
pub(crate) fn hyperexpand(e: &Expr) -> Expr {
    recorded::expr("hyperexpand", &[e])
}

/// `trigsimp(e)`
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    recorded::expr("trigsimp", &[e])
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
    let args: Vec<&Expr> = std::iter::once(e).chain(gens).collect();
    let flags: Vec<&str> = opts.iter().filter(|o| o.1).map(|o| o.0).collect();
    recorded::rows("factor", &args, &flags.join(","))[0][0].clone()
}

/// `powdenest(e, force=force)`
pub(crate) fn powdenest(e: &Expr, force: bool) -> Expr {
    let flags = if force { "force" } else { "" };
    recorded::rows("powdenest", &[e], flags)[0][0].clone()
}

/// `separatevars(e, symbols, dict, force)`
pub(crate) fn separatevars(
    e: &Expr,
    symbols: &[Expr],
    dict: bool,
    force: bool,
) -> Option<PyDict<Expr, Expr>> {
    let _ = (dict, force);
    let mut args = vec![e];
    args.extend(symbols);
    recorded::rows("separatevars", &args, "")
        .first()
        .map(|r| recorded::pairs(r).into_iter().collect())
}

/// `separatevars(e, force=force)`
pub(crate) fn separatevars_expr(e: &Expr, force: bool) -> Expr {
    let flags = if force { "force" } else { "" };
    recorded::rows("separatevars of an expression", &[e], flags)[0][0].clone()
}

/// `posify(e)`
pub(crate) fn posify(e: &Expr) -> (Expr, PyDict<Expr, Expr>) {
    let rows = recorded::rows("posify", &[e], "");
    let reps = recorded::pairs(&rows[1]).into_iter().collect();
    (rows[0][0].clone(), reps)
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
    recorded::expr("gcd", &[a, b])
}

/// `div(f, g, *gens)`
pub(crate) fn div(f: &Expr, g: &Expr, gens: &[Expr]) -> (Expr, Expr) {
    let args: Vec<&Expr> = [f, g].into_iter().chain(gens).collect();
    let rows = recorded::rows("div", &args, "");
    (rows[0][0].clone(), rows[0][1].clone())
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
    recorded::expr("integrate", &[f, x])
}

/// `limit(e, z, z0, dir)`
pub(crate) fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    let _ = (e, z, z0, dir);
    not_ported("limit")
}

/// `series(e, x, x0, n)`
pub(crate) fn series(e: &Expr, x: &Expr, x0: &Expr, n: i64) -> Expr {
    recorded::rows("series", &[e, x, x0], &n.to_string())[0][0].clone()
}

/// `factor_list(f, *gens)`
pub(crate) fn factor_list(f: &Expr, gens: &[Expr]) -> (Expr, Vec<(Expr, usize)>) {
    let _ = (f, gens);
    not_ported("factor_list")
}

/// `cse(e)`: the replacements and the one reduced expression.
pub(crate) fn cse(e: &Expr) -> (Vec<(Expr, Expr)>, Expr) {
    let rows = recorded::rows("cse", &[e], "");
    (recorded::pairs(&rows[0]), rows[1][0].clone())
}

/// `terms_gcd(f, **args)`
pub(crate) fn terms_gcd(f: &Expr, opts: Opts) -> Expr {
    let _ = opts;
    recorded::expr("terms_gcd", &[f])
}

/// `collect_const(e)`
pub(crate) fn collect_const(e: &Expr) -> Expr {
    recorded::expr("collect_const", &[e])
}

/// `lcm(f, g)`
pub(crate) fn lcm(f: &Expr, g: &Expr) -> Expr {
    recorded::expr("lcm", &[f, g])
}

/// Flags of `solve`: SymPy's defaults are `Default`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SolveFlags {
    /// None when it is not given, which is not `force=False`: `_tsolve` and
    /// `checksol` then take it as true.
    pub(crate) force: Option<bool>,
    /// `rational=True`, `False`, or `None`: the default, which solves with
    /// rationals and makes the answer's Floats again.
    pub(crate) rational: Option<bool>,
}

impl Default for SolveFlags {
    fn default() -> Self {
        SolveFlags {
            force: None,
            rational: None,
        }
    }
}

/// `solve(f, symbol, **flags)` for one expression and one symbol (or
/// function, or derivative): the list of solutions.
pub(crate) fn solve_one(f: &Expr, symbol: &Expr, flags: SolveFlags) -> Vec<Expr> {
    let flags = format!("{},{:?}", flags.force == Some(true), flags.rational);
    let rows = recorded::rows("solve", &[f, symbol], &flags);
    rows.into_iter().flatten().collect()
}

/// `solve([f1, f2, ...], symbols, dict=True)`: the solutions as dicts.
/// (Without `dict=True` SymPy returns one dict for a linear system, a list
/// of tuples for others; the callers here read either as dicts.)
pub(crate) fn solve_dicts(fs: &[Expr], symbols: &[Expr]) -> Vec<PyDict<Expr, Expr>> {
    // (sorted only to find the recorded answer: a real solve takes them in the
    // order given, which decides what stays free)
    let mut symbols: Vec<&Expr> = symbols.iter().collect();
    symbols.sort_by_key(|s| s.to_string());
    let args: Vec<&Expr> = fs.iter().chain(symbols).collect();
    recorded::rows("solve of a system", &args, "")
        .iter()
        .map(|r| recorded::pairs(r).into_iter().collect())
        .collect()
}

/// `checksol(f, sol)` with a dict
pub(crate) fn checksol(f: &Expr, sol: &PyDict<Expr, Expr>) -> Option<bool> {
    let mut sol: Vec<(&Expr, &Expr)> = sol.iter().collect();
    sol.sort_by_key(|(k, _)| k.to_string());
    let mut args = vec![f];
    args.extend(sol.into_iter().flat_map(|(k, v)| [k, v]));
    recorded::rows("checksol", &args, "")
        .first()
        .map(|r| r[0].truthy())
}

/// `Poly(e, x).degree()`; `None` for `-oo`
pub(crate) fn poly_degree(e: &Expr, x: &Expr) -> Option<i64> {
    recorded::rows("Poly.degree", &[e, x], "")
        .first()
        .map(|r| recorded::small(&r[0]))
}

/// `Poly(e, x).as_dict()`
pub(crate) fn poly_as_dict(e: &Expr, x: &Expr) -> PyDict<i64, Expr> {
    let rows = recorded::rows("Poly.as_dict", &[e, x], "");
    recorded::pairs(&rows[0])
        .into_iter()
        .map(|(k, v)| (recorded::small(&k), v))
        .collect()
}

/// `Poly([c1, c2, ...], x).as_dict()`
pub(crate) fn poly_from_list_as_dict(coeffs: &[Expr], x: &Expr) -> PyDict<i64, Expr> {
    let args: Vec<&Expr> = coeffs.iter().chain([x]).collect();
    let rows = recorded::rows("Poly.as_dict of a list", &args, "");
    recorded::pairs(&rows[0])
        .into_iter()
        .map(|(k, v)| (recorded::small(&k), v))
        .collect()
}
