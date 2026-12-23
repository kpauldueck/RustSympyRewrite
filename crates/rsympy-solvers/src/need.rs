//! What the solvers call in packages that other people are porting: polys,
//! matrices, simplify, integrals, series.
//!
//! Thin wrappers with the arguments of SymPy's functions. What has a typed
//! function in `rsympy-core` calls it. What another team is still porting is
//! called by its SymPy name ([`call_by_name`]): it raises `NotPortedYet`
//! until its route exists, and works from then on. No algorithm is
//! implemented here.

use rsympy_core::error::not_ported;
use rsympy_core::expr::Expr;
use rsympy_core::numbers::s;
use rsympy_core::py::PyDict;

use rsympy_core::parsing::eval::sympify_expr;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::polys::options::Options;
use rsympy_core::polys::poly::Poly;
use rsympy_core::polys::polyroots::{self, RootsOptions};
use rsympy_core::polys::polytools;

pub(crate) mod matrix;

use crate::recorded;
use crate::solvers::{self, Eqs, Syms};

/// Hints or options, as `(name, value)`.
pub(crate) type Opts<'a> = &'a [(&'a str, bool)];

/// `target(*args, **kw)`, by its `module.qualname`.
pub(crate) fn call_by_name(target: &str, args: &[&Expr], kw: Vec<(String, Obj)>) -> Obj {
    let args = args.iter().map(|e| Obj::Expr((*e).clone())).collect();
    dispatch::call(&dispatch::object(target, false), args, kw)
}

/// [`call_by_name`] for a function that returns one expression.
pub(crate) fn by_name(target: &str, args: &[&Expr]) -> Expr {
    sympify_expr(&call_by_name(target, args, vec![]))
}

/// `build_options(gens, flags)`.
pub(crate) fn options(gens: &[Expr], flags: Opts) -> Options {
    let gens: Vec<Obj> = gens.iter().cloned().map(Obj::Expr).collect();
    let flags = flags.iter().filter(|(k, _)| *k != "deep");
    let flags = flags.map(|(k, v)| (k.to_string(), Obj::Bool(*v))).collect();
    Options::build(&gens, &flags)
}

/// The keyword arguments of `roots`.
pub(crate) fn roots_options(flags: Opts) -> RootsOptions<'static> {
    let mut o = RootsOptions::default();
    for (k, v) in flags {
        match *k {
            "auto" => o.auto = *v,
            "cubics" => o.cubics = *v,
            "trig" => o.trig = *v,
            "quartics" => o.quartics = *v,
            "quintics" => o.quintics = *v,
            "strict" => o.strict = *v,
            "multiple" => o.multiple = *v,
            k => o.flags.push((k.to_string(), Obj::Bool(*v))),
        }
    }
    o
}

/// `simplify(e)`
pub(crate) fn simplify(e: &Expr) -> Expr {
    recorded::or("simplify", &[e], || {
        if e.args().is_empty() && e.is_a(rsympy_core::Tag::Expr) {
            // (what `simplify` answers before it tries anything)
            let zero = e.is_zero() == Some(true) && !e.is_Number();
            return if zero { s::zero() } else { e.clone() };
        }
        by_name("sympy.simplify.simplify.simplify", &[e])
    })
}

/// `together(e)`
pub(crate) fn together(e: &Expr) -> Expr {
    recorded::or("together", &[e], || {
        rsympy_core::polys::rationaltools::together(e, false, true)
    })
}

/// `cancel(e)`
pub(crate) fn cancel(e: &Expr) -> Expr {
    recorded::or("cancel", &[e], || polytools::cancel(e))
}

/// `factor(e)`
pub(crate) fn factor(e: &Expr) -> Expr {
    recorded::or("factor", &[e], || polytools::factor(e))
}

/// `radsimp(e)`
pub(crate) fn radsimp(e: &Expr) -> Expr {
    recorded::or("radsimp", &[e], || {
        rsympy_core::radsimp::radsimp(e, true, 4)
    })
}

/// `ratsimp(e)`
pub(crate) fn ratsimp(e: &Expr) -> Expr {
    recorded::or("ratsimp", &[e], || polytools::ratsimp(e))
}

/// `nsimplify(e)`
pub(crate) fn nsimplify(e: &Expr) -> Expr {
    recorded::or("nsimplify", &[e], || {
        by_name("sympy.simplify.simplify.nsimplify", &[e])
    })
}

/// `sqrtdenest(e)`
pub(crate) fn sqrtdenest(e: &Expr) -> Expr {
    recorded::or("sqrtdenest", &[e], || {
        rsympy_core::sqrtdenest::sqrtdenest(e, 3)
    })
}

/// `besselsimp(e)`
pub(crate) fn besselsimp(e: &Expr) -> Expr {
    recorded::or("besselsimp", &[e], || {
        by_name("sympy.simplify.simplify.besselsimp", &[e])
    })
}

/// `hyperexpand(e)`
pub(crate) fn hyperexpand(e: &Expr) -> Expr {
    recorded::or("hyperexpand", &[e], || {
        rsympy_core::simplify::hyperexpand::hyperexpand(e, false, Some("default"), None)
    })
}

/// `trigsimp(e)`
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    recorded::or("trigsimp", &[e], || {
        by_name("sympy.simplify.trigsimp.trigsimp", &[e])
    })
}

/// `TR1(e)`
pub(crate) fn tr1(e: &Expr) -> Expr {
    rsympy_core::fu::tr1(e)
}

/// `TR2i(e)`
pub(crate) fn tr2i(e: &Expr) -> Expr {
    rsympy_core::fu::tr2i(e, false)
}

/// `TR10(e)`
pub(crate) fn tr10(e: &Expr) -> Expr {
    rsympy_core::fu::tr10(e, true)
}

/// `TR11(e)`
pub(crate) fn tr11(e: &Expr) -> Expr {
    rsympy_core::fu::tr11(e, None)
}

/// `factor(e, *gens, **opts)`
pub(crate) fn factor_gens(e: &Expr, gens: &[Expr], opts: Opts) -> Expr {
    let args: Vec<&Expr> = std::iter::once(e).chain(gens).collect();
    let flags: Vec<&str> = opts.iter().filter(|o| o.1).map(|o| o.0).collect();
    recorded::or_flags("factor", &args, &flags.join(","), || {
        let deep = opts.contains(&("deep", true));
        let options = options(gens, opts);
        if deep {
            polytools::factor_deep(e, &options)
        } else {
            polytools::factor_with(e, &options)
        }
    })
}

/// `powdenest(e, force=force)`
pub(crate) fn powdenest(e: &Expr, force: bool) -> Expr {
    let flags = if force { "force" } else { "" };
    recorded::or_flags("powdenest", &[e], flags, || {
        if force {
            rsympy_core::powsimp::powdenest_force(e)
        } else {
            rsympy_core::powsimp::powdenest(e)
        }
    })
}

/// `separatevars(e, symbols, dict, force)`
pub(crate) fn separatevars(
    e: &Expr,
    symbols: &[Expr],
    dict: bool,
    force: bool,
) -> Option<PyDict<Expr, Expr>> {
    let mut args = vec![e];
    args.extend(symbols);
    if recorded::active() {
        return recorded::rows("separatevars", &args, "")
            .first()
            .map(|r| recorded::pairs(r).into_iter().collect());
    }
    let symbols = Obj::list(symbols.iter().cloned().map(Obj::Expr).collect());
    let kw = |k: &str, v| (k.to_string(), v);
    let kw = vec![
        kw("symbols", symbols),
        kw("dict", Obj::Bool(dict)),
        kw("force", Obj::Bool(force)),
    ];
    match call_by_name("sympy.simplify.simplify.separatevars", &[e], kw) {
        Obj::Dict(d) => {
            let key = |k: &Obj| match k {
                Obj::Str(t) => rsympy_core::symbol::symbol(t),
                k => sympify_expr(k),
            };
            let d = d.borrow();
            Some(d.iter().map(|(k, v)| (key(k), sympify_expr(v))).collect())
        }
        _ => None,
    }
}

/// `separatevars(e, force=force)`
pub(crate) fn separatevars_expr(e: &Expr, force: bool) -> Expr {
    let flags = if force { "force" } else { "" };
    recorded::or_flags("separatevars of an expression", &[e], flags, || {
        let kw = vec![("force".to_string(), Obj::Bool(force))];
        sympify_expr(&call_by_name(
            "sympy.simplify.simplify.separatevars",
            &[e],
            kw,
        ))
    })
}

/// `posify(e)`
pub(crate) fn posify(e: &Expr) -> (Expr, PyDict<Expr, Expr>) {
    if !recorded::active() {
        return rsympy_core::powsimp::posify(e);
    }
    let rows = recorded::rows("posify", &[e], "");
    let reps = recorded::pairs(&rows[1]).into_iter().collect();
    (rows[0][0].clone(), reps)
}

/// `hypersimp(f, k)`
pub(crate) fn hypersimp(f: &Expr, k: &Expr) -> Option<Expr> {
    let r = call_by_name("sympy.simplify.simplify.hypersimp", &[f, k], vec![]);
    match r {
        Obj::None => None,
        o => Some(sympify_expr(&o)),
    }
}

/// `hypersimilar(f, g, k)`
pub(crate) fn hypersimilar(f: &Expr, g: &Expr, k: &Expr) -> bool {
    call_by_name("sympy.simplify.simplify.hypersimilar", &[f, g, k], vec![]).truthy()
}

/// `roots(f, *gens, **opts)`
pub(crate) fn roots(f: &Expr, gens: &[Expr], opts: Opts) -> PyDict<Expr, usize> {
    let gens: Vec<Obj> = gens.iter().cloned().map(Obj::Expr).collect();
    let v = polyroots::roots(f, &gens, &roots_options(opts));
    v.iter().map(|(r, k)| (r.clone(), *k as usize)).collect()
}

/// `gcd(a, b)`
pub(crate) fn gcd(a: &Expr, b: &Expr) -> Expr {
    recorded::or("gcd", &[a, b], || polytools::gcd_expr(a, b))
}

/// `div(f, g, *gens)`
pub(crate) fn div(f: &Expr, g: &Expr, gens: &[Expr]) -> (Expr, Expr) {
    if recorded::active() {
        let args: Vec<&Expr> = [f, g].into_iter().chain(gens).collect();
        let rows = recorded::rows("div", &args, "");
        return (rows[0][0].clone(), rows[0][1].clone());
    }
    match polytools::pair_from_expr(f, g, &options(gens, &[("auto", true)])) {
        Ok((f, g, _)) => {
            let (q, r) = f.div(&g, true);
            (q.as_expr(), r.as_expr())
        }
        Err(e) => e.computation_failed("div"),
    }
}

/// `solveset(f, symbol)` over the complex numbers
pub(crate) fn solveset(f: &Expr, symbol: &Expr) -> Expr {
    crate::solveset::solveset_complex(f, symbol)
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
    let p = Poly::from_expr(f, &options(gens, &[("expand", expand)]));
    PolyTerms {
        coeffs: p.coeffs(None),
        monoms: p.monoms(None),
        gens: p.gens.clone(),
    }
}

/// `integrate(f, x)`
pub(crate) fn integrate(f: &Expr, x: &Expr) -> Expr {
    recorded::or("integrate", &[f, x], || {
        rsympy_core::integrals::engine::integrate(f, &[x.clone().into()], &Default::default())
    })
}

/// `limit(e, z, z0, dir)`
pub(crate) fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    let dir = Obj::str(dir);
    let dir = ("dir".to_string(), dir);
    let r = call_by_name("sympy.series.limits.limit", &[e, z, z0], vec![dir]);
    sympify_expr(&r)
}

/// `series(e, x, x0, n)`
pub(crate) fn series(e: &Expr, x: &Expr, x0: &Expr, n: i64) -> Expr {
    recorded::or_flags("series", &[e, x, x0], &n.to_string(), || {
        let args = [e, x, x0].map(|e| Obj::Expr(e.clone()));
        let args = args.into_iter().chain([Obj::Int(n.into())]).collect();
        let f = dispatch::object("sympy.series.series.series", false);
        sympify_expr(&dispatch::call(&f, args, vec![]))
    })
}

/// `factor_list(f, *gens)`
pub(crate) fn factor_list(f: &Expr, gens: &[Expr]) -> (Expr, Vec<(Expr, usize)>) {
    let v = polytools::generic_factor_list(f, &options(gens, &[]), polytools::Method::Factor);
    let exponent = |k: &Expr| match k.as_int().and_then(|k| k.as_i64()) {
        Some(k) => k as usize,
        None => not_ported("factor_list with a symbolic exponent"),
    };
    let numer = v.numer.iter();
    (
        v.coeff,
        numer
            .map(|(p, k)| (p.as_expr(), exponent(&k.value)))
            .collect(),
    )
}

/// `cse(e)`: the replacements and the one reduced expression.
pub(crate) fn cse(e: &Expr) -> (Vec<(Expr, Expr)>, Expr) {
    if recorded::active() {
        let rows = recorded::rows("cse", &[e], "");
        return (recorded::pairs(&rows[0]), rows[1][0].clone());
    }
    let f = dispatch::object("sympy.simplify.cse_main.cse", false);
    let r = dispatch::iterate(&dispatch::call(&f, vec![Obj::Expr(e.clone())], vec![]));
    let pairs = dispatch::iterate(&r[0]);
    let pairs = pairs.iter().map(|p| {
        let p = dispatch::iterate(p);
        (sympify_expr(&p[0]), sympify_expr(&p[1]))
    });
    let reduced = dispatch::iterate(&r[1]);
    (pairs.collect(), sympify_expr(&reduced[0]))
}

/// `terms_gcd(f, **args)`
pub(crate) fn terms_gcd(f: &Expr, opts: Opts) -> Expr {
    recorded::or("terms_gcd", &[f], || {
        let on = |k: &str, default| opts.iter().find(|o| o.0 == k).map_or(default, |o| o.1);
        polytools::terms_gcd(f, &Options::default(), on("deep", false), on("clear", true))
    })
}

/// `collect_const(e)`
pub(crate) fn collect_const(e: &Expr) -> Expr {
    recorded::or("collect_const", &[e], || {
        rsympy_core::radsimp::collect_const(e, &[], true)
    })
}

/// `lcm(f, g)`
pub(crate) fn lcm(f: &Expr, g: &Expr) -> Expr {
    recorded::or("lcm", &[f, g], || polytools::lcm_expr(f, g))
}

/// Flags of `solve`: SymPy's defaults are `Default`.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct SolveFlags {
    /// None when it is not given, which is not `force=False`: `_tsolve` and
    /// `checksol` then take it as true.
    pub(crate) force: Option<bool>,
    /// `rational=True`, `False`, or `None`: the default, which solves with
    /// rationals and makes the answer's Floats again.
    pub(crate) rational: Option<bool>,
}

/// `solve(f, symbol, **flags)` for one expression and one symbol (or
/// function, or derivative): the list of solutions.
pub(crate) fn solve_one(f: &Expr, symbol: &Expr, flags: SolveFlags) -> Vec<Expr> {
    if !recorded::active() {
        let flags = solvers::Flags {
            force: flags.force,
            rational: flags.rational,
            ..Default::default()
        };
        return solvers::solve_for(f, symbol, flags);
    }
    let flags = format!("{},{:?}", flags.force == Some(true), flags.rational);
    let rows = recorded::rows("solve", &[f, symbol], &flags);
    rows.into_iter().flatten().collect()
}

/// `solve([f1, f2, ...], symbols, dict=True)`: the solutions as dicts.
/// (Without `dict=True` SymPy returns one dict for a linear system, a list
/// of tuples for others; the callers here read either as dicts.)
pub(crate) fn solve_dicts(fs: &[Expr], symbols: &[Expr]) -> Vec<PyDict<Expr, Expr>> {
    if !recorded::active() {
        let flags = solvers::Flags {
            dict: Some(true),
            ..Default::default()
        };
        let symbols = Syms::Seq(symbols.to_vec());
        return solvers::solve(Eqs::Many(fs.to_vec()), symbols, flags).into_dicts();
    }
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
    if !recorded::active() {
        return solvers::checksol_dict(f, &mut sol.clone(), &Default::default());
    }
    let mut sol: Vec<(&Expr, &Expr)> = sol.iter().collect();
    sol.sort_by_key(|(k, _)| k.to_string());
    let mut args = vec![f];
    args.extend(sol.into_iter().flat_map(|(k, v)| [k, v]));
    recorded::rows("checksol", &args, "")
        .first()
        .map(|r| r[0].truthy())
}

/// `Poly(e, x)`
fn univariate(e: &Expr, x: &Expr) -> Poly {
    Poly::from_expr(e, &options(std::slice::from_ref(x), &[]))
}

/// `p.as_dict()` for one generator
fn univariate_dict(p: &Poly) -> PyDict<i64, Expr> {
    let terms = p.terms(None).into_iter().rev();
    terms
        .map(|(m, c)| (m[0], c))
        .filter(|t| t.1.truthy())
        .collect()
}

/// `Poly(e, x).degree()`; `None` for `-oo`
pub(crate) fn poly_degree(e: &Expr, x: &Expr) -> Option<i64> {
    if !recorded::active() {
        return univariate(e, x).degree(0);
    }
    recorded::rows("Poly.degree", &[e, x], "")
        .first()
        .map(|r| recorded::small(&r[0]))
}

/// `Poly(e, x).as_dict()`
pub(crate) fn poly_as_dict(e: &Expr, x: &Expr) -> PyDict<i64, Expr> {
    if !recorded::active() {
        return univariate_dict(&univariate(e, x));
    }
    let rows = recorded::rows("Poly.as_dict", &[e, x], "");
    recorded::pairs(&rows[0])
        .into_iter()
        .map(|(k, v)| (recorded::small(&k), v))
        .collect()
}

/// `Poly([c1, c2, ...], x).as_dict()`
pub(crate) fn poly_from_list_as_dict(coeffs: &[Expr], x: &Expr) -> PyDict<i64, Expr> {
    if !recorded::active() {
        let monoms = (0..coeffs.len() as i64).rev().map(|i| vec![i]);
        let rep = monoms.zip(coeffs.iter().cloned()).collect();
        let opt = options(std::slice::from_ref(x), &[]);
        return univariate_dict(&Poly::from_rep(&rep, &opt));
    }
    let args: Vec<&Expr> = coeffs.iter().chain([x]).collect();
    let rows = recorded::rows("Poly.as_dict of a list", &args, "");
    recorded::pairs(&rows[0])
        .into_iter()
        .map(|(k, v)| (recorded::small(&k), v))
        .collect()
}
