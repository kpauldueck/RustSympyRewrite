//! The calls of `calculus` and `sets` into `sympy.polys` and into the crates
//! built on this one (solvers) or not ported yet (simplify, limits). The
//! latter are reached by their SymPy names, so they raise `NotPortedYet`
//! until such a crate is installed (`parsing::ext`).

use crate::basic::{Pattern, atoms};
use crate::error::not_ported;
use crate::evalf::evalf;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::eval::sympify_expr;
use crate::parsing::{Obj, dispatch};
use crate::polys::options::Options;
use crate::polys::polytools;

/// `target(*args, **kwargs)`, by its `module.qualname`.
pub fn call_by_name(target: &str, args: &[&Expr], kwargs: Vec<(&str, Obj)>) -> Obj {
    let args = args.iter().map(|e| Obj::Expr((*e).clone())).collect();
    let kwargs = kwargs.into_iter().map(|(k, v)| (k.to_string(), v));
    dispatch::call(&dispatch::object(target, false), args, kwargs.collect())
}

fn by_name(target: &str, args: &[&Expr]) -> Expr {
    sympify_expr(&call_by_name(target, args, vec![]))
}

/// `factor(e)`.
pub fn factor(e: &Expr) -> Expr {
    polytools::factor(e)
}

/// `degree(f, gen)` for an integer degree.
pub fn degree(f: &Expr, x: &Expr) -> usize {
    let d = polytools::degree(f, x);
    match d.as_int().and_then(rsympy_num::Int::as_i64) {
        Some(d) => d as usize,
        None => not_ported("the degree of 0"),
    }
}

/// `lcm_list(seq)`.
pub fn lcm_list(seq: &[Expr]) -> Expr {
    let r = polytools::gcd_or_lcm_list(seq, &Options::default(), true, false);
    r.0.as_expr()
}

/// `e.simplify()` with its defaults.
pub fn simplify(e: &Expr) -> Expr {
    by_name("sympy.simplify.simplify.simplify", &[e])
}

/// `limit(e, z, z0, dir)`.
pub fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    let kw = vec![("dir", Obj::str(dir))];
    sympify_expr(&call_by_name("sympy.series.limits.limit", &[e, z, z0], kw))
}

/// `a.equals(b)`.
pub fn equals(a: &Expr, b: &Expr) -> Option<bool> {
    if a == b {
        return Some(true);
    }
    let other = vec![Obj::Expr(b.clone())];
    match dispatch::method(&Obj::Expr(a.clone()), "equals", other, vec![]) {
        Obj::Bool(b) => Some(b),
        _ => None,
    }
}

/// `solveset(f, symbol, domain)`.
pub fn solveset(f: &Expr, symbol: Option<&Expr>, domain: &Expr) -> Expr {
    let mut kw = vec![("domain", Obj::Expr(domain.clone()))];
    if let Some(x) = symbol {
        kw.push(("symbol", Obj::Expr(x.clone())));
    }
    sympify_expr(&call_by_name("sympy.solvers.solveset.solveset", &[f], kw))
}

/// `solveset_real(f, symbol)`.
pub fn solveset_real(f: &Expr, symbol: &Expr) -> Expr {
    solveset(f, Some(symbol), &crate::sets::reals())
}

/// `solve_univariate_inequality(expr, gen, relational, domain)`.
pub fn solve_univariate_inequality(
    expr: &Expr,
    gen_: &Expr,
    relational: bool,
    domain: &Expr,
) -> Expr {
    let kw = vec![
        ("relational", Obj::Bool(relational)),
        ("domain", Obj::Expr(domain.clone())),
    ];
    let target = "sympy.solvers.inequalities.solve_univariate_inequality";
    sympify_expr(&call_by_name(target, &[expr, gen_], kw))
}

fn exprs(o: &Obj) -> Vec<Expr> {
    dispatch::iterate(o).iter().map(sympify_expr).collect()
}

/// `decompogen(f, symbol)`.
pub fn decompogen(f: &Expr, symbol: &Expr) -> Vec<Expr> {
    let target = "sympy.solvers.decompogen.decompogen";
    exprs(&call_by_name(target, &[f, symbol], vec![]))
}

/// `compogen(g_s, symbol)`.
pub fn compogen(g_s: &[Expr], symbol: &Expr) -> Expr {
    let f = dispatch::object("sympy.solvers.decompogen.compogen", false);
    let g_s = Obj::list(g_s.iter().cloned().map(Obj::Expr).collect());
    let args = vec![g_s, Obj::Expr(symbol.clone())];
    sympify_expr(&dispatch::call(&f, args, vec![]))
}

/// `invert_real(f_x, y, x)`, or `invert_complex`.
pub fn invert(f: &Expr, y: &Expr, x: &Expr, real: bool) -> (Expr, Expr) {
    let target = if real {
        "sympy.solvers.solveset.invert_real"
    } else {
        "sympy.solvers.solveset.invert_complex"
    };
    let pair = exprs(&call_by_name(target, &[f, y, x], vec![]));
    (pair[0].clone(), pair[1].clone())
}

/// `_solveset_multi(eqs, syms, domains)`.
pub fn solveset_multi(eqs: &[Expr], syms: &[Expr], domains: &[Expr]) -> Option<Expr> {
    let f = dispatch::object("sympy.solvers.solveset._solveset_multi", false);
    let list = |v: &[Expr]| Obj::list(v.iter().cloned().map(Obj::Expr).collect());
    let args = vec![list(eqs), list(syms), list(domains)];
    match dispatch::call(&f, args, vec![]) {
        Obj::None => None,
        o => Some(sympify_expr(&o)),
    }
}

/// `solve_linear(lhs, 0, [sym])`.
pub fn solve_linear(lhs: &Expr, sym: &Expr) -> (Expr, Expr) {
    let f = dispatch::object("sympy.solvers.solvers.solve_linear", false);
    let symbols = Obj::list(vec![Obj::Expr(sym.clone())]);
    let args = vec![Obj::Expr(lhs.clone()), Obj::Int(0.into()), symbols];
    let pair = exprs(&dispatch::call(&f, args, vec![]));
    (pair[0].clone(), pair[1].clone())
}

/// `denoms(eq)`: a set, whose order here is not Python's.
pub fn denoms(eq: &Expr) -> Vec<Expr> {
    match call_by_name("sympy.solvers.solvers.denoms", &[eq], vec![]) {
        Obj::Set(v) => v.iter().map(sympify_expr).collect(),
        o => exprs(&o),
    }
}

/// `list(diophantine(eq, syms=syms, permute=True))`: a set of tuples, whose
/// order here is not Python's.
pub fn diophantine(eq: &Expr, syms: &[Expr]) -> Vec<Vec<Expr>> {
    let kw = vec![
        (
            "syms",
            Obj::tuple(syms.iter().cloned().map(Obj::Expr).collect()),
        ),
        ("permute", Obj::Bool(true)),
    ];
    let target = "sympy.solvers.diophantine.diophantine.diophantine";
    match call_by_name(target, &[eq], kw) {
        Obj::Set(v) => v.iter().map(exprs).collect(),
        o => dispatch::iterate(&o).iter().map(exprs).collect(),
    }
}

/// `_nsort(roots)`.
pub fn nsort(roots: &[Expr]) -> Vec<Expr> {
    let f = dispatch::object("sympy.polys.polyutils._nsort", false);
    let roots = Obj::list(roots.iter().cloned().map(Obj::Expr).collect());
    exprs(&dispatch::call(&f, vec![roots], vec![]))
}

/// What `periodicity(f, x)` finds for a function that nothing periodic can
/// be a part of, however `simplify` writes it: `Some(true)` for "None", it
/// is no constant; `Some(false)` for "zero", it is one. `None`: `simplify`
/// has to tell.
///
/// `periodicity` only finds a period where a trigonometric function, a Mod
/// or the exponential of something complex is a part of the function. It
/// takes the function apart, and an aperiodic part that is no constant makes
/// the whole aperiodic.
pub(crate) fn never_periodic(f: &Expr, x: &Expr) -> Option<bool> {
    if !f.is_a(Tag::Expr) {
        return None;
    }
    if !f.free_symbols().contains(x) {
        return Some(false);
    }
    // exp and log of a parameter may be complex
    let single = f.free_symbols().len() == 1;
    let plain = |e: &Expr| {
        e.is_Rational()
            || e.is_a(Tag::Symbol)
            || matches!(e.cls(), C::Add | C::Mul | C::Pi | C::Exp1 | C::Float)
            || e.is_Pow() && (e.arg(1).is_Rational() || single && real(e.arg(0)) && real(e.arg(1)))
            || single && matches!(e.cls(), C::Exp | C::Abs) && real(e.arg(0))
            || single && e.is_cls(C::Log)
    };
    fn real(e: &Expr) -> bool {
        e.is_extended_real() == Some(true)
    }
    if !f.preorder().iter().all(plain) {
        return None;
    }
    if single {
        // two values that differ
        let at = |p: i64, q: i64| {
            let v = evalf(&f.subs(x, &Expr::rational(p, q)), 15);
            v.is_number().then_some(v).filter(|v| {
                v.is_finite() == Some(true) && atoms(v, &[Pattern::Class(C::Float)]).len() < 3
            })
        };
        let points = [(7, 3), (17, 5), (1, 7), (-5, 11), (41, 3), (-29, 7)];
        let values: Vec<Expr> = points.iter().filter_map(|(p, q)| at(*p, *q)).collect();
        for v in values.iter().skip(1) {
            let d = evalf(&ops::abs(&ops::sub(v, &values[0])), 15);
            let least = Expr::rational(1, 1_000_000);
            if d.is_comparable() && ops::gt(&d, &least).truthy() {
                return Some(true);
            }
        }
    }
    // a rational function of symbols, over the rationals
    let rational = |e: &Expr| {
        e.is_Rational()
            || e.is_a(Tag::Symbol)
            || matches!(e.cls(), C::Add | C::Mul)
            || e.is_Pow() && e.arg(1).is_Integer()
    };
    if f.is_commutative() == Some(true) && f.preorder().iter().all(rational) {
        let c = polytools::cancel(f);
        if c.preorder().iter().any(|e| e.is_infinite() == Some(true)) || c == s::nan() {
            return None;
        }
        return Some(c.free_symbols().contains(x));
    }
    None
}
