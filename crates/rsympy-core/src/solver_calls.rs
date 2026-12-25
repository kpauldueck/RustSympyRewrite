//! Calls of `sympy.solvers` by name. The solvers are a crate built on this
//! one (`rsympy-solvers`), whose functions are found by their SymPy names
//! once they are installed. Without them a call raises `NotPortedYet`.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::parsing::eval::sympify_expr;
use crate::parsing::{Obj, dispatch};

fn call(target: &str, args: Vec<Obj>, kwargs: &[(&str, bool)]) -> Obj {
    let kwargs = kwargs.iter();
    let kwargs = kwargs.map(|(k, v)| (k.to_string(), Obj::Bool(*v)));
    dispatch::call(&dispatch::object(target, false), args, kwargs.collect())
}

/// `dict(found)`, in the order of its keys.
fn pairs(o: &Obj) -> Vec<(Expr, Expr)> {
    match o {
        Obj::Dict(d) => {
            let d = d.borrow();
            d.iter()
                .map(|(k, v)| (sympify_expr(k), sympify_expr(v)))
                .collect()
        }
        _ => not_ported("solve(dict=True) that gives no dicts"),
    }
}

fn list(items: &[Expr]) -> Obj {
    Obj::list(items.iter().cloned().map(Obj::Expr).collect())
}

fn exprs(o: &Obj) -> Vec<Expr> {
    dispatch::iterate(o).iter().map(sympify_expr).collect()
}

fn solve(eqs: Obj, symbols: &[Expr], kwargs: &[(&str, bool)]) -> Obj {
    let symbols = symbols.iter().cloned().map(Obj::Expr);
    let args = std::iter::once(eqs).chain(symbols).collect();
    call("sympy.solvers.solvers.solve", args, kwargs)
}

/// `solve(eq)`, whatever it gives.
pub(crate) fn solve_obj(eq: Obj) -> Vec<Obj> {
    dispatch::iterate(&call("sympy.solvers.solvers.solve", vec![eq], &[]))
}

/// `solve(eqs, *symbols, dict=True)`: each solution's `(symbol, value)`s.
pub(crate) fn solve_dicts(eqs: &[Expr], symbols: &[Expr]) -> Vec<Vec<(Expr, Expr)>> {
    let found = solve(list(eqs), symbols, &[("dict", true)]);
    dispatch::iterate(&found).iter().map(pairs).collect()
}

/// `solve(eqs, [*symbols], dict=True)`.
pub(crate) fn solve_list_dicts(eqs: &[Expr], symbols: &[Expr]) -> Vec<Vec<(Expr, Expr)>> {
    let args = vec![list(eqs), list(symbols)];
    let found = call("sympy.solvers.solvers.solve", args, &[("dict", true)]);
    dispatch::iterate(&found).iter().map(pairs).collect()
}

/// `solve(eqs, dict=True, exclude=(x,))`.
pub(crate) fn solve_dicts_without(eqs: &[Expr], x: &Expr) -> Vec<Vec<(Expr, Expr)>> {
    let found = dispatch::call(
        &dispatch::object("sympy.solvers.solvers.solve", false),
        vec![list(eqs)],
        vec![
            ("dict".into(), Obj::Bool(true)),
            ("exclude".into(), Obj::tuple(vec![Obj::Expr(x.clone())])),
        ],
    );
    dispatch::iterate(&found).iter().map(pairs).collect()
}

/// `solve(eqs, symbols)` of a linear system: the values of the symbols it
/// finds, none for the empty list of a system without solutions.
pub(crate) fn solve_linear(eqs: &[Expr], symbols: &[Expr]) -> Vec<(Expr, Expr)> {
    let args = vec![list(eqs), list(symbols)];
    match call("sympy.solvers.solvers.solve", args, &[]) {
        o @ Obj::Dict(_) => pairs(&o),
        o if dispatch::iterate(&o).is_empty() => vec![],
        _ => not_ported("solve of a linear system that gives no dict"),
    }
}

/// `solve(eqs, *symbols, set=True)[1]`, in any order; every solution must
/// have a value for each symbol.
pub(crate) fn solve_set(eqs: &[Expr], symbols: &[Expr]) -> Vec<Vec<Expr>> {
    let found = dispatch::iterate(&solve(list(eqs), symbols, &[("set", true)]));
    match found.as_slice() {
        [] => vec![],
        [syms, values] => {
            if exprs(syms) != symbols {
                not_ported("solve(set=True) for some of the symbols");
            }
            dispatch::iterate(values).iter().map(exprs).collect()
        }
        _ => not_ported("solve(set=True) with this result"),
    }
}

/// `solve(eqs, symbols)` where it gives a list of tuples.
pub(crate) fn solve_tuples(eqs: &[Expr], symbols: &[Expr]) -> Vec<Vec<Expr>> {
    let found = call(
        "sympy.solvers.solvers.solve",
        vec![list(eqs), list(symbols)],
        &[],
    );
    if matches!(found, Obj::Dict(_)) {
        not_ported("solve that gives a dict in place of tuples");
    }
    dispatch::iterate(&found).iter().map(exprs).collect()
}

/// `solve(eq, symbol)`: the list of solutions.
pub(crate) fn solve_one(eq: &Expr, symbol: &Expr) -> Vec<Expr> {
    let symbols = std::slice::from_ref(symbol);
    exprs(&solve(Obj::Expr(eq.clone()), symbols, &[]))
}

/// `solve(eq, symbol, check=False)`: the list of solutions.
pub(crate) fn solve_unchecked(eq: &Expr, symbol: &Expr) -> Vec<Expr> {
    let symbols = std::slice::from_ref(symbol);
    exprs(&solve(Obj::Expr(eq.clone()), symbols, &[("check", false)]))
}

/// `_solve_inequality(ie, symbol, linear=linear)`.
pub(crate) fn solve_inequality(ie: &Expr, symbol: &Expr, linear: bool) -> Expr {
    let args = vec![Obj::Expr(ie.clone()), Obj::Expr(symbol.clone())];
    let target = "sympy.solvers.inequalities._solve_inequality";
    sympify_expr(&call(target, args, &[("linear", linear)]))
}

/// `reduce_inequalities(inequalities, symbol)`.
pub(crate) fn reduce_inequalities(inequalities: &[Expr], symbol: &Expr) -> Expr {
    let args = vec![list(inequalities), Obj::Expr(symbol.clone())];
    let target = "sympy.solvers.inequalities.reduce_inequalities";
    sympify_expr(&call(target, args, &[]))
}

/// `solveset(f, symbol, domain)`, where the last two may be left out.
pub(crate) fn solveset(f: &Expr, symbol: Option<&Expr>, domain: Option<&Expr>) -> Expr {
    let symbol = match (symbol, domain) {
        (None, Some(_)) => Some(Obj::None),
        (x, _) => x.cloned().map(Obj::Expr),
    };
    let args = [
        Some(Obj::Expr(f.clone())),
        symbol,
        domain.cloned().map(Obj::Expr),
    ];
    let args = args.into_iter().flatten().collect();
    sympify_expr(&call("sympy.solvers.solveset.solveset", args, &[]))
}

/// `list(linsolve((a, b), *symbols))`, with `a` and `b` the two parts of the
/// augmented matrix `rows`.
pub(crate) fn linsolve_augmented(rows: &[Vec<Expr>], symbols: Option<&[Expr]>) -> Vec<Vec<Expr>> {
    use crate::matrices::{Mat, MatClass};
    let n = rows[0].len() - 1;
    let part = |columns: std::ops::Range<usize>| {
        let entries = rows.iter().flat_map(|r| r[columns.clone()].to_vec());
        let m = Mat::new(
            MatClass::Dense,
            rows.len(),
            columns.len(),
            entries.collect(),
        );
        crate::parsing::matobj::wrap(m)
    };
    let system = Obj::Tuple(vec![part(0..n), part(n..n + 1)].into());
    let args = std::iter::once(system).chain(symbols.map(list)).collect();
    exprs(&call("sympy.solvers.solveset.linsolve", args, &[]))
        .iter()
        .map(|t| t.args().to_vec())
        .collect()
}

/// `list(linsolve(eqs, *symbols))`.
pub(crate) fn linsolve(eqs: &[Expr], symbols: &[Expr]) -> Vec<Vec<Expr>> {
    let symbols = symbols.iter().cloned().map(Obj::Expr);
    let args = std::iter::once(list(eqs)).chain(symbols).collect();
    exprs(&call("sympy.solvers.solveset.linsolve", args, &[]))
        .iter()
        .map(|t| t.args().to_vec())
        .collect()
}

/// `nonlinsolve(system, symbols)`.
pub(crate) fn nonlinsolve(system: &[Expr], symbols: &[Expr]) -> Expr {
    let args = vec![list(system), list(symbols)];
    sympify_expr(&call("sympy.solvers.solveset.nonlinsolve", args, &[]))
}

/// `diophantine(eq)`: the solutions, each a tuple. (It gives a set, whose
/// order the caller must not depend on, so there may be one at most.)
pub(crate) fn diophantine(eq: &Expr) -> Vec<Vec<Expr>> {
    let args = vec![Obj::Expr(eq.clone())];
    let found = call(
        "sympy.solvers.diophantine.diophantine.diophantine",
        args,
        &[],
    );
    let found = dispatch::iterate(&found);
    if found.len() > 1 {
        not_ported("diophantine: the order of several solutions");
    }
    found.iter().map(exprs).collect()
}

/// `reduce_rational_inequalities([[condition]], gen, relational=False)`.
pub(crate) fn reduce_rational_inequalities(condition: &Expr, generator: &Expr) -> Expr {
    let args = vec![
        Obj::list(vec![list(std::slice::from_ref(condition))]),
        Obj::Expr(generator.clone()),
    ];
    let target = "sympy.solvers.inequalities.reduce_rational_inequalities";
    sympify_expr(&call(target, args, &[("relational", false)]))
}

/// `Poly(eq, x).real_roots()`.
pub(crate) fn real_roots(eq: &Expr, x: &Expr) -> Vec<Expr> {
    let p = crate::polys::poly::Poly::with_gens(eq, std::slice::from_ref(x));
    exprs(&dispatch::method(
        &Obj::Expr(p.expr()),
        "real_roots",
        vec![],
        vec![],
    ))
}

/// `_nsort(roots, separated=True)[0]` (`sympy.polys.polyutils`): the real
/// roots, sorted.
pub(crate) fn nsort_real(roots: &[Expr]) -> Vec<Expr> {
    let sorted = call(
        "sympy.polys.polyutils._nsort",
        vec![list(roots)],
        &[("separated", true)],
    );
    exprs(&dispatch::iterate(&sorted)[0])
}
