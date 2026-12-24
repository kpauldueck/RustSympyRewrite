//! What the integration engine asks of SymPy packages that are ported
//! elsewhere (polys, limits, solvers, simplify), in one place: the cases it
//! can decide exactly by itself, and a `not_ported` with the SymPy name for
//! the rest. Replace a body here by the real call when its package lands.

use crate::error::{ErrorKind, catch_any};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::eval::sympify_expr;
use crate::parsing::{Obj, dispatch};
use crate::polys::poly::Poly;
use crate::polys::polyroots::RootsOptions;
use crate::polys::polytools;
use crate::solver_calls;

use super::heurisch::{HeurischOptions, heurisch_with, heurisch_wrapper_with};

/// `limit(e, z, z0, dir)`.
pub fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    // the pole of c/z at 0: S.Infinity*sign(c)
    if z0.is_zero() == Some(true) && dir == "+" {
        let c = ops::mul(e, z);
        if c.is_Rational() && c.truthy() {
            return ops::mul(&s::infinity(), &c);
        }
    }
    crate::limit::limit(e, z, z0, dir).doit(&Hints::flags(&[("deep", false)]))
}

/// `solve(f, x, check=check)`.
pub fn solve(f: &Expr, x: &Expr, check: bool) -> Vec<Expr> {
    if check {
        solver_calls::solve_one(f, x)
    } else {
        solver_calls::solve_unchecked(f, x)
    }
}

/// `e.factor()`.
pub fn factor(e: &Expr) -> Expr {
    polytools::factor(e)
}

/// `simplify(e)`.
pub fn simplify(e: &Expr) -> Expr {
    crate::simplify::simplify(e)
}

/// `simplify(e) == 0`.
pub fn simplifies_to_zero(e: &Expr) -> bool {
    e.is_zero() == Some(true) || simplify(e).is_cls(C::Zero)
}

/// `e.trigsimp()`.
pub fn trigsimp(e: &Expr) -> Expr {
    crate::trigsimp::trigsimp(e)
}

// ---------------------------------------------------------------------------
// polynomials in one variable

/// `f.as_poly(x)`, `None` if it is not a polynomial in `x`.
pub fn as_poly(f: &Expr, x: &Expr) -> Option<Poly> {
    let kinds = [ErrorKind::PolynomialError, ErrorKind::GeneratorsNeeded];
    catch_any(&kinds, || Poly::with_gens(f, std::slice::from_ref(x))).ok()
}

/// `roots(f, x)`: the roots with their multiplicity. Raises
/// `PolynomialError` where `f` is no polynomial in `x`.
pub fn roots(f: &Expr, x: &Expr) -> Vec<(Expr, i64)> {
    let gens = [Obj::Expr(x.clone())];
    crate::polys::polyroots::roots(f, &gens, &RootsOptions::default())
        .into_iter()
        .collect()
}

// ---------------------------------------------------------------------------
// singularities

/// The points of `solveset(self.cancel().as_numer_denom()[1], x, domain)`
/// and of `solveset(log's argument, x, domain)` for every log in `e`, with
/// the Interval from `a` to `b`: those `Expr._eval_interval` looks at.
pub fn singularities_between(e: &Expr, x: &Expr, a: &Expr, b: &Expr) -> Vec<Expr> {
    let domain = crate::sets::interval(a, b, &s::false_(), &s::false_());
    let logs = e.atoms_where(|l| l.is_cls(C::Log)).into_iter();
    let of = std::iter::once(polytools::cancel(e).as_numer_denom().1)
        .chain(logs.map(|l| l.arg(0).clone()));
    let mut points: Option<Expr> = None;
    for f in of {
        let found = solver_calls::solveset(&f, Some(x), Some(&domain));
        points = Some(match points {
            None => found,
            Some(p) => crate::sets::union(vec![p, found]),
        });
    }
    let points = points.expect("the denominator");
    // if singularities is a ConditionSet (not iterable), catch the exception
    // and pass
    let kinds = [ErrorKind::TypeError];
    catch_any(&kinds, || elements(&points)).unwrap_or_default()
}

/// `list(set)`.
fn elements(set: &Expr) -> Vec<Expr> {
    let items = dispatch::iterate(&Obj::Expr(set.clone()));
    items.iter().map(sympify_expr).collect()
}

/// `reduce_inequalities(relationals, v)`, or where it gives up
/// `And(*[_solve_inequality(i, v, linear=True) for i in relationals])`.
pub fn reduce_inequalities(rels: &[Expr], v: &Expr) -> Expr {
    // ValueError when there are potentially nonvanishing imaginary parts
    let kinds = [ErrorKind::ValueError, ErrorKind::NotImplementedError];
    catch_any(&kinds, || solver_calls::reduce_inequalities(rels, v)).unwrap_or_else(|_| {
        // at least isolate the symbol to one side
        let isolated = |r: &Expr| solver_calls::solve_inequality(r, v, true);
        crate::logic::boolalg::and(rels.iter().map(isolated).collect())
    })
}

// ---------------------------------------------------------------------------
// sibling integration methods, with the options the engine passes

/// `heurisch_wrapper(f, x, hints=[])` for `conds` "piecewise", else
/// `heurisch(f, x, hints=[])`. (The empty list is not the default `None`:
/// with it the algorithm tries `li`, `erf`, `erfi`, ... as well.)
pub fn heurisch_with_hints(f: &Expr, x: &Expr, conds: &str) -> Option<Expr> {
    let o = HeurischOptions {
        hints: Some(vec![]),
        ..HeurischOptions::default()
    };
    if conds == "piecewise" {
        heurisch_wrapper_with(f, x, &o)
    } else {
        heurisch_with(f, x, &o)
    }
}

/// `list(singularities(f, x))`.
pub fn singularities(f: &Expr, x: &Expr) -> Vec<Expr> {
    elements(&crate::calculus::singularities::singularities(f, x, None))
}
