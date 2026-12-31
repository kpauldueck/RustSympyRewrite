//! What `sympy.stats` needs from packages that are ported elsewhere: one
//! thin wrapper each, to be connected when the port is there.

use crate::basic::{Pattern, atoms};
use crate::concrete::Limit;
use crate::concrete::summations;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{self, Hints};
use crate::generated::{ClassId as C, Tag};
use crate::integrals::engine::{IntegrateHints, integrate as integrate_with};
use crate::matching::{ReplaceQuery, ReplaceValue};
use crate::matrices::reductions::{ISZERO, SIMPLIFY};
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::polys::options::Options;
use crate::polys::polytools;
use crate::sets::{self, boolean};
use crate::{ops, series, solver_calls, univariate};

use super::rv::Kwargs;

/// `solveset(f, symbol, domain=S.Complexes)` (`sympy.solvers.solveset`).
pub(crate) fn solveset(f: &Expr, symbol: &Expr, domain: Option<&Expr>) -> Expr {
    solver_calls::solveset(f, Some(symbol), domain)
}

/// `integrate(f, *limits)` (`sympy.integrals.integrals`).
pub(crate) fn integrate_limits(f: &Expr, limits: &[Limit]) -> Expr {
    integrate_with(f, limits, &IntegrateHints::default())
}

/// `summation(f, *limits)` (`sympy.concrete.summations`).
pub(crate) fn summation_limits(f: &Expr, limits: &[Limit]) -> Expr {
    summations::summation(f, limits)
}

/// `list(linsolve(system, *symbols))[0]` (`sympy.solvers.solveset`) of the
/// augmented matrix `system`, here only with Rationals. `free` gives the
/// symbol of a column without a pivot, from its place and how many such
/// columns the solution has before it.
pub(crate) fn linsolve_augmented(
    system: &[Vec<Expr>],
    free: &dyn Fn(usize, usize) -> Expr,
) -> Vec<Expr> {
    let cols = system[0].len();
    let m = Mat::new(MatClass::Dense, system.len(), cols, system.concat());
    if m.rationals().is_none() {
        let names: Vec<Expr> = (0..cols - 1).map(|j| free(j, j)).collect();
        // (the symbols are the ones of the unknowns, or numbered apart)
        let own = names != (0..cols - 1).map(|j| free(j, 0)).collect::<Vec<_>>();
        let found = solver_calls::linsolve_augmented(system, (!own).then_some(&names));
        let Some(sol) = found.into_iter().next() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        return sol;
    }
    let (m, pivots) = m.rref(ISZERO, SIMPLIFY, true);
    let n = cols - 1;
    if pivots.last() == Some(&n) {
        // list(EmptySet)[0]
        raise(ErrorKind::IndexError, "list index out of range");
    }
    let loose: Vec<usize> = (0..n).filter(|j| !pivots.contains(j)).collect();
    let symbols: Vec<Expr> = loose.iter().enumerate().map(|(k, &j)| free(j, k)).collect();
    (0..n)
        .map(|j| {
            let Some(row) = pivots.iter().position(|&p| p == j) else {
                let k = loose.iter().position(|&l| l == j).expect("no pivot");
                return symbols[k].clone();
            };
            let mut terms = vec![m.get(row, n)];
            for (&l, x) in loose.iter().zip(&symbols) {
                terms.push(ops::mul(&ops::neg(&m.get(row, l)), x));
            }
            crate::add::add(terms)
        })
        .collect()
}

/// `beta(x, y)` (`sympy.functions.special.beta_functions`).
pub(crate) fn beta(x: &Expr, y: &Expr) -> Expr {
    functions::call(C::Beta, vec![x.clone(), y.clone()])
}

/// `e.doit()`.
pub(crate) fn doit(e: &Expr) -> Expr {
    e.doit(&Hints::default())
}

/// `e.replace(old, new)` for a Symbol `old`.
pub(crate) fn replace(e: &Expr, old: &Expr, new: &Expr) -> Expr {
    e.replace(
        &ReplaceQuery::Expr(old.clone()),
        &ReplaceValue::Expr(new.clone()),
    )
}

/// `integrate(f, limit, **kwargs)`, with `limit` a tuple `(x, a, b)` or
/// `(x, set)`.
pub(crate) fn integrate(f: &Expr, limit: &[&Expr], kwargs: &Kwargs) -> Expr {
    let limit = Limit::Seq(limit.iter().map(|&e| Some(e.clone())).collect());
    integrate_with(f, &[limit], &IntegrateHints::from_hints(kwargs))
}

/// `summation(f, (k, a, b), **kwargs)`.
pub(crate) fn summation(f: &Expr, limit: [&Expr; 3], kwargs: &Kwargs) -> Expr {
    if !kwargs.0.is_empty() {
        not_ported("concrete: summation with other keywords");
    }
    let limit = Limit::Seq(limit.into_iter().cloned().map(Some).collect());
    summations::summation(f, &[limit])
}

/// `reduce_rational_inequalities([[condition]], gen, relational=False)`,
/// which may raise `PolynomialError`.
///
/// Here for one relation that is linear in `gen` with Rational coefficients.
pub(crate) fn reduce_rational_inequalities(condition: &Expr, generator: &Expr) -> Expr {
    let general = || solver_calls::reduce_rational_inequalities(condition, generator);
    if !condition.is_a(Tag::Relational) || !atoms(condition, &[Pattern::Class(C::Float)]).is_empty()
    {
        return general();
    }
    let e = ops::sub(condition.arg(0), condition.arg(1));
    let Some(coeffs) = univariate::coeffs(&e, generator) else {
        return general();
    };
    let [b, a] = &coeffs[..] else {
        return general();
    };
    let (a, b) = (Expr::from_rational(a), Expr::from_rational(b));
    let root = ops::neg(&ops::div(&b, &a));
    let up = a.is_positive() == Some(true);
    let below = |open| {
        sets::interval(
            &s::negative_infinity(),
            &root,
            &boolean(true),
            &boolean(open),
        )
    };
    let above = |open| sets::interval(&root, &s::infinity(), &boolean(open), &boolean(true));
    match condition.cls() {
        C::Equality => sets::finite_set(vec![root]),
        C::Unequality => sets::union(vec![below(true), above(true)]),
        C::StrictGreaterThan if up => above(true),
        C::StrictGreaterThan => below(true),
        C::GreaterThan if up => above(false),
        C::GreaterThan => below(false),
        C::StrictLessThan if up => below(true),
        C::StrictLessThan => above(true),
        C::LessThan if up => below(false),
        C::LessThan => above(false),
        _ => general(),
    }
}

/// The coefficients of `poly(expr, var)`, from the constant up: `None` if
/// it raises `PolynomialError`, empty for the zero polynomial.
pub(crate) fn poly_coefficients(expr: &Expr, var: &Expr) -> Option<Vec<Expr>> {
    let options = Options::with_gens(std::slice::from_ref(var));
    let coeffs = catch_kind(ErrorKind::PolynomialError, || {
        polytools::poly(expr, &options).all_coeffs()
    });
    coeffs.map(|mut v| {
        v.reverse();
        if matches!(v.as_slice(), [c] if c.is_cls(C::Zero)) {
            v.clear();
        }
        v
    })
}

/// The `n` coefficients of `poly(series(f, t, 0, n).removeO(), t)`, from the
/// constant up; `None` if one of the calls raises `PolynomialError`.
pub(crate) fn series_coefficients(f: &Expr, t: &Expr, n: usize) -> Option<Vec<Expr>> {
    let taylor = catch_kind(ErrorKind::PolynomialError, || {
        let zero = s::zero();
        series::expr::remove_o(&series::expr::series(
            f,
            Some(t),
            &zero,
            n as i64,
            "+",
            None,
            &zero,
        ))
    })?;
    poly_coefficients(&taylor, t)
}

/// `simplify(expr)` (`sympy.simplify.simplify`).
pub(crate) fn simplify(expr: &Expr) -> Expr {
    crate::simplify::simplify(expr)
}
