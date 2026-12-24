//! `solve` of `sympy.solvers.solvers` for systems of linear equations, as
//! `ratsimpmodprime` and `apart_undetermined_coeffs` use it.

use std::collections::BTreeMap;

use super::domains::ex_domain;
use super::options::{Extension, Options};
use super::poly::Poly;
use super::polytools::sring;
use super::solvers::{Value, solve_lin_sys};
use crate::basic::{Pattern, SubsArgs, has, subs};
use crate::compare::{default_sort_key, key_lt, ordered};
use crate::error::{ErrorKind, catch_any, not_ported};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::py::PyDict;

/// Symbols and their values, in the order SymPy finds them.
pub type Solution = PyDict<Expr, Expr>;

/// Which solution of a system with several `solve` gives.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Which {
    /// The solved symbols in terms of the others.
    General,
    /// `particular=True`: one with as few nonzero values as possible, found
    /// by a heuristic with `quick=True`.
    Particular { quick: bool },
}

fn is_zero(e: &Expr) -> bool {
    *e == s::zero()
}

/// Substitutes one at a time, as `v.subs(dict)` does.
pub fn subs_all(e: &Expr, values: &Solution) -> Expr {
    let pairs = values.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    subs(e, SubsArgs::Unordered(pairs), false)
}

fn free_of<'a>(e: &Expr, symbols: &'a [Expr]) -> Vec<&'a Expr> {
    let free = e.free_symbols();
    symbols.iter().filter(|x| free.contains(x)).collect()
}

/// `solve(eqs, symbols, dict=True)[0]` for equations that are linear in the
/// symbols; empty where there is no solution, or nothing to solve.
pub fn solve_linear(eqs: &[Expr], symbols: &[Expr], which: Which) -> Solution {
    let mut system = vec![];
    for e in eqs {
        let special = [C::Float, C::Arg, C::Piecewise];
        if has(e, &special.map(Pattern::Class)) {
            not_ported("solve of a linear system with such coefficients");
        }
        if !free_of(e, symbols).is_empty() {
            system.push(e.clone());
        } else if !e.is_Number() {
            not_ported("solve of an equation without its symbols");
        } else if e.is_zero() != Some(true) {
            return Solution::new();
        }
    }
    if system.is_empty() {
        return Solution::new();
    }
    // Split the system into connected components
    let groups = components(&system, symbols);
    if groups.len() == 1 {
        return solve_component(&system, symbols, which);
    }
    let mut all = Solution::new();
    for group in groups {
        let own: Vec<Expr> = symbols
            .iter()
            .filter(|x| group.iter().any(|e| e.free_symbols().contains(x)))
            .cloned()
            .collect();
        for (k, v) in solve_component(&group, &own, which).iter() {
            all.insert(k.clone(), v.clone());
        }
    }
    all
}

/// The equations by the symbols they share.
fn components(system: &[Expr], symbols: &[Expr]) -> Vec<Vec<Expr>> {
    let mut groups: Vec<(Vec<&Expr>, Vec<Expr>)> = vec![];
    for e in system {
        let own = free_of(e, symbols);
        let (joined, mut rest): (Vec<_>, Vec<_>) = groups
            .into_iter()
            .partition(|(syms, _)| syms.iter().any(|x| own.contains(x)));
        let mut group = (own, vec![]);
        for (syms, eqs) in joined {
            group.0.extend(syms);
            group.1.extend(eqs);
        }
        group.1.push(e.clone());
        rest.push(group);
        groups = rest;
    }
    groups.into_iter().map(|(_, eqs)| eqs).collect()
}

/// `d - i` for `i, d = _invert(e, *symbols)`.
fn inverted(e: &Expr, symbols: &[Expr]) -> Expr {
    let deps: Vec<Pattern> = symbols.iter().cloned().map(Pattern::Expr).collect();
    let (mut lhs, mut rhs) = (e.clone(), s::zero());
    loop {
        let was = lhs.clone();
        loop {
            let (indep, dep) = lhs.as_independent(&deps, None);
            if lhs.is_Add() {
                if indep.is_zero() == Some(true) {
                    break;
                }
                lhs = dep;
                rhs = rhs - indep;
            } else {
                if indep == s::one() {
                    break;
                }
                lhs = dep;
                rhs = rhs / indep;
            }
        }
        if lhs.is_Add() {
            // collect the terms that have the same dependent part
            let mut terms: PyDict<Expr, Vec<Expr>> = PyDict::new();
            for a in lhs.args() {
                let (i, d) = a.as_independent(&deps, None);
                match terms.get_mut(&d) {
                    Some(v) => v.push(i),
                    None => {
                        terms.insert(d, vec![i]);
                    }
                }
            }
            if terms.iter().any(|(_, i)| i.len() > 1) {
                let args = terms.iter().map(|(d, i)| match &i[..] {
                    [i] => i * d,
                    i => crate::add::add(i.to_vec()) * d,
                });
                lhs = crate::add::add(args.collect());
            }
        }
        if lhs == was {
            return lhs - rhs;
        }
    }
}

/// `_solve_system` of equations that belong together.
fn solve_component(system: &[Expr], symbols: &[Expr], which: Which) -> Solution {
    let nonlinear = || -> ! { not_ported("solve of a system that is not linear") };
    let opt = Options {
        extension: Some(Extension::True),
        ..Options::with_gens(symbols)
    };
    let rows = system.iter().map(|e| {
        let e = inverted(e, symbols).as_numer_denom().0;
        let kinds = [ErrorKind::PolynomialError];
        let Ok(p) = catch_any(&kinds, || Poly::from_basic(&e, &opt)) else {
            nonlinear()
        };
        let mut row = BTreeMap::new();
        for (m, c) in p.terms(None) {
            match m.iter().sum::<i64>() {
                0 => row.insert(symbols.len(), -c),
                1 => row.insert(m.iter().position(|e| *e == 1).expect("a generator"), c),
                _ => nonlinear(),
            };
        }
        row
    });
    let matrix: Vec<Row> = rows.collect();
    match which {
        Which::General => solve_linear_system(&matrix, symbols).unwrap_or_default(),
        Which::Particular { quick } => minsolve_linear_system(&matrix, symbols, quick),
    }
}

/// The nonzero coefficients of an augmented matrix's row, by column.
type Row = BTreeMap<usize, Expr>;

/// `solve_linear_system(system, *symbols)`: `None` without a solution.
fn solve_linear_system(system: &[Row], symbols: &[Expr]) -> Option<Solution> {
    let n = symbols.len();
    let eqs: Vec<Expr> = system
        .iter()
        .map(|row| {
            let term = |(j, c): (&usize, &Expr)| match symbols.get(*j) {
                Some(x) => c * x,
                None => -c,
            };
            crate::add::add(row.iter().map(term).collect())
        })
        .collect();
    // sympy_eqs_to_ring(eqs, symbols)
    let opt = Options {
        field: Some(true),
        extension: Some(Extension::True),
        ..Options::with_gens(symbols)
    };
    let (ring, polys, _) = catch_any(&[ErrorKind::NotInvertible], || sring(&eqs, &opt))
        .unwrap_or_else(|_| {
            // https://github.com/sympy/sympy/issues/18874
            let opt = Options {
                domain: Some(ex_domain()),
                ..Options::with_gens(symbols)
            };
            sring(&eqs, &opt)
        });
    let found = solve_lin_sys(&polys, &ring)?;
    let mut out = Solution::new();
    for (j, v) in found {
        let v = match v {
            Value::Ground(c) => super::domains::to_sympy(&ring.domain, &c),
            Value::Poly(p) => Poly::from_terms(p.d, &ring.domain, symbols).as_expr(),
        };
        if symbols[j] != v {
            out.insert(symbols[j].clone(), v);
        }
    }
    debug_assert!(out.len() <= n);
    Some(out)
}

/// `minsolve_linear_system(system, *symbols, quick=quick)`.
fn minsolve_linear_system(system: &[Row], symbols: &[Expr], quick: bool) -> Solution {
    // Check if there are any non-zero solutions at all
    let s0 = solve_linear_system(system, symbols).unwrap_or_default();
    if s0.iter().all(|(_, v)| is_zero(v)) {
        return s0;
    }
    if quick {
        // We just solve the system and try to heuristically find a nice
        // solution.
        return quick_solution(s0);
    }
    // We try to select n variables which we want to be non-zero.
    // All others will be assumed zero. We try to solve the modified system.
    // If there is a non-trivial solution, just set the free variables to
    // one. If we do this for increasing n, trying all combinations of
    // variables, we will find an optimal solution.
    // We speed up slightly by starting at one less than the number of
    // variables the quick method manages.
    let mut best = quick_solution(s0);
    let n0 = best.iter().filter(|(_, v)| !is_zero(v)).count();
    for n in (2..n0).rev() {
        match (combinations(symbols.len(), n).into_iter())
            .find_map(|nonzero| with_nonzero(system, symbols, &nonzero))
        {
            Some(found) => best = found,
            None => break,
        }
    }
    best
}

/// A solution whose symbols other than `nonzero` are 0, with 1 for each
/// free one; `None` if all of its solved symbols are 0.
fn with_nonzero(system: &[Row], symbols: &[Expr], nonzero: &[usize]) -> Option<Solution> {
    let part = |row: &Row| -> Row {
        let entry = |(k, j): (usize, usize)| row.get(&j).map(|c| (k, c.clone()));
        let own = nonzero.iter().copied().chain([symbols.len()]);
        own.enumerate().filter_map(entry).collect()
    };
    let matrix: Vec<Row> = system.iter().map(part).collect();
    let own: Vec<Expr> = nonzero.iter().map(|&i| symbols[i].clone()).collect();
    let found = solve_linear_system(&matrix, &own)?;
    if found.iter().all(|(_, v)| is_zero(v)) {
        return None;
    }
    let ones: Vec<(Expr, Expr)> = own.iter().map(|x| (x.clone(), s::one())).collect();
    let mut out = Solution::new();
    for (k, v) in found.iter() {
        let v = subs(v, SubsArgs::Sequence(ones.clone()), false);
        out.insert(k.clone(), v);
    }
    for x in symbols {
        if out.get(x).is_none() {
            out.insert(x.clone(), Expr::integer(i64::from(own.contains(x))));
        }
    }
    Some(out)
}

/// `itertools.combinations(range(n), k)`.
fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = vec![vec![]];
    for size in 0..k {
        out = out
            .into_iter()
            .flat_map(|v| {
                let first = v.last().map_or(0, |i| i + 1);
                (first..n + size + 1 - k).map(move |i| [&v[..], &[i]].concat())
            })
            .collect();
    }
    out
}

/// The heuristic of `quick=True`: values for all symbols in `solution`.
fn quick_solution(mut solution: Solution) -> Solution {
    let mut determined = Solution::new();
    let update = |determined: &mut Solution, solution: &mut Solution| {
        let mut left = Solution::new();
        for (k, v) in solution.iter() {
            let v = subs_all(v, determined);
            if v.free_symbols().is_empty() {
                determined.insert(k.clone(), v);
            } else {
                left.insert(k.clone(), v);
            }
        }
        *solution = left;
    };
    update(&mut determined, &mut solution);
    while !solution.is_empty() {
        // NOTE sort by default_sort_key to get deterministic result
        let mut best: Option<(usize, _, &Expr)> = None;
        for (_, v) in solution.iter() {
            let key = (v.free_symbols().len(), default_sort_key(v, None));
            if best
                .as_ref()
                .is_none_or(|b| b.0 < key.0 || b.0 == key.0 && key_lt(&b.1, &key.1))
            {
                best = Some((key.0, key.1, v));
            }
        }
        let k = best.expect("not empty").2.clone();
        let free = ordered(k.free_symbols().to_vec());
        let x = free.last().expect("a free symbol").clone();
        let value = if free.len() != 1 {
            s::zero()
        } else {
            // _vsolve(k, x, check=False)[0]
            let zero = k.subs(&x, &s::zero());
            let slope = k.coeff(&x, 1, false);
            if !zero.is_Rational() || !slope.is_Rational() {
                not_ported("solve for the last symbol of a linear system");
            }
            let val = -zero / slope;
            let nonzero = |v: &Expr| v.subs(&x, &val).truthy();
            if is_zero(&val) && !solution.iter().any(|(_, v)| nonzero(v)) {
                s::one()
            } else {
                val
            }
        };
        determined.insert(x, value);
        update(&mut determined, &mut solution);
    }
    determined
}
