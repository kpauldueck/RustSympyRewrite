//! Systems of equations: `_solve_system`, the linear solvers, and the
//! determinants for them.

use rsympy_core::ErrorKind::{
    AssertionError, NonInvertibleMatrixError, NotImplementedError, ValueError,
};
use rsympy_core::basic::{Pattern, atoms, has_xfree};
use rsympy_core::compare::{SortKey, default_sort_key, key_lt, ordered, ordered_with, py_sort_by};
use rsympy_core::error::{catch_kind, raise};
use rsympy_core::expand::expand_mul;
use rsympy_core::functions::Hints;
use rsympy_core::numbers::s;
use rsympy_core::simptools::collect_dict;
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, Expr, Tag, add, mul};

use super::single::no_method;
use super::{
    Eqs, Flags, Sol, Solution, Syms, add_unique, checksol, checksol_dict, intersects, invert,
    patterns, recast_to_symbols, same_solution, simple_dens, solve, subs_dict, unique, vsolve,
};
use crate::exprs::{mexpand, no_boolean};
use crate::need_solve as need;
use crate::need_solve::solvers::{self as polys, Poly, PolyArgs};

/// A Matrix given by its rows.
pub type Rows = [Vec<Expr>];

/// `connected_components((V, E))` of equations that share a symbol: `E` has
/// `(e1, e2)` for each `e1` and each earlier `e2` (as they stand in `exprs`)
/// with a common symbol in `syms`.
fn connected_components(exprs: &[Expr], syms: &[Vec<Expr>]) -> Vec<Vec<Expr>> {
    // (equal expressions are one vertex)
    let vertices = unique(exprs.iter().cloned());
    let index = |e: &Expr| vertices.iter().position(|v| v == e).expect("a vertex");
    let mut gmap: Vec<Vec<usize>> = vec![vec![]; vertices.len()];
    for (n, e1) in exprs.iter().enumerate() {
        for (m, e2) in exprs[..n].iter().enumerate() {
            if intersects(&syms[n], &syms[m]) {
                let (i, j) = (index(e1), index(e2));
                gmap[i].push(j);
                gmap[j].push(i);
            }
        }
    }

    // _strongly_connected_components(V, Gmap)
    let n = vertices.len();
    let mut lowlink = vec![0; n];
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut callstack: Vec<(usize, usize)> = Vec::new();
    let mut components = Vec::new();
    for v in 0..n {
        if indices[v].is_some() {
            continue;
        }
        let mut start = Some(v);
        loop {
            if let Some(v) = start.take() {
                lowlink[v] = stack.len();
                indices[v] = Some(stack.len());
                stack.push(v);
                callstack.push((v, 0));
            }
            let Some((v1, it)) = callstack.last_mut() else {
                break;
            };
            let v1 = *v1;
            let Some(&v2) = gmap[v1].get(*it) else {
                // Finished a component?
                if Some(lowlink[v1]) == indices[v1] {
                    let at = stack.iter().rposition(|v| *v == v1).expect("on the stack");
                    let component = stack.split_off(at);
                    components.push(component.iter().map(|v| vertices[*v].clone()).collect());
                }
                callstack.pop();
                if let Some((up, _)) = callstack.last() {
                    lowlink[*up] = lowlink[*up].min(lowlink[v1]);
                }
                continue;
            };
            *it += 1;
            match indices[v2] {
                // Recurse on v2
                None => start = Some(v2),
                Some(i) if stack.contains(&v2) => lowlink[v1] = lowlink[v1].min(i),
                Some(_) => {}
            }
        }
    }
    // Reverse topological sort order:
    components
}

/// `e.free_symbols & symbols`.
fn free_in(e: &Expr, symbols: &[Expr]) -> Vec<Expr> {
    let mut free = e.free_symbols();
    free.retain(|s| symbols.contains(s));
    free
}

/// `_solve_system(exprs, symbols, **flags)`: `(linear, solution)` where
/// `linear` is true if the system was linear, and `solution` has the
/// solutions for the symbols.
pub fn solve_system(exprs: &[Expr], symbols: &[Expr], mut flags: Flags) -> (bool, Vec<Sol>) {
    if exprs.is_empty() {
        return (false, vec![]);
    }

    if flags.split.take().unwrap_or(true) {
        // Split the system into connected components
        let exprsyms: Vec<Vec<Expr>> = exprs.iter().map(|e| free_in(e, symbols)).collect();
        // Equations are connected if they share a symbol
        let subexprs = connected_components(exprs, &exprsyms);
        if subexprs.len() > 1 {
            // Full solution is cartesian product of subsystems
            let mut sols = vec![Sol::new()];
            let mut linear = true;
            for subexpr in &subexprs {
                let free: Vec<Expr> = subexpr.iter().flat_map(|e| e.free_symbols()).collect();
                let mut subsyms = symbols.to_vec();
                subsyms.retain(|s| free.contains(s));
                flags.split = Some(false); // skip split step
                let (lin, subsol) = solve_system(subexpr, &subsyms, flags.clone());
                linear = linear && lin;
                sols = sols
                    .iter()
                    .flat_map(|first| {
                        subsol.iter().map(move |sd| {
                            let mut sol = first.clone();
                            for (k, v) in sd.iter() {
                                sol.insert(k.clone(), v.clone());
                            }
                            sol
                        })
                    })
                    .collect();
            }
            return (linear, sols);
        }
    }

    let mut polys_: Vec<Poly> = Vec::new();
    let mut dens = Vec::new();
    let mut failed = Vec::new();
    let mut result: Vec<Sol> = Vec::new();
    let mut linear = true;
    let manual = flags.manual.unwrap_or(false);
    let check = flags.check.unwrap_or(true);
    let checkdens = check;

    for g in exprs {
        for d in simple_dens(g, symbols) {
            add_unique(&mut dens, d);
        }
        let (i, d) = invert(g, symbols, false);
        if symbols.contains(&d) && linear {
            linear = solve_linear(g, None, Some(std::slice::from_ref(&d)), &[]).0 == d;
        }
        let g = (d - i).as_numer_denom().0;
        if manual {
            failed.push(g);
            continue;
        }
        let args = PolyArgs {
            extension: Some(true),
            ..PolyArgs::default()
        };
        match Poly::as_poly(&g, symbols, args) {
            Some(poly) => polys_.push(poly),
            None => failed.push(g),
        }
    }

    if !polys_.is_empty() {
        if polys_.iter().all(|p| p.is_linear()) {
            let m = symbols.len();
            let mut matrix = vec![vec![s::zero(); m + 1]; polys_.len()];
            for (row, poly) in matrix.iter_mut().zip(&polys_) {
                for (monom, coeff) in poly.terms() {
                    match monom.iter().position(|e| *e == 1) {
                        Some(j) if j > m => {
                            raise(rsympy_core::ErrorKind::IndexError, "Index out of range")
                        }
                        Some(j) => row[j] = coeff,
                        None => row[m] = -&coeff,
                    }
                }
            }

            // returns a dictionary ({symbols: values}) or None
            let sol = if flags.particular.take().unwrap_or(false) {
                minsolve_linear_system(&matrix, symbols, flags.quick.unwrap_or(false))
            } else {
                solve_linear_system(&matrix, symbols)
            };
            result.extend(sol.filter(|sol| !sol.is_empty()));
            // linear doesn't change
        } else {
            linear = false;
            if symbols.len() > polys_.len() {
                let free: Vec<Expr> = polys_.iter().flat_map(|p| p.free_symbols()).collect();
                let mut free = unique(free);
                free.retain(|s| symbols.contains(s));
                let free = ordered(free);
                let mut got_s: Vec<Expr> = Vec::new();
                for syms in combinations(free.len(), free.len().min(polys_.len())) {
                    let syms: Vec<Expr> = syms.iter().map(|i| free[*i].clone()).collect();
                    // returns [], None or list of tuples
                    let res = catch_kind(NotImplementedError, || {
                        polys::solve_poly_system(&polys_, &syms)
                    });
                    for r in unique_tuples(res.flatten().unwrap_or_default()) {
                        // (skip it if) sol depends on previously
                        // solved symbols: discard it
                        if !r.iter().any(|r1| intersects(&r1.free_symbols(), &got_s)) {
                            for s in &syms {
                                add_unique(&mut got_s, s.clone());
                            }
                            result.push(syms.iter().cloned().zip(r).collect());
                        }
                    }
                }
                if got_s.is_empty() {
                    failed.extend(polys_.iter().map(|g| g.as_expr()));
                }
            } else {
                match catch_kind(NotImplementedError, || {
                    polys::solve_poly_system(&polys_, symbols)
                }) {
                    Some(res) => {
                        result = unique_tuples(res.unwrap_or_default())
                            .into_iter()
                            .map(|r| symbols.iter().cloned().zip(r).collect())
                            .collect();
                    }
                    None => failed.extend(polys_.iter().map(|g| g.as_expr())),
                }
            }
        }
    }

    // convert None or [] to [{}]
    if result.is_empty() {
        result.push(Sol::new());
    }

    let default_simplify = !failed.is_empty();
    if !failed.is_empty() {
        linear = false;
        result = solve_failed(failed, symbols, result, check, &flags);
    }

    if result.is_empty() {
        return (false, vec![]);
    }

    // rely on linear/polynomial system solvers to simplify
    // XXX the following tests show that the expressions
    // returned are not the same as they would be if simplify
    // were applied to this:
    //   sympy/solvers/ode/tests/test_systems/test__classify_linear_system
    //   sympy/solvers/tests/test_solvers/test_issue_4886
    // so the docs should be updated to reflect that or else
    // the following should be `bool(failed) or not linear`
    if flags.simplify.unwrap_or(default_simplify) {
        for r in result.iter_mut() {
            for (_, v) in r.iter_mut() {
                *v = need::simplify(v);
            }
        }
        flags.simplify = Some(false); // don't need to do so in checksol now
    }

    if checkdens {
        result.retain_mut(|r| {
            !dens
                .iter()
                .any(|d| checksol_dict(d, r, &flags) == Some(true))
        });
    }

    if check && !linear {
        result.retain_mut(|r| {
            !exprs
                .iter()
                .any(|e| checksol_dict(e, r, &flags) == Some(false))
        });
    }

    result.retain(|r| !r.is_empty());
    (linear, result)
}

/// `set(items)` of tuples.
fn unique_tuples(items: Vec<Vec<Expr>>) -> Vec<Vec<Expr>> {
    let mut out: Vec<Vec<Expr>> = Vec::new();
    for t in items {
        if !out.contains(&t) {
            out.push(t);
        }
    }
    out
}

/// `itertools.combinations(range(n), k)`.
fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut c: Vec<usize> = (0..k).collect();
    if k > n {
        return out;
    }
    loop {
        out.push(c.clone());
        let Some(i) = (0..k).rev().find(|i| c[*i] != i + n - k) else {
            return out;
        };
        c[i] += 1;
        for j in i + 1..k {
            c[j] = c[j - 1] + 1;
        }
    }
}

/// The part of `_solve_system` for the equations that are no polynomials (or
/// that `solve_poly_system` could not solve). For each failed equation, see
/// if we can solve for one of the remaining symbols from that equation. If
/// so, we update the solution set and continue with the next failed
/// equation, repeating until we are done or we get an equation that can't
/// be solved.
fn solve_failed(
    failed: Vec<Expr>,
    legal: &[Expr],
    mut result: Vec<Sol>,
    check: bool,
    flags: &Flags,
) -> Vec<Sol> {
    // sort so equation with the fewest potential symbols is first
    let count = |e: &Expr| SortKey::Int(free_in(e, legal).len() as i64);
    let u = dummy(None, &[]); // used in solution checking
    for eq in ordered_with(failed, &[&count], true) {
        let mut newresult: Vec<Sol> = Vec::new();
        let mut bad_results = Vec::new();
        let mut hit = false;
        let mut independent = false;
        for r in &result {
            let mut got_s: Vec<Expr> = Vec::new();
            // update eq with everything that is known so far
            let eq2 = subs_dict(&eq, r);
            // if check is True then we see if it satisfies this
            // equation, otherwise we just accept it
            if check && !r.is_empty() {
                let minimal = Flags {
                    minimal: Some(true),
                    ..Flags::default()
                };
                if let Some(b) = checksol(&u, &u, &eq2, &minimal) {
                    // this solution is sufficient to know whether
                    // it is valid or not so we either accept or
                    // reject it, then continue
                    if b {
                        newresult.push(r.clone());
                    } else {
                        bad_results.push(r.clone());
                    }
                    continue;
                }
            }
            // search for a symbol amongst those available that
            // can be solved for
            let ok_syms = ok_syms(&eq2, legal);
            if ok_syms.is_empty() {
                // skip as it's independent of desired symbols
                // (SymPy breaks here, so what `newresult` got is not used)
                independent = true;
                break;
            }
            for s in &ok_syms {
                let one = || vsolve(&eq2, s, flags);
                let Some(soln) = catch_kind(NotImplementedError, one) else {
                    continue;
                };
                // put each solution in r and append the now-expanded
                // result in the new result list; use copy since the
                // solution for s is being added in-place
                for sol in soln {
                    if intersects(&sol.free_symbols(), &got_s) {
                        // sol depends on previously solved symbols: discard it
                        continue;
                    }
                    let mut rnew: Sol = r
                        .iter()
                        .map(|(k, v)| (k.clone(), v.subs(s, &sol)))
                        .collect();
                    // and add this new solution
                    rnew.insert(s.clone(), sol);
                    // check that it is independent of previous solutions
                    let superset = newresult.iter().any(|i| {
                        // (when) this is a superset of a known solution that
                        // is smaller, updated with what is known
                        i.len() < rnew.len()
                            && i.iter()
                                .all(|(k, v)| rnew.get(k) == Some(&v.xreplace(&rnew)))
                    });
                    if !superset {
                        newresult.push(rnew); // keep it
                    }
                }
                hit = true;
                add_unique(&mut got_s, s.clone());
            }
            if !hit {
                no_method(format!("could not solve {eq2}"));
            }
        }
        if !independent {
            result = newresult;
            for b in bad_results {
                if let Some(i) = result.iter().position(|r| same_solution(r, &b)) {
                    result.remove(i);
                }
            }
        }
    }
    result
}

/// `_ok_syms(e, sort=True)`: solve first for symbols that have lower degree
/// in the equation. Ideally we want to solve firstly for symbols that appear
/// linearly with rational coefficients e.g. if `e = x*y + z` then we should
/// solve for `z` first.
fn ok_syms(e: &Expr, legal: &[Expr]) -> Vec<Expr> {
    let rv = free_in(e, legal);
    if rv.len() < 2 {
        return rv; // (the keys do not matter)
    }
    let key = |sym: &Expr| {
        // S.Infinity for all three if there is no Poly
        let complexity = match Poly::as_poly(e, std::slice::from_ref(sym), PolyArgs::default()) {
            None => [i64::MAX; 3],
            Some(ep) => {
                let coeff_syms = ep.lc().free_symbols();
                let common = coeff_syms.iter().filter(|s| rv.contains(s)).count();
                [
                    ep.degree(None).unwrap_or(i64::MIN),
                    common as i64,
                    coeff_syms.len() as i64,
                ]
            }
        };
        (complexity, default_sort_key(sym, None))
    };
    let mut keyed: Vec<_> = rv.iter().map(|sym| (key(sym), sym.clone())).collect();
    py_sort_by(&mut keyed, |(a, _), (b, _)| {
        a.0 < b.0 || a.0 == b.0 && key_lt(&a.1, &b.1)
    });
    keyed.into_iter().map(|(_, sym)| sym).collect()
}

/// `solve_linear(lhs, rhs, symbols, exclude)`: `(0, 1)`, `(0, 0)`,
/// `(symbol, solution)` or `(n, d)`, as SymPy's docstring explains. None for
/// `rhs` is 0, and for `symbols` all of them.
pub fn solve_linear(
    lhs: &Expr,
    rhs: Option<&Expr>,
    symbols: Option<&[Expr]>,
    exclude: &[Expr],
) -> (Expr, Expr) {
    let eq = if lhs.is_cls(C::Equality) {
        if let Some(rhs) = rhs.filter(|r| r.truthy()) {
            raise(
                ValueError,
                format!("\nIf lhs is an Equality, rhs must be 0 but was {rhs}"),
            );
        }
        lhs.arg(0) - lhs.arg(1)
    } else {
        lhs - rhs.unwrap_or(&s::zero())
    };
    let (n, d) = eq.as_numer_denom();
    if !n.truthy() {
        return (s::zero(), s::one());
    }

    let mut free = n.free_symbols();
    if let Some(symbols) = symbols.filter(|s| !s.is_empty()) {
        let bad: Vec<&Expr> = symbols.iter().filter(|s| !s.is_Symbol()).collect();
        if !bad.is_empty() {
            let list = |v: &mut dyn Iterator<Item = &Expr>| {
                let items: Vec<String> = v.map(|e| e.to_string()).collect();
                format!("[{}]", items.join(", "))
            };
            let what = match bad.as_slice() {
                [one] => one.to_string(),
                many => list(&mut many.iter().copied()),
            };
            let eg = match symbols {
                [one] => format!("solve({eq}, {one})"),
                many => format!("solve({eq}, *{})", list(&mut many.iter())),
            };
            raise(
                ValueError,
                format!(
                    "\nsolve_linear only handles symbols, not {what}. To isolate\n\
                     non-symbols use solve, e.g. >>> {eg} <<<."
                ),
            );
        }
        free.retain(|s| symbols.contains(s));
    }
    let mut symbols = free;
    symbols.retain(|s| !exclude.contains(s));
    if symbols.is_empty() {
        return (s::zero(), s::one());
    }

    // derivatives are easy to do but tricky to analyze to see if they
    // are going to disallow a linear solution, so for simplicity we
    // just evaluate the ones that have the symbols of interest
    let derivs = atoms(&n, &[Pattern::Class(C::Derivative)]);

    let mut dens = None;
    let mut all_zero = true;
    let mut keyed: Vec<_> = symbols
        .iter()
        .map(|s| (default_sort_key(s, None), s))
        .collect();
    py_sort_by(&mut keyed, |a, b| key_lt(&a.0, &b.0)); // canonical order
    for (_, xi) in keyed {
        if derivs.is_empty() && has_higher_power(&n, xi) {
            // its derivative by xi has xi in it
            all_zero = false;
            continue;
        }
        // if there are derivatives in this var, calculate them now
        let done: Sol = derivs
            .iter()
            .filter(|der| der.free_symbols().contains(xi))
            .map(|der| (der.clone(), der.doit(&Hints::default())))
            .collect();
        let newn = subs_dict(&n, &done);
        let dnewn_dxi = newn.diff(xi);
        // dnewn_dxi can be nonzero if it survives differentation by any
        // of its free symbols
        let free = dnewn_dxi.free_symbols();
        if dnewn_dxi.truthy()
            && (free.is_empty()
                || free.iter().any(|s| dnewn_dxi.diff(s).truthy())
                || free.len() == symbols.len() && free.iter().all(|s| symbols.contains(s)))
        {
            all_zero = false;
            if dnewn_dxi.is_cls(C::NaN) {
                break;
            }
            if !free.contains(xi) {
                let vi = s::negative_one() / &dnewn_dxi * newn.subs(xi, &s::zero());
                let dens = dens.get_or_insert_with(|| simple_dens(&eq, &symbols));
                let minimal = Flags {
                    minimal: Some(true),
                    ..Flags::default()
                };
                if !dens
                    .iter()
                    .any(|di| checksol(di, xi, &vi, &minimal) == Some(true))
                {
                    // simplify any trivial integral
                    let irep: Sol = atoms(&vi, &[Pattern::Class(C::Integral)])
                        .into_iter()
                        .filter(|i| i.arg(0).is_number())
                        .map(|i| (i.clone(), i.doit(&Hints::default())))
                        .collect();
                    // do a slight bit of simplification
                    let vi = super::subs_list(&vi, irep.into_iter().collect());
                    return (xi.clone(), expand_mul(&vi, true));
                }
            }
        }
    }
    if all_zero {
        return (s::zero(), s::one());
    }
    if n.is_Symbol() {
        // no solution for this symbol was found
        return (s::zero(), s::zero());
    }
    (n, d)
}

/// `minsolve_linear_system(system, *symbols, quick=quick)`: a particular
/// solution with as many zeros as there can be.
pub fn minsolve_linear_system(system: &Rows, symbols: &[Expr], quick: bool) -> Option<Sol> {
    let zero = |v: &Expr| v.is_cls(C::Zero);
    // Check if there are any non-zero solutions at all
    let s0 = solve_linear_system(system, symbols)?;
    if s0.values().all(zero) {
        return Some(s0);
    }
    if quick {
        // We just solve the system and try to heuristically find a nice
        // solution.
        let mut s = s0; // (solved again, in SymPy)
        fn update(determined: &mut Sol, solution: &mut Sol) {
            let mut delete = Vec::new();
            for (k, v) in solution.iter_mut() {
                *v = subs_dict(v, determined);
                if v.free_symbols().is_empty() {
                    delete.push(k.clone());
                    determined.insert(k.clone(), v.clone());
                }
            }
            for k in delete {
                solution.remove(&k);
            }
        }
        let mut determined = Sol::new();
        update(&mut determined, &mut s);
        while !s.is_empty() {
            // NOTE sort by default_sort_key to get deterministic result
            let key = |x: &Expr| (x.free_symbols().len(), default_sort_key(x, None));
            let mut best: Option<((usize, SortKey), &Expr)> = None;
            for v in s.values() {
                let new = key(v);
                if best.as_ref().is_none_or(|(old, _)| {
                    old.0 < new.0 || old.0 == new.0 && key_lt(&old.1, &new.1)
                }) {
                    best = Some((new, v));
                }
            }
            let k = best.expect("s is not empty").1.clone();
            let kfree = k.free_symbols();
            let n = kfree.len();
            let x = ordered(kfree).pop().expect("the others were removed");
            let mut value = s::zero();
            if n == 1 {
                let unchecked = Flags {
                    check: Some(false),
                    ..Flags::default()
                };
                let Some(val) = vsolve(&k, &x, &unchecked).into_iter().next() else {
                    raise(
                        rsympy_core::ErrorKind::IndexError,
                        "list index out of range",
                    )
                };
                value = if !val.truthy() && !s.values().any(|v| v.subs(&x, &val).truthy()) {
                    s::one()
                } else {
                    val
                };
            }
            determined.insert(x, value);
            update(&mut determined, &mut s);
        }
        return Some(determined);
    }
    // We try to select n variables which we want to be non-zero.
    // All others will be assumed zero. We try to solve the modified system.
    // If there is a non-trivial solution, just set the free variables to
    // one. If we do this for increasing n, trying all combinations of
    // variables, we will find an optimal solution.
    // We speed up slightly by starting at one less than the number of
    // variables the quick method manages.
    let mut bestsol = minsolve_linear_system(system, symbols, true)?;
    let n0 = bestsol.values().filter(|x| !zero(x)).count();
    for n in (2..n0).rev() {
        let mut thissol = None;
        for nonzeros in combinations(symbols.len(), n) {
            let subm: Vec<Vec<Expr>> = system
                .iter()
                .map(|row| {
                    let mut new: Vec<Expr> = nonzeros.iter().map(|i| row[*i].clone()).collect();
                    new.extend(row.last().cloned());
                    new
                })
                .collect();
            let chosen: Vec<Expr> = nonzeros.iter().map(|i| symbols[*i].clone()).collect();
            let Some(mut s) = solve_linear_system(&subm, &chosen) else {
                continue;
            };
            if s.values().all(zero) {
                continue;
            }
            let ones: Vec<(Expr, Expr)> = chosen.iter().map(|v| (v.clone(), s::one())).collect();
            for (_, v) in s.iter_mut() {
                *v = super::subs_list(v, ones.clone());
            }
            for sym in symbols {
                s.setdefault_with(sym.clone(), || {
                    if chosen.contains(sym) {
                        s::one()
                    } else {
                        s::zero()
                    }
                });
            }
            thissol = Some(s);
            break;
        }
        match thissol {
            None => break,
            Some(s) => bestsol = s,
        }
    }
    Some(bestsol)
}

/// `solve_linear_system(system, *symbols)` for an augmented matrix: None if
/// there is no solution. Arbitrary parameters are left out.
pub fn solve_linear_system(system: &Rows, symbols: &[Expr]) -> Option<Sol> {
    if system.iter().any(|row| row.len() != symbols.len() + 1) {
        raise(AssertionError, "");
    }
    // This is just a wrapper for solve_lin_sys
    let eqs: Vec<Expr> = system
        .iter()
        .map(|row| {
            let factors = symbols.iter().cloned().chain([s::negative_one()]);
            add::add(row.iter().zip(factors).map(|(a, b)| a * b).collect())
        })
        .collect();
    let sol = polys::solve_lin_sys_exprs(&eqs, symbols)?;
    Some(sol.into_iter().filter(|(sym, val)| sym != val).collect())
}

/// `solve_undetermined_coeffs(equ, coeffs, *syms, **flags)`: the values of
/// `coeffs` with which `equ` is 0 for all values of the other symbols. None
/// if a generator contained a coefficient symbol.
pub fn solve_undetermined_coeffs(
    equ: &Expr,
    coeffs: &[Expr],
    syms: Option<&[Expr]>,
    flags: Flags,
) -> Option<Solution> {
    if coeffs.is_empty() || !coeffs.iter().all(|i| i.is_Symbol()) {
        raise(ValueError, "must provide symbols for coeffs");
    }

    let eq = if equ.is_cls(C::Equality) {
        equ.arg(0) - equ.arg(1)
    } else {
        equ.clone()
    };

    let ceq = need::cancel(&eq);
    no_boolean(&ceq, "as_numer_denom");
    let xeq = mexpand(&ceq.as_numer_denom().0, true);

    let coeffs = free_in(&xeq, coeffs);
    if coeffs.is_empty() {
        // solve(0, x) -> []
        return Some(if flags.set.unwrap_or(false) {
            Solution::Set(vec![], vec![])
        } else {
            Solution::List(vec![])
        });
    }

    let (xeq, syms) = match syms.filter(|s| !s.is_empty()) {
        None => {
            // e.g. A*exp(x) + B - (exp(x) + y) separated into parts that
            // don't/do depend on coeffs gives
            // -(exp(x) + y), A*exp(x) + B
            // then see what symbols are common to both
            // {x} = {x, A, B} - {x, y}
            let (ind, dep) = xeq.as_independent(&patterns(&coeffs), Some(true));
            let dfree = dep.free_symbols();
            let ifree = ind.free_symbols();
            let mut syms = dfree.clone();
            syms.retain(|s| ifree.contains(s));
            if syms.is_empty() {
                // but if the system looks like (a + b)*x + b - c
                // then {} = {a, b, x} - c
                // so calculate {x} = {a, b, x} - {a, b}
                syms = dfree;
                syms.retain(|s| !coeffs.contains(s));
            }
            if syms.is_empty() {
                syms.push(dummy(None, &[]));
            }
            (xeq, syms)
        }
        Some(syms) => {
            let (mut e, s, _) = recast_to_symbols(&[xeq], syms);
            (e.remove(0), s)
        }
    };

    // find the functional forms in which symbols appear
    let mut gens: Vec<Expr> = xeq
        .as_coefficients_dict(&patterns(&syms))
        .keys()
        .cloned()
        .collect();
    gens.retain(|g| !g.is_cls(C::One));
    if gens.iter().any(|g| has_xfree(g, &coeffs)) {
        return None; // a generator contained a coefficient symbol
    }

    // make sure we are working with symbols for generators
    let (e, gens, _) = recast_to_symbols(&[xeq], &gens);

    // collect coefficients in front of generators
    let system: Vec<Expr> = collect_dict(&e[0], &gens, false)
        .values()
        .cloned()
        .collect();

    // get a solution
    let settings = flags.dict.unwrap_or(false) || flags.set.unwrap_or(false);
    // (coeffs is a set)
    let soln = solve(Eqs::Many(system), Syms::Set(coeffs), flags);

    // unpack unless told otherwise if length is 1
    if settings {
        return Some(soln);
    }
    Some(match soln {
        Solution::List(mut v) if v.len() == 1 => Solution::Expr(v.remove(0)),
        Solution::Dicts(mut v) if v.len() == 1 => Solution::Dict(v.remove(0)),
        Solution::Tuples(mut v) if v.len() == 1 => Solution::Tuple(v.remove(0)),
        soln => soln,
    })
}

/// `solve_linear_system_LU(matrix, syms)` for an augmented matrix.
pub fn solve_linear_system_lu(matrix: &Rows, syms: &[Expr]) -> Sol {
    let n = matrix.len();
    if matrix.iter().any(|row| row.len() != n + 1) {
        raise(ValueError, "Rows should be equal to columns - 1");
    }
    let a: Vec<Vec<Expr>> = matrix.iter().map(|row| row[..n].to_vec()).collect();
    let b: Vec<Expr> = matrix.iter().map(|row| row[n].clone()).collect();
    let soln = polys::matrix_lusolve(&a, &b);
    if syms.len() < soln.len() {
        raise(
            rsympy_core::ErrorKind::IndexError,
            "list index out of range",
        );
    }
    syms.iter().cloned().zip(soln).collect()
}

/// `generate_bell(n)`: the permutations of `range(n)`, each a swap of two
/// neighbors in the one before.
fn generate_bell(n: usize) -> Vec<Vec<usize>> {
    match n {
        0 => raise(ValueError, "n must be a positive integer"),
        1 => return vec![vec![0]],
        2 => return vec![vec![0, 1], vec![1, 0]],
        3 => {
            return vec![
                vec![0, 1, 2],
                vec![0, 2, 1],
                vec![2, 0, 1],
                vec![2, 1, 0],
                vec![1, 2, 0],
                vec![1, 0, 2],
            ];
        }
        _ => {}
    }
    let m = n - 1;
    let mut out = Vec::new();
    let mut op = vec![-1isize; n];
    op[0] = 0;
    let mut l: Vec<usize> = (0..n).collect();
    loop {
        out.push(l.clone());
        // find biggest element with op
        let Some(i) = (0..n).filter(|i| op[*i] != 0).max_by_key(|i| l[*i]) else {
            return out; // there are no ops left
        };
        // swap it with neighbor in the indicated direction
        let j = i.wrapping_add_signed(op[i]);
        l.swap(i, j);
        op.swap(i, j);
        // if it landed at the end or if the neighbor in the same
        // direction is bigger then turn off op
        if j == 0 || j == m || l[j.wrapping_add_signed(op[j])] > l[j] {
            op[j] = 0;
        }
        // any element bigger to the left gets +1 op
        for i in 0..j {
            if l[i] > l[j] {
                op[i] = 1;
            }
        }
        // any element bigger to the right gets -1 op
        for i in j + 1..n {
            if l[i] > l[j] {
                op[i] = -1;
            }
        }
    }
}

/// `det_perm(M)`: the determinant by using permutations to select factors.
pub fn det_perm(m: &Rows) -> Expr {
    let mut args = Vec::new();
    let mut positive = true;
    for perm in generate_bell(m.len()) {
        let fac = perm.iter().zip(m).map(|(j, row)| row[*j].clone());
        let term = mul::mul(fac.collect());
        args.push(if positive { term } else { -&term });
        positive = !positive;
    }
    add::add(args)
}

/// `M.minor_submatrix(i, j)`.
fn minor_submatrix(m: &Rows, i: usize, j: usize) -> Vec<Vec<Expr>> {
    let mut out = m.to_vec();
    out.remove(i);
    for row in out.iter_mut() {
        row.remove(j);
    }
    out
}

/// `det_minor(M)`: the determinant computed from minors without introducing
/// new nesting in products.
pub fn det_minor(m: &Rows) -> Expr {
    if m.len() == 2 {
        return &m[0][0] * &m[1][1] - &m[1][0] * &m[0][1];
    }
    let mut sum = s::zero();
    for i in 0..m.len() {
        let a = &m[0][i];
        if a.truthy() {
            let minor = det_minor(&minor_submatrix(m, 0, i));
            let terms = minor.add_args().iter().map(|d| a * d).collect();
            let term = add::add(terms);
            sum = sum + if i % 2 == 0 { term } else { term * -1 };
        }
    }
    sum
}

/// `det_quick(M, method)`: the determinant, assuming that either there are
/// lots of zeros or the matrix is small.
pub fn det_quick(m: &Rows, method: Option<&str>) -> Expr {
    let symbolic = |i: &Expr| rsympy_core::basic::has(i, &[Pattern::Tag(Tag::Symbol)]);
    let mut elements = m.iter().flatten();
    if elements.clone().any(symbolic) {
        if m.len() < 8 && elements.all(symbolic) {
            return det_perm(m);
        }
        return det_minor(m);
    }
    polys::matrix_det(m, method)
}

/// `inv_quick(M)`: the inverse, assuming that either there are lots of
/// zeros or the matrix is small.
pub fn inv_quick(m: &Rows) -> Vec<Vec<Expr>> {
    let mut elements = m.iter().flatten();
    if elements.clone().all(|i| i.is_Number()) {
        return polys::matrix_inv(m);
    }
    let det = if elements.any(|i| i.is_Number()) {
        det_minor
    } else {
        det_perm
    };
    let n = m.len();
    let d = det(m);
    if d.is_cls(C::Zero) {
        raise(NonInvertibleMatrixError, "Matrix det == 0; not invertible");
    }
    // ret[j, i] = s*di/d
    let element = |j: usize, i: usize| {
        let di = det(&minor_submatrix(m, i, j));
        let di = if (i + j).is_multiple_of(2) {
            di
        } else {
            di * -1
        };
        di / &d
    };
    (0..n)
        .map(|j| (0..n).map(|i| element(j, i)).collect())
        .collect()
}

/// Whether `n` is a sum of monomials with rational coefficients, one of
/// which has `x**2` or a higher power.
fn has_higher_power(n: &Expr, x: &Expr) -> bool {
    /// The exponent of `x` in a monomial.
    fn degree(term: &Expr, x: &Expr) -> Option<i64> {
        match term.cls() {
            C::Symbol | C::Dummy if term.is_commutative() == Some(true) => {
                Some(i64::from(term == x))
            }
            C::Pow => {
                let (base, exp) = (term.arg(0), term.arg(1));
                if !base.is_Symbol() || base.is_commutative() != Some(true) || !exp.is_Integer() {
                    return None;
                }
                let exp = exp.p().as_i64().filter(|e| (2..1000).contains(e))?;
                Some(if base == x { exp } else { 0 })
            }
            C::Mul => term
                .args()
                .iter()
                .try_fold(0, |sum, a| Some(sum.max(degree(a, x)?))),
            _ => (term.is_Rational() && term.truthy()).then_some(0),
        }
    }
    if !n.is_cls(C::Add) {
        return false;
    }
    let mut higher = None;
    for term in n.args() {
        match degree(term, x) {
            None => return false,
            Some(d) if d > 1 && higher.is_none() => higher = Some(term.as_coeff_Mul(false).1),
            _ => {}
        }
    }
    // (an unevaluated sum may have a monomial twice)
    higher.is_some_and(|m| {
        let same = |t: &&Expr| t.as_coeff_Mul(false).1 == m;
        n.args().iter().filter(same).count() == 1
    })
}
