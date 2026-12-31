//! `sympy.solvers.diophantine.diophantine`.
//!
//! The files: [`value`] is Python's arithmetic on mixed `int` and `Expr`,
//! [`pell`] and [`sums`] the integer algorithms, [`solution_set`] and
//! [`equation`] the classes, [`transform`] the changes of variables, and
//! this one `diophantine` and the `diop_*` functions.

use rsympy_num::InOrder;
use std::rc::Rc;

use rsympy_core::add;
use rsympy_core::basic::{self, SubsArgs};
use rsympy_core::error::{ErrorKind, catch, catch_kind, not_ported, raise};
use rsympy_core::expand;
use rsympy_core::expr::Expr;
use rsympy_core::exprtools;
use rsympy_core::functions::Hints;
use rsympy_core::numbers::s;
use rsympy_core::parsing::eval::type_name;
use rsympy_core::parsing::ext::DefaultDict;
use rsympy_core::parsing::{Obj, call_global};
use rsympy_core::sets;
use rsympy_core::simplify;

use crate::need_dioph as need;

pub mod equation;
#[doc(hidden)]
pub mod pell;
mod route;
pub mod solution_set;
pub mod sums;
pub mod transform;
pub mod value;

pub(crate) use route::{read, route};

use equation::{Equation, Kind, classify};
use pell::integer_symbol;
use solution_set::is_sequence;
use value::{TupleSet, V, items, tuple, type_error};

/// `_mexpand(e)`
fn mexpand(e: &V) -> V {
    expand::mexpand(&e.s()).into()
}

/// `symbols(names, integer=True)`
fn integer_symbols(names: &str) -> Obj {
    let integer = vec![("integer".to_string(), Obj::Bool(true))];
    call_global("symbols", vec![Obj::str(names)], integer)
}

/// `e.expand(force=True)`
fn expand_force(e: &Expr) -> Expr {
    e.expand(true, &Hints::flags(&[("force", true)]))
}

/// The total degree of a product of powers of commutative symbols (`1` has
/// degree 0); None for anything else.
fn monomial_degree(e: &Expr) -> Option<i64> {
    let symbol = |b: &Expr| b.is_Symbol() && b.is_commutative() == Some(true);
    if e.is_Mul() {
        return e.args().iter().map(monomial_degree).sum();
    }
    if e.is_Pow() {
        let n = e.arg(1).as_int()?.as_i64()?;
        return (symbol(e.arg(0)) && n > 0).then_some(n);
    }
    if symbol(e) {
        return Some(1);
    }
    (e.is_Rational() && s::one() == *e).then_some(0)
}

/// `Poly(eq).total_degree()` for an expanded `eq`. When the terms are
/// Numbers times distinct products of powers of symbols, which the keys of
/// `coeff` show, this needs no polys.
fn total_degree(eq: &Expr, coeff: &DefaultDict) -> i64 {
    let degrees: Option<Vec<i64>> = coeff
        .0
        .borrow()
        .iter()
        .map(|(k, _)| monomial_degree(k.as_expr()?))
        .collect();
    match degrees {
        Some(d) => d.into_iter().max().expect("a term"),
        None => need::poly_total_degree(eq),
    }
}

/// `Poly(eq).as_expr()`, and whether one of the generators is a number.
/// For a polynomial in its symbols with rational coefficients that is the
/// expanded `eq` itself.
fn poly_as_expr(eq: &Expr) -> (Expr, bool) {
    let e = eq.expand(true, &Hints::default());
    let coeffs = e.as_coefficients_dict(&[]);
    if coeffs
        .iter()
        .all(|(k, c)| c.is_Rational() && monomial_degree(k).is_some())
    {
        return (e, false);
    }
    let (gens, e) = need::poly_as_expr(eq);
    (e, gens.iter().any(|g| g.is_number()))
}

/// `factor_list(eq)`
fn factor_list(eq: &Expr) -> (Expr, Vec<Expr>) {
    let (c, factors) = need::factor_list(eq, &[]);
    (c, factors.into_iter().map(|(b, _)| b).collect())
}

/// `list(solveset_real(eq, x).intersect(S.Integers))`
fn integer_roots(eq: &Expr, x: &Expr) -> Vec<Expr> {
    let real = need::solveset_real(eq, x);
    sets::iter::list(&sets::intersection(vec![real, sets::integers()]))
}

/// `eq.subs(zip(old, new))`
fn subs_zip(eq: &Expr, old: &[V], new: &[V]) -> Expr {
    let pairs = old.iter().zip(new).map(|(o, n)| (o.s(), n.s())).collect();
    basic::subs(eq, SubsArgs::Sequence(pairs), false)
}

/// `check_assumptions(val, **symb.assumptions0) is False`
fn contradicts(val: &V, symb: &Expr) -> bool {
    let val = val.s();
    let facts = symb.symbol_data().expect("a Symbol").assumptions0;
    // (every fact is looked at until one is wrong)
    facts
        .items(false)
        .into_iter()
        .any(|(fact, v)| matches!(val.is(fact), Some(e) if Some(e) != v))
}

/// `diophantine(eq, param, syms, permute)`, a `set` of tuples.
pub fn diophantine(eq: &Expr, param: &V, syms: Option<&Obj>, permute: bool) -> TupleSet {
    let mut eq = eq.clone();
    if eq.class_name() == "Equality" {
        eq = rsympy_core::ops::sub(eq.arg(0), eq.arg(1));
    }
    enum Step {
        Done(TupleSet),
        Go(Expr, Vec<V>),
    }
    let start = catch_kind(ErrorKind::AssertionError, || {
        let assert = |ok: bool| {
            if !ok {
                raise(ErrorKind::AssertionError, "");
            }
        };
        let mut var = expand_force(&eq).free_symbols();
        rsympy_core::compare::sorted_default(&mut var);
        let var: Vec<V> = var.into_iter().map(V::from).collect();
        if let Some(syms) = syms.filter(|s| s.truthy()) {
            if !is_sequence(syms) {
                type_error("syms should be given as a sequence, e.g. a list");
            }
            let mut syms = items(syms);
            syms.retain(|i| var.iter().any(|v| v.equals(i)));
            let same = syms.len() == var.len() && syms.iter().zip(&var).all(|(a, b)| a.equals(b));
            if !same {
                let index: Vec<Option<usize>> = var
                    .iter()
                    .map(|v| syms.iter().rposition(|i| i.equals(v)))
                    .collect();
                let sols = diophantine(&eq, param, None, permute);
                let pick = |t: &Obj| {
                    let t = items(t);
                    let picked: Vec<V> = index
                        .iter()
                        .map(|i| match i {
                            Some(i) => t[*i].clone(),
                            None => raise(ErrorKind::KeyError, "a symbol that is not in syms"),
                        })
                        .collect();
                    tuple(&picked)
                };
                return Step::Done(sols.iter().map(pick).collect());
            }
        }
        let (n, d) = eq.as_numer_denom();
        if n.is_number() {
            return Step::Done(TupleSet::default());
        }
        if !d.is_number() {
            let t = &pell::default_t();
            let dsol = diophantine(&d, t, None, false);
            let good = diophantine(&n, t, None, false);
            let keep = |s: &&Obj| {
                !dsol.contains(s) && mexpand(&subs_zip(&d, &var, &items(s)).into()).truthy()
            };
            let mut good: TupleSet = good.iter().filter(keep).cloned().collect();
            // (set.__sub__ has ways of its own to fill the new table)
            good.ordered = false;
            return Step::Done(good);
        }
        let mut eq = exprtools::factor_terms(&n, false, false, false, true);
        assert(!eq.is_number());
        let deps: Vec<basic::Pattern> = var.iter().map(|v| basic::Pattern::Expr(v.s())).collect();
        eq = eq.as_independent(&deps, Some(false)).1;
        let (e, number) = poly_as_expr(&eq);
        assert(!number);
        assert(e.is_polynomial(&[]) == Some(true));
        Step::Go(e, var)
    });
    let (eq, var) = match start {
        Some(Step::Done(s)) => return s,
        Some(Step::Go(eq, var)) => (eq, var),
        None => type_error("Equation should be a polynomial with Rational coefficients."),
    };

    let mut permuting = Permute::No;
    let known = catch(|| {
        // if we know that factoring should not be attempted, skip the
        // factoring step
        let c = classify(&eq);
        if permute {
            permuting = permutation_of(&c);
        }
        if c.kind != Kind::GeneralSumOfSquares {
            raise(ErrorKind::TypeError, "");
        }
    });
    let terms = match known {
        Ok(()) => vec![eq.clone()],
        Err(e)
            if matches!(
                e.kind,
                ErrorKind::TypeError | ErrorKind::NotImplementedError
            ) =>
        {
            let (c, factors) = factor_list(&eq);
            if c.is_Rational() && c != s::one() {
                let eq = rsympy_core::ops::div(&eq, &c);
                return diophantine(&eq, param, syms, permute);
            }
            factors
        }
        Err(e) => raise(e.kind, e.message),
    };

    let mut sols = TupleSet::default();
    for base in terms {
        let c = classify(&base);
        let var_t = c.vars();
        let base = simplify::signsimp(&base, Some(false)).as_coeff_Mul(false).1;
        let solution = diop_solve(&base, param);
        match c.kind {
            Kind::Linear
            | Kind::HomogeneousTernaryQuadratic
            | Kind::HomogeneousTernaryQuadraticNormal
            | Kind::GeneralPythagorean => {
                sols.add(merge_solution(&var, &var_t, &items(&solution)));
            }
            Kind::BinaryQuadratic
            | Kind::GeneralSumOfSquares
            | Kind::GeneralSumOfEvenPowers
            | Kind::Univariate => {
                for sol in set_items(&solution) {
                    sols.add(merge_solution(&var, &var_t, &items(&sol)));
                }
            }
            _ => raise(
                ErrorKind::NotImplementedError,
                format!("unhandled type: {}", c.kind.name()),
            ),
        }
    }

    // sols.discard(())
    let nonempty = |o: &&Obj| !matches!(o, Obj::Tuple(t) if t.is_empty());
    let null: Vec<V> = var.iter().map(|_| V::from(0)).collect();
    // if there is no solution, return trivial solution
    if sols.iter().filter(nonempty).count() == 0
        && subs_zip(&eq, &var, &null).is_zero() == Some(true)
        && !null.iter().zip(&var).any(|(v, s)| contradicts(v, &s.s()))
    {
        sols.add(tuple(&null));
    }

    let mut final_soln = TupleSet::default();
    for sol in sols.iter().filter(nonempty) {
        let v = items(sol);
        if !v.iter().all(V::int_valued) {
            final_soln.add(sol.clone());
            continue;
        }
        match permuting {
            Permute::No => final_soln.add(sol.clone()),
            Permute::Signs => permute_signs(&v)
                .iter()
                .for_each(|t| final_soln.add(tuple(t))),
            Permute::FewSigns => {
                let product = &v[1] * &v[0];
                for t in permute_signs(&v) {
                    if (&t[0] * &t[1]).equals(&product) {
                        final_soln.add(tuple(&t));
                    }
                }
            }
            Permute::SignsAndValues => {
                for t in signed_permutations(&v) {
                    final_soln.add(tuple(&t));
                }
            }
        }
    }
    if permuting != Permute::No {
        // (SymPy adds them from a set in between)
        final_soln.ordered = false;
    }
    final_soln
}

/// How `diophantine(permute=True)` makes more solutions of each one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Permute {
    No,
    /// `do_permute_signs`
    Signs,
    /// `permute_few_signs`
    FewSigns,
    /// `do_permute_signs_var`
    SignsAndValues,
}

fn permutation_of(c: &Equation) -> Permute {
    let v = c.vars();
    match c.kind {
        Kind::GeneralSumOfSquares | Kind::GeneralSumOfEvenPowers => Permute::SignsAndValues,
        Kind::HomogeneousTernaryQuadratic
        | Kind::HomogeneousTernaryQuadraticNormal
        | Kind::BinaryQuadratic
            if v.len() == 2 || v.len() == 3 =>
        {
            // c is dict(coeff): a missing key counts as 0 and is not added
            let has = |k: &V| {
                let c = c.coeff.0.borrow();
                c.iter()
                    .any(|(k2, v)| V(k2.clone()).equals(k) && v.truthy())
            };
            let pairs = (0..v.len()).flat_map(|i| (i + 1..v.len()).map(move |j| (i, j)));
            let xy_coeff = pairs.fold(true, |all, (i, j)| all && has(&(&v[i] * &v[j])));
            let x_coeff = v.iter().all(has);
            if !xy_coeff && !x_coeff {
                Permute::Signs
            } else if !x_coeff {
                Permute::FewSigns
            } else {
                Permute::No
            }
        }
        _ => Permute::No,
    }
}

/// `permute_signs(t)` (`sympy.utilities.iterables`)
pub fn permute_signs(t: &[V]) -> Vec<Vec<V>> {
    let zero = |i: &V| i.equals(0);
    let n = t.iter().filter(|i| !zero(i)).count();
    // product((1, -1), ...), whose last sign goes to the first number
    (0..1u64 << n)
        .map(|bits| {
            let mut at = 0;
            t.iter()
                .map(|i| {
                    if !i.truthy() {
                        return i.clone();
                    }
                    let minus = bits >> at & 1 == 1;
                    at += 1;
                    i * if minus { -1 } else { 1 }
                })
                .collect()
        })
        .collect()
}

/// `multiset_permutations(m)` (`sympy.utilities.iterables`) for numbers.
fn multiset_permutations(m: &[V]) -> Vec<Vec<V>> {
    let mut m = m.to_vec();
    if m.iter().any(|i| i.int().is_none()) {
        not_ported("multiset_permutations of other objects than integers");
    }
    m.in_order_by(|a, b| a.int().cmp(&b.int()));
    let mut groups: Vec<(V, usize)> = vec![];
    for i in m {
        match groups.last_mut() {
            Some((k, n)) if k.equals(&i) => *n += 1,
            _ => groups.push((i, 1)),
        }
    }
    fn go(groups: &mut [(V, usize)], left: usize, item: &mut Vec<V>, out: &mut Vec<Vec<V>>) {
        if left == 0 {
            out.push(item.clone());
            return;
        }
        for i in 0..groups.len() {
            if groups[i].1 == 0 {
                continue;
            }
            groups[i].1 -= 1;
            item.push(groups[i].0.clone());
            go(groups, left - 1, item, out);
            item.pop();
            groups[i].1 += 1;
        }
    }
    let size = groups.iter().map(|g| g.1).sum();
    let mut out = vec![];
    go(&mut groups, size, &mut vec![], &mut out);
    out
}

/// `signed_permutations(t)` (`sympy.utilities.iterables`)
pub fn signed_permutations(t: &[V]) -> Vec<Vec<V>> {
    multiset_permutations(t)
        .iter()
        .flat_map(|j| permute_signs(j))
        .collect()
}

/// `merge_solution(var, var_t, solution)`, a tuple.
pub fn merge_solution(var: &[V], var_t: &[V], solution: &[V]) -> Obj {
    if solution.iter().any(V::is_none) {
        return Obj::tuple(vec![]);
    }
    let mut solution = solution.iter();
    let mut n = 0;
    let mut sol = vec![];
    for v in var {
        if var_t.iter().any(|t| t.equals(v)) {
            match solution.next() {
                Some(x) => sol.push(x.clone()),
                None => not_ported("merge_solution: StopIteration"),
            }
        } else {
            n += 1;
            sol.push(integer_symbol(&format!("n{n}")));
        }
    }
    // (the `assumptions0` of what is no symbol is empty)
    let differs = |(v, s): (&V, &V)| s.s().symbol_data().is_some() && contradicts(v, &s.s());
    if sol.iter().zip(var).any(differs) {
        return Obj::tuple(vec![]);
    }
    tuple(&sol)
}

/// The items of a `set`.
fn set_items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Set(v) => v.to_vec(),
        _ => type_error("object is not iterable"),
    }
}

/// `diop_solve(eq, param)`: a `Tuple`, a `tuple` or a `set`.
pub fn diop_solve(eq: &Expr, param: &V) -> Obj {
    let c = classify(eq);
    let infinity = V::from(s::infinity());
    match c.kind {
        Kind::Linear => diop_linear(eq, param),
        Kind::BinaryQuadratic => diop_quadratic(eq, param),
        Kind::HomogeneousTernaryQuadratic => transform::diop_ternary_quadratic(eq, true),
        Kind::HomogeneousTernaryQuadraticNormal => {
            transform::diop_ternary_quadratic_normal(eq, true)
        }
        Kind::GeneralPythagorean => diop_general_pythagorean(eq, param),
        Kind::Univariate => diop_univariate(eq),
        Kind::GeneralSumOfSquares => diop_general_sum_of_squares(eq, &infinity),
        Kind::GeneralSumOfEvenPowers => diop_general_sum_of_even_powers(eq, &infinity),
        k => raise(
            ErrorKind::NotImplementedError,
            format!("No solver has been written for {}.", k.name()),
        ),
    }
}

/// `str(param)`
fn param_name(param: &V) -> String {
    match &param.0 {
        Obj::Expr(e) if e.is_Symbol() => e.symbol_data().expect("a Symbol").name.to_string(),
        Obj::Str(s) => s.to_string(),
        _ => not_ported("a parameter that is no symbol"),
    }
}

/// `diop_linear(eq, param)`
pub fn diop_linear(eq: &Expr, param: &V) -> Obj {
    let c = classify(eq);
    if c.kind != Kind::Linear {
        return Obj::None;
    }
    let parameters = (!param.is_none())
        .then(|| integer_symbols(&format!("{}_0:{}", param_name(param), c.dimension)));
    let mut result = c.fresh().solve(parameters, None);
    if param.is_none() {
        let zeros = vec![V::from(0); result.parameters.len()];
        result = Rc::new(result.call(&zeros));
    }
    match result.solutions().first() {
        Some(t) => t.clone(),
        None => Obj::tuple(vec![Obj::None; result.parameters.len()]),
    }
}

/// `diop_univariate(eq)`
pub fn diop_univariate(eq: &Expr) -> Obj {
    let c = classify(eq);
    if c.kind != Kind::Univariate {
        return Obj::None;
    }
    let roots = integer_roots(eq, &c.vars()[0].s());
    let sols: TupleSet = roots
        .iter()
        .map(|i| tuple(&[V::from(V::from(i).to_int())]))
        .collect();
    sols.obj()
}

/// `diop_quadratic(eq, param)`
pub fn diop_quadratic(eq: &Expr, param: &V) -> Obj {
    let c = classify(eq);
    if c.kind != Kind::BinaryQuadratic {
        return Obj::None;
    }
    let parameters =
        (!param.is_none()).then(|| Obj::list(vec![param.0.clone(), integer_symbol("u").0]));
    let result = c.fresh().solve(parameters, None);
    let copy = result.set.borrow().copied();
    copy.obj()
}

/// `diop_general_pythagorean(eq, param)`
pub fn diop_general_pythagorean(eq: &Expr, param: &V) -> Obj {
    let c = classify(eq);
    if c.kind != Kind::GeneralPythagorean {
        return Obj::None;
    }
    let params = (!param.is_none())
        .then(|| integer_symbols(&format!("{}1:{}", param_name(param), c.dimension)));
    let result = c.fresh().solve(params, None);
    result.solutions().remove(0)
}

fn with_limit(eq: &Expr, kind: Kind, limit: &V) -> Obj {
    let c = classify(eq);
    if c.kind != kind {
        return Obj::None;
    }
    let result = c.fresh().solve(None, Some(limit.clone()));
    let copy = result.set.borrow().copied();
    copy.obj()
}

/// `diop_general_sum_of_squares(eq, limit)`
pub fn diop_general_sum_of_squares(eq: &Expr, limit: &V) -> Obj {
    with_limit(eq, Kind::GeneralSumOfSquares, limit)
}

/// `diop_general_sum_of_even_powers(eq, limit)`
pub fn diop_general_sum_of_even_powers(eq: &Expr, limit: &V) -> Obj {
    with_limit(eq, Kind::GeneralSumOfEvenPowers, limit)
}

/// `is_solution_quad(var, coeff, u, v)`
pub fn is_solution_quad(var: &[V], coeff: &DefaultDict, u: &V, v: &V) -> bool {
    let reps = var.iter().map(V::s).zip([u.s(), v.s()]).collect();
    let terms = coeff.0.borrow();
    let terms = terms.iter().map(|(i, j)| {
        let Some(i) = i.as_expr() else {
            let ty = type_name(i);
            let message = format!("'{ty}' object has no attribute 'xreplace'");
            raise(ErrorKind::AttributeError, message);
        };
        let i = i.xreplace(&reps);
        (V(j.clone()) * V::from(i)).s()
    });
    mexpand(&add::add(terms.collect()).into()).equals(0)
}
