//! `sympy/concrete/delta.py`: sums and products containing the Kronecker
//! Delta function. `solve` is only as far as the equations are linear in
//! their symbols, with integer coefficients.

use rsympy_num::Int;

use crate::add::add;
use crate::basic::Pattern;
use crate::compare::sorted_default;
use crate::concrete::{self, Limit};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::{call, piecewise};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::univariate::symbolic_coeffs;

/// A limit `(k, a, b)`.
#[derive(Clone)]
pub struct Range {
    pub k: Expr,
    pub a: Expr,
    pub b: Expr,
    /// Whether `a` and `b` are Python ints and not SymPy objects.
    pub python: bool,
}

impl Range {
    pub fn new(k: &Expr, a: &Expr, b: &Expr) -> Range {
        Range {
            k: k.clone(),
            a: a.clone(),
            b: b.clone(),
            python: false,
        }
    }

    fn with(&self, a: &Expr, b: &Expr) -> Range {
        Range {
            python: self.python,
            ..Range::new(&self.k, a, b)
        }
    }

    /// `((limit[2] - limit[1]) < 0) == True`.
    fn is_empty(&self) -> bool {
        ops::lt(&ops::sub(&self.b, &self.a), &s::zero()).is_cls(C::BooleanTrue)
    }

    pub fn limit(&self) -> Limit {
        let items = [&self.k, &self.a, &self.b].map(|e| Some(e.clone()));
        Limit::Seq(items.to_vec())
    }
}

/// `f.has(KroneckerDelta)`.
pub fn has_delta(f: &Expr) -> bool {
    crate::basic::has(f, &[Pattern::Class(C::KroneckerDelta)])
}

fn difference(delta: &Expr) -> Expr {
    ops::sub(delta.arg(0), delta.arg(1))
}

/// `_is_simple_delta(delta, index)`: True if `delta` is a KroneckerDelta
/// and is nonzero for a single value of the index.
pub fn is_simple_delta(delta: &Expr, index: &Expr) -> bool {
    delta.is_cls(C::KroneckerDelta)
        && crate::basic::has(delta, &[Pattern::Expr(index.clone())])
        && symbolic_coeffs(&difference(delta), index).is_some_and(|c| c.len() == 2)
}

/// `_has_simple_delta(expr, index)`: True if `expr` is an expression that
/// contains a KroneckerDelta that is simple in the index.
pub fn has_simple_delta(e: &Expr, index: &Expr) -> bool {
    has_delta(e)
        && (is_simple_delta(e, index)
            || ((e.is_Add() || e.is_Mul()) && e.args().iter().any(|a| has_simple_delta(a, index))))
}

/// `_expand_delta(expr, index)`: expand the first Add containing a simple
/// KroneckerDelta.
pub fn expand_delta(e: &Expr, index: &Expr) -> Expr {
    if !e.is_Mul() {
        return e.clone();
    }
    let mut found = false;
    let mut terms = vec![s::one()];
    for h in e.args() {
        if !found && h.is_Add() && has_simple_delta(h, index) {
            found = true;
            let first = terms[0].clone();
            terms = h.args().iter().map(|t| ops::mul(&first, t)).collect();
        } else {
            terms = terms.iter().map(|t| ops::mul(t, h)).collect();
        }
    }
    add(terms)
}

/// `_extract_delta(expr, index)`: a simple KroneckerDelta of the
/// expression, and the Mul of the remaining terms.
pub fn extract_delta(e: &Expr, index: &Expr) -> (Option<Expr>, Expr) {
    if !has_simple_delta(e, index) {
        return (None, e.clone());
    }
    if e.is_cls(C::KroneckerDelta) {
        return (Some(e.clone()), s::one());
    }
    if !e.is_Mul() {
        crate::error::raise(crate::error::ErrorKind::ValueError, "Incorrect expr");
    }
    let mut args = e.args().to_vec();
    let delta = args.iter().position(|a| is_simple_delta(a, index));
    let delta = delta.map(|i| args.remove(i));
    (delta, mul(args))
}

/// The coefficients of a linear expression in some symbols, and the
/// constant.
struct Linear {
    coeffs: Vec<Int>,
    constant: Int,
}

/// `e` as a linear expression with integer coefficients.
fn linear(e: &Expr, symbols: &[Expr]) -> Linear {
    let mut out = Linear {
        coeffs: vec![Int::ZERO; symbols.len()],
        constant: Int::ZERO,
    };
    for t in e.add_args() {
        let (c, x) = t.as_coeff_Mul(false);
        if c.is_Integer() && x.is_cls(C::One) {
            out.constant = &out.constant + &c.p();
            continue;
        }
        let at = symbols.iter().position(|y| *y == x);
        let Some(at) = at.filter(|_| c.is_Integer()) else {
            not_ported("solve of an equation that is not linear with integer coefficients");
        };
        out.coeffs[at] = &out.coeffs[at] + &c.p();
    }
    out
}

/// A solution must fit what the symbol assumes.
fn check_assumptions(x: &Expr, value: &Expr) {
    for (fact, known) in x.assumptions_kb().items(false) {
        if known.is_some() && value.is(fact).is_some_and(|v| Some(v) != known) {
            not_ported("solve: a solution that contradicts the assumptions");
        }
    }
}

/// `solve(eqs, dict=True)` for linear equations: the solution, or `None`
/// if there is none.
fn solve(eqs: &[Expr], only: Option<&Expr>) -> Option<Vec<(Expr, Expr)>> {
    let mut symbols: Vec<Expr> = Vec::new();
    for e in eqs {
        for x in e.free_symbols() {
            if !symbols.contains(&x) {
                symbols.push(x);
            }
        }
    }
    sorted_default(&mut symbols);
    if let Some(x) = only {
        // (the other symbols are parameters, at the end)
        symbols.retain(|y| y != x);
        symbols.insert(0, x.clone());
    }
    let mut rows: Vec<Linear> = eqs.iter().map(|e| linear(e, &symbols)).collect();
    // the reduced row echelon form
    let mut pivots: Vec<usize> = Vec::new();
    for column in 0..symbols.len() {
        let done = pivots.len();
        if only.is_some() && column > 0 {
            break;
        }
        let Some(i) = (done..rows.len()).find(|i| !rows[*i].coeffs[column].is_zero()) else {
            continue;
        };
        rows.swap(done, i);
        let one = rows[done].coeffs[column].clone();
        if one.abs() != Int::ONE {
            not_ported("solve: a solution with fractions");
        }
        let row = &mut rows[done];
        row.constant = &row.constant * &one;
        row.coeffs.iter_mut().for_each(|c| *c = &*c * &one);
        for i in 0..rows.len() {
            let k = rows[i].coeffs[column].clone();
            if i == done || k.is_zero() {
                continue;
            }
            let (pc, pk) = (rows[done].coeffs.clone(), rows[done].constant.clone());
            let row = &mut rows[i];
            row.constant = &row.constant - &(&pk * &k);
            for (c, p) in row.coeffs.iter_mut().zip(&pc) {
                *c = &*c - &(p * &k);
            }
        }
        pivots.push(column);
    }
    let rest = &rows[pivots.len()..];
    if rest.iter().any(|r| !r.constant.is_zero()) {
        return None;
    }
    let solution = |(row, column): (&Linear, &usize)| {
        let terms = row.coeffs.iter().zip(&symbols).enumerate();
        let mut v: Vec<Expr> = terms
            .filter(|(i, _)| i != column)
            .map(|(_, (c, x))| ops::mul(&Expr::integer(-c), x))
            .collect();
        v.push(Expr::integer(-&row.constant));
        let (x, v) = (symbols[*column].clone(), add(v));
        check_assumptions(&x, &v);
        (x, v)
    };
    Some(rows.iter().zip(&pivots).map(solution).collect())
}

fn delta(a: &Expr, b: &Expr) -> Expr {
    call(C::KroneckerDelta, vec![a.clone(), b.clone()])
}

/// `_remove_multiple_delta(expr)`: evaluate products of KroneckerDelta's.
pub fn remove_multiple_delta(e: &Expr) -> Expr {
    if e.is_Add() {
        return add(e.args().iter().map(remove_multiple_delta).collect());
    }
    if !e.is_Mul() {
        return e.clone();
    }
    let args = e.args().iter().cloned();
    let (deltas, mut rest): (Vec<Expr>, Vec<Expr>) =
        args.partition(|a| a.is_cls(C::KroneckerDelta));
    if deltas.is_empty() {
        return e.clone();
    }
    let eqs: Vec<Expr> = deltas.iter().map(difference).collect();
    let Some(solution) = solve(&eqs, None) else {
        return s::zero();
    };
    rest.extend(solution.iter().map(|(k, v)| delta(k, v)));
    let new = mul(rest);
    if new != *e {
        return remove_multiple_delta(&new);
    }
    e.clone()
}

/// `_simplify_delta(expr)`: rewrite a KroneckerDelta's indices in its
/// simplest form.
pub fn simplify_delta(e: &Expr) -> Expr {
    if e.is_cls(C::KroneckerDelta)
        && let Some(v) = solve(&[difference(e)], None)
    {
        return mul(v.iter().map(|(k, v)| delta(k, v)).collect());
    }
    e.clone()
}

/// `factor(expr)`, for an expression without anything to factor.
fn factor(e: &Expr) -> Expr {
    if e.is_Atom() || e.is_cls(C::KroneckerDelta) {
        return e.clone();
    }
    not_ported("deltaproduct: factor (needs polys)")
}

/// `deltaproduct(f, limit)`: handle products containing a KroneckerDelta.
pub fn deltaproduct(f: &Expr, limit: &Range) -> Expr {
    if limit.is_empty() {
        return s::one();
    }
    if !has_delta(f) {
        return product(f, limit);
    }
    let k = &limit.k;
    let one = s::one();
    if f.is_Add() {
        // Identify the term in the Add that has a simple KroneckerDelta
        let mut terms = f.args().to_vec();
        sorted_default(&mut terms);
        let Some(i) = terms.iter().position(|a| has_simple_delta(a, k)) else {
            not_ported("deltaproduct: a sum without a simple delta");
        };
        let delta = terms.remove(i);
        let new = add(terms);
        let part = |a: &Expr, b: &Expr| deltaproduct(&new, &limit.with(a, b));
        let around = |i: &Expr| {
            let below = part(&limit.a, &ops::sub(i, &one));
            let above = part(&ops::add(i, &one), &limit.b);
            ops::mul(&ops::mul(&below, &delta.subs(k, i)), &above)
        };
        let whole = deltaproduct(&new, limit);
        let result = if limit.python {
            let bound = |e: &Expr| e.p().as_i64().expect("a small range");
            let terms = (bound(&limit.a)..=bound(&limit.b)).map(|i| around(&Expr::integer(i)));
            let sum = terms.fold(s::zero(), |a, b| ops::add(&a, &b));
            ops::add(&whole, &sum)
        } else {
            let integer = [(crate::facts::Fact::Integer, true)];
            let i = crate::symbol::dummy(Some("kprime"), &integer);
            let range = Range::new(&i, &limit.a, &limit.b);
            let sum = deltasummation(&around(&i), &range, has_simple_delta(&new, k));
            ops::add(&whole, &sum)
        };
        return remove_multiple_delta(&result);
    }
    if extract_delta(f, k).0.is_none() {
        let g = expand_delta(f, k);
        if *f != g {
            return factor(&deltaproduct(&g, limit));
        }
        return product(f, limit);
    }
    let ends = ops::mul(&f.subs(k, &limit.a), &delta(&limit.b, &limit.a));
    let empty = delta(&limit.b, &ops::sub(&limit.a, &one));
    ops::add(
        &remove_multiple_delta(&ends),
        &ops::mul(&one, &simplify_delta(&empty)),
    )
}

/// `product(f, limit)`.
fn product(f: &Expr, limit: &Range) -> Expr {
    crate::concrete_doit::product(f, &[limit.limit()])
}

/// `summation(f, limit)`.
fn summation(f: &Expr, limit: &Range) -> Expr {
    crate::concrete_doit::summation(f, &[limit.limit()])
}

/// `deltasummation(f, limit, no_piecewise)`: handle summations containing
/// a KroneckerDelta.
pub fn deltasummation(f: &Expr, limit: &Range, no_piecewise: bool) -> Expr {
    if limit.is_empty() {
        return s::zero();
    }
    if !has_delta(f) {
        return summation(f, limit);
    }
    let x = &limit.k;
    let g = expand_delta(f, x);
    if g.is_Add() {
        let parts = g.args().iter();
        let sum = add(parts
            .map(|h| deltasummation(h, limit, no_piecewise))
            .collect());
        return piecewise::piecewise_fold(&sum, Some(true));
    }
    // try to extract a simple KroneckerDelta term
    let (delta, e) = extract_delta(&g, x);
    let Some(delta) = delta else {
        return summation(f, limit);
    };
    let mut no_piecewise = no_piecewise;
    if let Some(range) = delta.args().get(2) {
        let zero = s::zero();
        let below = ops::le(&ops::sub(&limit.a, range.arg(0)), &zero);
        let above = ops::ge(&ops::sub(&limit.b, range.arg(1)), &zero);
        no_piecewise |= below.is_cls(C::BooleanTrue) && above.is_cls(C::BooleanTrue);
    }
    let Some(solution) = solve(&[difference(&delta)], Some(x)) else {
        return s::zero();
    };
    let value = &solution[0].1;
    let result = e.subs(x, value);
    if no_piecewise {
        return result;
    }
    let interval = crate::sets::interval_with(&limit.a, &limit.b, false, false);
    let inside = crate::sets::as_relational(&interval, std::slice::from_ref(value));
    piecewise::piecewise(vec![(result, inside), (s::zero(), s::true_())])
}

/// `Sum(f, limit)`.
pub fn sum(f: &Expr, limit: &Range) -> Expr {
    concrete::sum(f, &[limit.limit()])
}
