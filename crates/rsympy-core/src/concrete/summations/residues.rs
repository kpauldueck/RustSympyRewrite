//! `eval_sum_residue`: infinite sums of rational functions with residues.

use rsympy_num::Rational;

use crate::error::raise;
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::py::PyDict;
use crate::symbol::dummy;

use super::super::{hooks, limit3};

type Poly = Vec<Rational>;

fn as_expr(p: &Poly, i: &Expr) -> Expr {
    let c: Vec<Expr> = p.iter().map(Expr::from_rational).collect();
    hooks::poly_expr(&c, i)
}

fn is_even_function(numer: &Poly, denom: &Poly) -> bool {
    let all = |p: &Poly, parity: usize| {
        p.iter()
            .enumerate()
            .all(|(n, c)| n % 2 == parity || c.is_zero())
    };
    all(numer, 0) && all(denom, 0) || all(numer, 1) && all(denom, 1)
}

/// `f` as a quotient of polynomials.
fn match_rational(f: &Expr, i: &Expr) -> Option<(Poly, Poly)> {
    let (numer, denom) = f.as_numer_denom();
    // (parallel_poly_from_expr fails when one of the two is no polynomial)
    for e in [&numer, &denom] {
        if matches!(hooks::poly(e, i), hooks::InPoly::Error) {
            return None;
        }
    }
    Some((
        hooks::as_rational_poly(&numer, i)?,
        hooks::as_rational_poly(&denom, i)?,
    ))
}

/// The integer roots and the others; `None` when it is not known of one
/// whether it is an integer.
fn get_poles(denom: &Poly) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let (mut int_roots, mut nonint_roots) = (Vec::new(), Vec::new());
    for r in hooks::all_roots_of_sqf_part(denom) {
        match r.is_integer()? {
            true => int_roots.push(r),
            false => nonint_roots.push(r),
        }
    }
    Some((int_roots, nonint_roots))
}

/// `Poly.shift(a)`: `p(x + a)`.
fn shift_poly(p: &Poly, a: &Rational) -> Poly {
    let mut out = p.clone();
    for k in 0..p.len() {
        for j in (k..p.len().saturating_sub(1)).rev() {
            out[j] = &out[j] + &(a * &out[j + 1]);
        }
    }
    out
}

/// `sum(items)`.
fn total(items: impl Iterator<Item = Expr>) -> Expr {
    items.fold(s::zero(), |a, b| a + b)
}

/// `eval_sum_residue(f, (i, a, b))`: compute the infinite summation with
/// residues.
pub fn eval_sum_residue(f: &Expr, i_a_b: &Expr) -> Option<Expr> {
    let (i, a, b) = (i_a_b.arg(0), i_a_b.arg(1), i_a_b.arg(2));

    // If lower limit > upper limit: Karr Summation Convention
    if let Some((a, b)) = super::swapped(a, b) {
        return eval_sum_residue(f, &limit3(i, &a, &b));
    }

    // We don't know how to deal with symbolic constants in summand
    if f.free_symbols().iter().any(|v| v != i) {
        return None;
    }

    let known = |e: &Expr| e.is_Integer() || matches!(e.cls(), C::Infinity | C::NegativeInfinity);
    if !known(a) || !known(b) {
        return None;
    }

    // Quick exit heuristic for the sums which doesn't have infinite range
    let (from, to) = (a.is_cls(C::NegativeInfinity), b.is_cls(C::Infinity));
    if !from && !to {
        return None;
    }

    let (mut numer, mut denom, alternating) = match match_rational(f, i) {
        Some((n, d)) => (n, d, false),
        None => {
            let (n, d) = match_rational(&(f / s::negative_one().pow(i)), i)?;
            (n, d, true)
        }
    };

    if denom.len() < numer.len() + 2 && !numer.is_empty() {
        return None;
    }

    // Need a dummy symbol with no assumptions set for get_residue_factor
    let z = dummy(Some("z"), &[]);
    let get_residue_factor = |numer: &Poly, denom: &Poly| {
        let ratio = (as_expr(numer, i) / as_expr(denom, i)).subs(i, &z);
        let head = if alternating { C::Csc } else { C::Cot };
        ratio * call(head, vec![s::pi() * &z])
    };
    let residues = |factor: &Expr, roots: &[Expr]| {
        total(roots.iter().map(|root| hooks::residue(factor, &z, root)))
    };

    if from && to {
        let (int_roots, nonint_roots) = get_poles(&denom)?;
        if !int_roots.is_empty() {
            return None;
        }
        let factor = get_residue_factor(&numer, &denom);
        return Some(-s::pi() * residues(&factor, &nonint_roots));
    }

    if !(a.is_finite() == Some(true) && to) {
        return None;
    }

    if !is_even_function(&numer, &denom) {
        // Try shifting summation and check if the summand can be made
        // and even function from the origin.
        // Sum(f(n), (n, a, b)) => Sum(f(n + s), (n, a - s, b - s))
        let n = denom.len() as i64 - 1;
        let lead = denom.last().expect("a nonzero denominator");
        let next = if n > 0 {
            denom[n as usize - 1].clone()
        } else {
            raise(
                crate::error::ErrorKind::ValueError,
                "a constant denominator",
            )
        };
        let shift = (-&next)
            .div(lead)
            .and_then(|v| v.div(&Rational::from(n)))
            .expect("nonzero");

        if !shift.is_integer() || shift.is_zero() {
            return None;
        }

        numer = shift_poly(&numer, &shift);
        denom = shift_poly(&denom, &shift);
        if !is_even_function(&numer, &denom) {
            return None;
        }

        let shift = Expr::from_rational(&shift);
        let (n, d) = (as_expr(&numer, i), as_expr(&denom, i));
        let f = if alternating {
            s::negative_one().pow(i) * (s::negative_one().pow(&shift) * n / d)
        } else {
            n / d
        };
        return eval_sum_residue(&f, &limit3(i, &(a - &shift), &(b - &shift)));
    }

    let (int_roots, nonint_roots) = get_poles(&denom)?;
    let start = a.as_int().expect("finite").as_i64()?;
    let ints: Vec<i64> = int_roots
        .iter()
        .map(|r| {
            r.as_int()
                .and_then(|r| r.as_i64())
                .unwrap_or_else(|| crate::error::not_ported("eval_sum_residue: this root"))
        })
        .collect();
    let bounds = ints.iter().max().zip(ints.iter().min());
    if let Some((max, min)) = bounds {
        // Integer valued poles must be next to each other
        // and also symmetric from origin (Because the function is even)
        if ints.len() as i64 != max - min + 1 {
            return None;
        }
        // Check whether the summation indices contain poles
        if start <= *max {
            return None;
        }
    }

    let factor = get_residue_factor(&numer, &denom);
    let roots: Vec<Expr> = ints
        .iter()
        .map(|&r| Expr::integer(r))
        .chain(nonint_roots)
        .collect();
    let full_sum = -s::pi() * residues(&factor, &roots);
    let at = |i0: i64| {
        let mut rule = PyDict::new();
        rule.insert(i.clone(), Expr::integer(i0));
        f.xreplace(&rule)
    };

    let Some((max, _)) = bounds else {
        // Compute Sum(f, (i, 0, oo)) by adding a extraneous evaluation
        // at the origin.
        let half_sum = (full_sum + at(0)) / 2;
        // Add and subtract extraneous evaluations
        let extraneous_neg = total((start..0).map(at));
        let extraneous_pos = total((0..start).map(at));
        return Some(half_sum + extraneous_neg - extraneous_pos);
    };

    // Compute Sum(f, (i, min(poles) + 1, oo))
    let half_sum = full_sum / 2;
    // Subtract extraneous evaluations
    Some(half_sum - total((max + 1..start).map(at)))
}
