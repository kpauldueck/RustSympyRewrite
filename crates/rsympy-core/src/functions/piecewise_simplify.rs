//! `piecewise_simplify` of `sympy/functions/elementary/piecewise.py`.

use crate::error::{ErrorKind, catch, reraise};
use crate::expr::Expr;
use crate::functions::piecewise::{expr_cond_pair, intervals, piecewise};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::{and, eq_py_bool};
use crate::numbers::s;
use crate::ops;
use crate::sets;
use crate::simplify::{SimplifyOptions, simplify_with};

/// `piecewise_simplify(expr, **kwargs)`.
pub fn piecewise_simplify(expr: &Expr, opts: &SimplifyOptions) -> Expr {
    let expr = piecewise_simplify_arguments(expr, opts);
    if !expr.is_cls(C::Piecewise) {
        return expr;
    }
    let args = simplify_equal_to_next_segment(simplify_eq_and(expr.args().to_vec()));
    piecewise(
        args.iter()
            .map(|ec| (ec.arg(0).clone(), ec.arg(1).clone()))
            .collect(),
    )
}

/// `piecewise_simplify_arguments(expr, **kwargs)`.
pub fn piecewise_simplify_arguments(expr: &Expr, opts: &SimplifyOptions) -> Expr {
    // simplify conditions
    let f1 = expr.arg(0).arg(1).free_symbols();
    let from_intervals = match f1.as_slice() {
        [x] if !expr.has_cls(C::Equality) => interval_arguments(expr, x),
        _ => None,
    };
    let args = from_intervals.unwrap_or_else(|| {
        let pair = |ec: &Expr| (ec.arg(0).clone(), simplify_with(ec.arg(1), opts));
        expr.args().iter().map(pair).collect()
    });

    // simplify expressions
    // Skip doit to avoid growth at every call for some integrals
    // and sums, see sympy/sympy#17165
    let segments = SimplifyOptions {
        doit: false,
        ..opts.clone()
    };
    piecewise(
        args.into_iter()
            .map(|(e, c)| (simplify_with(&e, &segments), c))
            .collect(),
    )
}

/// The part of `piecewise_simplify_arguments` for conditions in one symbol
/// `x`: each segment with the interval it applies in as its condition.
/// `None` when `expr._intervals(x)` is not ok.
fn interval_arguments(expr: &Expr, x: &Expr) -> Option<Vec<(Expr, Expr)>> {
    // this won't return intervals involving Eq
    // and it won't handle symbols treated as booleans
    let abe = intervals(expr, x, true)?;
    // True if c.subs(x, a) is True, else False
    let include = |c: &Expr, a: &Expr| match catch(|| eq_py_bool(&c.subs(x, a), true)) {
        Ok(b) => b,
        Err(e) if e.kind.is_subclass_of(ErrorKind::TypeError) => false,
        Err(e) => reraise(e),
    };
    let infinite = |e: &Expr| e.is_infinite() == Some(true);

    let mut args = Vec::new();
    let mut covered = s::empty_set();
    for (mut a, b, e, i) in abe {
        let c = expr.arg(i).arg(1);
        let mut incl_a = include(c, &a);
        let incl_b = include(c, &b);
        let iv = sets::interval_with(&a, &b, !incl_a, !incl_b);
        let cset = sets::complement(&iv, &covered);
        if !cset.truthy() {
            continue;
        }
        match catch(|| sets::inf(&cset)) {
            Ok(inf) => {
                a = inf;
                incl_a = include(c, &a);
            }
            // continue with the given `a`
            Err(e) if e.kind.is_subclass_of(ErrorKind::NotImplementedError) => {}
            Err(e) => reraise(e),
        }
        let a_in_covered = || sets::is_in(&a, &covered);
        let c = if incl_a && incl_b {
            if infinite(&a) && infinite(&b) {
                s::true_()
            } else if infinite(&b) {
                if a_in_covered() {
                    ops::gt(x, &a)
                } else {
                    ops::ge(x, &a)
                }
            } else if infinite(&a) {
                ops::le(x, &b)
            } else if a_in_covered() {
                and(vec![ops::lt(&a, x), ops::le(x, &b)])
            } else {
                and(vec![ops::le(&a, x), ops::le(x, &b)])
            }
        } else if incl_a {
            if infinite(&a) {
                ops::lt(x, &b)
            } else if a_in_covered() {
                and(vec![ops::lt(&a, x), ops::lt(x, &b)])
            } else {
                and(vec![ops::le(&a, x), ops::lt(x, &b)])
            }
        } else if incl_b {
            if infinite(&b) {
                ops::gt(x, &a)
            } else {
                and(vec![ops::lt(&a, x), ops::le(x, &b)])
            }
        } else if a_in_covered() {
            ops::lt(x, &b)
        } else {
            and(vec![ops::lt(&a, x), ops::lt(x, &b)])
        };
        covered = sets::union(vec![covered, iv]);
        if a.is_cls(C::NegativeInfinity) && incl_a {
            covered = sets::union(vec![covered, sets::finite_set(vec![a])]);
        }
        if b.is_cls(C::Infinity) && incl_b {
            covered = sets::union(vec![covered, sets::finite_set(vec![b])]);
        }
        args.push((e, c));
    }
    if sets::is_subset(&sets::reals(), &covered) != Some(true) {
        args.push((s::nan(), s::true_()));
    }
    Some(args)
}

/// The equalities in a condition, sorted, and the rest of it.
fn equalities(cond: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    let is_eq = |e: &Expr| e.is_cls(C::Equality);
    if cond.is_cls(C::And) {
        let (eqs, other) = cond.args().iter().cloned().partition(is_eq);
        (crate::compare::ordered(eqs), other)
    } else if is_eq(cond) {
        (vec![cond.clone()], vec![])
    } else {
        (vec![], vec![])
    }
}

/// `_blessed(e)`: whether the lhs of an equality behaves like a Symbol and
/// the rhs is a simple replacement for it.
fn blessed(e: &Expr) -> bool {
    let diff_wrt = crate::derivative::has_diff_wrt;
    let rhs = e.arg(1);
    diff_wrt(e.arg(0)) && (diff_wrt(rhs) || rhs.is_Rational() || rhs.is_a(Tag::NumberSymbol))
}

/// `_piecewise_simplify_equal_to_next_segment(args)`: a segment for an
/// equality whose expression is there the same as in the next segment gets
/// the next segment's expression.
fn simplify_equal_to_next_segment(mut args: Vec<Expr>) -> Vec<Expr> {
    let mut prevexpr: Option<Expr> = None;
    for i in (0..args.len()).rev() {
        let (expr, cond) = (args[i].arg(0).clone(), args[i].arg(1).clone());
        let Some(prev) = &prevexpr else {
            prevexpr = Some(expr);
            continue;
        };
        let (eqs, other) = equalities(&cond);
        let (mut prev, mut here) = (prev.clone(), expr.clone());
        if other.is_empty() {
            for e in &eqs {
                // allow 2 args to collapse into 1 for any e
                // otherwise limit simplification to only simple-arg
                // Eq instances
                if args.len() == 2 || blessed(e) {
                    prev = prev.subs(e.arg(0), e.arg(1));
                    here = here.subs(e.arg(0), e.arg(1));
                }
            }
        }
        // Did it evaluate to the same?
        if prev == here {
            // Set the expression for the Not equal section to the same
            // as the next. These will be merged when creating the new
            // Piecewise
            args[i] = expr_cond_pair(args[i + 1].arg(0), &cond);
        } else {
            // Update the expression that we compare against
            prevexpr = Some(expr);
        }
    }
    args
}

/// `_piecewise_simplify_eq_and(args)`: puts the value an equality in a
/// condition gives a symbol into the expression and the rest of the
/// condition.
fn simplify_eq_and(mut args: Vec<Expr>) -> Vec<Expr> {
    for ec in &mut args {
        let mut expr = ec.arg(0).clone();
        let (mut eqs, mut other) = equalities(ec.arg(1));
        if eqs.is_empty() {
            continue;
        }
        for j in 0..eqs.len() {
            let e = eqs[j].clone();
            // these blessed lhs objects behave like Symbols
            // and the rhs are simple replacements for the "symbols"
            if e.is_cls(C::Equality) && blessed(&e) {
                let put = |x: &Expr| x.subs(e.arg(0), e.arg(1));
                expr = put(&expr);
                eqs[j + 1..].iter_mut().for_each(|x| *x = put(x));
                other.iter_mut().for_each(|x| *x = put(x));
            }
        }
        eqs.extend(other);
        *ec = expr_cond_pair(&expr, &and(eqs));
    }
    args
}
