//! `piecewise_simplify` of `sympy.functions.elementary.piecewise`.

use rsympy_core::basic::{Pattern, has};
use rsympy_core::compare::ordered;
use rsympy_core::derivative::diff_wrt;
use rsympy_core::error::{ErrorKind, catch_kind, raise};
use rsympy_core::functions::piecewise::{intervals, piecewise};
use rsympy_core::logic::boolalg::and;
use rsympy_core::numbers::s;
use rsympy_core::{ClassId as C, Expr, ops, sets};

use super::simplify::{RATIO, simplify, simplify_opts};

type Pairs = Vec<(Expr, Expr)>;

/// `a in covered`
fn is_in(a: &Expr, covered: &Expr) -> bool {
    match sets::contains(covered, a) {
        c if c.is_cls(C::BooleanTrue) => true,
        c if c.is_cls(C::BooleanFalse) => false,
        _ => raise(
            ErrorKind::TypeError,
            format!("did not evaluate to a bool: {a} in {covered}"),
        ),
    }
}

/// The new arguments of a Piecewise of one symbol, from its intervals.
fn from_intervals(expr: &Expr, x: &Expr) -> Option<Pairs> {
    // this won't return intervals involving Eq
    // and it won't handle symbols treated as
    // booleans
    let abe = intervals(expr, x, true)?;
    // True if c.subs(x, a) is True, else False
    let include = |c: &Expr, a: &Expr| {
        catch_kind(ErrorKind::TypeError, || c.subs(x, a).is_cls(C::BooleanTrue)) == Some(true)
    };
    let infinite = |a: &Expr| a.is_infinite() == Some(true);
    let mut args = vec![];
    let mut covered = s::empty_set();
    for (mut a, b, e, i) in abe {
        let mut c = expr.arg(i).arg(1).clone();
        let mut incl_a = include(&c, &a);
        let incl_b = include(&c, &b);
        let iv = sets::interval_with(&a, &b, !incl_a, !incl_b);
        let cset = sets::complement(&iv, &covered);
        if cset.is_cls(C::EmptySet) {
            continue;
        }
        // (else continue with the given `a`)
        if let Some(inf) = catch_kind(ErrorKind::NotImplementedError, || sets::inf(&cset)) {
            a = inf;
            incl_a = include(&c, &a);
        }
        let above = || ops::lt(&a, x);
        let from = || ops::le(&a, x);
        let below = || ops::lt(x, &b);
        let to = || ops::le(x, &b);
        c = if incl_a && incl_b {
            if infinite(&a) && infinite(&b) {
                s::true_()
            } else if infinite(&b) {
                if is_in(&a, &covered) {
                    ops::gt(x, &a)
                } else {
                    ops::ge(x, &a)
                }
            } else if infinite(&a) {
                to()
            } else if is_in(&a, &covered) {
                and(vec![above(), to()])
            } else {
                and(vec![from(), to()])
            }
        } else if incl_a {
            if infinite(&a) {
                below()
            } else if is_in(&a, &covered) {
                and(vec![above(), below()])
            } else {
                and(vec![from(), below()])
            }
        } else if incl_b {
            if infinite(&b) {
                ops::gt(x, &a)
            } else {
                and(vec![above(), to()])
            }
        } else if is_in(&a, &covered) {
            below()
        } else {
            and(vec![above(), below()])
        };
        covered = sets::union(vec![covered, iv]);
        for (end, included) in [(&a, incl_a), (&b, incl_b)] {
            let edge = if end == &a {
                C::NegativeInfinity
            } else {
                C::Infinity
            };
            if end.is_cls(edge) && included {
                covered = sets::union(vec![covered, sets::finite_set(vec![end.clone()])]);
            }
        }
        args.push((e, c));
    }
    if sets::is_subset(&sets::reals(), &covered) != Some(true) {
        args.push((s::nan(), s::true_()));
    }
    Some(args)
}

/// `piecewise_simplify_arguments(expr, doit=...)`
fn simplify_arguments(expr: &Expr) -> Expr {
    // simplify conditions
    let f1 = expr.arg(0).arg(1).free_symbols();
    let mut args = None;
    if let [x] = f1.as_slice()
        && !has(expr, &[Pattern::Class(C::Equality)])
    {
        args = from_intervals(expr, x);
    }
    let args = args.unwrap_or_else(|| {
        let pairs = expr.args().iter();
        pairs
            .map(|p| (p.arg(0).clone(), simplify(p.arg(1))))
            .collect()
    });
    // simplify expressions
    // Skip doit to avoid growth at every call for some integrals
    // and sums, see sympy/sympy#17165
    let args = args.into_iter();
    piecewise(
        args.map(|(e, c)| (simplify_opts(&e, RATIO, false), c))
            .collect(),
    )
}

/// `_blessed(e)`
fn blessed(e: &Expr) -> bool {
    let rhs = e.arg(1);
    diff_wrt(e.arg(0)) && (diff_wrt(rhs) || rhs.is_Rational() || rhs.is_NumberSymbol())
}

/// The equalities of a condition, and what else is in an And.
fn sift_eqs(cond: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    match cond.cls() {
        C::And => cond
            .args()
            .iter()
            .cloned()
            .partition(|i| i.is_cls(C::Equality)),
        C::Equality => (vec![cond.clone()], vec![]),
        _ => (vec![], vec![]),
    }
}

/// `_piecewise_simplify_eq_and(args)`
fn simplify_eq_and(args: &mut Pairs) {
    for (expr, cond) in args.iter_mut() {
        let (eqs, mut other) = sift_eqs(cond);
        if eqs.is_empty() {
            continue;
        }
        let mut eqs = ordered(eqs);
        for j in 0..eqs.len() {
            // these blessed lhs objects behave like Symbols
            // and the rhs are simple replacements for the "symbols"
            let e = eqs[j].clone();
            if !e.is_cls(C::Equality) {
                // (True has no lhs)
                raise(ErrorKind::AttributeError, "no attribute 'lhs'");
            }
            if blessed(&e) {
                let sub = |x: &Expr| x.subs(e.arg(0), e.arg(1));
                *expr = sub(expr);
                for ei in &mut eqs[j + 1..] {
                    *ei = sub(ei);
                }
                other = other.iter().map(sub).collect();
            }
        }
        *cond = and(eqs.into_iter().chain(other).collect());
    }
}

/// `_piecewise_simplify_equal_to_next_segment(args)`
fn simplify_equal_to_next_segment(args: &mut Pairs) {
    let mut prevexpr: Option<Expr> = None;
    let n = args.len();
    for i in (0..n).rev() {
        let (expr, cond) = args[i].clone();
        let Some(prev) = &prevexpr else {
            prevexpr = Some(expr);
            continue;
        };
        let (eqs, other) = sift_eqs(&cond);
        let (mut p, mut q) = (prev.clone(), expr.clone());
        if other.is_empty() {
            for e in ordered(eqs) {
                // allow 2 args to collapse into 1 for any e
                // otherwise limit simplification to only simple-arg
                // Eq instances
                if n == 2 || blessed(&e) {
                    p = p.subs(e.arg(0), e.arg(1));
                    q = q.subs(e.arg(0), e.arg(1));
                }
            }
        }
        // Did it evaluate to the same?
        if p == q {
            // Set the expression for the Not equal section to the same
            // as the next. These will be merged when creating the new
            // Piecewise
            args[i].0 = args[i + 1].0.clone();
        } else {
            // Update the expression that we compare against
            prevexpr = Some(expr);
        }
    }
}

/// `piecewise_simplify(expr)`
pub(crate) fn piecewise_simplify(expr: &Expr) -> Expr {
    let expr = simplify_arguments(expr);
    if !expr.is_Piecewise() {
        return expr;
    }
    let pairs = expr.args().iter();
    let mut args = pairs
        .map(|p| (p.arg(0).clone(), p.arg(1).clone()))
        .collect();
    simplify_eq_and(&mut args);
    simplify_equal_to_next_segment(&mut args);
    piecewise(args)
}
