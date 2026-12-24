//! `Boolean.as_set()`: the set of real numbers for which a univariate
//! Boolean holds.
//!
//! `Relational._eval_as_set` asks `solve_univariate_inequality`. The
//! polynomial relations of degree one and two with rational coefficients
//! are solved here with the same case analysis; the others ask it by name.

use super::arith::{quadratic_roots, rational_coeffs};
use super::{
    as_relational, complement, finite_set, intersection, interval_with, reals, union, universal_set,
};
use crate::basic::{Pattern, SubsArgs, atoms, subs};
use crate::calculus::util::periodicity;
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{ClassId as C, Tag};
use crate::kind::{Kind, kind};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::polyhooks::solve_univariate_inequality;
use crate::py::PyDict;
use crate::relational::{lhs, new_rel, rhs};
use crate::symbol::dummy;

/// `e.as_set()`.
pub fn as_set(e: &Expr) -> Expr {
    match e.cls() {
        C::BooleanTrue => return universal_set(),
        C::BooleanFalse => return s::empty_set(),
        C::Contains => return e.arg(1).clone(),
        _ if e.is_Symbol() => return universal_set(),
        _ if !e.is_a(Tag::Boolean) => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'as_set'", e.class_name()),
        ),
        _ => {}
    }
    let free = e.free_symbols();
    let [x] = free.as_slice() else {
        raise(
            ErrorKind::NotImplementedError,
            "Sorry, as_set has not yet been implemented for multivariate expressions",
        )
    };
    if kind(x) == Kind::Number {
        let mut reps = Vec::new();
        for r in atoms(e, &[Pattern::Tag(Tag::Relational)]) {
            if not_periodic(&r, x)
                || periodicity(&r, x, false).is_none_or(|p| py_eq(&p, &s::zero()))
            {
                continue;
            }
            let set = eval_as_set(&r, x);
            if set.is_cls(C::EmptySet) || set.is_cls(C::UniversalSet) || set == reals() {
                reps.push((r, as_relational(&set, std::slice::from_ref(x))));
                continue;
            }
            raise(
                ErrorKind::NotImplementedError,
                "\nas_set is not implemented for relationals with periodic solutions",
            );
        }
        if !reps.is_empty() {
            let new = subs(e, SubsArgs::Unordered(reps), false);
            return if new.cls() != e.cls() {
                as_set(&new) // restart with new obj
            } else {
                eval_as_set(&new, x)
            };
        }
    }
    eval_as_set(e, x)
}

/// `e._eval_as_set()`; a relation's symbol is `x`.
fn eval_as_set(e: &Expr, x: &Expr) -> Expr {
    let each = || e.args().iter().map(as_set).collect::<Vec<Expr>>();
    match e.cls() {
        C::And => intersection(each()),
        C::Or => union(each()),
        C::Not => complement(&reals(), &as_set(e.arg(0))),
        C::ITE => as_set(&crate::logic::boolalg::to_nnf(e, true)),
        _ if e.is_a(Tag::Relational) => relational(e, x),
        _ => raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute '_eval_as_set'",
                e.class_name()
            ),
        ),
    }
}

fn is_oo(e: &Expr) -> bool {
    matches!(e.cls(), C::Infinity | C::NegativeInfinity)
}

fn not_periodic(r: &Expr, x: &Expr) -> bool {
    let (a, b) = (lhs(r), rhs(r));
    if [(&a, &b), (&b, &a)]
        .iter()
        .any(|(v, oo)| *v == x && is_oo(oo))
    {
        return true;
    }
    rational_coeffs(&a, x).is_some() && rational_coeffs(&b, x).is_some()
}

/// `Relational._eval_as_set` for a relation that [`relational`] leaves to
/// the solvers.
fn other_relational(e: &Expr, x: &Expr) -> Expr {
    catch_kind(ErrorKind::NotImplementedError, || {
        solve_univariate_inequality(e, x, false, &reals())
    })
    // unsolvable
    .unwrap_or_else(|| super::conditionset::new(x, e, &reals()))
}

/// `solve_univariate_inequality(expr, gen, relational=False)` where the two
/// sides differ by a polynomial of degree two or less.
fn relational(e: &Expr, gen_: &Expr) -> Expr {
    if gen_.is_extended_real() == Some(false) {
        return s::empty_set();
    }
    // This keeps the function independent of the assumptions about `gen`.
    let (mut expr, mut x) = (e.clone(), gen_.clone());
    if gen_.is_extended_real().is_none() {
        x = dummy(Some("gen"), &[(Fact::ExtendedReal, true)]);
        let rule: PyDict<Expr, Expr> = [(gen_.clone(), x.clone())].into_iter().collect();
        let Some(new) = catch_kind(ErrorKind::TypeError, || expr.xreplace(&rule)) else {
            raise(
                ErrorKind::TypeError,
                "When gen is real, the relational has a complex part which leads to an \
                 invalid comparison like I < 0.",
            )
        };
        expr = new;
    }
    if expr.is_cls(C::BooleanTrue) {
        return reals();
    } else if expr.is_cls(C::BooleanFalse) {
        return s::empty_set();
    }
    let (a, b) = (lhs(&expr), rhs(&expr));
    if is_oo(&a) || is_oo(&b) {
        // (which set stands for all the numbers, and whether a relation
        // that no finite number fulfils is false, hangs on what the
        // difference simplifies to)
        return other_relational(e, gen_);
    }
    let diff = ops::sub(&a, &b);
    let zero = s::zero();
    if !diff.free_symbols().contains(&x) {
        // period == S.Zero
        let c = new_rel(expr.cls(), &diff, &zero);
        return if c.is_cls(C::BooleanTrue) {
            reals()
        } else {
            s::empty_set()
        };
    }
    let Some(p) = rational_coeffs(&diff, &x) else {
        return other_relational(e, gen_);
    };
    // the solutions of diff == 0, in order
    let roots: Vec<Expr> = match p.as_slice() {
        [c, b] => vec![Expr::from_rational(
            &-&c.div(b).expect("a nonzero coefficient"),
        )],
        _ => match quadratic_roots(&p) {
            Some(roots) => roots,
            None => return other_relational(e, gen_),
        },
    };
    // the sign of diff in the i-th of the intervals between the roots
    let lead = p.last().expect("not a constant").signum();
    let sign = |i: usize| match roots.len() {
        0 => lead,
        // (degree one, or a double root)
        1 if p.len() == 2 && i == 0 => -lead,
        2 if i == 1 => -lead,
        _ => lead,
    };
    let valid = |sign: i32| match expr.cls() {
        C::Equality => sign == 0,
        C::Unequality => sign != 0,
        C::StrictLessThan => sign < 0,
        C::LessThan => sign <= 0,
        C::StrictGreaterThan => sign > 0,
        _ => sign >= 0,
    };
    let mut sol_sets = vec![s::empty_set()];
    let mut start = s::negative_infinity();
    for (i, end) in roots.iter().enumerate() {
        if valid(sign(i)) {
            sol_sets.push(interval_with(&start, end, true, true));
        }
        if valid(0) {
            sol_sets.push(finite_set(vec![end.clone()]));
        }
        start = end.clone();
    }
    if valid(sign(roots.len())) {
        sol_sets.push(interval_with(&start, &s::infinity(), true, true));
    }
    intersection(vec![union(sol_sets), reals(), reals()])
}
