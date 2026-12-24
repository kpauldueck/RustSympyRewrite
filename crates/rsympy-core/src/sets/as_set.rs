//! `Boolean.as_set()`: the set of real numbers for which a univariate
//! Boolean holds.
//!
//! `Relational._eval_as_set` asks `solve_univariate_inequality`. The
//! polynomial relations of degree one and two with rational coefficients
//! are solved here with the same case analysis; the others ask it by name.

use super::arith::{quadratic_roots, rational_coeffs};
use super::{
    complement, finite_set, intersection, interval_with, reals, union, universal_set,
    whole_interval,
};
use crate::basic::{Pattern, SubsArgs, atoms, subs};
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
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
    if crate::kind::kind(x) == crate::kind::Kind::Number {
        // x.kind is NumberKind
        let mut reps = Vec::new();
        for r in atoms(e, &[Pattern::Tag(Tag::Relational)]) {
            let period = || crate::calculus::util::periodicity(&r, x, false);
            if not_periodic(&r, x) || period().is_none_or(|p| p.is_cls(C::Zero)) {
                continue;
            }
            let set = relational(&r, x);
            if set == s::empty_set() || set == universal_set() || set == reals() {
                reps.push((r, super::as_relational(&set, std::slice::from_ref(x))));
                continue;
            }
            raise(
                ErrorKind::NotImplementedError,
                "\nas_set is not implemented for relationals with periodic solutions",
            );
        }
        if !reps.is_empty() {
            let new = subs(e, SubsArgs::Unordered(reps), false);
            if new.cls() != e.cls() {
                return as_set(&new); // restart with new obj
            }
            return eval_as_set(&new, x);
        }
    }
    eval_as_set(e, x)
}

/// `e._eval_as_set()`, `x` is its only free symbol.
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

/// `Relational._eval_as_set()`.
fn relational(e: &Expr, x: &Expr) -> Expr {
    if let Some(set) = polynomial_relational(e, x) {
        return set;
    }
    // solve_univariate_inequality raises NotImplementedError for
    // unsolvable equations/inequalities.
    catch_kind(ErrorKind::NotImplementedError, || {
        crate::polyhooks::solve_univariate_inequality(e, x, false, &reals())
    })
    .unwrap_or_else(|| super::conditionset::new(x, e, &reals()))
}

/// `solve_univariate_inequality(expr, gen, relational=False)` where no
/// solver is needed.
fn polynomial_relational(e: &Expr, gen_: &Expr) -> Option<Expr> {
    if gen_.is_extended_real() == Some(false) {
        return Some(s::empty_set());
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
        return Some(reals());
    } else if expr.is_cls(C::BooleanFalse) {
        return Some(s::empty_set());
    }
    let (a, b) = (lhs(&expr), rhs(&expr));
    if is_oo(&a) || is_oo(&b) {
        return Some(match expr.cls() {
            C::Equality => s::empty_set(),
            C::Unequality => reals(),
            _ => whole_interval(),
        });
    }
    let diff = ops::sub(&a, &b);
    let zero = s::zero();
    if !diff.free_symbols().contains(&x) {
        // period == S.Zero
        let c = new_rel(expr.cls(), &diff, &zero);
        return Some(if c.is_cls(C::BooleanTrue) {
            reals()
        } else {
            s::empty_set()
        });
    }
    let p = rational_coeffs(&diff, &x)?;
    // the solutions of diff == 0, in order
    let roots: Vec<Expr> = match p.as_slice() {
        [c, b] => vec![Expr::from_rational(
            &-&c.div(b).expect("a nonzero coefficient"),
        )],
        _ => quadratic_roots(&p)?,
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
    Some(intersection(vec![union(sol_sets), reals(), reals()]))
}
