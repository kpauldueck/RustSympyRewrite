//! `Boolean.as_set()`: the set of real numbers for which a univariate
//! Boolean holds.
//!
//! `Relational._eval_as_set` asks `solve_univariate_inequality`. The
//! polynomial relations of degree one, and of degree two with rational
//! roots, are solved here with the same case analysis; the others are not
//! ported.

use super::arith::rational_coeffs;
use super::{
    complement, finite_set, intersection, interval_with, reals, union, universal_set,
    whole_interval,
};
use crate::basic::{Pattern, atoms};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::relational::{lhs, new_rel, rhs};
use crate::symbol::dummy;
use rsympy_num::{Int, Rational};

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
    if x.is_commutative() == Some(true) {
        // x.kind is NumberKind
        for r in atoms(e, &[Pattern::Tag(Tag::Relational)]) {
            // periodicity(r, x) is None
            if !not_periodic(&r, x) {
                not_ported("periodicity of a relation that is not a polynomial one");
            }
        }
    }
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

/// The square root of a nonnegative rational, if it is rational.
fn rational_sqrt(r: &Rational) -> Option<Rational> {
    let root = |n: &Int| {
        let q = n.isqrt()?;
        (&q * &q == *n).then_some(q)
    };
    Rational::new(root(r.numer())?, root(r.denom())?).ok()
}

/// `solve_univariate_inequality(expr, gen, relational=False)`.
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
        return match expr.cls() {
            C::Equality => s::empty_set(),
            C::Unequality => reals(),
            _ => whole_interval(),
        };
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
        not_ported("solve_univariate_inequality");
    };
    // the solutions of diff == 0, in order
    let two = Rational::from(2);
    let roots: Vec<Rational> = match p.as_slice() {
        [c, b] => vec![-&c.div(b).expect("a nonzero coefficient")],
        [c, b, a] => {
            let disc = &(b * b) - &(&(&Rational::from(4) * a) * c);
            if disc.signum() < 0 {
                vec![]
            } else {
                let Some(root) = rational_sqrt(&disc) else {
                    not_ported("solve_univariate_inequality with irrational roots");
                };
                let at = |r: Rational| {
                    (&-b + &r)
                        .div(&(&two * a))
                        .expect("a nonzero leading coefficient")
                };
                let mut v = vec![at(-&root), at(root)];
                v.dedup();
                v.sort();
                v
            }
        }
        _ => not_ported("solve_univariate_inequality of a higher degree or a constant"),
    };
    let sign = |at: &Rational| {
        p.iter()
            .rev()
            .fold(Rational::from(0), |acc, c| &(&acc * at) + c)
            .signum()
    };
    let valid = |sign: i32| match expr.cls() {
        C::Equality => sign == 0,
        C::Unequality => sign != 0,
        C::StrictLessThan => sign < 0,
        C::LessThan => sign <= 0,
        C::StrictGreaterThan => sign > 0,
        _ => sign >= 0,
    };
    // the points between which the relation keeps its truth value
    let one = Rational::from(1);
    let mut sol_sets = vec![s::empty_set()];
    let mut start = s::negative_infinity();
    for (i, r) in roots.iter().enumerate() {
        let before = match i {
            0 => r - &one,
            _ => (&roots[i - 1] + r).div(&two).expect("two is not zero"),
        };
        let end = Expr::from_rational(r);
        if valid(sign(&before)) {
            sol_sets.push(interval_with(&start, &end, true, true));
        }
        if valid(0) {
            sol_sets.push(finite_set(vec![end.clone()]));
        }
        start = end;
    }
    let after = roots.last().map_or(Rational::from(0), |r| r + &one);
    if valid(sign(&after)) {
        sol_sets.push(interval_with(&start, &s::infinity(), true, true));
    }
    intersection(vec![union(sol_sets), reals(), reals()])
}
