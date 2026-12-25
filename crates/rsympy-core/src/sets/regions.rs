//! `PolarComplexRegion`, `normalize_theta_set` (`sympy.sets.fancysets`)
//! and `DisjointUnion` (`sympy.sets.sets`).

use super::*;
use crate::functions::{abs, arg as argument};

/// `isinstance(e, PolarComplexRegion)`, or `e.polar`.
pub(crate) fn is_polar(e: &Expr) -> bool {
    e.is_cls(C::PolarComplexRegion)
}

/// `ComplexRegion(sets, polar=polar)`.
pub(crate) fn complex_region(sets: &Expr, polar: bool) -> Expr {
    if polar {
        polar_complex_region(sets)
    } else {
        cartesian_complex_region(sets)
    }
}

/// `PolarComplexRegion(sets)`.
pub(crate) fn polar_complex_region(sets: &Expr) -> Expr {
    if !sets.is_a(Tag::Set) {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'is_ProductSet'",
                sets.class_name()
            ),
        );
    }
    let parts = if sets.is_cls(C::ProductSet) {
        vec![sets.clone()]
    } else {
        // sets is Union of ProductSets
        sets.args().to_vec()
    };
    // (a union of intervals has other parts)
    if parts.iter().any(|v| v.args().len() < 2) {
        raise(ErrorKind::IndexError, "tuple index out of range");
    }
    // Normalize input theta
    let new = parts
        .iter()
        .map(|v| product_set(vec![v.arg(0).clone(), normalize_theta_set(v.arg(1))]))
        .collect();
    raw(C::PolarComplexRegion, vec![union(new)])
}

/// `self.a_interval` (`i` = 0) or `self.b_interval` (`i` = 1).
pub(crate) fn axis_interval(e: &Expr, i: usize) -> Expr {
    union(region_psets(e).iter().map(|p| p.arg(i).clone()).collect())
}

/// `normalize_theta_set(theta)`: the angles brought into `[0, 2*pi)`.
pub fn normalize_theta_set(theta: &Expr) -> Expr {
    let pi_coeff = crate::functions::trigonometric::pi_coeff;
    let times_pi = |k: &Expr| ops::mul(k, &s::pi());
    let two_pi = || times_pi(&Expr::integer(2));
    let bool_ = |b: bool| if b { s::true_() } else { s::false_() };
    let interval = |a: &Expr, b: &Expr, l: bool, r: bool| interval(a, b, &bool_(l), &bool_(r));
    if is_interval(theta) {
        let len = measure(theta);
        // one complete circle
        if ops::ge(&len, &two_pi()).truthy() {
            if len == two_pi() && left_open(theta) && right_open(theta) {
                let Some(k) = pi_coeff(&start(theta)) else {
                    raise(ErrorKind::TypeError, "unsupported operand type(s) for *");
                };
                return union(vec![
                    interval(&s::zero(), &times_pi(&k), false, true),
                    interval(&times_pi(&k), &two_pi(), true, true),
                ]);
            }
            return interval(&s::zero(), &two_pi(), false, true);
        }
        let (Some(a), Some(b)) = (pi_coeff(&start(theta)), pi_coeff(&end(theta))) else {
            raise(
                ErrorKind::NotImplementedError,
                "Normalizing theta without pi as coefficient is not yet implemented",
            );
        };
        let (new_start, new_end) = (times_pi(&a), times_pi(&b));
        if ops::gt(&new_start, &new_end).truthy() {
            union(vec![
                interval(&s::zero(), &new_end, false, right_open(theta)),
                interval(&new_start, &two_pi(), left_open(theta), true),
            ])
        } else {
            interval(&new_start, &new_end, left_open(theta), right_open(theta))
        }
    } else if is_finite_flag(theta) {
        let new = theta.args().iter().map(|e| match pi_coeff(e) {
            Some(k) => times_pi(&k),
            None => raise(
                ErrorKind::NotImplementedError,
                "Normalizing theta without pi as coefficient, is not Implemented.",
            ),
        });
        finite_set(new.collect())
    } else if theta.is_cls(C::Union) {
        union(theta.args().iter().map(normalize_theta_set).collect())
    } else if is_subset(theta, &reals()) == Some(true) {
        raise(
            ErrorKind::NotImplementedError,
            "Normalizing theta when, it is of this type is not implemented",
        )
    } else {
        raise(ErrorKind::ValueError, format!(" {theta} is not a real set"))
    }
}

/// `ComplexRegion._contains(other)` for a polar region.
pub(super) fn polar_contains(slf: &Expr, other: &Expr) -> Option<Expr> {
    let is_tuple = other.is_cls(C::Tuple);
    let any = |f: &dyn Fn(&Expr) -> Option<bool>| tfn(fuzzy_or(region_psets(slf).iter().map(f)));
    if !is_tuple && other.is_zero() == Some(true) {
        // ignore undefined complex argument
        return any(&|p| fuzzy_opt(contains_(p.arg(0), &s::zero())));
    }
    if is_tuple {
        // Tuple.is_zero
        not_implemented(slf, "_contains of a Tuple in polar form");
    }
    let (r, mut theta) = (abs(other), argument(other));
    if theta.is_real() == Some(true) && theta.is_number() {
        // angles in psets are normalized to [0, 2pi)
        theta = ops::rem(&theta, &ops::mul(&Expr::integer(2), &s::pi()));
        return any(&|p| {
            fuzzy_and([
                fuzzy_opt(contains_(p.arg(0), &r)),
                fuzzy_opt(contains_(p.arg(1), &theta)),
            ])
        });
    }
    None
}

/// `DisjointUnion(*sets)`.
pub fn disjoint_union(sets: Vec<Expr>) -> Expr {
    if !sets.iter().all(is_set) {
        raise(
            ErrorKind::TypeError,
            "Invalid input: input args to DisjointUnion must be Sets",
        );
    }
    raw(C::DisjointUnion, sets)
}

/// `DisjointUnion._eval_rewrite_as_Union(*sets)`.
pub(crate) fn disjoint_union_as_union(sets: &[Expr]) -> Expr {
    sets.iter().enumerate().fold(s::empty_set(), |u, (i, x)| {
        let index = finite_set(vec![Expr::integer(i as i64)]);
        union(vec![u, product_set(vec![x.clone(), index])])
    })
}

/// `DisjointUnion._contains(element)`.
pub(super) fn disjoint_union_contains(slf: &Expr, element: &Expr) -> Option<Expr> {
    let [x, i] = element.args() else {
        return Some(s::false_());
    };
    if !element.is_cls(C::Tuple) || !i.is_Integer() {
        return Some(s::false_());
    }
    match i.p().as_i64().and_then(|i| usize::try_from(i).ok()) {
        Some(i) if i < slf.args().len() => contains_(slf.arg(i), x),
        _ => Some(s::false_()),
    }
}
