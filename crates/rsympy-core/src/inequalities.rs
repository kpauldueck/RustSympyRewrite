//! `sympy.solvers.inequalities`: what the core classes need of it.

use crate::basic::Pattern;
use crate::error::{ErrorKind, catch_any, not_ported};
use crate::expr::Expr;
use crate::exprtools::{factor_terms, fraction};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::{and, not};
use crate::numbers::s;
use crate::ops;
use crate::polys::poly::Poly;
use crate::relational::{new_rel, reversed};
use crate::traversal::{Keys, preorder_traversal};

/// `sympy.solvers.solvers.denoms(eq)`.
fn denoms(eq: &Expr) -> Vec<Expr> {
    let mut out: Vec<Expr> = Vec::new();
    for p in preorder_traversal(eq, Keys::None) {
        if !p.is_a(Tag::Expr) {
            continue;
        }
        let den = fraction(&p, false).1;
        if den.is_cls(C::One) {
            continue;
        }
        for d in den.mul_args() {
            if !out.contains(&d) {
                out.push(d);
            }
        }
    }
    out
}

/// Whether `ie` evaluates to True where `s` is `i`.
fn holds_at(ie: &Expr, s: &Expr, i: &Expr) -> bool {
    catch_any(&[ErrorKind::TypeError], || ie.subs(s, i)).is_ok_and(|v| v.is_cls(C::BooleanTrue))
}

/// `_solve_inequality(ie, s)`: the relational with `s` alone on the left.
/// Where the two sides are no polynomial of degree one in `s`, it needs
/// `reduce_rational_inequalities`.
pub fn solve_inequality(ie: &Expr, s: &Expr) -> Expr {
    if !ie.free_symbols().contains(s) {
        return ie.clone();
    }
    let ie = if ie.arg(1) == s { &reversed(ie) } else { ie };
    if ie.arg(0) == s && !ie.arg(1).free_symbols().contains(s) {
        return ie.clone();
    }
    let expr = ops::sub(ie.arg(0), ie.arg(1));
    let p = catch_any(&[ErrorKind::PolynomialError], || {
        Poly::with_gens(&expr, std::slice::from_ref(s))
    });
    let p = match p {
        Ok(p) if p.degree(0).is_none_or(|d| d <= 1) => p,
        Ok(_) => return crate::integrals::solve_inequality(ie, s),
        _ => not_ported("_solve_inequality: reduce_rational_inequalities"),
    };
    if p.degree(0) == Some(0) {
        return new_rel(ie.cls(), &p.as_expr(), &s::zero());
    }
    let mut conds = Vec::new();
    // Do a safe inversion of e, moving non-s terms to the rhs and dividing
    // by a nonzero factor if the relational is Eq/Ne; for other relationals
    // the sign must also be positive or negative
    let e = p.as_expr();
    let deps = [Pattern::Expr(s.clone())];
    let (b, _) = e.as_independent(&deps, Some(true));
    let e = ops::sub(&e, &b);
    let mut rhs = ops::neg(&b);
    let ef = factor_terms(&e, false, false, false, true);
    let (mut a, mut e) = ef.as_independent(&deps, Some(false));
    if a.is_zero() != Some(false)
        || (a.is_negative().is_none()
            && a.is_positive().is_none()
            && !matches!(ie.cls(), C::Equality | C::Unequality))
    {
        e = ef;
        a = s::one();
    }
    rhs = ops::div(&rhs, &a);
    let rv = if a.is_positive() == Some(true) {
        new_rel(ie.cls(), &e, &rhs)
    } else {
        new_rel(reversed(ie).cls(), &e, &rhs)
    };
    // return conditions under which the value is valid, too.
    let mut beginning = denoms(ie.arg(0));
    beginning.extend(denoms(ie.arg(1)));
    let current = denoms(&rv);
    for d in beginning.iter().filter(|d| !current.contains(d)) {
        let c = solve_inequality(&new_rel(C::Equality, d, &s::zero()), s);
        if c.is_cls(C::Equality) && c.arg(0) == s && holds_at(&rv, s, c.arg(1)) {
            // rv is permitting this value but it shouldn't
            conds.push(not(&c));
        }
    }
    for i in [s::negative_infinity(), s::infinity()] {
        if holds_at(&rv, s, &i) && !holds_at(ie, s, &i) {
            conds.push(if i.is_cls(C::Infinity) {
                ops::lt(s, &i)
            } else {
                ops::lt(&i, s)
            });
        }
    }
    conds.push(rv);
    and(conds)
}
