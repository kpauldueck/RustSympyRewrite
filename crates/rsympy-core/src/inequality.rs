//! `sympy.solvers.inequalities._solve_inequality` for what is linear in the
//! symbol. (The rest needs `reduce_rational_inequalities`.)

use crate::error::{ErrorKind, catch_kind, not_ported};
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::generated::ClassId as C;
use crate::logic::boolalg::{and, not};
use crate::numbers::s;
use crate::ops;
use crate::relational::{equality, new_rel, rel_op, reversed};
use crate::simplify::constant::denoms;
use crate::univariate::{NoCoeffs, poly_coeffs};

/// What a relational is for one value of the symbol.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Truth {
    True,
    False,
    /// It stays a relational, or cannot be evaluated.
    Unknown,
}

/// `classify(ie, x, i)`: `ie` with `i` for `s`.
fn classify(ie: &Expr, x: &Expr, i: &Expr) -> Truth {
    match catch_kind(ErrorKind::TypeError, || ie.subs(x, i)) {
        Some(v) if v.is_cls(C::BooleanTrue) => Truth::True,
        Some(v) if v.is_cls(C::BooleanFalse) => Truth::False,
        _ => Truth::Unknown,
    }
}

/// Whether `Poly.as_expr` gives a coefficient `e` back as it is: a sum of
/// integers times positive powers of Symbols.
fn is_plain_coefficient(e: &Expr) -> bool {
    e.add_args().iter().all(|t| {
        t.mul_args().iter().all(|f| {
            let (base, exp) = f.as_base_exp();
            f.is_Rational() || base.is_symbol() && exp.is_Integer() && exp.p().is_positive()
        })
    })
}

/// `Poly(e, x)` as an expression in expanded form, and its degree; `None`
/// for a `PolynomialError`.
fn as_polynomial(e: &Expr, x: &Expr) -> Option<(Expr, usize)> {
    match poly_coeffs(e, x) {
        Err(NoCoeffs::NotPolynomial) => None,
        Ok(c) if !c.is_empty() => {
            let terms = c.iter().enumerate().map(|(i, c)| {
                let c = Expr::rational(c.numer().clone(), c.denom().clone());
                ops::mul(&c, &ops::pow(x, &Expr::integer(i as i64)))
            });
            Some((crate::add::add(terms.collect()), c.len() - 1))
        }
        _ => {
            let expanded = e.expand(true, &crate::functions::Hints::default());
            let coeffs = crate::linear::linear_coeffs(&expanded, std::slice::from_ref(x));
            match coeffs.as_deref() {
                Some([m, b])
                    if m.truthy()
                        && !m.is_Add()
                        && is_plain_coefficient(m)
                        && is_plain_coefficient(b) =>
                {
                    Some((ops::add(&ops::mul(m, x), b), 1))
                }
                _ => not_ported("_solve_inequality (needs Poly)"),
            }
        }
    }
}

/// `_solve_inequality(ie, x, linear)`: the relational `ie` with `s` isolated
/// on the left.
pub fn solve_inequality(ie: &Expr, x: &Expr, linear: bool) -> Expr {
    if !ie.free_symbols().contains(x) {
        return ie.clone();
    }
    let ie = if ie.arg(1) == x {
        reversed(ie)
    } else {
        ie.clone()
    };
    if ie.arg(0) == x && !ie.arg(1).free_symbols().contains(x) {
        return ie;
    }

    let expr = ops::sub(ie.arg(0), ie.arg(1));
    let e = match as_polynomial(&expr, x) {
        Some((e, 0)) => return and(vec![new_rel(ie.cls(), &e, &s::zero())]),
        Some((e, degree)) if linear || degree == 1 => e,
        _ => not_ported("reduce_rational_inequalities (sympy.solvers)"),
    };

    // Do a safe inversion of e, moving non-s terms
    // to the rhs and dividing by a nonzero factor if
    // the relational is Eq/Ne; for other relationals
    // the sign must also be positive or negative
    let deps = [crate::basic::Pattern::Expr(x.clone())];
    let (b, _) = e.as_independent(&deps, Some(true));
    let e = ops::sub(&e, &b);
    let ef = factor_terms(&e, false, false, false, true);
    let (mut a, mut e) = ef.as_independent(&deps, Some(false));
    let sign_unknown = a.is_positive().is_none() && a.is_negative().is_none();
    if a.is_zero() != Some(false) // don't divide by potential 0
        // if sign is not known then reject if not Eq/Ne
        || sign_unknown && !matches!(rel_op(&ie), "!=" | "==")
    {
        e = ef;
        a = s::one();
    }
    let rhs = ops::div(&ops::neg(&b), &a);
    let rv = if a.is_positive() == Some(true) {
        new_rel(ie.cls(), &e, &rhs)
    } else {
        new_rel(reversed(&ie).cls(), &e, &rhs)
    };

    // return conditions under which the value is
    // valid, too.
    let mut conds = Vec::new();
    let mut beginning = denoms(ie.arg(0));
    for d in denoms(ie.arg(1)) {
        if !beginning.contains(&d) {
            beginning.push(d);
        }
    }
    let current = denoms(&rv);
    beginning.retain(|d| !current.contains(d));
    for d in beginning {
        let c = solve_inequality(&equality(&d, &s::zero()), x, linear);
        if c.is_cls(C::Equality) && c.arg(0) == x && classify(&rv, x, c.arg(1)) == Truth::True {
            // rv is permitting this value but it shouldn't
            conds.push(not(&c));
        }
    }
    for i in [s::negative_infinity(), s::infinity()] {
        if classify(&rv, x, &i) == Truth::True && classify(&ie, x, &i) != Truth::True {
            conds.push(if i.is_cls(C::Infinity) {
                new_rel(C::StrictLessThan, x, &i)
            } else {
                new_rel(C::StrictLessThan, &i, x)
            });
        }
    }
    conds.push(rv);
    and(conds)
}
