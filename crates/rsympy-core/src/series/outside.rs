//! Calls of the series code into parts of SymPy that other modules do not
//! have yet, one function each, and small spellings of Python calls.

use crate::basic::Pattern;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::Tag;
use crate::numbers::s;

/// `e.limit(x, x0, dir)`.
pub(crate) fn limit(e: &Expr, x: &Expr, x0: &Expr, dir: &str) -> Expr {
    let hints = Hints(vec![("deep".to_string(), HintValue::Bool(false))]);
    crate::limit::limit(e, x, x0, dir).doit(&hints)
}

/// `e.limit(x, 0)`.
pub(crate) fn limit_at_zero(e: &Expr, x: &Expr) -> Expr {
    limit(e, x, &s::zero(), "+")
}

/// `e.trigsimp()`: nothing to do without trigonometric or hyperbolic
/// functions.
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    if e.has_a(Tag::TrigonometricFunction) || e.has_a(Tag::HyperbolicFunction) {
        not_ported("trigsimp");
    }
    e.clone()
}

/// `e.simplify()`.
pub(crate) fn simplify(e: &Expr) -> Expr {
    if e.is_Atom() && e.is_a(Tag::Expr) {
        return e.clone();
    }
    crate::polyhooks::simplify(e)
}

/// `integrate(e, *limits)`.
pub(crate) fn integrate(e: &Expr, limits: &[Expr]) -> Expr {
    limits
        .iter()
        .fold(e.clone(), |e, l| crate::polyhooks::integrate(&e, l))
}

/// `degree(f, x)`, for a polynomial whose leading coefficient cannot vanish:
/// a single term, or a sum of different products of symbols.
pub(crate) fn degree(f: &Expr, x: &Expr) -> Expr {
    let unknown = || -> ! { not_ported("degree (sympy.polys)") };
    if *f == s::zero() {
        return s::negative_infinity();
    }
    if !f.free_symbols().contains(x) {
        return s::zero();
    }
    if f.is_commutative() != Some(true) {
        unknown();
    }
    let mut leading: (i64, Vec<Expr>) = (-1, vec![]);
    for term in f.expand(true, &Hints::default()).add_args() {
        let (c, power) = term.as_independent(&[Pattern::Expr(x.clone())], Some(false));
        let (b, e) = power.as_base_exp();
        let e = match e.as_int().and_then(|e| e.as_i64()) {
            _ if power == s::one() => 0,
            Some(e) if b == *x && e > 0 => e,
            _ => unknown(),
        };
        if e > leading.0 {
            leading = (e, vec![]);
        }
        if e == leading.0 {
            leading.1.push(c);
        }
    }
    let independent = |c: &Expr| {
        c.mul_args().iter().all(|g| {
            let (b, e) = g.as_base_exp();
            g.is_Rational() || b.is_Symbol() && e.is_Integer() && e.p().is_positive()
        })
    };
    if leading.1.len() > 1 && !leading.1.iter().all(independent) {
        unknown();
    }
    Expr::integer(leading.0)
}

/// `powdenest(eq, force=True)`.
pub(crate) fn powdenest_force(eq: &Expr) -> Expr {
    crate::powsimp::powdenest_with(eq, true, false)
}
