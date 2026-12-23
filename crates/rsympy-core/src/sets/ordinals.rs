//! `sympy.sets.ordinals`: `Ordinal`, `OmegaPower`, `ord0` and `omega`.
//!
//! The arithmetic takes what the operators do: `None` is `NotImplemented`.

use std::cmp::Ordering;

use rsympy_num::Int;

use crate::construct::raw;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// `ord0`.
pub fn ord0() -> Expr {
    raw(C::OrdinalZero, vec![])
}

/// `omega`.
pub fn omega() -> Expr {
    raw(C::OrdinalOmega, vec![])
}

/// `isinstance(e, Ordinal)`.
pub fn is_ordinal(e: &Expr) -> bool {
    matches!(e.cls(), C::Ordinal | C::OrdinalZero | C::OrdinalOmega)
}

/// `Ordinal.convert(n)`; `None` for its `TypeError`.
pub fn convert(n: &Expr) -> Option<Expr> {
    if is_ordinal(n) {
        return Some(n.clone());
    }
    if !n.is_Integer() || n.p().is_negative() {
        return None;
    }
    Some(if n.p().is_zero() {
        ord0()
    } else {
        raw(
            C::Ordinal,
            vec![raw(C::OmegaPower, vec![ord0(), n.clone()])],
        )
    })
}

/// `OmegaPower(a, b)`.
pub fn omega_power(a: &Expr, b: &Expr) -> Expr {
    if !b.is_Integer() || !b.p().is_positive() {
        raise(
            ErrorKind::TypeError,
            "multiplicity must be a positive integer",
        );
    }
    let Some(a) = convert(a) else {
        raise(
            ErrorKind::TypeError,
            "multiplicity must be a positive integer",
        );
    };
    raw(C::OmegaPower, vec![a, b.clone()])
}

/// `self.terms`.
pub fn terms(e: &Expr) -> Vec<Expr> {
    if e.is_cls(C::OrdinalOmega) {
        return vec![omega_power(&s::one(), &s::one())];
    }
    e.args().to_vec()
}

/// `Ordinal(*terms)`.
pub fn ordinal(terms: Vec<Expr>) -> Expr {
    if !terms.iter().all(|t| t.is_cls(C::OmegaPower)) {
        raise(ErrorKind::AttributeError, "object has no attribute 'exp'");
    }
    if terms
        .windows(2)
        .any(|w| compare(w[0].arg(0), w[1].arg(0)) == Ordering::Less)
    {
        raise(ErrorKind::ValueError, "powers must be in decreasing order");
    }
    raw(C::Ordinal, terms)
}

/// `a._compare_term(b, op)`: by exponent, then by multiplicity.
fn compare_terms(a: &Expr, b: &Expr) -> Ordering {
    compare(a.arg(0), b.arg(0)).then_with(|| a.arg(1).p().cmp(&b.arg(1).p()))
}

/// The order of two Ordinals.
pub fn compare(a: &Expr, b: &Expr) -> Ordering {
    let (x, y) = (terms(a), terms(b));
    x.iter()
        .zip(&y)
        .map(|(p, q)| compare_terms(p, q))
        .find(|o| *o != Ordering::Equal)
        .unwrap_or_else(|| x.len().cmp(&y.len()))
}

/// Whether the order of `a` and `b` is that of two multiplicities, so that
/// `a < b` is SymPy's `true` or `false` rather than a Python bool.
pub fn decided_by_multiplicity(a: &Expr, b: &Expr) -> bool {
    let (x, y) = (terms(a), terms(b));
    let mut pairs = x.iter().zip(&y);
    pairs
        .find(|(p, q)| compare_terms(p, q) != Ordering::Equal)
        .is_some_and(|(p, q)| {
            compare(p.arg(0), q.arg(0)) == Ordering::Equal
                || decided_by_multiplicity(p.arg(0), q.arg(0))
        })
}

/// `self == other` for an Ordinal, or an OmegaPower.
pub fn eq(a: &Expr, b: &Expr) -> bool {
    if a.is_cls(C::OmegaPower) {
        if b.is_cls(C::OmegaPower) {
            return compare_terms(a, b) == Ordering::Equal;
        }
        return b.is_Integer() && b.p().is_positive() && {
            let b = omega_power(&s::zero(), b);
            compare_terms(a, &b) == Ordering::Equal
        };
    }
    convert(b).is_some_and(|b| compare(a, &b) == Ordering::Equal)
}

/// `self.leading_term`.
pub fn leading_term(e: &Expr) -> Expr {
    terms(e)
        .into_iter()
        .next()
        .unwrap_or_else(|| raise(ErrorKind::ValueError, "ordinal zero has no leading term"))
}

/// `self.trailing_term`.
pub fn trailing_term(e: &Expr) -> Expr {
    terms(e)
        .pop()
        .unwrap_or_else(|| raise(ErrorKind::ValueError, "ordinal zero has no trailing term"))
}

fn is_ord0(e: &Expr) -> bool {
    terms(e).is_empty()
}

/// `self.is_successor_ordinal`.
pub fn is_successor(e: &Expr) -> bool {
    !is_ord0(e) && is_ord0(trailing_term(e).arg(0))
}

/// `self.is_limit_ordinal`.
pub fn is_limit(e: &Expr) -> bool {
    !is_ord0(e) && !is_ord0(trailing_term(e).arg(0))
}

/// `a + b`.
pub fn add(a: &Expr, b: &Expr) -> Expr {
    if is_ord0(b) {
        return a.clone();
    }
    let (x, y) = (terms(a), terms(b));
    let lead = &y[0];
    let b_exp = lead.arg(0);
    let kept = x
        .iter()
        .rposition(|t| compare(t.arg(0), b_exp) != Ordering::Less);
    let Some(r) = kept else {
        return ordinal(y);
    };
    if compare(x[r].arg(0), b_exp) == Ordering::Equal {
        let mult = ops::add(x[r].arg(1), lead.arg(1));
        let mut out = x[..r].to_vec();
        out.push(omega_power(b_exp, &mult));
        out.extend_from_slice(&y[1..]);
        ordinal(out)
    } else {
        ordinal(x[..=r].iter().chain(&y).cloned().collect())
    }
}

/// `a * b`.
pub fn mul(a: &Expr, b: &Expr) -> Expr {
    if is_ord0(a) || is_ord0(b) {
        return ord0();
    }
    let lead = leading_term(a);
    let (a_exp, a_mult) = (lead.arg(0), lead.arg(1));
    let shifted = |t: &Expr| omega_power(&add(a_exp, t.arg(0)), t.arg(1));
    let y = terms(b);
    if is_limit(b) {
        return ordinal(y.iter().map(shifted).collect());
    }
    let (last, rest) = y.split_last().expect("not zero");
    let mut out: Vec<Expr> = rest.iter().map(shifted).collect();
    out.push(omega_power(a_exp, &ops::mul(a_mult, last.arg(1))));
    out.extend_from_slice(&terms(a)[1..]);
    ordinal(out)
}

/// `a ** b`: only for `omega`.
pub fn pow(a: &Expr, b: &Expr) -> Option<Expr> {
    if !eq(a, &omega()) {
        return None;
    }
    Some(ordinal(vec![omega_power(b, &s::one())]))
}

/// `Ordinal.__str__`.
pub fn text(e: &Expr) -> String {
    if is_ord0(e) {
        return "ord0".to_string();
    }
    let one = convert(&s::one()).expect("an ordinal");
    let term = |i: &Expr| {
        let (exp, mult) = (i.arg(0), i.arg(1));
        if is_ord0(exp) {
            return mult.p().to_string();
        }
        let mut out = if compare(exp, &one) == Ordering::Equal {
            "w".to_string()
        } else if terms(exp).len() > 1 || is_limit(exp) {
            format!("w**({})", text(exp))
        } else {
            format!("w**{}", text(exp))
        };
        if mult.p() != Int::ONE {
            out.push_str(&format!("*{}", mult.p()));
        }
        out
    };
    terms(e).iter().map(term).collect::<Vec<_>>().join(" + ")
}
