//! `sympy.integrals.laplace`: the Laplace transform and its inverse, by
//! rules first and by integration after that.
//!
//! The functions have SymPy's names without the leading underscore. Its
//! debugging output (`SYMPY_DEBUG`) is not ported.

mod forward;
mod inverse;
mod irrational;
mod rules;

use std::sync::Arc;

use crate::error::not_ported;
use crate::expr::{Expr, UndefData};
use crate::functions::{call, call_undefined};
use crate::generated::{ClassId as C, Tag};
use crate::matching::{ReplaceQuery, ReplaceValue};
use crate::numbers::s;
use crate::symbol::{wild, wild_with};

use super::transforms::{Answer, TransformHints, inverse_laplace};

pub use forward::{laplace_deep_collect, laplace_transform_};
pub use inverse::{complete_the_square_in_denom, fast_inverse_laplace, inverse_laplace_transform_};

/// A transform, its convergence plane and its conditions.
pub type Transform = (Expr, Expr, Expr);

/// `LaplaceTransform(f, t, s)`.
fn laplace(f: &Expr, t: &Expr, s: &Expr) -> Expr {
    call(C::LaplaceTransform, vec![f.clone(), t.clone(), s.clone()])
}

/// `Wild(name, exclude=[x])`.
fn wild_without(name: &str, x: &Expr) -> Expr {
    let exclude = vec![crate::basic::Pattern::Expr(x.clone())];
    wild_with(name, exclude, vec![], &[])
}

/// `e == n` for an integer `n`.
fn is(e: &Expr, n: i64) -> bool {
    *e == Expr::integer(n)
}

/// `LaplaceTransform.doit(**hints)`.
pub(super) fn laplace_doit(e: &Expr, hints: TransformHints) -> Answer {
    // (other hints are ignored)
    let simplify = hints.simplify.unwrap_or(false);
    let (f, plane, cond) = laplace_transform_(e.arg(0), e.arg(1), e.arg(2), simplify);
    if hints.noconds.unwrap_or(true) {
        Answer::Value(f)
    } else {
        Answer::Plane(f, plane, cond)
    }
}

/// `laplace_transform(f, t, s, **hints)`. (Matrices are not ported.)
pub fn laplace_transform(f: &Expr, t: &Expr, s: &Expr, noconds: bool, simplify: bool) -> Answer {
    let e = laplace(f, t, s);
    let hints = TransformHints {
        noconds: Some(noconds),
        simplify: Some(simplify),
        ..TransformHints::default()
    };
    laplace_doit(&e, hints)
}

/// `InverseLaplaceTransform.doit(**hints)`.
pub(super) fn inverse_laplace_doit(e: &Expr, hints: TransformHints) -> Answer {
    let simplify = hints.simplify.unwrap_or(false);
    let plane = super::transforms::fundamental_plane(e);
    let (f, cond) =
        inverse_laplace_transform_(e.arg(0), e.arg(1), e.arg(2), plane.as_ref(), simplify, true);
    if hints.noconds.unwrap_or(true) {
        Answer::Value(f)
    } else {
        Answer::Cond(f, cond)
    }
}

/// `inverse_laplace_transform(F, s, t, plane, **hints)`. (Matrices are not
/// ported.)
pub fn inverse_laplace_transform(
    f: &Expr,
    s: &Expr,
    t: &Expr,
    plane: Option<&Expr>,
    noconds: bool,
    simplify: bool,
) -> Answer {
    let e = inverse_laplace(f, s, t, plane);
    let hints = TransformHints {
        noconds: Some(noconds),
        simplify: Some(simplify),
        ..TransformHints::default()
    };
    inverse_laplace_doit(&e, hints)
}

type Function = Arc<UndefData>;

/// `laplace_correspondence(f, fdict)`: replaces the unevaluated
/// `LaplaceTransform(y(t), t, s)` by `Y(s)` and
/// `InverseLaplaceTransform(Y(s), s, t)` by `y(t)` for each `y: Y`.
pub fn laplace_correspondence(f: &Expr, fdict: &[(Function, Function)]) -> Expr {
    let [p, sw, t, a] = ["p", "s", "t", "a"].map(|n| wild(n, &[]));
    if !f.is_a(Tag::Expr)
        || (!f.has_cls(C::LaplaceTransform) && !f.has_cls(C::InverseLaplaceTransform))
    {
        return f.clone();
    }
    for (y, big_y) in fdict {
        let pattern = laplace(&call_undefined(y, vec![a.clone()]), &t, &sw);
        if let Some(m) = f.match_(&pattern)
            && m.get(&a) == m.get(&t)
        {
            return call_undefined(big_y, vec![m.get(&sw).expect("s").clone()]);
        }
        let pattern = inverse_laplace(&call_undefined(big_y, vec![a.clone()]), &sw, &t, Some(&p));
        if let Some(m) = f.match_(&pattern)
            && m.get(&a) == m.get(&sw)
        {
            return call_undefined(y, vec![m.get(&t).expect("t").clone()]);
        }
    }
    f.func(
        f.args()
            .iter()
            .map(|a| laplace_correspondence(a, fdict))
            .collect(),
    )
}

/// `laplace_initial_conds(f, t, fdict)`: replaces the unevaluated initial
/// conditions of each function by the values given for it, its derivatives'
/// in ascending order.
pub fn laplace_initial_conds(f: &Expr, t: &Expr, fdict: &[(Function, Vec<Expr>)]) -> Expr {
    use crate::derivative::{derivative, pair};
    let mut f = f.clone();
    for (y, ic) in fdict {
        for (k, value) in ic.iter().enumerate() {
            let y_t = call_undefined(y, vec![t.clone()]);
            let at_zero = |d: Expr| crate::subs_node::subs_node(&d, t, &s::zero());
            let query = match k {
                0 => call_undefined(y, vec![s::zero()]),
                1 => at_zero(derivative(&y_t, std::slice::from_ref(t))),
                k => at_zero(derivative(&y_t, &[pair(t, &Expr::integer(k as i64))])),
            };
            f = f.replace(
                &ReplaceQuery::Expr(query),
                &ReplaceValue::Expr(value.clone()),
            );
        }
    }
    f
}

/// `expand_dirac_delta(expr)`. (Nothing in SymPy calls it.)
pub fn expand_dirac_delta(_expr: &Expr) -> ! {
    not_ported("expand_dirac_delta: _lin_eq2dict (sympy.polys)")
}
