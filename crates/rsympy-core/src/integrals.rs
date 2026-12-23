//! `sympy.integrals.integrals.Integral`: the methods that do not integrate.
//! (Its construction and substitution are in `concrete`, with those of the
//! other `ExprWithLimits`.)

pub mod deltafunctions;
pub mod engine;
pub mod heurisch;
pub mod hooks;
pub mod intpoly;
pub mod laplace;
pub mod manual;
pub mod meijerint;
pub mod prde;
pub mod pyexpr;
pub mod quadrature;
pub mod rationaltools;
pub mod rde;
pub mod risch;
pub mod singularityfunctions;
pub mod transforms;
pub mod trigonometry;

use crate::concrete::{limits, with_limits};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::symbol::dummy;

/// `Integral._eval_is_zero`.
pub(crate) fn eval_is_zero(e: &Expr) -> Option<bool> {
    // This is a very naive and quick test, not intended to do the integral to
    // answer whether it is zero or not, e.g. Integral(sin(x), (x, 0, 2*pi))
    // is zero but this routine should return None for that case. But, like
    // Mul, there are trivial situations for which the integral will be
    // zero so we check for those.
    let f = e.arg(0);
    if f.is_zero() == Some(true) {
        return Some(true);
    }
    let mut got_none = false;
    for l in limits(e) {
        if let [_, a, b] = l.args() {
            let z = if a == b {
                Some(true)
            } else {
                ops::sub(a, b).is_zero()
            };
            match z {
                Some(true) => return Some(true),
                None => got_none = true,
                Some(false) => {}
            }
        }
    }
    let mut free = f.free_symbols();
    for xab in limits(e) {
        let x = xab.arg(0);
        if xab.args().len() == 1 {
            free.push(x.clone());
            continue;
        }
        if xab.args().len() == 2 && !free.contains(x) {
            match xab.arg(1).is_zero() {
                Some(true) => return Some(true),
                None => got_none = true,
                Some(false) => {}
            }
        }
        // take integration symbol out of free since it will be replaced
        // with the free symbols in the limits
        free.retain(|i| i != x);
        // add in the new symbols
        for i in &xab.args()[1..] {
            free.extend(i.free_symbols());
        }
    }
    (f.is_zero() == Some(false) && !got_none).then_some(false)
}

/// `Integral._eval_derivative(sym)`: differentiation under the integral
/// sign.
pub(crate) fn eval_derivative(e: &Expr, sym: &Expr) -> Expr {
    // the order matters if variables of integration appear in the limits
    // so work our way in from the outside to the inside.
    let (limit, inner) = limits(e).split_last().expect("a limit");
    let (x, a, b) = match limit.args() {
        [x, a, b] => (x, Some(a), Some(b)),
        [x, b] => (x, None, Some(b)),
        _ => (limit.arg(0), None, None),
    };
    let mut f = e.arg(0).clone();
    if !inner.is_empty() {
        // f is the argument to an integral
        f = with_limits(C::Integral, &f, inner);
    }

    // assemble the pieces
    let at = |ab: &Expr| -> Expr {
        let dab_dsym = ab.diff(sym);
        if !dab_dsym.truthy() {
            return s::zero();
        }
        let mut f = f.clone();
        if f.is_cls(C::Integral) {
            let lims: Vec<Expr> = limits(&f)
                .iter()
                .map(|l| {
                    if l.args().len() == 1 && l.arg(0) == x {
                        crate::derivative::pair(x, x)
                    } else {
                        l.clone()
                    }
                })
                .collect();
            f = with_limits(C::Integral, f.arg(0), &lims);
        }
        ops::mul(&f.subs(x, ab), &dab_dsym)
    };

    let mut rv = s::zero();
    if let Some(b) = b {
        rv = ops::add(&rv, &at(b));
    }
    if let Some(a) = a {
        rv = ops::sub(&rv, &at(a));
    }
    if limit.args().len() == 1 && sym == x {
        // the dummy variable *is* also the real-world variable
        ops::add(&rv, &f)
    } else {
        // the dummy variable might match sym but it's
        // only a dummy and the actual variable is determined
        // by the limits, so mask off the variable of integration
        // while differentiating
        let u = dummy(Some("u"), &[]);
        let arg = f.subs(x, &u).diff(sym).subs(&u, x);
        if arg.truthy() {
            let lim = crate::concrete::Limit::Seq(vec![Some(x.clone()), a.cloned(), b.cloned()]);
            return ops::add(&rv, &crate::concrete::integral(&arg, &[lim]));
        }
        rv
    }
}

/// `Integral.doit(**hints)`: the answers that need no integration.
pub(crate) fn doit(e: &Expr, hints: &Hints) -> Expr {
    if hints.get("integrals").is_some() && !hints.is_set("integrals") {
        return e.clone();
    }
    // check for the trivial zero
    if e.is_zero() == Some(true) {
        return s::zero();
    }
    not_ported("Integral.doit")
}
