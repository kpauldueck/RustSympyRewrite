//! `sympy.integrals.deltafunctions`: integrands with a `DiracDelta`.

use crate::basic::Pattern;
use crate::compare::sorted_default;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints, call};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::power::pow;

use super::engine::{IntegrateHints, integrate_1};
use super::needs;

/// `f.expand(diracdelta=True, wrt=x)`.
fn expand_wrt(f: &Expr, x: &Expr) -> Expr {
    let mut h = Hints::flags(&[("diracdelta", true)]);
    h.set("wrt", HintValue::Expr(x.clone()));
    f.expand(true, &h)
}

/// `DiracDelta(...).is_simple(x)`: whether the argument is linear in `x`.
pub fn is_simple(delta: &Expr, x: &Expr) -> bool {
    needs::as_poly(delta.arg(0), x).is_some_and(|p| p.degree() == 1)
}

/// `change_mul(node, x)`: the DiracDelta to integrate, linear in `x`, and
/// the product of the other factors; without one, `None` and the product
/// with its deltas expanded (`None` if that changes nothing).
pub fn change_mul(node: &Expr, x: &Expr) -> (Option<Expr>, Option<Expr>) {
    let delta = |e: &Expr| e.is_cls(C::DiracDelta);
    let delta_pow = |e: &Expr| e.is_Pow() && delta(e.arg(0));

    let mut new_args = Vec::new();
    let mut dirac = None;

    // Sorting is needed so that we consistently collapse the same delta;
    // However, we must preserve the ordering of non-commutative terms
    let (mut sorted_args, nc) = node.args_cnc(true);
    sorted_default(&mut sorted_args);
    sorted_args.extend(nc);

    for arg in &sorted_args {
        let mut arg = arg.clone();
        if delta_pow(&arg) {
            let less = ops::sub(arg.arg(1), &s::one());
            new_args.push(pow(arg.arg(0), &less));
            arg = arg.arg(0).clone();
        }
        if dirac.is_none() && delta(&arg) && is_simple(&arg, x) {
            dirac = Some(arg);
        } else {
            new_args.push(arg);
        }
    }
    if let Some(dirac) = dirac {
        return (Some(dirac), Some(mul(new_args)));
    }
    // there was no simple dirac
    let new_args: Vec<Expr> = sorted_args
        .iter()
        .map(|arg| {
            if delta(arg) {
                expand_wrt(arg, x)
            } else if delta_pow(arg) {
                pow(&expand_wrt(arg.arg(0), x), arg.arg(1))
            } else {
                arg.clone()
            }
        })
        .collect();
    let nnode = (new_args != sorted_args).then(|| mul(new_args).expand(true, &Hints::default()));
    (None, nnode)
}

/// `deltaintegrate(f, x)`: `None` without a DiracDelta, or when the
/// integral cannot be done here.
pub fn deltaintegrate(f: &Expr, x: &Expr) -> Option<Expr> {
    if !f.has_cls(C::DiracDelta) {
        return None;
    }
    let integrate = |f: &Expr| integrate_1(f, x, &IntegrateHints::default());

    // g(x) = DiracDelta(h(x))
    if f.is_cls(C::DiracDelta) {
        let h = expand_wrt(f, x);
        if h != *f {
            // let's try to integrate the simplified expression
            return Some(integrate(&h));
        }
        // can't simplify the expression
        // FIXME: the second term tells whether is DeltaDirac or Derivative
        // For integrating derivatives of DiracDelta we need the chain rule
        if !is_simple(f, x) {
            return None;
        }
        let arg = f.arg(0);
        return Some(match f.args().get(1) {
            Some(k) if !k.is_cls(C::Zero) => {
                // f.args[0].as_poly().LC()
                if arg.free_symbols() != [x.clone()] {
                    not_ported("DiracDelta(arg, k).args[0].as_poly() in several variables");
                }
                let lc = needs::as_poly(arg, x).expect("is_simple").lc();
                let k = ops::sub(k, &s::one());
                ops::div(&call(C::DiracDelta, vec![arg.clone(), k]), &lc)
            }
            _ => call(C::Heaviside, vec![arg.clone()]),
        });
    }

    if !(f.is_Mul() || f.is_Pow()) {
        return None;
    }
    // g(x) = a*b*c*f(DiracDelta(h(x)))*d*e
    let g = f.expand(true, &Hints::default());
    if *f != g {
        // the expansion worked
        let fh = integrate(&g);
        return (!fh.is_cls(C::Integral)).then_some(fh);
    }
    // no expansion performed, try to extract a simple DiracDelta term
    let (deltaterm, rest_mult) = change_mul(f, x);
    let Some(deltaterm) = deltaterm else {
        return rest_mult
            .filter(Expr::truthy)
            .map(|rest_mult| integrate(&rest_mult));
    };
    let mut rest_mult = rest_mult.expect("the rest of a product");
    let mut deltaterm = expand_wrt(&deltaterm, x);
    if deltaterm.is_Mul() {
        // Take out any extracted factors
        let (d, rest_mult_2) = change_mul(&deltaterm, x);
        let (Some(d), Some(rest_mult_2)) = (d, rest_mult_2) else {
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for *: 'NoneType'",
            )
        };
        deltaterm = d;
        rest_mult = ops::mul(&rest_mult, &rest_mult_2);
    }
    let point = needs::solve(deltaterm.arg(0), x, true)
        .into_iter()
        .next()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"));

    // Return the largest hyperreal term left after
    // repeated integration by parts.  For example,
    //
    //   integrate(y*DiracDelta(x, 1),x) == y*DiracDelta(x,0),  not 0
    //
    // This is so Integral(y*DiracDelta(x).diff(x),x).doit()
    // will return y*DiracDelta(x) instead of 0 or DiracDelta(x),
    // both of which are correct everywhere the value is defined
    // but give wrong answers for nested integration.
    let mut n = match deltaterm.args() {
        [_] => 0,
        args => args[1]
            .p()
            .as_i64()
            .unwrap_or_else(|| not_ported("a derivative of DiracDelta of this order")),
    };
    let mut m = 0;
    while n >= 0 {
        let sign = pow(&s::negative_one(), &Expr::integer(n));
        let mut d = rest_mult.clone();
        for _ in 0..n {
            d = d.diff(x);
        }
        let r = ops::mul(&sign, &d.subs(x, &point));
        if r.is_zero() == Some(true) {
            n -= 1;
            m += 1;
        } else if m == 0 {
            let h = call(C::Heaviside, vec![ops::sub(x, &point)]);
            return Some(ops::mul(&r, &h));
        } else {
            let d = call(C::DiracDelta, vec![x.clone(), Expr::integer(m - 1)]);
            return Some(ops::mul(&r, &d));
        }
    }
    // In some very weak sense, x=0 is still a singularity,
    // but we hope will not be of any practical consequence.
    Some(s::zero())
}

/// `DiracDelta._eval_expand_diracdelta(**hints)`, with `wrt` in the hints.
pub(crate) fn expand_diracdelta(e: &Expr, hints: &Hints) -> Expr {
    let wrt = match hints.get("wrt") {
        Some(HintValue::Expr(x)) => x.clone(),
        None | Some(HintValue::None) => match e.free_symbols().as_slice() {
            [x] => x.clone(),
            _ => raise(
                ErrorKind::TypeError,
                "When there is more than 1 free symbol or variable in the expression, the 'wrt' \
                 keyword is required as a hint to expand when using the DiracDelta hint.",
            ),
        },
        Some(_) => not_ported("expand(diracdelta=True) with this wrt"),
    };
    let arg = e.arg(0);
    let derivative = e.args().get(1).is_some_and(|k| !py_eq(k, &s::zero()));
    if !crate::basic::has(arg, &[Pattern::Expr(wrt.clone())]) || derivative {
        return e.clone();
    }
    crate::error::catch_kind(ErrorKind::PolynomialError, || {
        let argroots = needs::roots(arg, &wrt);
        let mut result = s::zero();
        let darg = ops::abs(&arg.diff(&wrt));
        for (r, m) in argroots {
            if r.is_real() == Some(false) || m != 1 {
                // don't handle non-real and if m != 1 then
                // a polynomial will have a zero in the derivative (darg)
                // at r
                return None;
            }
            let d = call(C::DiracDelta, vec![ops::sub(&wrt, &r)]);
            result = ops::add(&result, &ops::div(&d, &darg.subs(&wrt, &r)));
        }
        Some(result)
    })
    .flatten()
    .unwrap_or_else(|| e.clone())
}
