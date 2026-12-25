//! The secant method of mpmath's `findroot` from two starting points.

use crate::ctx;
use crate::pynum::*;

/// `ctx.findroot(f, x0)` or `ctx.findroot(f, (x0, x1))`, by the secant
/// method. Raises `ValueError` where Python raises that or an
/// `UnboundLocalError`.
pub fn findroot(f: &dyn Fn(&N) -> N, x0: &N, x1: Option<&N>) -> N {
    ctx::workprec(ctx::prec() + 20, || {
        let tol = eps() * 1024;
        let mut x0 = x0.conv();
        let mut x1 = x1.map_or_else(|| &x0 + 0.25, N::conv);
        // (`f(*x0)` with two arguments is a TypeError: only f(x0[0]))
        let mut f0 = f(&x0);
        if f0.abs() == 0 {
            return x0;
        }
        let mut found = false;
        for _ in 0..30 {
            let f1 = f(&x1);
            let l = &x1 - &x0;
            if !l.truthy() {
                break;
            }
            let s = (&f1 - &f0) / &l;
            if !s.truthy() {
                break;
            }
            let x2 = &x1 - &(&f1 / &s);
            (x0, x1) = (x1, x2);
            f0 = f1;
            found = true;
            if l.abs() < &tol * &py_max(N::from(1), x1.abs()) {
                break;
            }
        }
        if !found {
            value_error("Could not find root using the given solver.");
        }
        if f(&x1).abs().pow(2) > tol {
            value_error("Could not find root within given tolerance.");
        }
        x1
    })
}
