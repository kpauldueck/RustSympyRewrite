//! `mpmath/calculus/polynomials.py` (`polyval`, `polyroots`) and the secant
//! method of `findroot` from two starting points.

use std::cmp::Ordering;

use crate::ctx::{self, CtxError};
use crate::mpf::MpfError;
use crate::pynum::*;

/// `ctx.polyval(coeffs, x)`.
pub fn polyval(coeffs: &[N], x: &N) -> N {
    let Some((first, rest)) = coeffs.split_first() else {
        return zero();
    };
    rest.iter().fold(first.conv(), |p, c| c + &(x * &p))
}

/// `(0.4+0.9j)**n` as CPython computes it for a small `n` (`c_powi`).
fn start(n: usize) -> N {
    if n > 100 {
        not_ported("polyroots of a polynomial of degree above 101");
    }
    let prod = |a: (f64, f64), b: (f64, f64)| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    let (mut r, mut p) = ((1.0, 0.0), (0.4, 0.9));
    let mut mask = 1;
    while n >= mask {
        if n & mask != 0 {
            r = prod(r, p);
        }
        mask <<= 1;
        p = prod(p, p);
    }
    N::C(r.0, r.1).conv()
}

/// `ctx.polyroots(coeffs, maxsteps, cleanup, extraprec)`: the roots by the
/// Durand-Kerner method, sorted by the size of the imaginary part. Raises
/// `NoConvergence`.
pub fn polyroots(coeffs: &[N], maxsteps: usize, cleanup: bool, extraprec: i64) -> Vec<N> {
    if coeffs.len() <= 1 {
        if !coeffs.first().is_some_and(N::truthy) {
            value_error("Input to polyroots must not be the zero polynomial");
        }
        // Constant polynomial with no roots
        return vec![];
    }
    let tol = eps().pos();
    let roots = ctx::extraprec(extraprec, || {
        let deg = coeffs.len() - 1;
        // Must be monic
        let lead = coeffs[0].conv();
        let coeffs: Vec<N> = if lead == 1 {
            coeffs.iter().map(N::conv).collect()
        } else {
            coeffs.iter().map(|c| c / &lead).collect()
        };
        let mut roots: Vec<N> = (0..deg).map(start).collect();
        let mut err = vec![one(); deg];
        let worst = |err: &[N]| err.iter().cloned().reduce(py_max).expect("deg > 0").abs();
        // Durand-Kerner iteration until convergence
        for _ in 0..maxsteps {
            if worst(&err) < tol {
                break;
            }
            for i in 0..deg {
                let p = roots[i].clone();
                let mut x = polyval(&coeffs, &p);
                for (j, r) in roots.iter().enumerate() {
                    if i == j {
                        continue;
                    }
                    match attempt(|| &x / &(&p - r)) {
                        Ok(v) => x = v,
                        Err(CtxError::Mpf(MpfError::ZeroDivision)) => {}
                        Err(e) => raise(e),
                    }
                }
                roots[i] = &p - &x;
                err[i] = x.abs();
            }
        }
        if worst(&err) >= tol {
            no_convergence(format!("Didn't converge in maxsteps={maxsteps} steps."));
        }
        // Remove small real or imaginary parts
        if cleanup {
            for r in &mut roots {
                *r = if r.abs() < tol {
                    zero()
                } else if r.im().abs() < tol {
                    r.re()
                } else if r.re().abs() < tol {
                    r.im() * N::C(0.0, 1.0)
                } else {
                    continue;
                };
            }
        }
        roots.sort_by(|a, b| {
            let ((i, r), (j, s)) = ((a.im().abs(), a.re()), (b.im().abs(), b.re()));
            if i < j || i == j && r < s {
                Ordering::Less
            } else if i == j && r == s {
                Ordering::Equal
            } else {
                Ordering::Greater
            }
        });
        roots
    });
    roots.iter().map(N::pos).collect()
}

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
