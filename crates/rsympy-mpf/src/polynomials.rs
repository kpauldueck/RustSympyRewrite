//! `mpmath.calculus.polynomials`: `polyval` and `polyroots`.

use std::cmp::Ordering;

use crate::ctx;
use crate::pynum::{N, eps, no_convergence, one, py_max, value_error, zero};

/// `ctx.polyval(coeffs, x)`.
pub fn polyval(coeffs: &[N], x: &N) -> N {
    let Some((first, rest)) = coeffs.split_first() else {
        return zero();
    };
    rest.iter().fold(first.conv(), |p, c| c + x * &p)
}

/// `ctx.mpc((0.4+0.9j)**n)`, the power as CPython's `c_powu` has it.
fn start(n: usize) -> N {
    let times = |a: (f64, f64), b: (f64, f64)| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    if n > 100 {
        crate::pynum::not_ported("polyroots of a degree over 101");
    }
    let (mut r, mut p) = ((1.0, 0.0), (0.4, 0.9));
    let mut mask = 1;
    while n >= mask {
        if n & mask != 0 {
            r = times(r, p);
        }
        mask <<= 1;
        p = times(p, p);
    }
    // (the constructor rounds, `convert` does not)
    N::C(r.0, r.1).conv().pos()
}

/// Sorts by `lt`, stably.
pub fn sort_by_lt(v: &mut [N], lt: impl Fn(&N, &N) -> bool) {
    v.sort_by(|a, b| {
        if lt(a, b) {
            Ordering::Less
        } else if lt(b, a) {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    });
}

/// `ctx.polyroots(coeffs, maxsteps, cleanup, extraprec)`: the roots by the
/// Durand-Kerner method.
pub fn polyroots(coeffs: &[N], maxsteps: i64, cleanup: bool, extraprec: i64) -> Vec<N> {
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
        let worst = |err: &[N]| err.iter().cloned().reduce(py_max).expect("a root").abs();
        // Durand-Kerner iteration until convergence
        for _ in 0..maxsteps {
            if worst(&err) < tol {
                break;
            }
            for i in 0..deg {
                let p = roots[i].clone();
                let mut x = polyval(&coeffs, &p);
                for (j, root) in roots.iter().enumerate() {
                    if i != j {
                        let d = &p - root;
                        // (except ZeroDivisionError: continue)
                        if d.truthy() {
                            x = x / d;
                        }
                    }
                }
                roots[i] = p - &x;
                err[i] = x.abs();
            }
        }
        if worst(&err) >= tol {
            no_convergence(format!("Didn't converge in maxsteps={maxsteps} steps."));
        }
        // Remove small real or imaginary parts
        if cleanup {
            for r in &mut roots {
                if r.abs() < tol {
                    *r = zero();
                } else if r.im().abs() < tol {
                    *r = r.re();
                } else if r.re().abs() < tol {
                    *r = r.im() * N::C(0.0, 1.0);
                }
            }
        }
        sort_by_lt(&mut roots, |a, b| {
            let (ia, ib) = (a.im().abs(), b.im().abs());
            ia < ib || (ia == ib && a.re() < b.re())
        });
        roots
    });
    roots.iter().map(N::pos).collect()
}
