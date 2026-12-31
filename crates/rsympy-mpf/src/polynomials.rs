//! `mpmath.calculus.polynomials`: `polyval` and `polyroots`.

use std::cmp::Ordering;

use rsympy_num::Int;
use rsympy_num::floats::{Divisor, Float, To};

use crate::ctx::{self, Value};
use crate::mpc::{Mpc, mpc_abs};
use crate::mpf::{FZERO, Mpf, Rnd, mpf_lt};
use crate::pynum::{N, eps, no_convergence, one, py_max, value_error, zero};

/// `ctx.polyval(coeffs, x)`.
pub fn polyval(coeffs: &[N], x: &N) -> N {
    let Some((first, rest)) = coeffs.split_first() else {
        return zero();
    };
    rest.iter().fold(first.conv(), |p, c| c + x * &p)
}

/// `ctx.mpc((0.4+0.9j)**n)`, the power as CPython's `c_powu` has it, or its
/// `_Py_c_pow` above 100.
fn start(n: usize) -> N {
    let times = |a: (f64, f64), b: (f64, f64)| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    if n > 100 {
        let (re, im) =
            crate::pyfloat::complex_pow_float(0.4, 0.9, n as f64).expect("less than one");
        return N::C(re, im).conv().pos();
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

/// The iteration of [`polyroots`] until it converges, or doesn't.
fn durand_kerner(coeffs: &[N], roots: &mut [N], tol: &N, maxsteps: i64) -> bool {
    let deg = roots.len();
    let mut err = vec![one(); deg];
    let worst = |err: &[N]| err.iter().cloned().reduce(py_max).expect("a root").abs();
    for _ in 0..maxsteps {
        if worst(&err) < *tol {
            break;
        }
        for i in 0..deg {
            let p = roots[i].clone();
            let mut x = polyval(coeffs, &p);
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
    worst(&err) < *tol
}

/// [`durand_kerner`] with floats that stay on the stack: the same steps with
/// the same rounding.
struct Quick {
    coeffs: Vec<Mpc>,
    roots: Vec<Mpc>,
    /// The tolerance is `2**tol`.
    tol: i64,
    maxsteps: i64,
    prec: u64,
}

impl Quick {
    fn new(coeffs: &[N], roots: &[N], tol: &N, maxsteps: i64) -> Option<Quick> {
        let (prec, rnd) = ctx::prec_rounding();
        let tol = tol.raw_mpf();
        if !(70..=500).contains(&prec) || rnd != Rnd::Nearest || !tol.man.is_one() {
            return None;
        }
        let parts = |x: &N| match x.value() {
            Value::Mpf(x) => (x, FZERO),
            Value::Mpc(z) => z,
        };
        Some(Quick {
            coeffs: coeffs.iter().map(parts).collect(),
            roots: roots.iter().map(parts).collect(),
            tol: tol.exp.as_i64()?,
            maxsteps,
            prec: prec as u64,
        })
    }

    /// The roots, and whether it converged. `None` if a number doesn't fit.
    fn run(&self) -> Option<(Vec<N>, bool)> {
        // (10 more bits, of at most `Float::BITS`)
        match (self.prec + 12).div_ceil(64) {
            0..=2 => self.steps::<2>(),
            3 => self.steps::<3>(),
            4 => self.steps::<4>(),
            5 => self.steps::<5>(),
            6 => self.steps::<6>(),
            _ => self.steps::<8>(),
        }
    }

    fn steps<const W: usize>(&self) -> Option<(Vec<N>, bool)> {
        type Pair<const W: usize> = (Float<W>, Float<W>);
        let of = |x: &Mpf| {
            if x.man.is_zero() && *x != FZERO {
                return None;
            }
            Float::<W>::of(x.sign == 1, &x.man, x.exp.as_i64()?)
        };
        let pairs = |v: &[Mpc]| -> Option<Vec<Pair<W>>> {
            v.iter().map(|z| Some((of(&z.0)?, of(&z.1)?))).collect()
        };
        let mpf = |x: &Float<W>| {
            let (negative, man, exp, bc) = x.parts();
            Mpf {
                sign: u8::from(negative),
                man,
                exp: exp.into(),
                bc,
            }
        };
        let mpc = |z: &Pair<W>| (mpf(&z.0), mpf(&z.1));
        let (prec, wp) = (self.prec, self.prec + 10);
        // |z| < 2**tol
        let small = |z: &Pair<W>| {
            let squares = Float::dot((&z.0, &z.0), (&z.1, &z.1), prec + 4, To::Down);
            if squares.is_zero() {
                return true;
            }
            let size = squares.size() - 2 * self.tol;
            if size == 0 && squares.top() == u64::MAX {
                // (the root may be rounded up)
                let tol = Mpf {
                    sign: 0,
                    man: Int::ONE,
                    exp: self.tol.into(),
                    bc: 1,
                };
                return mpf_lt(&mpc_abs(&mpc(z), prec as i64, Rnd::Nearest), &tol);
            }
            size <= 0
        };
        let (coeffs, mut roots) = (pairs(&self.coeffs)?, pairs(&self.roots)?);
        let (first, rest) = coeffs.split_first()?;
        let mut done = vec![false; roots.len()];
        for _ in 0..self.maxsteps {
            if done.iter().all(|d| *d) {
                break;
            }
            for i in 0..roots.len() {
                let p = roots[i];
                // polyval
                let mut x = *first;
                for c in rest {
                    let re = Float::dot_sub((&p.0, &x.0), (&p.1, &x.1), prec, To::Nearest);
                    let im = Float::dot((&p.0, &x.1), (&p.1, &x.0), prec, To::Nearest);
                    x = (
                        c.0.add(&re, prec, To::Nearest),
                        c.1.add(&im, prec, To::Nearest),
                    );
                }
                for (j, root) in roots.iter().enumerate() {
                    if i == j {
                        continue;
                    }
                    let c = p.0.sub(&root.0, prec, To::Nearest);
                    let d = p.1.sub(&root.1, prec, To::Nearest);
                    if c.is_zero() && d.is_zero() {
                        continue;
                    }
                    // mpc_div
                    let mag = Float::dot((&c, &c), (&d, &d), wp, To::Down);
                    let t = Float::dot((&x.0, &c), (&x.1, &d), wp, To::Down);
                    let u = Float::dot_sub((&x.1, &c), (&x.0, &d), wp, To::Down);
                    let mag = Divisor::new(mag);
                    x = (
                        mag.divides(&t, prec, To::Nearest),
                        mag.divides(&u, prec, To::Nearest),
                    );
                }
                let next = (
                    p.0.sub(&x.0, prec, To::Nearest),
                    p.1.sub(&x.1, prec, To::Nearest),
                );
                if [&next.0, &next.1]
                    .iter()
                    .any(|x| x.size().unsigned_abs() >> 48 != 0)
                {
                    return None;
                }
                roots[i] = next;
                done[i] = small(&x);
            }
        }
        let roots = roots.iter().map(|z| N::from(mpc(z))).collect();
        Some((roots, done.iter().all(|d| *d)))
    }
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
        let quick = Quick::new(&coeffs, &roots, &tol, maxsteps);
        let converged = if let Some((found, converged)) = quick.and_then(|q| q.run()) {
            roots = found;
            converged
        } else {
            durand_kerner(&coeffs, &mut roots, &tol, maxsteps)
        };
        if !converged {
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

#[cfg(test)]
mod tests {
    use super::*;

    /// The quick iteration against the general one.
    #[test]
    fn roots_on_the_stack() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |n: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 20) % n
        };
        for round in 0..120 {
            let deg = 2 + next(9) as usize;
            let mut number = || match next(8) {
                0..=2 => N::I(Int::ZERO),
                3 => N::C(next(9) as f64 / 4.0 - 1.0, next(9) as f64 / 8.0),
                _ => N::I(Int::from(next(1 << (1 + round % 30)) as i64 - 3)),
            };
            let mut coeffs: Vec<N> = (0..=deg).map(|_| number()).collect();
            coeffs[0] = one();
            let steps = [50, 7][round % 2];
            ctx::extraprec([20, 80, 150, 230, 300, 420][round % 6], || {
                let coeffs: Vec<N> = coeffs.iter().map(N::conv).collect();
                let tol = N::F(0.5f64.powi(50)).conv();
                let mut roots: Vec<N> = (0..deg).map(start).collect();
                let quick = Quick::new(&coeffs, &roots, &tol, steps).expect("fits");
                let (found, converged) = quick.run().expect("fits");
                assert_eq!(converged, durand_kerner(&coeffs, &mut roots, &tol, steps));
                let raw = |v: &[N]| -> Vec<Value> { v.iter().map(N::value).collect() };
                assert_eq!(format!("{:?}", raw(&found)), format!("{:?}", raw(&roots)));
            });
        }
    }
}
