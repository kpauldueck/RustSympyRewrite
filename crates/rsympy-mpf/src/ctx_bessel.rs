//! `mpmath/functions/bessel.py`: the Bessel functions, the Airy functions
//! and the zeros of Bessel functions, with the root finders of
//! `calculus/optimization.py` they use.

// Python idioms the ports keep: `0 * x` makes a zero of the type of `x`,
// and nan makes `a < b` and `b >= a` differ.
#![allow(clippy::erasing_op, clippy::cloned_ref_to_slice_refs)]
#![allow(clippy::manual_range_contains, clippy::neg_cmp_op_on_partial_ord)]

use crate::ctx::{self, prec, set_prec, workprec};
use crate::ctx_hyper::{Kw, Term, hypercomb};
use crate::pynum::*;
use crate::{ns, term};

/// `ctx.prec + m` as the `prec` argument of `fmul`: infinite is exact.
fn prec_plus(m: &N) -> i64 {
    let p = m + prec();
    // (`max(0, nan)` is 0)
    if p == inf() || isnan(&p) {
        return EXACT;
    }
    p.small().max(0)
}

/// `ctx._besselj(n, z)`.
fn besselj_int(n: i64, z: &N) -> N {
    let (prec, rnd) = ctx::prec_rounding();
    match z.value() {
        ctx::Value::Mpf(x) => N::from(crate::libhyper::mpf_besseljn(n, &x, prec, rnd)),
        ctx::Value::Mpc(x) => N::from(crate::libhyper::mpc_besseljn(n, &x, prec, rnd)),
    }
}

/// `n` as a Python int when it is integral, as `besselj` converts it.
fn int_order(n: &N) -> (N, bool) {
    if matches!(n, N::I(_)) {
        return (n.clone(), true);
    }
    let n = n.conv();
    if isint(&n) {
        (N::I(n.re().int()), true)
    } else {
        (n, false)
    }
}

/// `ctx.besselj(n, z, derivative)` for a nonnegative int `derivative`.
pub fn besselj(n: &N, z: &N, derivative: i64) -> N {
    let (n, n_isint) = int_order(n);
    if n_isint && n < 0 {
        return N::from(-1).pow(-&n) * besselj(&-&n, z, derivative);
    }
    let z = &z.conv();
    let m = mag(z);
    if derivative != 0 {
        // Integer order derivative
        // TODO: the integer formula is not always the best
        let d = derivative;
        let v = workprec(prec(), || {
            set_prec(prec() + 15);
            let terms: Vec<N> = (0..=d)
                .map(|k| {
                    let b = ok(crate::ctx_gamma::binomial(
                        &mpf_int(d).value(),
                        &mpf_int(k).value(),
                    ));
                    N::from(-1).pow(k) * N::V(b) * besselj(&(2 * N::from(k) + &n - d), z, 0)
                })
                .collect();
            fsum(&terms)
        });
        return (v * mpf_int(2).pow(-d)).pos();
    }
    // Fast case: J_n(x), n int, appropriate magnitude for fixed-point calculation
    if n_isint && m.abs() < 10 && n.abs() < 20 {
        return besselj_int(n.small(), z);
    }
    let v = if !z.truthy() {
        if !n.truthy() {
            one() + &n + z
        } else if n.conv().re() > 0 {
            &n * z
        } else {
            inf() + z + &n
        }
    } else {
        workprec(prec(), || {
            // XXX: workaround for accuracy in low level hypergeometric series
            // when alternating, large arguments
            let e = 3 * m.abs();
            let p = N::from(prec());
            let e = if p < e { p } else { e };
            set_prec(prec() + e.small());
            let w = fmul(z, &N::from(0.5), EXACT);
            let h = |p: &[N]| {
                let n = &p[0];
                let r = fneg(&fmul(&w, &w, prec_plus(&m)), EXACT);
                vec![term!([&w], [n], [], [n + 1], [], [n + 1], r)]
            };
            hypercomb(&h, &[n.clone()], &Kw::default())
        })
    };
    v.pos()
}

/// `ctx.besseli(n, z)`.
pub fn besseli(n: &N, z: &N) -> N {
    let n = &n.conv();
    let z = &z.conv();
    if !z.truthy() {
        if !n.truthy() {
            // I(0,0) = 1
            return 1 + n + z;
        }
        if isint(n) {
            return 0 * (n + z);
        }
        let r = n.re();
        return if r == 0 {
            nan() * (n + z)
        } else if r > 0 {
            0 * (n + z)
        } else {
            inf() + (n + z)
        };
    }
    let m = mag(z);
    let h = |p: &[N]| {
        let n = &p[0];
        let w = fmul(z, &N::from(0.5), EXACT);
        let r = fmul(&w, &w, prec_plus(&m));
        vec![term!([&w], [n], [], [n + 1], [], [n + 1], r)]
    };
    hypercomb(&h, &[n.clone()], &Kw::default())
}

/// `ctx.bessely(n, z, derivative)`.
pub fn bessely(n: &N, z: &N, derivative: i64) -> N {
    let (mut n, z) = (n.conv(), &z.conv());
    wrapped(|| {
        if !z.truthy() {
            if derivative != 0 {
                // Not implemented
                value_error("");
            }
            if !n.truthy() {
                // ~ log(z/2)
                return -inf() + (&n + z);
            }
            if n.im().truthy() {
                return nan() * (&n + z);
            }
            let r = n.re();
            let q = &n + 0.5;
            if isint(&q) {
                if n > 0 {
                    return -inf() + (&n + z);
                }
                return 0 * (&n + z);
            }
            if r < 0 && floor(&q).int().is_odd() {
                return inf() + (&n + z);
            }
            return ninf() + (&n + z);
        }
        // XXX: use hypercomb
        set_prec(prec() + 10);
        let d = nint_distance(&n).1;
        if d < -prec() {
            let h = eps();
            set_prec(prec() * 2);
            n = &n + h;
        } else if d < 0 {
            set_prec(prec() - d.small());
        }
        // TODO: avoid cancellation for imaginary arguments
        let (cos, sin) = cospi_sinpi(&n);
        (besselj(&n, z, derivative) * cos - besselj(&-&n, z, derivative)) / sin
    })
}

/// `ctx.besselk(n, z)`.
pub fn besselk(n: &N, z: &N) -> N {
    let (n, z) = (n.conv(), &z.conv());
    wrapped(|| {
        if !z.truthy() {
            return inf();
        }
        let m = mag(z);
        let small = m < 1;
        if !small {
            set_prec(prec() + m.small());
        }
        let h = |p: &[N]| {
            let n = &p[0];
            if small {
                // Represent as limit definition
                let r = (z / 2).pow(2);
                vec![
                    term!([z, 2], [-n, n - 1], [n], [], [], [1 - n], &r),
                    term!([z, 2], [n, -n - 1], [-n], [], [], [1 + n], &r),
                ]
            } else {
                // We could use the limit definition always, but it leads
                // to very bad cancellation (of exponentially large terms)
                // for large real z
                // Instead represent in terms of 2F0
                vec![term!(
                    [pi() / 2, z, exp(&-z)],
                    [0.5, -0.5, 1],
                    [],
                    [],
                    [n + 0.5, 0.5 - n],
                    [],
                    -1 / (2 * z)
                )]
            }
        };
        hypercomb(&h, &[n.clone()], &Kw::default())
    })
}

/// `ctx.hankel1(n, x)`.
pub fn hankel1(n: &N, x: &N) -> N {
    let (n, x) = (n.conv(), x.conv());
    wrapped(|| besselj(&n, &x, 0) + j() * bessely(&n, &x, 0))
}

/// `ctx.hankel2(n, x)`.
pub fn hankel2(n: &N, x: &N) -> N {
    let (n, x) = (n.conv(), x.conv());
    wrapped(|| besselj(&n, &x, 0) - j() * bessely(&n, &x, 0))
}

// ---------------------------------------------------------------------
// Airy functions

fn cbrt(n: i64) -> N {
    N::V(ok(ctx::builtin(ctx::Builtin::Cbrt, &mpf_int(n).value())))
}

fn nthroot(x: &N, n: i64) -> N {
    N::V(ok(ctx::nthroot(&x.value(), n)))
}

/// `ctx.gamma(ctx.mpf(n)/3)`.
fn gamma_third(n: i64) -> N {
    gamma(&(mpf_int(n) / 3))
}

/// `_airyai_C1`, `_airyai_C2`. (mpmath keeps them at the highest precision
/// they were asked for; here they are computed each time, as in a fresh
/// context.)
fn airyai_c() -> (N, N) {
    (
        1 / (cbrt(9) * gamma_third(2)),
        -1 / (cbrt(3) * gamma_third(1)),
    )
}

/// `_airybi_C1`, `_airybi_C2`.
fn airybi_c() -> (N, N) {
    let r = nthroot(&N::from(3), 6);
    (1 / (&r * gamma_third(2)), &r / gamma_third(1))
}

/// Whether `z` is infinite or nan (`not ctx.isnormal(z) and z`).
fn special(z: &N) -> bool {
    !ctx::isnormal(&z.value()) && z.truthy()
}

fn airy_extraprec(z: &N) -> i64 {
    if z.truthy() {
        (1.5 * mag(z)).small().max(0)
    } else {
        0
    }
}

/// `f()` with `extra` more bits.
fn with_extra(extra: i64, f: impl FnOnce() -> N) -> N {
    workprec(prec() + extra, f)
}

/// `ctx.airyai(z, derivative)` for `derivative` 0 or 1.
pub fn airyai(z: &N, derivative: i64) -> N {
    let z = &z.conv();
    // Values at infinities
    if special(z) {
        if (derivative == 0 && *z == inf()) || *z == ninf() {
            return 1 / z;
        }
        // TODO: limits
        value_error("essential singularity of Ai(z)");
    }
    // Account for exponential scaling
    let extra = airy_extraprec(z);
    let asym = z.re() > 4;
    let h = |_: &[N]| -> Vec<Term> {
        // http://functions.wolfram.com/03.05.06.0022.01
        if asym {
            let (mut r, mut u) = (zero(), zero());
            with_extra(extra, || {
                let w = z.pow(1.5);
                r = -0.75 / &w;
                u = -2 * &w / 3;
                w
            });
            if derivative == 1 {
                let c = -exp(&u) / (2 * sqrt(&pi())) * nthroot(z, 4);
                return vec![term!([&c], [1], [], [], [(-1, 6), (7, 6)], [], &r)];
            }
            let c = exp(&u) / (2 * sqrt(&pi()) * nthroot(z, 4));
            return vec![term!([&c], [1], [], [], [(1, 6), (5, 6)], [], &r)];
        }
        // http://functions.wolfram.com/03.05.26.0001.01
        let w = with_extra(extra, || z.pow(3) / 9);
        let (c1, c2) = airyai_c();
        airy_terms(derivative, z, &w, &c1, &c2)
    };
    hypercomb(&h, &[], &Kw::default())
}

/// The two `0F1` terms of `Ai`, `Bi` and their derivatives.
fn airy_terms(derivative: i64, z: &N, w: &N, c1: &N, c2: &N) -> Vec<Term> {
    if derivative == 1 {
        vec![
            term!([c1 * 0.5, z], [1, 2], [], [], [], [(5, 3)], w),
            term!([c2], [1], [], [], [], [(1, 3)], w),
        ]
    } else {
        vec![
            term!([c1], [1], [], [], [], [(2, 3)], w),
            term!([z * c2], [1], [], [], [], [(4, 3)], w),
        ]
    }
}

/// `ctx.airybi(z, derivative)` for `derivative` 0 or 1.
pub fn airybi(z: &N, derivative: i64) -> N {
    let z = &z.conv();
    // Values at infinities
    if special(z) {
        if *z == inf() {
            return z.clone();
        }
        if derivative == 0 && *z == ninf() {
            return 1 / z;
        }
        value_error("essential singularity of Bi(z)");
    }
    let extra = airy_extraprec(z);
    let h = |_: &[N]| -> Vec<Term> {
        let w = with_extra(extra, || z.pow(3) / 9);
        let (c1, c2) = airybi_c();
        airy_terms(derivative, z, &w, &c1, &c2)
    };
    hypercomb(&h, &[], &Kw::default())
}

// ---------------------------------------------------------------------
// root finding

/// `ctx.findroot(f, x0, solver='secant')`.
pub fn findroot_secant(f: &dyn Fn(&N) -> N, x0: &N) -> N {
    workprec(prec() + 20, || {
        let tol = eps() * 1024;
        let mut x0 = x0.conv();
        // happily return starting point if it's a root
        if f(&x0).abs() == 0 {
            return x0;
        }
        let mut x1 = &x0 + 0.25;
        let mut f0 = f(&x0);
        let mut root = None;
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
            let x2 = &x1 - &f1 / &s;
            (x0, x1) = (x1, x2);
            f0 = f1;
            root = Some(x1.clone());
            if l.abs() < &tol * py_max(N::from(1), x1.abs()) {
                break;
            }
        }
        let Some(x) = root else {
            value_error("Could not find root using the given solver.")
        };
        if f(&x).abs().pow(2) > tol {
            value_error("Could not find root within given tolerance.");
        }
        x
    })
}

/// `find_in_interval(ctx, f, (a, b))`: the Illinois method.
fn find_in_interval(f: &dyn Fn(&N) -> N, a: &N, b: &N) -> N {
    workprec(prec() + 20, || {
        let tol = eps() * 1024;
        let (mut a, mut b) = (a.conv(), b.conv());
        // (`f(*x0)` with two arguments is a TypeError: only f(x0[0]))
        if f(&a).abs() == 0 {
            return a;
        }
        let (mut fa, mut fb) = (f(&a), f(&b));
        let mut root = None;
        for _ in 0..30 {
            let l = &b - &a;
            if l == 0 {
                break;
            }
            let s = (&fb - &fa) / &l;
            let z = &a - &fa / &s;
            let fz = f(&z);
            if fz.abs() < tol {
                root = Some(z);
                break;
            }
            if &fz * &fb < 0 {
                // root in [z, b]
                (a, fa) = (b, fb);
                (b, fb) = (z, fz);
            } else {
                // root in [a, z]
                (b, fb) = (z, fz);
                fa = 0.5 * &fa;
            }
            let x = (&a + &b) / 2;
            root = Some(x.clone());
            if l.abs() < &tol * py_max(N::from(1), x.abs()) {
                break;
            }
        }
        root.unwrap_or_else(|| value_error("Could not find root using the given solver."))
    })
}

/// `mcmahon(ctx, kind, prime, v, m)` for `prime` 0: McMahon's expansion of
/// the `m`th zero, with an error estimate.
fn mcmahon(kind: u8, v: &N, m: i64) -> (N, N) {
    let u = 4 * v.pow(2);
    let k = if kind == 1 { 1 } else { 3 };
    let b = (N::from(4 * m) + 2 * v - k) * pi() / 4;
    let b8 = |p: i64| (8 * &b).pow(p);
    let terms = [
        b.clone(),
        -(&u - 1) / (8 * &b),
        -4 * (&u - 1) * (7 * &u - 31) / (3 * b8(3)),
        -32 * (&u - 1) * (83 * u.pow(2) - 982 * &u + 3779) / (15 * b8(5)),
        -64 * (&u - 1) * (6949 * u.pow(3) - 153855 * u.pow(2) + 1585743 * &u - 6277237)
            / (105 * b8(7)),
    ];
    let mut s = terms[0].clone();
    for i in 1..terms.len() {
        if terms[i].abs() < terms[i - 1].abs() {
            s = s + &terms[i];
        }
    }
    // (the loop always ends with i == len(terms) - 1)
    (s, terms[terms.len() - 1].abs())
}

/// `generalized_bisection(ctx, f, a, b, n)`.
fn generalized_bisection(f: &dyn Fn(&N) -> N, a: &N, b: &N, n: i64) -> Vec<(N, N)> {
    let (a, b) = (a.conv().pos(), b.conv().pos());
    let mut count = n + 1;
    loop {
        let step = (&b - &a) / mpf_int(count - 1);
        let mut points: Vec<N> = (0..count).map(|i| i * &step + &a).collect();
        *points.last_mut().expect("two points") = b.clone();
        let signs: Vec<N> = points.iter().map(|x| sign(&f(x))).collect();
        let ok: Vec<(N, N)> = (0..points.len() - 1)
            .filter(|&i| &signs[i] * &signs[i + 1] == -1)
            .map(|i| (points[i].clone(), points[i + 1].clone()))
            .collect();
        if ok.len() as i64 == n {
            return ok;
        }
        count *= 2;
    }
}

/// `ctx.besseljzero(v, m)` (`kind` 1) and `ctx.besselyzero(v, m)` (2).
pub fn bessel_zero(kind: u8, v: &N, m: i64) -> N {
    let p = prec();
    let isoltol = 0.01;
    let mags = py_max(py_max(N::from(p), mag(v)), mag(&N::from(m)));
    let r = workprec((mags + 10).small(), || {
        let v = &v.conv().pos();
        if *v < 0 {
            value_error("v cannot be negative");
        }
        if m < 1 {
            value_error("m cannot be less than 1");
        }
        let f = |x: &N| {
            if kind == 1 {
                besselj(v, x, 0)
            } else {
                bessely(v, x, 0)
            }
        };
        let (r, err) = mcmahon(kind, v, m);
        if err < isoltol {
            return find_in_interval(&f, &(&r - isoltol), &(&r + isoltol));
        }
        let low = N::from(if kind == 1 { 2.4 } else { 0.8 });
        let mut n = m + 1;
        loop {
            let (r1, err) = mcmahon(kind, v, n);
            if err < isoltol {
                let (r2, _) = mcmahon(kind, v, n + 1);
                let ab = generalized_bisection(&f, &low, &(0.5 * (r1 + r2)), n);
                let (a, b) = &ab[m as usize - 1];
                return find_in_interval(&f, a, b);
            }
            n *= 2;
        }
    });
    r.pos()
}
