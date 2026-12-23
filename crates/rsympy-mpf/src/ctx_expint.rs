//! `mpmath/functions/expintegrals.py`: the error functions, `gammainc`,
//! `betainc` and the exponential, logarithmic, trigonometric and Fresnel
//! integrals.

// Python idioms the ports keep: `0 * x` makes a zero of the type of `x`,
// and nan makes `a < b` and `b >= a` differ.
#![allow(clippy::erasing_op, clippy::cloned_ref_to_slice_refs)]
#![allow(clippy::manual_range_contains, clippy::neg_cmp_op_on_partial_ord)]

use std::cell::Cell;

use crate::ctx::{self, CtxError, Value, prec, set_prec, workprec};
use crate::ctx_bessel::findroot_secant;
use crate::ctx_hyper::{Kw, beta, force_series, hyp1f1, hyp1f2, hyp2f1, hypercomb, hyperu};
use crate::libhyper as lib;
use crate::mpf::{MpfError, MpfResult, Rnd};
use crate::pynum::*;
use crate::{mpc::Mpc, mpf::FZERO, mpf::Mpf, ns, term};

/// A function made by `_wrap_libmp_function`.
pub(crate) fn wrap(
    x: &N,
    real: fn(&Mpf, i64, Rnd) -> MpfResult<Mpf>,
    complex: fn(&Mpc, i64, Rnd) -> MpfResult<Mpc>,
) -> N {
    let (prec, rnd) = ctx::prec_rounding();
    match x.value() {
        Value::Mpf(x) => match real(&x, prec, rnd) {
            Ok(v) => N::from(v),
            Err(MpfError::ComplexResult(m)) => {
                if ctx::trap_complex() {
                    raise(MpfError::ComplexResult(m));
                }
                N::from(ok(complex(&(x, FZERO), prec, rnd)))
            }
            Err(e) => raise(e),
        },
        Value::Mpc(z) => N::from(ok(complex(&z, prec, rnd))),
    }
}

/// `f` of the real number `z` (or of the real part of an mpc with zero
/// imaginary part, as an mpc); `None` for other complex numbers.
fn real_case(z: &N, f: fn(&Mpf, i64, Rnd) -> MpfResult<Mpf>) -> Option<N> {
    let (prec, rnd) = ctx::prec_rounding();
    match z.value() {
        Value::Mpf(x) => Some(N::from(ok(f(&x, prec, rnd)))),
        Value::Mpc((re, im)) if im == FZERO => Some(N::from((ok(f(&re, prec, rnd)), FZERO))),
        Value::Mpc(_) => None,
    }
}

/// `ctx.square_exp_arg(z, mult)`.
fn square_exp_arg(z: &N, mult: i64) -> N {
    let z2 = fmul(z, z, prec() * 4 + 20);
    if mult == 1 {
        z2
    } else {
        fmul(&z2, &N::from(mult), EXACT)
    }
}

/// `2/sqrt(pi) * z * hyp1f1((1,2),(3,2),z2)`, imaginary for an imaginary
/// `z`.
fn erf_series(z: &N, mult: i64) -> N {
    let z2 = square_exp_arg(z, mult);
    let v = 2 / sqrt(&pi()) * z * hyp1f1((1, 2), (3, 2), &z2);
    if !z.re().truthy() { v.im() * j() } else { v }
}

fn erf_complex(z: &N) -> N {
    wrapped(|| erf_series(z, -1))
}

/// `ctx.erf(z)`.
pub fn erf(z: &N) -> N {
    real_case(z, lib::mpf_erf).unwrap_or_else(|| erf_complex(&z.conv()))
}

/// `ctx.erfc(z)`.
pub fn erfc(z: &N) -> N {
    let z = &z.conv();
    real_case(z, lib::mpf_erfc).unwrap_or_else(|| {
        wrapped(|| {
            let v = if z.re() > 2 {
                let z2 = square_exp_arg(z, 1);
                let nz2 = fneg(&z2, EXACT);
                exp(&nz2) / sqrt(&pi()) * hyperu((1, 2), (1, 2), &z2)
            } else {
                1 - erf_complex(z)
            };
            if !z.re().truthy() {
                1 + v.im() * j()
            } else {
                v
            }
        })
    })
}

/// `ctx.erfi(z)`.
pub fn erfi(z: &N) -> N {
    let z = &z.conv();
    wrapped(|| {
        if !z.truthy() {
            return z.clone();
        }
        erf_series(z, 1)
    })
}

/// `ctx.erfinv(x)`.
pub fn erfinv(x: &N) -> N {
    let x = x.conv();
    wrapped(|| {
        let xre = x.re();
        if xre != x || xre < -1 || xre > 1 {
            value_error("erfinv(x) is defined only for -1 <= x <= 1");
        }
        let x = xre;
        if !x.truthy() {
            return x;
        }
        if x == 1 {
            return inf();
        }
        if x == -1 {
            return ninf();
        }
        let a = if x.abs() < 0.9 {
            0.53728 * x.pow(3) + 0.813198 * &x
        } else {
            // An asymptotic formula
            let u = ln(&(2 / pi() / (x.abs() - 1).pow(2)));
            sign(&x) * sqrt(&(&u - ln(&u))) / sqrt(&N::from(2))
        };
        set_prec(prec() + 10);
        findroot_secant(&|t| erf(t) - &x, &a)
    })
}

/// `ctx.betainc(a, b, x1, x2, regularized)`.
pub fn betainc(a: &N, b: &N, x1: &N, x2: &N, regularized: bool) -> N {
    let (mut a, b, x1, x2) = (a.conv(), b.conv(), x1.conv(), x2.conv());
    wrapped(|| {
        let f = |a: &N, x: &N| x.pow(a) * hyp2f1(a, 1 - &b, a + 1, x);
        let v = if x1 == x2 {
            N::from(0)
        } else if !x1.truthy() {
            if x1 == 0 && x2 == 1 {
                beta(&a, &b)
            } else {
                f(&a, &x2) / &a
            }
        } else {
            let (m, d) = nint_distance(&a);
            if !m.is_positive() {
                if d < -prec() {
                    let h = eps();
                    set_prec(prec() * 2);
                    a = &a + h;
                } else if d < -4 {
                    set_prec(prec() - d.small());
                }
            }
            let s1 = f(&a, &x2);
            let s2 = f(&a, &x1);
            (s1 - s2) / &a
        };
        if regularized { v / beta(&a, &b) } else { v }
    })
}

thread_local! {
    /// The depth of calls of [`gammainc`]: some infinite limits recurse
    /// without end.
    static DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// `ctx.gammainc(z, a, b, regularized)`.
pub fn gammainc(z: &N, a: &N, b: Option<&N>, regularized: bool) -> N {
    let depth = DEPTH.get();
    if depth > 50 {
        raise(CtxError::Recursion);
    }
    DEPTH.set(depth + 1);
    let r = attempt(|| gammainc_(z, a, b, regularized));
    DEPTH.set(depth);
    ok(r)
}

fn gammainc_(z: &N, a: &N, b: Option<&N>, regularized: bool) -> N {
    let (z, a) = (&z.conv(), &a.conv());
    let lower_modified = a.truthy();
    let b = b.map_or_else(inf, N::conv);
    let upper_modified = b != inf();
    // Complete gamma function
    if !(upper_modified || lower_modified) {
        if regularized {
            return if z.re() < 0 {
                inf()
            } else if z.re() > 0 {
                one()
            } else {
                nan()
            };
        }
        return gamma(z);
    }
    if *a == b {
        return zero();
    }
    // Standardize
    if a.re() > b.re() {
        return -gammainc(z, &b, Some(a), regularized);
    }
    // Generalized gamma
    if upper_modified && lower_modified {
        gamma3(z, a, &b, regularized).pos()
    } else if lower_modified {
        upper_gamma(z, a, regularized)
    } else {
        lower_gamma(z, &b, regularized)
    }
}

/// `[z] * regularized`.
fn regular(z: &N, regularized: bool) -> Vec<N> {
    if regularized { vec![z.clone()] } else { vec![] }
}

fn lower_gamma(z: &N, b: &N, regularized: bool) -> N {
    // Pole
    if isnpint(z) {
        return z.retype(inf());
    }
    let g = regular(z, regularized);
    let negb = fneg(b, EXACT);
    let h = |p: &[N]| {
        let z = &p[0];
        let mut t = term!([exp(&negb), b, z], [1, z, -1], [], [], [1], [1 + z], b);
        t.beta = g.clone();
        vec![t]
    };
    hypercomb(&h, &[z.clone()], &Kw::default())
}

/// `ctx._gamma_upper_int(n, z)`: `None` for `NotImplementedError`.
fn gamma_upper_int(n: &N, z: &N) -> Option<N> {
    unless_not_implemented(|| {
        let n = n.re().small();
        if n == 0 {
            return e1(z);
        }
        match z.value() {
            Value::Mpf(x) => N::V(ok(lib::expint_value(n, &x, true))),
            Value::Mpc(_) => not_implemented(),
        }
    })
}

fn upper_gamma(z: &N, a: &N, regularized: bool) -> N {
    // Fast integer case, when available
    if isint(z) {
        let v = if regularized {
            // Gamma pole
            if isnpint(z) {
                return z.retype(zero());
            }
            workprec(prec() + 10, || gamma_upper_int(z, a).map(|v| v / gamma(z)))
        } else {
            gamma_upper_int(z, a)
        };
        if let Some(v) = v {
            return v;
        }
    }
    // hypercomb is unable to detect the exact zeros, so handle them here
    if *z == 2 && *a == -1 {
        return (z + a) * 0;
    }
    if *z == 3 && (*a == N::C(-1.0, -1.0) || *a == N::C(-1.0, 1.0)) {
        return (z + a) * 0;
    }
    let nega = fneg(a, EXACT);
    let g = regular(z, regularized);
    // Use 2F0 series when possible; fall back to lower gamma representation
    let h = |p: &[N]| {
        let r = &p[0] - 1;
        let mut t = term!([exp(&nega), a], [1, &r], [], [], [1, -&r], [], 1 / &nega);
        t.beta = g.clone();
        vec![t]
    };
    let v = unless_no_convergence(|| hypercomb(&h, &[z.clone()], &force_series()));
    if let Some(v) = v {
        return v;
    }
    let h = |p: &[N]| {
        let z = &p[0];
        let mut t1 = term!([], [1, z - 1], [z], [], [], [], 0);
        t1.beta = g.clone();
        let mut t2 = term!([-exp(&nega), a, z], [1, z, -1], [], [], [1], [1 + z], a);
        t2.beta = g.clone();
        vec![t1, t2]
    };
    hypercomb(&h, &[z.clone()], &Kw::default())
}

fn gamma3(z: &N, a: &N, b: &N, regularized: bool) -> N {
    let pole = isnpint(z);
    if regularized && pole {
        return zero();
    }
    let r = workprec(prec() + 15, || {
        // We don't know in advance whether it's better to write as a difference
        // of lower or upper gamma functions, so try both
        let t1 = gammainc(z, a, None, regularized);
        let t2 = gammainc(z, b, None, regularized);
        let r = &t1 - &t2;
        if mag(&r) - py_max(mag(&t1), mag(&t2)) > -10 {
            return Some(r);
        }
        if !pole {
            let zero = N::from(0);
            let t1 = gammainc(z, &zero, Some(b), regularized);
            let t2 = gammainc(z, &zero, Some(a), regularized);
            return Some(t1 - t2);
        }
        None
    });
    r.unwrap_or_else(|| not_implemented())
}

/// `ctx.expint(n, z)`.
pub fn expint(n: &N, z: &N) -> N {
    let (n, z) = (&n.conv(), &z.conv());
    wrapped(|| {
        if isint(n) && z.is_real() {
            let v = unless_not_implemented(|| {
                let n = n.int();
                if n.is_one() {
                    return e1(z);
                }
                let n = n
                    .as_i64()
                    .unwrap_or_else(|| not_ported("expint of a huge order"));
                N::V(ok(lib::expint_value(n, &z.raw_mpf(), false)))
            });
            if let Some(v) = v {
                return v;
            }
        }
        if isnan(n) || isnan(z) {
            return z * n;
        }
        if *z == inf() {
            return 1 / z;
        }
        if *z == 0 {
            // integral from 1 to infinity of t^n
            if n.re() <= 1 {
                // TODO: reasonable sign of infinity
                return z.retype(inf());
            }
            return one() / (n - 1);
        }
        if *n == 0 {
            return exp(&-z) / z;
        }
        if *n == -1 {
            return exp(&-z) * (z + 1) / z.pow(2);
        }
        z.pow(n - 1) * gammainc(&(1 - n), z, None, false)
    })
}

/// `ctx.li(z, offset)`.
pub fn li(z: &N, offset: bool) -> N {
    let z = &z.conv();
    wrapped(|| {
        if offset {
            if *z == 2 {
                return zero();
            }
            return ei(&ln(z)) - ei(&ln2());
        }
        if !z.truthy() {
            return z.clone();
        }
        if *z == 1 {
            return ninf();
        }
        ei(&ln(z))
    })
}

/// `ctx.ei(z)`: the libmp function (which `init_builtins` puts in place of
/// the generic one).
pub fn ei(z: &N) -> N {
    wrap(z, lib::mpf_ei, lib::mpc_ei)
}

/// `ctx.e1(z)`.
pub fn e1(z: &N) -> N {
    wrap(z, lib::mpf_e1, lib::mpc_e1)
}

/// `ctx.ci(z)`.
pub fn ci(z: &N) -> N {
    let z = &z.conv();
    if let Some(v) = unless_not_implemented(|| wrap(z, lib::mpf_ci, lib::mpc_ci)) {
        return v;
    }
    wrapped(|| {
        if isinf(z) {
            if *z == inf() {
                return zero();
            }
            if *z == ninf() {
                return pi() * N::C(0.0, 1.0);
            }
        }
        let jz = fmul(&j(), z, EXACT);
        let njz = fneg(&jz, EXACT);
        let mut v = 0.5 * (ei(&jz) + ei(&njz));
        let (zreal, zimag) = (z.re(), z.im());
        let half = || pi() * N::C(0.0, 0.5);
        let full = || pi() * N::C(0.0, 1.0);
        if zreal == 0 {
            if zimag > 0 {
                v = v + half();
            }
            if zimag < 0 {
                v = v - half();
            }
        }
        if zreal < 0 {
            if zimag >= 0 {
                v = v + full();
            }
            if zimag < 0 {
                v = v - full();
            }
        }
        if z.is_real() && zreal > 0 {
            v = v.re();
        }
        v
    })
}

/// `ctx.si(z)`.
pub fn si(z: &N) -> N {
    let z = &z.conv();
    if let Some(v) = unless_not_implemented(|| wrap(z, lib::mpf_si, lib::mpc_si)) {
        return v;
    }
    wrapped(|| {
        if isinf(z) {
            if *z == inf() {
                return 0.5 * pi();
            }
            if *z == ninf() {
                return -0.5 * pi();
            }
        }
        // Suffers from cancellation near 0
        if mag(z) >= -1 {
            let jz = fmul(&j(), z, EXACT);
            let njz = fneg(&jz, EXACT);
            let mut v = N::C(-0.0, -0.5) * (ei(&jz) - ei(&njz));
            let zreal = z.re();
            if zreal > 0 {
                v = v - 0.5 * pi();
            }
            if zreal < 0 {
                v = v + 0.5 * pi();
            }
            if z.is_real() {
                v = v.re();
            }
            return v;
        }
        z * hyp1f2((1, 2), (3, 2), (3, 2), &(-0.25 * z * z))
    })
}

/// `ctx.chi(z)`.
pub fn chi(z: &N) -> N {
    let z = &z.conv();
    wrapped(|| {
        let nz = fneg(z, EXACT);
        let v = 0.5 * (ei(z) + ei(&nz));
        let (zreal, zimag) = (z.re(), z.im());
        if zimag > 0 {
            v + pi() * N::C(0.0, 0.5)
        } else if zimag < 0 {
            v - pi() * N::C(0.0, 0.5)
        } else if zreal < 0 {
            v + pi() * N::C(0.0, 1.0)
        } else {
            v
        }
    })
}

/// `ctx.shi(z)`.
pub fn shi(z: &N) -> N {
    let z = &z.conv();
    wrapped(|| {
        // Suffers from cancellation near 0
        if mag(z) >= -1 {
            let nz = fneg(z, EXACT);
            let mut v = 0.5 * (ei(z) - ei(&nz));
            let zimag = z.im();
            if zimag > 0 {
                v = v - N::C(0.0, 0.5) * pi();
            }
            if zimag < 0 {
                v = v + N::C(0.0, 0.5) * pi();
            }
            return v;
        }
        z * hyp1f2((1, 2), (3, 2), (3, 2), &(0.25 * z * z))
    })
}

fn fresnel(z: &N, f: impl FnOnce(&N) -> N) -> N {
    let z = &z.conv();
    wrapped(|| {
        if *z == inf() {
            return N::F(0.5).conv();
        }
        if *z == ninf() {
            return N::F(-0.5).conv();
        }
        f(z)
    })
}

/// `ctx.fresnels(z)`.
pub fn fresnels(z: &N) -> N {
    fresnel(z, |z| {
        let u = -pi().pow(2) * z.pow(4) / 16;
        pi() * z.pow(3) / 6 * hyp1f2((3, 4), (3, 2), (7, 4), &u)
    })
}

/// `ctx.fresnelc(z)`.
pub fn fresnelc(z: &N) -> N {
    fresnel(z, |z| {
        let u = -pi().pow(2) * z.pow(4) / 16;
        z * hyp1f2((1, 4), (1, 2), (5, 4), &u)
    })
}
