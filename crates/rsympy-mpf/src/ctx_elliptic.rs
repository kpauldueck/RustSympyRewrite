//! `mpmath/functions/elliptic.py`: Carlson's symmetric integrals and
//! Legendre's elliptic integrals.

// Python idioms the ports keep: `0 * x` makes a zero of the type of `x`,
// and nan makes `a < b` and `b >= a` differ.
#![allow(clippy::erasing_op, clippy::cloned_ref_to_slice_refs)]
#![allow(clippy::manual_range_contains, clippy::neg_cmp_op_on_partial_ord)]

use crate::ctx::{prec, set_prec, workprec};
use crate::ctx_expint::wrap;
use crate::ctx_quad::{py_min, quadsubdiv, sum_accurately};
use crate::libhyper as lib;
use crate::ns;
use crate::pynum::*;

fn isnormal(x: &N) -> bool {
    crate::ctx::isnormal(&x.value())
}

/// `ctx.root(x, n)`.
fn root(x: &N, n: i64) -> N {
    N::V(ok(crate::ctx::root(&x.value(), n, 0)))
}

fn max_of(xs: Vec<N>) -> N {
    xs.into_iter().reduce(py_max).expect("a value")
}

/// `ctx.ellipk(m)`.
pub fn ellipk(m: &N) -> N {
    wrap(m, lib::mpf_ellipk, lib::mpc_ellipk)
}

fn rf_calc(x: &N, y: &N, z: &N, r: &N) -> N {
    if y == z {
        return rc_calc(x, y, r, true);
    }
    if x == z {
        return rc_calc(y, x, r, true);
    }
    if x == y {
        return rc_calc(z, x, r, true);
    }
    let all = [x, y, z];
    if !all.iter().all(|t| isnormal(t)) {
        if all.iter().any(|t| isnan(t)) {
            return x * y * z;
        }
        if all.iter().any(|t| isinf(t)) {
            return zero();
        }
    }
    let (mut xm, mut ym, mut zm) = (x.clone(), y.clone(), z.clone());
    let a0 = (x + y + z) / 3;
    let mut am = a0.clone();
    let q = root(&(3 * r), -6) * max_of(all.iter().map(|t| (&a0 - *t).abs()).collect());
    let g = one() * 0.25;
    let mut pow4 = one();
    loop {
        let (xs, ys, zs) = (sqrt(&xm), sqrt(&ym), sqrt(&zm));
        let lm = &xs * &ys + &xs * &zs + &ys * &zs;
        let am1 = (&am + &lm) * &g;
        xm = (xm + &lm) * &g;
        ym = (ym + &lm) * &g;
        zm = (zm + &lm) * &g;
        if &pow4 * &q < am.abs() {
            break;
        }
        am = am1;
        pow4 = pow4 * &g;
    }
    let t = &pow4 / &am;
    let x = (&a0 - x) * &t;
    let y = (&a0 - y) * &t;
    let z = -&x - &y;
    let e2 = &x * &y - z.pow(2);
    let e3 = &x * &y * &z;
    power(&am, &N::from(-0.5)) * (9240 - 924 * &e2 + 385 * e2.pow(2) + 660 * &e3 - 630 * &e2 * &e3)
        / 9240
}

#[allow(clippy::only_used_in_recursion)]
fn rc_calc(x: &N, y: &N, r: &N, pv: bool) -> N {
    if !(isnormal(x) && isnormal(y)) {
        if isinf(x) || isinf(y) {
            return 1 / (x * y);
        }
        if *y == 0 {
            return inf();
        }
        if *x == 0 {
            return pi() / sqrt(y) / 2;
        }
        value_error("");
    }
    // Cauchy principal value
    if pv && y.im() == 0 && y.re() < 0 {
        return sqrt(&(x / (x - y))) * rc_calc(&(x - y), &-y, r, true);
    }
    if x == y {
        return 1 / sqrt(x);
    }
    let extraprec = 2 * py_max(N::from(0), -mag(&(x - y)) + mag(x));
    let orig = prec();
    set_prec(orig + extraprec.small());
    let v = if x.is_real() && y.is_real() {
        let a = sqrt(&(x / y));
        if x < y {
            let b = sqrt(&(y - x));
            acos(&a) / b
        } else {
            let b = sqrt(&(x - y));
            acosh(&a) / b
        }
    } else {
        let (sx, sy) = (sqrt(x), sqrt(y));
        acos(&(sx / &sy)) / (sqrt(&(1 - x / y)) * &sy)
    };
    set_prec(orig);
    v
}

fn rj_calc(x: &N, y: &N, z: &N, p: &N, r: &N, integration: i64) -> N {
    let all = [x, y, z, p];
    if !all.iter().all(|t| isnormal(t)) {
        if all.iter().any(|t| isnan(t)) {
            return x * y * z;
        }
        if all.iter().any(|t| isinf(t)) {
            return zero();
        }
    }
    if !p.truthy() {
        return inf();
    }
    if [x, y, z].iter().filter(|t| !t.truthy()).count() > 1 {
        return inf();
    }
    let (mut x, mut y, mut z, mut p) = (x.clone(), y.clone(), z.clone(), p.clone());
    let mut initial_integral = zero();
    if integration >= 1 {
        let mut ok = x.re() >= 0 && y.re() >= 0 && z.re() >= 0 && p.re() > 0;
        if !ok && (x == p || y == p || z == p) {
            ok = true;
        }
        if !ok && (p.im() != 0 || p.re() >= 0) {
            let pair = |a: &N, b: &N, c: &N| a.im() == 0 && a.re() >= 0 && conj(b) == *c;
            ok = pair(&x, &y, &z) || pair(&y, &x, &z) || pair(&z, &x, &y);
        }
        if !ok || integration == 2 {
            let ts = [x.clone(), y.clone(), z.clone(), p.clone()];
            let least = ts.iter().map(N::re).reduce(py_min).expect("four");
            let mut n = ceil(&-least) + 1;
            // Integrate around any singularities
            let margin = if ts.iter().all(|t| t.im() >= 0 || t.re() > 0) {
                j()
            } else if ts.iter().all(|t| t.im() < 0 || t.re() > 0) {
                -j()
            } else {
                let mut margin = N::from(1);
                for t in &ts {
                    if t.im() >= 0 || t.re() > 0 {
                        continue;
                    }
                    margin = py_min(margin, t.im().abs() * 0.5);
                }
                margin * j()
            };
            n = n + margin;
            let f = |t: &N| 1 / (sqrt(&(t + &x)) * sqrt(&(t + &y)) * sqrt(&(t + &z)) * (t + &p));
            if integration == 2 {
                return 1.5 * quadsubdiv(&f, &[zero(), n, inf()]);
            }
            initial_integral = 1.5 * quadsubdiv(&f, &[zero(), n.clone()]);
            x = x + &n;
            y = y + &n;
            z = z + &n;
            p = p + &n;
        }
    }
    let (mut xm, mut ym, mut zm, mut pm) = (x.clone(), y.clone(), z.clone(), p.clone());
    let a0 = (&x + &y + &z + 2 * &p) / 5;
    let mut am = a0.clone();
    let delta = (&p - &x) * (&p - &y) * (&p - &z);
    let q =
        root(&(0.25 * r), -6) * max_of([&x, &y, &z, &p].iter().map(|t| (&a0 - *t).abs()).collect());
    let g = one() * 0.25;
    let mut pow4 = one();
    let mut s = N::from(0);
    loop {
        let (sx, sy, sz, sp) = (sqrt(&xm), sqrt(&ym), sqrt(&zm), sqrt(&pm));
        let lm = &sx * &sy + &sx * &sz + &sy * &sz;
        let am1 = (&am + &lm) * &g;
        xm = (xm + &lm) * &g;
        ym = (ym + &lm) * &g;
        zm = (zm + &lm) * &g;
        pm = (pm + &lm) * &g;
        let dm = (&sp + &sx) * (&sp + &sy) * (&sp + &sz);
        let em = &delta * pow4.pow(3) / dm.pow(2);
        if &pow4 * &q < am.abs() {
            break;
        }
        let t = rc_calc(&one(), &(one() + em), r, true) * &pow4 / dm;
        s = s + t;
        pow4 = pow4 * &g;
        am = am1;
    }
    let t = &pow4 / &am;
    let x = (&a0 - &x) * &t;
    let y = (&a0 - &y) * &t;
    let z = (&a0 - &z) * &t;
    let p = (-&x - &y - &z) / 2;
    let e2 = &x * &y + &x * &z + &y * &z - 3 * p.pow(2);
    let e3 = &x * &y * &z + 2 * &e2 * &p + 4 * p.pow(3);
    let e4 = (2 * &x * &y * &z + &e2 * &p + 3 * p.pow(3)) * &p;
    let e5 = &x * &y * &z * p.pow(2);
    let p = 24024 - 5148 * &e2 + 2457 * e2.pow(2) + 4004 * &e3 - 4158 * &e2 * &e3 - 3276 * &e4
        + 2772 * &e5;
    let v1 = &pow4 * power(&am, &N::from(-1.5)) * p / 24024;
    let v2 = 6 * s;
    initial_integral + v1 + v2
}

/// `f(tol)` at twenty more bits, rounded.
fn carlson(f: impl FnOnce(&N) -> N) -> N {
    workprec(prec() + 20, || f(&(eps() * 1024))).pos()
}

/// `ctx.elliprf(x, y, z)`.
pub fn elliprf(x: &N, y: &N, z: &N) -> N {
    let (x, y, z) = (x.conv(), y.conv(), z.conv());
    carlson(|tol| rf_calc(&x, &y, &z, tol))
}

/// `ctx.elliprc(x, y)`.
pub fn elliprc(x: &N, y: &N) -> N {
    let (x, y) = (x.conv(), y.conv());
    carlson(|tol| rc_calc(&x, &y, tol, true))
}

/// `ctx.elliprj(x, y, z, p)`.
pub fn elliprj(x: &N, y: &N, z: &N, p: &N) -> N {
    let (x, y, z, p) = (x.conv(), y.conv(), z.conv(), p.conv());
    carlson(|tol| rj_calc(&x, &y, &z, &p, tol, 1))
}

/// `ctx.elliprd(x, y, z)`.
pub fn elliprd(x: &N, y: &N, z: &N) -> N {
    elliprj(x, y, z, z)
}

/// `d = nint(re(z)/pi)` when `z` is more than a quarter period away from
/// zero, and `z - pi*d`; adds the precision that takes.
fn reduce_phi(z: &N) -> (Option<N>, N) {
    let x = z.re();
    let extra = py_max(N::from(0), mag(&x)).small();
    set_prec(prec() + extra);
    let pi = pi().pos();
    if x.abs() > &pi / 2 {
        let d = nint(&(&x / &pi));
        let z = z - &pi * &d;
        (Some(d), z)
    } else {
        (None, z.clone())
    }
}

/// `ctx.ellipf(phi, m)`.
pub fn ellipf(phi: &N, m: &N) -> N {
    let (z, m) = (&phi.conv(), &m.conv());
    wrapped(|| {
        if !(isnormal(z) && isnormal(m)) {
            if *m == 0 {
                return z + m;
            }
            if *z == 0 {
                return z * m;
            }
            if *m == inf() || *m == ninf() {
                return z / m;
            }
            value_error("");
        }
        let (d, z) = reduce_phi(z);
        if *m == 1 && d.is_some() {
            return inf();
        }
        let p = d.map_or_else(|| N::from(0), |d| 2 * d * ellipk(m));
        let (c, s) = cos_sin(&z);
        &s * elliprf(&c.pow(2), &(1 - m * s.pow(2)), &N::from(1)) + p
    })
}

/// `ctx.ellipe(m)`.
pub fn ellipe(m: &N) -> N {
    let m = m.conv();
    wrapped(|| wrap(&m, lib::mpf_ellipe, lib::mpc_ellipe))
}

/// `ctx.ellipe(phi, m)`.
pub fn ellipe_incomplete(phi: &N, m: &N) -> N {
    let (z, m) = (&phi.conv(), &m.conv());
    wrapped(|| {
        if !(isnormal(z) && isnormal(m)) {
            if *m == 0 {
                return z + m;
            }
            if *z == 0 {
                return z * m;
            }
            if *m == inf() || *m == ninf() {
                return inf();
            }
            value_error("");
        }
        let (d, z) = reduce_phi(z);
        let p = d.map_or_else(|| N::from(0), |d| 2 * d * ellipe(m));
        let terms = || {
            let (c, s) = cos_sin(&z);
            let x = c.pow(2);
            let y = 1 - m * s.pow(2);
            let one = N::from(1);
            let rf = elliprf(&x, &y, &one);
            let rd = elliprd(&x, &y, &one);
            ns![&s * rf, -m * s.pow(3) * rd / 3].into_iter()
        };
        sum_accurately(terms, 1) + p
    })
}

/// `ctx.ellippi(n, phi, m)`, and `ctx.ellippi(n, m)` without `phi`.
pub fn ellippi(n: &N, phi: Option<&N>, m: &N) -> N {
    let (n, m) = (&n.conv(), &m.conv());
    let phi = phi.map(N::conv);
    let complete = phi.is_none();
    wrapped(|| {
        let z = &phi.clone().unwrap_or_else(|| pi() / 2);
        let all = [n, z, m];
        if !all.iter().all(|t| isnormal(t)) {
            if all.iter().any(|t| isnan(t)) {
                value_error("");
            }
            if complete {
                if *m == 0 {
                    if *n == 1 {
                        return inf();
                    }
                    return pi() / (2 * sqrt(&(1 - n)));
                }
                if *n == 0 {
                    return ellipk(m);
                }
                if isinf(n) || isinf(m) {
                    return zero();
                }
            } else {
                if *z == 0 {
                    return z.clone();
                }
                if isinf(n) || isinf(m) {
                    return zero();
                }
            }
            if all.iter().any(|t| isinf(t)) {
                value_error("");
            }
        }
        let (d, z) = if complete {
            if *m == 1 {
                if *n == 1 {
                    return inf();
                }
                return -inf() / sign(&(n - 1));
            }
            (None, z.clone())
        } else {
            reduce_phi(z)
        };
        let p = d.map_or_else(|| N::from(0), |d| 2 * d * ellippi(n, None, m));
        if isinf(&p) {
            return inf();
        }
        let terms = || {
            let (c, s) = if complete {
                (zero(), one())
            } else {
                cos_sin(&z)
            };
            let x = c.pow(2);
            let y = 1 - m * s.pow(2);
            let one = N::from(1);
            let rf = elliprf(&x, &y, &one);
            let rj = elliprj(&x, &y, &one, &(1 - n * s.pow(2)));
            ns![&s * rf, n * s.pow(3) * rj / 3].into_iter()
        };
        sum_accurately(terms, 1) + p
    })
}
