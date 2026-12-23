//! `mpmath/functions/zeta.py` and `bell`: the Hurwitz zeta function and
//! its derivatives, `altzeta`, the Bernoulli and Euler polynomials,
//! polylogarithms, the Lerch transcendent and the Stieltjes constants.
//!
//! Not ported: the Riemann-Siegel formula, for zeta high up the critical
//! strip.

// Python idioms the ports keep: `0 * x` makes a zero of the type of `x`,
// and nan makes `a < b` and `b >= a` differ.
#![allow(clippy::erasing_op, clippy::cloned_ref_to_slice_refs)]
#![allow(clippy::manual_range_contains, clippy::neg_cmp_op_on_partial_ord)]

use crate::ctx::{prec, set_prec, workprec};
use crate::ctx_expint::{gammainc, wrap};
use crate::ctx_quad::{fdot, py_min, quad, quad_error, sum_accurately};
use crate::gammazeta::*;
use crate::ns;
use crate::pynum::*;
use rsympy_num::Int;

/// `ctx.bernoulli(n)`.
pub fn bernoulli(n: i64) -> N {
    N::V(ok(crate::ctx_gamma::bernoulli(&mpf_int(n).value())))
}

/// `ctx.harmonic(n)`.
pub fn harmonic(n: &N) -> N {
    wrap(n, mpf_harmonic, mpc_harmonic)
}

/// `ctx.sincpi(x)`.
fn sincpi(x: &N) -> N {
    wrapped(|| {
        if isinf(x) {
            return 1 / x;
        }
        if !x.truthy() {
            return x + 1;
        }
        sinpi(x) / (pi() * x)
    })
}

/// `ctx.expm1(x)`.
fn expm1(x: &N) -> N {
    wrapped(|| {
        if !x.truthy() {
            return zero();
        }
        if mag(x) < -prec() {
            return x + 0.5 * x.pow(2);
        }
        sum_accurately(|| ns![exp(x), -1].into_iter(), 1)
    })
}

/// `ctx.powm1(x, y)`.
fn powm1(x: &N, y: &N) -> N {
    let (x, y) = (&x.conv(), &y.conv());
    wrapped(|| {
        let w = x.pow(y) - one();
        if mag(&w) > -8 {
            return w;
        }
        if !w.truthy() && (!y.truthy() || (x.abs() == 1 && isint(y))) {
            return w;
        }
        let lnx = ln(x);
        if mag(y) + mag(&lnx) < -prec() {
            return &lnx * y + (&lnx * y).pow(2) / 2;
        }
        sum_accurately(|| ns![x.pow(y), -1].into_iter(), 1)
    })
}

/// `eulernum(m)` of `libintmath`: the Euler number `E(m)`.
pub fn eulernum(m: i64) -> Int {
    if m & 1 == 1 {
        return Int::ZERO;
    }
    if m == 0 {
        return Int::ONE;
    }
    let mut a: Vec<Int> = [0, 0, 1, 0, 0, 0].map(Int::from).to_vec();
    for n in 1..=m {
        let mut j = n + 1;
        while j > -1 {
            let i = j as usize;
            let t = &(&Int::from(j - 1) * &a[i]) + &(&Int::from(j + 1) * &a[i + 2]);
            a[i + 1] = t;
            j -= 2;
        }
        a.push(Int::ZERO);
    }
    let mut suma = Int::ZERO;
    let mut k = m + 1;
    while k > -1 {
        suma = &suma + &a[k as usize + 1];
        k -= 2;
    }
    let v = if m / 2 % 2 == 1 { -suma } else { suma };
    &v >> m as u64
}

/// `ctx.bell(n, x)`.
pub fn bell(n: &N, x: &N) -> N {
    let (n, x) = (&n.conv(), &x.conv());
    wrapped(|| {
        if !n.truthy() {
            return if isnan(x) { x.clone() } else { x.retype(1) };
        }
        if isinf(x) || isinf(n) || isnan(x) || isnan(n) {
            return x.pow(n);
        }
        if *n == 1 {
            return x.clone();
        }
        if *n == 2 {
            return x * (x + 1);
        }
        if *x == 0 {
            return sincpi(n);
        }
        // _polyexp(ctx, n, x, True)
        let terms = || {
            let mut t = x.clone();
            let mut k = 0;
            std::iter::from_fn(move || {
                if k == 0 {
                    k = 1;
                    return Some(sincpi(n));
                }
                let r = N::from(k).pow(n) * &t;
                k += 1;
                t = &t * x / k;
                Some(r)
            })
        };
        sum_accurately(terms, 4) / exp(x)
    })
}

/// `ctx.bernpoly(n, z)`.
pub fn bernpoly(n: &N, z: &N) -> N {
    let (n, z) = (n.small(), &z.conv());
    wrapped(|| {
        if n < 0 {
            value_error("Bernoulli polynomials only defined for n >= 0");
        }
        if *z == 0 || (*z == 1 && n > 1) {
            return bernoulli(n);
        }
        if *z == 0.5 {
            return (ldexp(&N::from(1), 1 - n) - 1) * bernoulli(n);
        }
        match n {
            0 => return z.pow(0),
            1 => return z - 0.5,
            2 => return (6 * z * (z - 1) + 1) / 6,
            3 => return z * (z * (z - 1.5) + 0.5),
            _ => {}
        }
        if isinf(z) {
            return z.pow(n);
        }
        if isnan(z) {
            return z.clone();
        }
        if z.abs() > 2 {
            let terms = || {
                let mut t = one();
                let r = one() / z;
                (0..=n).filter_map(move |k| {
                    if k == 0 {
                        return Some(t.clone());
                    }
                    t = &t * (n + 1 - k) / k * &r;
                    (!(k > 2 && k & 1 == 1)).then(|| &t * bernoulli(k))
                })
            };
            sum_accurately(terms, 1) * z.pow(n)
        } else {
            let terms = || {
                let mut t = one();
                (0..=n).filter_map(move |k| {
                    if k == 0 {
                        return Some(bernoulli(n));
                    }
                    t = &t * (n + 1 - k) / k * z;
                    let m = n - k;
                    (!(m > 2 && m & 1 == 1)).then(|| &t * bernoulli(m))
                })
            };
            sum_accurately(terms, 1)
        }
    })
}

/// `ctx.eulerpoly(n, z)`.
pub fn eulerpoly(n: &N, z: &N) -> N {
    let (n, z) = (n.small(), &z.conv());
    wrapped(|| {
        if n < 0 {
            value_error("Euler polynomials only defined for n >= 0");
        }
        match n {
            0 => return z.pow(0),
            1 => return z - 0.5,
            2 => return z * (z - 1),
            _ => {}
        }
        if isinf(z) {
            return z.pow(n);
        }
        if isnan(z) {
            return z.clone();
        }
        let m = n + 1;
        if *z == 0 {
            return -2 * (ldexp(&N::from(1), m) - 1) * bernoulli(m) / m * z.pow(0);
        }
        if *z == 1 {
            return 2 * (ldexp(&N::from(1), m) - 1) * bernoulli(m) / m * z.pow(0);
        }
        if *z == 0.5 {
            if n % 2 != 0 {
                return zero();
            }
            // Use exact code for Euler numbers
            if n < 100 || n * mag(&N::from(0.46839865 * n as f64)) < prec() as f64 * 0.25 {
                return ldexp(&N::from(eulernum(n)), -n);
            }
        }
        let terms = || {
            let mut t = one();
            let mut w = ldexp(&N::from(1), n + 2);
            (0..=n).filter_map(move |k| {
                if k > 0 {
                    t = &t * z * (n - k + 2) / k;
                    w = &w * 0.5;
                }
                let v = n - k + 1;
                (!(v > 2 && v & 1 == 1)).then(|| (2 - &w) * bernoulli(v) * &t)
            })
        };
        sum_accurately(terms, 1) / m
    })
}

// ---------------------------------------------------------------------
// zeta

/// `ctx.altzeta(s)`.
pub fn altzeta(s: &N) -> N {
    let v = unless_not_implemented(|| wrap(s, mpf_altzeta, mpc_altzeta));
    v.unwrap_or_else(|| {
        let s = &s.conv();
        wrapped(|| {
            if *s == 1 {
                return ln2() + 0 * s;
            }
            -powm1(&N::from(2), &(1 - s)) * zeta(s, &N::from(1), 0)
        })
    })
}

/// `ctx.zeta(s, a, derivative)`.
pub fn zeta(s: &N, a: &N, d: i64) -> N {
    let one_a = *a == 1;
    if one_a && d == 0 {
        let v = unless_not_implemented(|| wrap(s, mpf_zeta, mpc_zeta));
        if let Some(v) = v {
            return v;
        }
    }
    let s = &s.conv();
    if !s.truthy() && d == 0 {
        return one() * 0.5 - convert_param(a).0;
    }
    if one_a {
        let (re, im) = (s.re().abs(), s.im().abs());
        if im > 500 * prec() && 10 * re < prec() && d <= 4 {
            not_ported("mpmath's Riemann-Siegel zeta");
        }
    }
    if *s == 1 {
        return inf();
    }
    let abss = s.abs();
    if abss == inf() {
        if s.re() == inf() {
            return if d == 0 { one() } else { zero() };
        }
        return s * 0;
    } else if isnan(&abss) {
        return 1 / s;
    }
    if s.re() > 2 * prec() && one_a && d == 0 {
        return one() + power(&N::from(2), &-s);
    }
    hurwitz(s, a, d).pos()
}

/// `ctx._hurwitz(s, a, d)`.
fn hurwitz(s: &N, a: &N, d: i64) -> N {
    let orig = prec();
    workprec(orig, || {
        let mut extraprec = 10;
        set_prec(orig + extraprec);
        let (a, atype) = convert_param(a);
        if s.re() < 0
            && let Some(v) = hurwitz_reflection(s, &a, d, atype)
        {
            return v;
        }
        loop {
            set_prec(orig + extraprec);
            let (t1, t2) = hurwitz_em(s, &a, d, orig + 10);
            let cancellation = mag(&t1) - mag(&(&t1 + &t2));
            if cancellation < extraprec {
                return t1 + t2;
            }
            let limit = 100 * orig;
            let more = py_min(cancellation + 5, N::from(limit));
            extraprec = py_max(N::from(2 * extraprec), more).small();
            if extraprec > limit {
                no_convergence("zeta: too much cancellation");
            }
        }
    })
}

/// `_hurwitz_reflection(ctx, s, a, d, atype)`: `None` for
/// `NotImplementedError`.
fn hurwitz_reflection(s: &N, a: &N, d: i64, atype: char) -> Option<N> {
    if d != 0 {
        return None;
    }
    let negs = -s;
    // Integer reflection formula
    if isnpint(s) {
        let n = s.re().small();
        return Some(bernpoly(&N::from(1 - n), a) / (n - 1));
    }
    // Reflection formula for rational a
    let (mut p, q) = match a {
        N::Q(p, q) if atype == 'Q' => (p.clone(), q.clone()),
        N::I(n) if atype == 'Z' => (n.clone(), Int::ONE),
        _ => return None,
    };
    let t = 1 - s;
    let mut v = N::from(0);
    let mut shift = 0;
    let mut b = a.clone();
    while b > 1 {
        b = b - 1;
        v = v - b.pow(&negs);
        shift -= 1;
    }
    while b <= 0 {
        v = v + b.pow(&negs);
        b = b + 1;
        shift += 1;
    }
    p = &p + &(&Int::from(shift) * &q);
    debug_assert!(p.is_positive() && p <= q);
    let q = q
        .as_i64()
        .unwrap_or_else(|| not_ported("a huge denominator"));
    let terms: Vec<N> = (1..=q)
        .map(|k| cospi(&(&t / 2 - 2 * k * &b)) * hurwitz(&t, &N::from((k, q)), 0))
        .collect();
    let g = fsum(&terms) * (2 * gamma(&t) / (2 * pi() * q).pow(&t));
    Some(v + g)
}

/// `_hurwitz_em(ctx, s, a, d, prec)`: Euler-Maclaurin summation.
fn hurwitz_em(s: &N, a: &N, d: i64, wp: i64) -> (N, N) {
    let a = a.conv();
    let tol = -wp;
    // Estimate number of terms for Euler-Maclaurin summation; could be improved
    let mut m1 = 0;
    let mut m2 = wp.div_euclid(3);
    let mut n = m2;
    let mut lsum = N::from(0);
    // This speeds up the recurrence for derivatives
    let s = &if isint(s) {
        N::I(s.re().int())
    } else {
        s.clone()
    };
    let s1 = s - 1;
    loop {
        // Truncated L-series
        lsum = lsum + zetasum(s, &(m1 + &a), m2 - m1 - 1, d);
        let m2a = m2 + &a;
        let log_m2a = ln(&m2a);
        let log_m2ad = log_m2a.pow(d);
        let mut logs = vec![log_m2ad.clone()];
        let logr = 1 / &log_m2a;
        let rm2a = 1 / &m2a;
        let m2as = m2a.pow(-s);
        let mut tailsum = if d != 0 {
            gammainc(&N::from(d + 1), &(&s1 * &log_m2a), None, false) / s1.pow(d + 1)
        } else {
            1 / (&s1 * m2a.pow(&s1))
        };
        tailsum = tailsum + 0.5 * &log_m2ad * &m2as;
        let mut u = ns![1];
        let mut r = m2as;
        let mut fact = Int::from(2);
        for j in 1..=n {
            // TODO: the following could perhaps be tidied a bit
            let j2 = 2 * j;
            let upds = if j == 1 {
                vec![1]
            } else {
                vec![j2 - 2, j2 - 1]
            };
            for m in upds {
                let dd = m.min(d + 1) as usize;
                if m <= d {
                    logs.push(logs.last().expect("one log") * &logr);
                }
                let mut un = vec![N::from(0); dd + 1];
                for i in 0..dd {
                    un[i] = (1 - m - s) * &u[i];
                }
                for i in 1..=dd {
                    un[i] = &un[i] + (d - (i as i64 - 1)) * &u[i - 1];
                }
                u = un;
                r = r * &rm2a;
            }
            let pairs: Vec<(N, N)> = u.iter().cloned().zip(logs.iter().cloned()).collect();
            let t = fdot(&pairs) * &r * bernoulli(j2) / N::I(-&fact);
            tailsum = tailsum + &t;
            if mag(&t) < tol {
                return (lsum, if d % 2 != 0 { -tailsum } else { tailsum * 1 });
            }
            fact = &fact * &Int::from((j2 + 1) * (j2 + 2));
        }
        (m1, m2) = (m2, m2 * 2);
        if s.re() < 0 {
            n += n / 2;
        }
    }
}

/// `ctx._zetasum(s, a, n, [d])[0][0]`.
fn zetasum(s: &N, a: &N, n: i64, d: i64) -> N {
    if s.re().abs() < 0.5 * prec() as f64
        && isint(a)
        && let N::V(crate::ctx::Value::Mpc(z)) = s
    {
        let a = a.small();
        if a <= 0 {
            not_ported("mpmath's log_int_fixed of a nonpositive int");
        }
        return N::from(mpc_zetasum(z, a, n, d, prec()));
    }
    let negs = fneg(s, EXACT);
    let terms: Vec<N> = (0..=n)
        .map(|k| {
            if d == 0 {
                (a + k).pow(&negs)
            } else {
                ln(&(a + k)).pow(d) * (a + k).pow(&negs)
            }
        })
        .collect();
    let x = fsum(&terms);
    if d == 0 {
        x
    } else {
        N::from(if d % 2 != 0 { -1 } else { 1 }) * x
    }
}

// ---------------------------------------------------------------------
// polylogarithms

fn polylog_series(s: &N, z: &N) -> N {
    let tol = eps();
    let mut l = zero();
    let mut k = 1;
    let mut zk = z.clone();
    loop {
        let term = &zk / N::from(k).pow(s);
        l = l + &term;
        if term.abs() < tol {
            return l;
        }
        zk = zk * z;
        k += 1;
    }
}

fn polylog_continuation(n: i64, z: &N) -> N {
    if n < 0 {
        return z * 0;
    }
    let twopij = N::C(0.0, 2.0) * pi();
    let mut a = -twopij.pow(n) / fac(&N::from(n)) * bernpoly(&N::from(n), &(ln(z) / &twopij));
    if z.is_real() && *z < 0 {
        a = a.re();
    }
    if z.im() < 0 || (z.im() == 0 && z.re() >= 1) {
        a = a - &twopij * ln(z).pow(n - 1) / fac(&N::from(n - 1));
    }
    a
}

fn polylog_unitcircle(n: i64, z: &N) -> N {
    let tol = eps();
    let mut l;
    if n > 1 {
        l = zero();
        let logz = ln(z);
        let mut logmz = one();
        let mut m = 0;
        loop {
            if n - m != 1 {
                let term = zeta(&N::from(n - m), &N::from(1), 0) * &logmz / fac(&N::from(m));
                if term.truthy() && term.abs() < tol {
                    break;
                }
                l = l + term;
            }
            logmz = logmz * &logz;
            m += 1;
        }
        l = l + ln(z).pow(n - 1) / fac(&N::from(n - 1)) * (harmonic(&N::from(n - 1)) - ln(&-ln(z)));
    } else if n < 1 {
        // else
        l = fac(&N::from(-n)) * (-ln(z)).pow(n - 1);
        let logz = ln(z);
        let mut logkz = one();
        let mut k = 0;
        loop {
            let b = bernoulli(k - n + 1);
            if b.truthy() {
                let term = b * &logkz / (fac(&N::from(k)) * (k - n + 1));
                if term.abs() < tol {
                    break;
                }
                l = l - term;
            }
            logkz = logkz * &logz;
            k += 1;
        }
    } else {
        value_error("");
    }
    if z.is_real() && *z < 0 {
        l = l.re();
    }
    l
}

fn polylog_general(s: &N, z: &N) -> N {
    let u = ln(z);
    // theoretically for |u| < 2*pi
    if !(u.abs() < 5) {
        let j = j();
        let v = 1 - s;
        let y = ln(&-z) / (2 * pi() * &j);
        return gamma(&v)
            * (j.pow(&v) * zeta(&v, &(0.5 + &y), 0) + j.pow(-&v) * zeta(&v, &(0.5 - &y), 0))
            / (2 * pi()).pow(&v);
    }
    let mut v = zero();
    let mut t = N::from(1);
    let mut k = 0;
    loop {
        let term = zeta(&(s - k), &N::from(1), 0) * &t;
        if term.abs() < eps() {
            break;
        }
        v = v + term;
        k += 1;
        t = t * &u;
        t = t / k;
    }
    gamma(&(1 - s)) * (-u).pow(s - 1) + v
}

/// `ctx.polylog(s, z)`.
pub fn polylog(s: &N, z: &N) -> N {
    let (s, z) = (&s.conv(), &z.conv());
    wrapped(|| {
        if *z == 1 {
            return zeta(s, &N::from(1), 0);
        }
        if *z == -1 {
            return -altzeta(s);
        }
        if *s == 0 {
            return z / (1 - z);
        }
        if *s == 1 {
            return -ln(&(1 - z));
        }
        if *s == -1 {
            return z / (1 - z).pow(2);
        }
        if z.abs() <= 0.75 || (!isint(s) && z.abs() < 0.9) {
            return polylog_series(s, z);
        }
        if z.abs() >= 1.4 && isint(s) {
            return N::from(-1).pow(s + 1) * polylog_series(s, &(1 / z))
                + polylog_continuation(s.re().small(), z);
        }
        if isint(s) {
            return polylog_unitcircle(s.re().small(), z);
        }
        polylog_general(s, z)
    })
}

/// `ctx.chop(x)`.
fn chop(x: &N) -> N {
    let tol = 100 * eps();
    let absx = x.abs();
    if absx < tol {
        return zero();
    }
    if !x.is_real() {
        let part_tol = py_max(tol.clone(), absx * &tol);
        if x.im().abs() < part_tol {
            return x.re();
        }
        if x.re().abs() < part_tol {
            return N::from((crate::mpf::FZERO, x.im().raw_mpf()));
        }
    }
    x.clone()
}

/// The magnitude from which `exp(-2*pi*t)` has an exponent beyond this
/// port's `i64`: such terms of an integral are zero next to the others.
const HUGE: i64 = 50;

/// `ctx.lerchphi(z, s, a)`.
pub fn lerchphi(z: &N, s: &N, a: &N) -> N {
    let (z, s, a) = (&z.conv(), &s.conv(), &a.conv());
    wrapped(|| {
        if *z == 0 {
            return a.pow(-s);
        }
        if *z == 1 {
            return zeta(s, a, 0);
        }
        if *a == 1 {
            return polylog(s, z) / z;
        }
        if a.re() < 1 {
            if isnpint(a) {
                value_error("Lerch transcendent complex infinity");
            }
            let m = ceil(&(1 - a.re())).small();
            let mut v = zero();
            let mut zpow = one();
            for n in 0..m {
                v = v + &zpow / (a + n).pow(s);
                zpow = zpow * z;
            }
            return zpow * lerchphi(z, s, &(a + m)) + v;
        }
        let g = ln(z);
        let mut v = 1 / (2 * a.pow(s))
            + gammainc(&(1 - s), &(-a * &g), None, false) * (-&g).pow(s - 1) / z.pow(a);
        let h = s / 2;
        let r = 2 * pi();
        let f = |t: &N| {
            if mag(t) > HUGE {
                return zero();
            }
            sin(&(s * atan(&(t / a)) - t * &g)) / ((a.pow(2) + t.pow(2)).pow(&h) * expm1(&(&r * t)))
        };
        v = v + 2 * quad(&f, &[zero(), inf()]);
        if !z.im().truthy() && !s.im().truthy() && !a.im().truthy() && z.re() < 1 {
            v = chop(&v);
        }
        v
    })
}

/// `ctx.stieltjes(n, a)`.
pub fn stieltjes(n: &N, a: &N) -> N {
    let (n, a) = (&n.conv(), &a.conv());
    if *n < 0 {
        value_error("Stieltjes constants defined for n >= 0");
    }
    if *a == 1 && *n == 0 {
        return euler().pos();
    }
    let orig = prec();
    let f = |x: &N, mag: &N| {
        if crate::pynum::mag(x) > HUGE {
            return zero();
        }
        let xa = x / a;
        let v =
            (&xa - j()) * ln(&(a - j() * x)).pow(n) / (1 + xa.pow(2)) / (exp(&(2 * pi() * x)) - 1);
        v.re() / mag
    };
    let range = ns![0, inf()];
    workprec(orig, || {
        // Normalize integrand by approx. magnitude to speed up quadrature
        // (which uses absolute error)
        let mut mag = N::from(1);
        if *n > 50 {
            set_prec(20);
            mag = quad_error(&|x| f(x, &N::from(1)), &range, Some(3)).0;
        }
        set_prec(orig + 10 + n.pow(0.5).small());
        let s = quad_error(&|x| f(x, &mag), &range, Some(20)).0;
        ln(a).pow(n) / (2 * a) - ln(a).pow(n + 1) / (n + 1) + 2 * s / a * mag
    })
    .pos()
}
