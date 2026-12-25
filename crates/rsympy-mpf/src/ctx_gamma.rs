//! The context functions of mpmath built on `gammazeta`
//! (`functions/factorials.py`: `gammaprod`, `binomial`, `rf`, `ff`,
//! `fac2`), `psi`, `bernoulli`, and `lambertw`
//! (`functions/functions.py`).

use rsympy_num::Int;

use crate::ctx::*;
use crate::gammazeta::*;
use crate::mpf::*;

fn int(n: i64) -> Value {
    convert_int(&Int::from(n))
}

fn float(x: f64) -> Value {
    Value::Mpf(from_float(x, 0, ROUND_FAST))
}

/// `int(m)` for a real value.
fn to_python_int(m: &Value) -> CtxResult<Int> {
    match m {
        Value::Mpf(m) => Ok(to_int(m, None)?),
        Value::Mpc(_) => Err(CtxError::Type(
            "int() argument must be a string, a bytes-like object or a real number, not 'mpc'"
                .into(),
        )),
    }
}

fn small(n: &Int) -> CtxResult<i64> {
    n.as_i64()
        .ok_or(CtxError::NotPorted("an order that does not fit 64 bits"))
}

/// `ctx.psi(m, z)`.
pub fn psi(m: &Value, z: &Value) -> CtxResult<Value> {
    let m = small(&to_python_int(m)?)?;
    let (prec, rnd) = prec_rounding();
    if m < 0 {
        return Err(CtxError::NotPorted("psi of a negative order"));
    }
    Ok(match z {
        Value::Mpf(x) => Value::Mpf(mpf_psi(m, x, prec, rnd)?),
        Value::Mpc(z) => Value::Mpc(mpc_psi(m, z, prec, rnd)?),
    })
}

/// `ctx.bernoulli(n)`.
pub fn bernoulli(n: &Value) -> CtxResult<Value> {
    let n = small(&to_python_int(n)?)?;
    let (prec, rnd) = prec_rounding();
    Ok(Value::Mpf(mpf_bernoulli(n, prec, Some(rnd))?))
}

/// `ctx.zeta(s)`.
pub fn zeta(s: &Value) -> CtxResult<Value> {
    let (prec, rnd) = prec_rounding();
    let r = match s {
        Value::Mpf(x) => mpf_zeta(x, prec, rnd).map(Value::Mpf),
        Value::Mpc(z) => mpc_zeta(z, prec, rnd).map(Value::Mpc),
    };
    match r {
        Err(MpfError::NotImplemented) => Err(CtxError::NotPorted("zeta at a large complex number")),
        r => Ok(r?),
    }
}

/// `ctx.gammaprod(a, b)`.
pub fn gammaprod(a: &[Value], b: &[Value]) -> CtxResult<Value> {
    let split =
        |xs: &[Value]| -> (Vec<Value>, Vec<Value>) { xs.iter().cloned().partition(isnpint) };
    let (mut poles_num, regular_num) = split(a);
    let (mut poles_den, regular_den) = split(b);
    // One more pole in numerator or denominator gives 0 or inf
    if poles_num.len() < poles_den.len() {
        return Ok(Value::Mpf(FZERO));
    }
    if poles_num.len() > poles_den.len() {
        return Ok(Value::Mpf(FINF));
    }
    // All poles cancel
    // lim G(i)/G(j) = (-1)**(i+j) * gamma(1-j) / gamma(1-i)
    let p = extraprec(15, || {
        let mut p = one();
        while let (Some(i), Some(j)) = (poles_num.pop(), poles_den.pop()) {
            let sign = pow(&int(-1), &add(&i, &j))?;
            let g = mul(&sign, &gamma(&sub(&one(), &j))?);
            p = mul(&p, &div(&g, &gamma(&sub(&one(), &i))?)?);
        }
        for x in &regular_num {
            p = mul(&p, &gamma(x)?);
        }
        for x in &regular_den {
            p = div(&p, &gamma(x)?)?;
        }
        CtxResult::Ok(p)
    })?;
    Ok(pos(&p))
}

/// `ctx.fadd(x, y, prec=2*ctx.prec)`.
fn fadd2(x: &Value, y: &Value) -> Value {
    workprec(2 * prec(), || add(x, y))
}

/// `ctx.fsub(x, y, prec=2*ctx.prec)`.
fn fsub2(x: &Value, y: &Value) -> Value {
    workprec(2 * prec(), || sub(x, y))
}

/// `ctx.binomial(n, k)`.
pub fn binomial(n: &Value, k: &Value) -> CtxResult<Value> {
    let n1 = fadd2(n, &one());
    let k1 = fadd2(k, &one());
    let nk1 = fsub2(&n1, k);
    gammaprod(&[n1], &[k1, nk1])
}

/// `ctx.rf(x, n)`.
pub fn rf(x: &Value, n: &Value) -> CtxResult<Value> {
    gammaprod(&[fadd2(x, n)], std::slice::from_ref(x))
}

/// `ctx.ff(x, n)`.
pub fn ff(x: &Value, n: &Value) -> CtxResult<Value> {
    let x1 = fadd2(x, &one());
    let xn1 = fadd2(&fsub2(x, n), &one());
    gammaprod(&[x1], &[xn1])
}

/// `ctx.fac2(x)`.
pub fn fac2(x: &Value) -> CtxResult<Value> {
    defun_wrapped(|| {
        if isinf(x) {
            return Ok(if eq(x, &Value::Mpf(FINF)) {
                x.clone()
            } else {
                Value::Mpf(FNAN)
            });
        }
        // 2**(x/2)*(pi/2)**((cospi(x)-1)/4)*gamma(x/2+1)
        let half = div(x, &int(2))?;
        let a = pow(&int(2), &half)?;
        let pi2 = div(&CtxConstant::Pi.value(), &int(2))?;
        let b = pow(&pi2, &div(&sub(&cospi(x)?, &one()), &int(4))?)?;
        Ok(mul(&mul(&a, &b), &gamma(&add(&half, &one()))?))
    })
}

// ---------------------------------------------------------------------
// The Lambert W function
// ---------------------------------------------------------------------

/// `_lambertw_special(z, k)`.
fn lambertw_special(z: &Value, k: &Int) -> CtxResult<Value> {
    // W(0,0) = 0; all other branches are singular
    if !truthy(z) {
        if k.is_zero() {
            return Ok(z.clone());
        }
        return Ok(add(&Value::Mpf(FNINF), z));
    }
    let pi_j = |n: &Int| mul(&mul_int(&CtxConstant::Pi.value(), n), &j());
    let k2 = &Int::from(2) * k;
    if eq(z, &Value::Mpf(FINF)) {
        if k.is_zero() {
            return Ok(z.clone());
        }
        return Ok(add(z, &pi_j(&k2)));
    }
    if eq(z, &Value::Mpf(FNINF)) {
        return Ok(add(&neg(z), &pi_j(&(&k2 + 1))));
    }
    // Some kind of nan or complex inf/nan?
    ln(z)
}

/// A Python `complex`; an imaginary part of `None` is a Python `float`.
#[derive(Clone, Copy)]
struct Py(f64, Option<f64>);

/// A Python `complex`.
fn c(re: f64, im: f64) -> Py {
    Py(re, Some(im))
}

impl Py {
    fn im(self) -> f64 {
        self.1.unwrap_or(0.0)
    }
    fn zip(self, o: Py, re: f64, im: f64) -> Py {
        Py(re, (self.1.is_some() || o.1.is_some()).then_some(im))
    }
    fn add(self, o: Py) -> Py {
        self.zip(o, self.0 + o.0, self.im() + o.im())
    }
    fn sub(self, o: Py) -> Py {
        self.zip(o, self.0 - o.0, self.im() - o.im())
    }
    fn mul(self, o: Py) -> Py {
        let (a, b, c, d) = (self.0, self.im(), o.0, o.im());
        self.zip(o, a * c - b * d, a * d + b * c)
    }
    fn div(self, o: Py) -> Py {
        let (a, b, c, d) = (self.0, self.im(), o.0, o.im());
        if o.1.is_none() {
            return self.zip(o, a / c, b / c);
        }
        let m = c * c + d * d;
        self.zip(o, (a * c + b * d) / m, (b * c - a * d) / m)
    }
    fn sqrt(self) -> Py {
        match self.1 {
            None => Py(self.0.powf(0.5), None),
            Some(im) => {
                let r = self.0.hypot(im).powf(0.5);
                let t = im.atan2(self.0) * 0.5;
                c(r * t.cos(), r * t.sin())
            }
        }
    }
    /// `math.log` or `cmath.log`.
    fn log(self) -> Py {
        match self.1 {
            None => Py(self.0.ln(), None),
            Some(im) => c(self.0.hypot(im).ln(), im.atan2(self.0)),
        }
    }
    fn value(self) -> Value {
        match (float(self.0), self.1.map(float)) {
            (Value::Mpf(re), Some(Value::Mpf(im))) => Value::Mpc((re, im)),
            (re, _) => re,
        }
    }
}

/// `L1 - L2 + L2/L1 + L2*(L2-2)/(2*L1**2)` for Python numbers.
fn log_terms(l1: Py, l2: Py) -> Py {
    let two = Py(2.0, None);
    let last = l2.mul(l2.sub(two)).div(two.mul(l1.mul(l1)));
    l1.sub(l2).add(l2.div(l1)).add(last)
}

/// `_lambertw_approx_hybrid(z, k)` for `k` 0 or -1.
// (mpmath's coefficients: the -0.318 is not meant to be -1/pi)
#[allow(clippy::approx_constant)]
fn lambertw_approx_hybrid(z: &Value, k: i64) -> Py {
    let f = |v: &Mpf| to_float(v, false, ROUND_FAST).expect("not strict");
    let x = f(&z.real());
    let im = z.imag();
    let imag_sign = if im.man.is_zero() && im == FZERO {
        0
    } else if im.sign == 1 {
        -1
    } else {
        1
    };
    let mut y = f(&im);
    // hack to work regardless of whether Python supports -0.0
    if y == 0.0 {
        y = 0.0;
    }
    let real = |x: f64| Py(x, None);
    let mut z = c(x, y);
    let r = -0.367879441171442;
    let near_branch = |z: Py, sign: f64| {
        let d = z.sub(real(r));
        real(-1.0)
            .add(real(sign * 2.33164398159712).mul(d.sqrt()))
            .sub(real(1.81218788563936).mul(d))
    };
    let (l1, l2);
    if k == 0 {
        if -4.0 < y && y < 4.0 && -1.0 < x && x < 2.5 {
            let taylor = |a: Py, b: Py, at: Py| a.add(b.mul(z.sub(at)));
            if imag_sign != 0 {
                // Taylor series in upper/lower half-plane
                if y > 1.00 {
                    return taylor(c(0.876, 0.645), c(0.118, -0.174), c(0.75, 2.5));
                }
                if y > 0.25 {
                    return taylor(c(0.505, 0.204), c(0.375, -0.132), c(0.75, 0.5));
                }
                if y < -1.00 {
                    return taylor(c(0.876, -0.645), c(0.118, 0.174), c(0.75, -2.5));
                }
                if y < -0.25 {
                    return taylor(c(0.505, -0.204), c(0.375, 0.132), c(0.75, -0.5));
                }
            }
            // Taylor series near -1
            if x < -0.5 {
                let s = if imag_sign >= 0 { 1.0 } else { -1.0 };
                return taylor(c(-0.318, s * 1.34), c(-0.697, -s * 0.593), real(-1.0));
            }
            // return real type
            if imag_sign == 0 && x > r {
                z = real(x);
            }
            // Singularity near -1/e
            if x < -0.2 {
                return near_branch(z, 1.0);
            }
            // Taylor series near 0
            if x < 0.5 {
                return z;
            }
            // Simple linear approximation
            return real(0.2).add(real(0.3).mul(z));
        }
        l1 = if imag_sign == 0 && x > 0.0 {
            real(x).log()
        } else {
            z.log()
        };
        l2 = l1.log();
    } else {
        // return real type
        if imag_sign == 0 && r < x && x < 0.0 {
            z = real(x);
        }
        if imag_sign >= 0 && y < 0.1 && -0.6 < x && x < -0.2 {
            return near_branch(z, -1.0);
        }
        if imag_sign == 0 && (-0.2..0.0).contains(&x) {
            let l1 = (-x).ln();
            return real(l1 - (-l1).ln());
        }
        let turn = if imag_sign == -1 && y == 0.0 && x < 0.0 {
            std::f64::consts::PI
        } else {
            std::f64::consts::TAU
        };
        l1 = c(z.0, z.im()).log().sub(c(0.0, turn));
        l2 = l1.log();
    }
    log_terms(l1, l2)
}

/// `ctx.mag(x)` of a nonzero number.
fn finite_mag(x: &Value) -> CtxResult<i64> {
    match mag(x) {
        Mag::Finite(m) => Ok(m),
        _ => Err(CtxError::NotPorted("lambertw at an extreme value")),
    }
}

/// `ctx.sum_accurately(lambda: [z, ctx.exp(-1)])`.
fn distance_to_branch(z: &Value) -> CtxResult<Value> {
    let prec = prec();
    let mut extra = 10;
    loop {
        let (s, cancellation, p) = workprec(prec + extra + 5, || {
            let e = exp(&int(-1))?;
            let s = add(z, &e);
            // (z rounded to the precision is the first partial sum)
            let max_mag = finite_mag(z)?.max(finite_mag(&e)?);
            let c = match mag(&s) {
                Mag::NegInf => None,
                Mag::Finite(m) => Some(max_mag - m),
                _ => return Err(CtxError::NotPorted("lambertw at an extreme value")),
            };
            Ok((s, c, crate::ctx::prec()))
        })?;
        match cancellation {
            Some(c) if c < extra => return Ok(s),
            Some(c) => extra += c.min(p),
            None => extra += p,
        }
    }
}

/// The series of Corless et al. near the branch point -1/e.
fn branch_point_series(z: &Value, k: i64, tol: i64) -> CtxResult<(Value, bool)> {
    let cancellation = -finite_mag(&distance_to_branch(z)?)?;
    let prec = prec();
    set_prec(prec + cancellation);
    let ez = mul(&CtxConstant::E.value(), z);
    let mut p = sqrt(&mul_int(&add(&ez, &one()), &Int::from(2)))?;
    set_prec(prec);
    if k != 0 {
        p = neg(&p);
    }
    let mut u = vec![int(-1), int(1)];
    let mut a = vec![int(2), int(-1)];
    let mut s = Value::Mpf(FZERO);
    for l in 0..cancellation.max(2) as usize {
        if l >= u.len() {
            let terms: Vec<Mpf> = (2..l).map(|j| mul(&u[j], &u[l + 1 - j]).real()).collect();
            let (prec, rnd) = prec_rounding();
            a.push(Value::Mpf(mpf_sum(&terms, prec, rnd, false)));
            let li = l as i64;
            let t = add(&div(&u[l - 2], &int(2))?, &div(&a[l - 2], &int(4))?);
            let t = div(&mul_int(&t, &Int::from(li - 1)), &int(li + 1))?;
            let t = sub(&t, &div(&a[l], &int(2))?);
            u.push(sub(&t, &div(&u[l - 1], &int(li + 1))?));
        }
        let term = mul(&u[l], &pow_int(&p, &Int::from(l as i64))?);
        s = add(&s, &term);
        if match mag(&term) {
            Mag::Finite(m) => m < -tol,
            m => m == Mag::NegInf,
        } {
            return Ok((s, true));
        }
    }
    set_prec(prec + cancellation / 2);
    Ok((s, false))
}

/// `_lambertw_series(z, k, tol)`.
fn lambertw_series(z: &Value, k: &Int, tol: i64) -> CtxResult<(Value, bool)> {
    let magz = finite_mag(z)?;
    let im = z.imag();
    let im_real = im == FZERO;
    let e_inv = 0.36787944117144;
    if -10 < magz && magz < 900 && *k > -1000 && *k < 1000 {
        let k = k.as_i64().expect("small");
        // Near the branch point at -1/e
        if magz < 1 && lt(&fabs(&add(z, &float(e_inv))), &float(0.05))? {
            let im_negative = im.sign == 1;
            if k == 0 || (k == -1 && !im_negative) || (k == 1 && im_negative) {
                return branch_point_series(z, k, tol);
            }
        }
        if k == 0 || k == -1 {
            return Ok((lambertw_approx_hybrid(z, k).value(), false));
        }
    }
    let re = Value::Mpf(z.real());
    let l1 = if k.is_zero() {
        if magz < -1 {
            return Ok((mul(z, &sub(&one(), z)), false));
        }
        ln(z)?
    } else if *k == -1 && im_real && lt(&float(-e_inv), &re)? && lt(&re, &int(0))? {
        let l1 = ln(&neg(z))?;
        return Ok((sub(&l1, &ln(&neg(&l1))?), false));
    } else {
        // This holds both as z -> 0 and z -> inf.
        // Relative error is O(1/log(z)).
        let j2 = Value::Mpc((FZERO, FTWO));
        let turn = mul_int(&mul(&j2, &CtxConstant::Pi.value()), k);
        add(&ln(z)?, &turn)
    };
    let l2 = ln(&l1)?;
    // L1 - L2 + L2/L1 + L2*(L2-2)/(2*L1**2)
    let den = mul_int(&pow_int(&l1, &Int::from(2))?, &Int::from(2));
    let last = div(&mul(&l2, &sub(&l2, &int(2))), &den)?;
    let v = add(&add(&sub(&l1, &l2), &div(&l2, &l1)?), &last);
    Ok((v, false))
}

/// `ctx.lambertw(z, k)`.
pub fn lambertw(z: &Value, k: &Value) -> CtxResult<Value> {
    let k = to_python_int(k)?;
    if !isnormal(z) {
        return lambertw_special(z, &k);
    }
    let kmag = if k.is_zero() {
        1
    } else {
        finite_mag(&convert_int(&k))?
    };
    let w = extraprec(20 + kmag, || {
        let tol = prec() - 5;
        let (mut w, done) = lambertw_series(z, &k, tol)?;
        if done {
            return Ok(w);
        }
        // Use Halley iteration to solve w*exp(w) = z
        let two = int(2);
        for _ in 0..100 {
            let ew = exp(&w)?;
            let wew = mul(&w, &ew);
            let wewz = sub(&wew, z);
            let den = add(&mul(&two, &w), &two);
            let t = div(&mul(&add(&w, &two), &wewz), &den)?;
            let wn = sub(&w, &div(&wewz, &sub(&add(&wew, &ew), &t))?);
            let d = mag(&sub(&wn, &w));
            let limit = match mag(&wn) {
                Mag::Finite(m) => Mag::Finite(m - tol),
                m => m,
            };
            w = wn;
            // mag(wn-w) <= mag(wn) - tol
            if d != Mag::Nan && limit != Mag::Nan && !d.gt(limit) {
                break;
            }
        }
        CtxResult::Ok(w)
    })?;
    Ok(pos(&w))
}
