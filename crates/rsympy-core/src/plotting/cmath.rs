//! Complex functions as the C library computes them (glibc 2.39,
//! `math/s_ccosh_template.c` and its neighbours), from the real functions
//! that Rust's `f64` takes from the same library. numpy calls these for its
//! `complex128`, so the last bits agree.

use std::f64::consts::{LN_2, PI};

/// `complex128`: the real and the imaginary part.
pub type C = (f64, f64);

const NAN: C = (f64::NAN, f64::NAN);
/// `(DBL_MAX_EXP - 1) * M_LN2`, whole.
const T: f64 = 709.0;

/// `sincos(x)`, leaving out the numbers too small for it.
fn sincos(x: f64) -> (f64, f64) {
    if x.abs() > f64::MIN_POSITIVE {
        (x.sin(), x.cos())
    } else {
        (x, 1.0)
    }
}

/// `x * 2**n`.
fn scalbn(x: f64, n: i32) -> f64 {
    x * 2f64.powi(n)
}

/// `exp(x) * (c, s)` for an `x` whose `exp` can overflow though the product
/// does not. The products come first as in C.
fn scaled(mut x: f64, mut c: f64, mut s: f64) -> C {
    let e = T.exp();
    for _ in 0..2 {
        if x > T {
            x -= T;
            s *= e;
            c *= e;
        }
    }
    if x > T {
        return (f64::MAX * c, f64::MAX * s);
    }
    let e = x.exp();
    (e * c, e * s)
}

/// The same for `cosh` and `sinh`, which are half of it.
fn scaled_half(x: f64, mut c: f64, mut s: f64) -> C {
    let e = T.exp();
    let mut x = x - T;
    s *= e / 2.0;
    c *= e / 2.0;
    if x > T {
        x -= T;
        s *= e;
        c *= e;
    }
    if x > T {
        return (f64::MAX * c, f64::MAX * s);
    }
    let e = x.exp();
    (e * c, e * s)
}

pub fn ccosh((x, y): C) -> C {
    if x.is_finite() {
        if y.is_finite() {
            let (mut s, c) = sincos(y);
            if x.abs() > T {
                if x.is_sign_negative() {
                    s = -s;
                }
                return scaled_half(x.abs(), c, s);
            }
            return (x.cosh() * c, x.sinh() * s);
        }
        return (f64::NAN, if x == 0.0 { 0.0 } else { f64::NAN });
    }
    if x.is_infinite() {
        if y.is_finite() && y != 0.0 {
            let (s, c) = sincos(y);
            let sign = 1f64.copysign(x);
            return (f64::INFINITY.copysign(c), f64::INFINITY.copysign(s) * sign);
        }
        if y == 0.0 {
            return (f64::INFINITY, y * 1f64.copysign(x));
        }
        return (f64::INFINITY, f64::NAN);
    }
    (f64::NAN, if y == 0.0 { y } else { f64::NAN })
}

pub fn csinh((x, y): C) -> C {
    let negate = x.is_sign_negative();
    let x = x.abs();
    if x.is_finite() {
        if y.is_finite() {
            let (s, mut c) = sincos(y);
            if negate {
                c = -c;
            }
            if x > T {
                return scaled_half(x, c, s);
            }
            return (x.sinh() * c, x.cosh() * s);
        }
        if x == 0.0 {
            return (0f64.copysign(if negate { -1.0 } else { 1.0 }), f64::NAN);
        }
        return NAN;
    }
    if x.is_infinite() {
        if y.is_finite() && y != 0.0 {
            let (s, c) = sincos(y);
            let re = f64::INFINITY.copysign(c);
            return (
                if negate { -re } else { re },
                f64::INFINITY.copysign(s),
            );
        }
        let re = if negate { f64::NEG_INFINITY } else { x };
        if y == 0.0 {
            return (re, y);
        }
        return (f64::INFINITY, f64::NAN);
    }
    (f64::NAN, if y == 0.0 { y } else { f64::NAN })
}

pub fn ctanh((x, y): C) -> C {
    if !x.is_finite() || !y.is_finite() {
        if x.is_infinite() {
            let im = if y.is_finite() && y.abs() > 1.0 {
                0f64.copysign(y.sin() * y.cos())
            } else {
                0f64.copysign(y)
            };
            return (1f64.copysign(x), im);
        }
        if y == 0.0 {
            return (x, y);
        }
        return (if x == 0.0 { x } else { f64::NAN }, f64::NAN);
    }
    let (s, c) = sincos(y);
    // whole, as `(int) ((DBL_MAX_EXP - 1) * M_LN2 / 2)`
    let t = 354.0;
    if x.abs() > t {
        let e = (2.0 * t).exp();
        let re = 1f64.copysign(x);
        let mut im = 4.0 * s * c;
        let x = x.abs() - t;
        im /= e;
        im /= if x > t { e } else { (2.0 * x).exp() };
        return (re, im);
    }
    let (sh, ch) = if x.abs() > f64::MIN_POSITIVE {
        (x.sinh(), x.cosh())
    } else {
        (x, 1.0)
    };
    let den = if sh.abs() > c.abs() * f64::EPSILON {
        sh * sh + c * c
    } else {
        c * c
    };
    (sh * ch / den, s * c / den)
}

pub fn ccos((x, y): C) -> C {
    ccosh((-y, x))
}

pub fn csin((x, y): C) -> C {
    // (its own code, but the same as -i sinh(iz) for what is finite)
    if x.is_finite() && y.is_finite() {
        let (mut s, mut c) = sincos(x.abs());
        if x.is_sign_negative() {
            s = -s;
        }
        if y.abs() > T {
            if y.is_sign_negative() {
                c = -c;
            }
            return scaled_half(y.abs(), s, c);
        }
        return (y.cosh() * s, y.sinh() * c);
    }
    let (re, im) = csinh((-y, x));
    (im, -re)
}

pub fn ctan((x, y): C) -> C {
    let (re, im) = ctanh((-y, x));
    (im, -re)
}

pub fn cexp((x, y): C) -> C {
    if x.is_finite() {
        if y.is_finite() {
            let (s, c) = sincos(y);
            return scaled(x, c, s);
        }
        return NAN;
    }
    if x.is_infinite() {
        if y.is_finite() {
            let value = if x.is_sign_negative() { 0.0 } else { x };
            if y == 0.0 {
                return (value, y);
            }
            let (s, c) = sincos(y);
            return (value.copysign(c), value.copysign(s));
        }
        return if x.is_sign_positive() {
            (f64::INFINITY, f64::NAN)
        } else {
            (0.0, 0f64.copysign(y))
        };
    }
    (f64::NAN, if y == 0.0 { y } else { f64::NAN })
}

/// `x*x + y*y - 1`, exact but for the last rounding (`__x2y2m1`).
fn x2y2m1(x: f64, y: f64) -> f64 {
    let split = |a: f64, b: f64| {
        let hi = a * b;
        (hi, a.mul_add(b, -hi))
    };
    let ((a, b), (c, d)) = (split(x, x), split(y, y));
    let mut v = [b, a, d, c, -1.0];
    let by_size = |p: &f64, q: &f64| p.abs().total_cmp(&q.abs());
    v.sort_by(by_size);
    for i in 0..4 {
        // the larger second
        let (x, y) = (v[i + 1], v[i]);
        let hi = x + y;
        v[i] = (x - hi) + y;
        v[i + 1] = hi;
        v[i + 1..].sort_by(by_size);
    }
    v[4] + v[3] + v[2] + v[1] + v[0]
}

pub fn clog((x, y): C) -> C {
    if x == 0.0 && y == 0.0 {
        let im = if x.is_sign_negative() { PI } else { 0.0 };
        return (-1.0 / x.abs(), im.copysign(y));
    }
    if x.is_nan() || y.is_nan() {
        let inf = x.is_infinite() || y.is_infinite();
        return (if inf { f64::INFINITY } else { f64::NAN }, f64::NAN);
    }
    let (mut a, mut b) = (x.abs(), y.abs());
    let mut scale = 0;
    if a < b {
        std::mem::swap(&mut a, &mut b);
    }
    if a > f64::MAX / 2.0 {
        scale = -1;
        a = scalbn(a, scale);
        b = if b >= f64::MIN_POSITIVE * 2.0 {
            scalbn(b, scale)
        } else {
            0.0
        };
    } else if a < f64::MIN_POSITIVE && b < f64::MIN_POSITIVE {
        scale = f64::MANTISSA_DIGITS as i32;
        a = scalbn(a, scale);
        b = scalbn(b, scale);
    }
    let re = if a == 1.0 && scale == 0 {
        (b * b).ln_1p() / 2.0
    } else if a > 1.0 && a < 2.0 && b < 1.0 && scale == 0 {
        let mut d = (a - 1.0) * (a + 1.0);
        if b >= f64::EPSILON {
            d += b * b;
        }
        d.ln_1p() / 2.0
    } else if (0.5..1.0).contains(&a) && b < f64::EPSILON / 2.0 && scale == 0 {
        ((a - 1.0) * (a + 1.0)).ln_1p() / 2.0
    } else if (0.5..1.0).contains(&a) && scale == 0 && a * a + b * b >= 0.5 {
        x2y2m1(a, b).ln_1p() / 2.0
    } else {
        a.hypot(b).ln() - f64::from(scale) * LN_2
    };
    (re, y.atan2(x))
}

pub fn csqrt((x, y): C) -> C {
    if !x.is_finite() || !y.is_finite() {
        if y.is_infinite() {
            return (f64::INFINITY, y);
        }
        if x.is_infinite() {
            return if x < 0.0 {
                (
                    if y.is_nan() { f64::NAN } else { 0.0 },
                    f64::INFINITY.copysign(y),
                )
            } else {
                (x, if y.is_nan() { y } else { 0f64.copysign(y) })
            };
        }
        return NAN;
    }
    if y == 0.0 {
        return if x < 0.0 {
            (0.0, (-x).sqrt().copysign(y))
        } else {
            (x.sqrt().abs(), 0f64.copysign(y))
        };
    }
    if x == 0.0 {
        let r = if y.abs() >= 2.0 * f64::MIN_POSITIVE {
            (0.5 * y.abs()).sqrt()
        } else {
            0.5 * (2.0 * y.abs()).sqrt()
        };
        return (r, r.copysign(y));
    }
    let (mut a, mut b, mut scale) = (x, y, 0);
    if x.abs() > f64::MAX / 4.0 {
        scale = 1;
        a = scalbn(x, -2);
        b = scalbn(y, -2);
    } else if y.abs() > f64::MAX / 4.0 {
        scale = 1;
        a = if x.abs() >= 4.0 * f64::MIN_POSITIVE {
            scalbn(x, -2)
        } else {
            0.0
        };
        b = scalbn(y, -2);
    } else if x.abs() < 2.0 * f64::MIN_POSITIVE && y.abs() < 2.0 * f64::MIN_POSITIVE {
        scale = -27;
        a = scalbn(x, 54);
        b = scalbn(y, 54);
    }
    let d = a.hypot(b);
    // Use the identity   2  Re res  Im res = Im x to avoid cancellation
    let (mut r, mut s);
    if a > 0.0 {
        r = (0.5 * (d + a)).sqrt();
        if scale == 1 && b.abs() < 2.0 {
            // Avoid possible intermediate underflow
            s = b / r;
            r = scalbn(r, scale);
            scale = 0;
        } else {
            s = 0.5 * (b / r);
        }
    } else {
        s = (0.5 * (d - a)).sqrt();
        if scale == 1 && b.abs() < 2.0 {
            r = (b / s).abs();
            s = scalbn(s, scale);
            scale = 0;
        } else {
            r = (0.5 * (b / s)).abs();
        }
    }
    if scale != 0 {
        r = scalbn(r, scale);
        s = scalbn(s, scale);
    }
    (r, s.copysign(y))
}

pub fn mul((a, b): C, (c, d): C) -> C {
    (a * c - b * d, a * d + b * c)
}

/// `cpow(x, c)`: `cexp(c * clog(x))`, with the product of gcc's `*`, which
/// sees to infinities that became nans.
pub fn cpow(x: C, c: C) -> C {
    cexp(mul_c99(c, clog(x)))
}

/// `__muldc3`.
fn mul_c99((mut a, mut b): C, (mut c, mut d): C) -> C {
    let (ac, bd, ad, bc) = (a * c, b * d, a * d, b * c);
    let (x, y) = (ac - bd, ad + bc);
    if !(x.is_nan() && y.is_nan()) {
        return (x, y);
    }
    let boxed = |v: f64| if v.is_infinite() { 1f64 } else { 0f64 }.copysign(v);
    let clear = |v: f64| if v.is_nan() { 0f64.copysign(v) } else { v };
    let mut recalc = false;
    if a.is_infinite() || b.is_infinite() {
        (a, b, c, d) = (boxed(a), boxed(b), clear(c), clear(d));
        recalc = true;
    }
    if c.is_infinite() || d.is_infinite() {
        (a, b, c, d) = (clear(a), clear(b), boxed(c), boxed(d));
        recalc = true;
    }
    if !recalc && [ac, bd, ad, bc].iter().any(|v| v.is_infinite()) {
        (a, b, c, d) = (clear(a), clear(b), clear(c), clear(d));
        recalc = true;
    }
    if recalc {
        return (
            f64::INFINITY * (a * c - b * d),
            f64::INFINITY * (a * d + b * c),
        );
    }
    (x, y)
}
