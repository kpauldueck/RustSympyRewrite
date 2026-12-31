//! Complex functions with the C library's bits.
//!
//! numpy calls the C library for its `complex128`. For numbers of ordinary
//! size that comes down to the textbook identities below, each worked out in
//! one natural order from the real functions, which Rust's `f64` takes from
//! the same library; so the last bits agree. Zeros, infinities and NaNs follow
//! the tables in Annex G of the C standard. In `tanh` and `tan` of numbers past
//! 354 the tiny part can differ in its last digit.

use std::f64::consts::LN_2;

/// `complex128`: the real and the imaginary part.
pub type C = (f64, f64);

const NAN: C = (f64::NAN, f64::NAN);
const INF: f64 = f64::INFINITY;
/// The largest whole number whose `exp` is finite.
const LAST: f64 = 709.0;

/// `exp(x) * v` for `x > 0`, where `exp(x)` alone may overflow.
fn times_exp(mut x: f64, mut v: f64) -> f64 {
    if v == 0.0 {
        return v;
    }
    while x > LAST && v.is_finite() {
        v *= LAST.exp();
        x -= LAST;
    }
    if v.is_finite() { x.exp() * v } else { v }
}

/// `exp(x)*cos(y), exp(x)*sin(y)`
pub fn cexp((x, y): C) -> C {
    if y == 0.0 {
        return (x.exp(), y);
    }
    if !y.is_finite() {
        return match x {
            f64::NEG_INFINITY => (0.0, 0f64.copysign(y)),
            INF => (INF, f64::NAN),
            _ => NAN,
        };
    }
    if x.is_nan() {
        return NAN;
    }
    let (s, c) = (y.sin(), y.cos());
    if x > LAST && x.is_finite() {
        return (times_exp(x, c), times_exp(x, s));
    }
    let e = x.exp();
    (e * c, e * s)
}

/// `cosh(x)*cos(y), sinh(x)*sin(y)`
pub fn ccosh((x, y): C) -> C {
    if y == 0.0 && !x.is_finite() {
        let im = if x.is_nan() { y } else { y * x.signum() };
        return (x.cosh(), im);
    }
    if !y.is_finite() {
        return match x {
            0.0 => (f64::NAN, 0.0),
            _ if x.is_infinite() => (INF, f64::NAN),
            _ => NAN,
        };
    }
    let (s, c) = (y.sin(), y.cos());
    if x.abs() > LAST && x.is_finite() {
        let s = s.copysign(s * x);
        return (times_exp(x.abs(), c / 2.0), times_exp(x.abs(), s / 2.0));
    }
    (x.cosh() * c, x.sinh() * s)
}

/// `sinh(x)*cos(y), cosh(x)*sin(y)`
pub fn csinh((x, y): C) -> C {
    if y == 0.0 && !x.is_finite() {
        return (x.sinh(), y);
    }
    if !y.is_finite() {
        return match x {
            0.0 => (x, f64::NAN),
            _ if x.is_infinite() => (INF, f64::NAN),
            _ => NAN,
        };
    }
    let (s, c) = (y.sin(), y.cos());
    if x.abs() > LAST && x.is_finite() {
        let c = c.copysign(c * x);
        return (times_exp(x.abs(), c / 2.0), times_exp(x.abs(), s / 2.0));
    }
    (x.sinh() * c, x.cosh() * s)
}

/// `(sinh(x)*cosh(x) + I*sin(y)*cos(y)) / (sinh(x)**2 + cos(y)**2)`
pub fn ctanh((x, y): C) -> C {
    if y == 0.0 && !x.is_finite() {
        return (x.tanh(), y);
    }
    if !y.is_finite() {
        return match x {
            0.0 => (x, f64::NAN),
            _ if x.is_infinite() => (x.signum(), 0f64.copysign(y)),
            _ => NAN,
        };
    }
    let (s, c) = (y.sin(), y.cos());
    if x.abs() > LAST / 2.0 {
        // (the denominator is exp(2*|x|)/4)
        let small = (-x.abs()).exp();
        return (x.signum(), 4.0 * s * c * small * small);
    }
    let (sinh, cosh) = (x.sinh(), x.cosh());
    let below = sinh * sinh + c * c;
    (sinh * cosh / below, s * c / below)
}

/// `cosh(I*z)`
pub fn ccos((x, y): C) -> C {
    ccosh((-y, x))
}

/// `-I*sinh(I*z)`
pub fn csin((x, y): C) -> C {
    let (re, im) = csinh((-y, x));
    (im, -re)
}

/// `-I*tanh(I*z)`
pub fn ctan((x, y): C) -> C {
    let (re, im) = ctanh((-y, x));
    (im, -re)
}

/// `a**2 + b**2 - 1` for numbers whose squares add up to about 1, where the
/// plain formula loses digits.
///
/// Each square is split into its double and the rest, exactly. Then the two
/// smallest numbers of the pile are replaced by their sum, which stays in the
/// pile, and what it lost, until one is left; that one and the losses are added
/// from the largest down. (The nearest double would come out of fewer steps,
/// but the C library's value is this one, a last digit off now and then.)
fn squares_less_one(a: f64, b: f64) -> f64 {
    let (aa, bb) = (a * a, b * b);
    let mut pile = vec![-1.0, aa, bb, a.mul_add(a, -aa), b.mul_add(b, -bb)];
    let mut losses = vec![];
    while pile.len() > 1 {
        // (the smallest is the last)
        pile.sort_by(|p: &f64, q: &f64| q.abs().total_cmp(&p.abs()));
        let (small, large) = (pile.pop().unwrap_or(0.0), pile.pop().unwrap_or(0.0));
        let sum = large + small;
        losses.push(small - (sum - large));
        pile.push(sum);
    }
    losses.iter().rev().fold(pile[0], |all, lost| all + lost)
}

/// `log(|z|), arg(z)`
pub fn clog((x, y): C) -> C {
    let (a, b) = (x.abs().max(y.abs()), x.abs().min(y.abs()));
    let arg = y.atan2(x);
    if x.is_nan() || y.is_nan() || a.is_infinite() || a == 0.0 {
        // (`hypot` of an infinity and a NaN is infinite)
        return (x.hypot(y).ln(), arg);
    }
    // next to 1, the logarithm of |z|**2 = 1 + d keeps the digits of d
    let d = if a == 1.0 || (1.0..2.0).contains(&a) && b < 1.0 {
        (a - 1.0) * (a + 1.0) + b * b
    } else if (0.5..1.0).contains(&a) && b < f64::EPSILON / 2.0 {
        (a - 1.0) * (a + 1.0)
    } else if (0.5..1.0).contains(&a) && a * a + b * b >= 0.5 {
        squares_less_one(a, b)
    } else {
        // (halved, or made 2**53 times as big, to stay in range)
        let (scale, log) = if a > f64::MAX / 2.0 {
            (0.5, LN_2)
        } else if a < f64::MIN_POSITIVE {
            (2f64.powi(53), -53.0 * LN_2)
        } else {
            return (a.hypot(b).ln(), arg);
        };
        return ((a * scale).hypot(b * scale).ln() + log, arg);
    };
    (d.ln_1p() / 2.0, arg)
}

/// The root whose real part is not negative.
pub fn csqrt((x, y): C) -> C {
    if y.is_infinite() {
        return (INF, y);
    }
    if x.is_nan() || y.is_nan() && x.is_finite() {
        return NAN;
    }
    if x.is_infinite() {
        let other = if y.is_nan() { y } else { 0.0 };
        return if x > 0.0 {
            (x, other.copysign(y))
        } else {
            (other, INF.copysign(y))
        };
    }
    if y == 0.0 {
        let root = x.abs().sqrt();
        return if x < 0.0 {
            (0.0, root.copysign(y))
        } else {
            (root, y)
        };
    }
    let size = x.abs().max(y.abs());
    let (large, small) = (size > f64::MAX / 4.0, size < 2.0 * f64::MIN_POSITIVE);
    if large || small {
        let (scale, back) = if large {
            (0.25, 2.0)
        } else {
            (2f64.powi(54), 2f64.powi(-27))
        };
        let (re, im) = csqrt((x * scale, y * scale));
        return (re * back, im * back);
    }
    if x == 0.0 {
        let part = (0.5 * y.abs()).sqrt();
        return (part, part.copysign(y));
    }
    // the part that nothing cancels in, and the other from 2*re*im = y
    let main = (0.5 * (x.hypot(y) + x.abs())).sqrt();
    let other = 0.5 * (y.abs() / main);
    if x > 0.0 {
        (main, other.copysign(y))
    } else {
        (other, main.copysign(y))
    }
}

pub fn mul((a, b): C, (c, d): C) -> C {
    (a * c - b * d, a * d + b * c)
}

/// `cpow(x, c)`: `cexp(c * clog(x))`, with the product of C's `*`, which
/// sees to infinities that became NaNs.
pub fn cpow(x: C, c: C) -> C {
    cexp(mul_c99(c, clog(x)))
}

/// `p * q` as Annex G has it: infinite where a factor or a partial product is.
fn mul_c99(p: C, q: C) -> C {
    let plain = mul(p, q);
    if !(plain.0.is_nan() && plain.1.is_nan()) {
        return plain;
    }
    let infinite = |z: C| z.0.is_infinite() || z.1.is_infinite();
    let partial = (p.0 * q.0, p.1 * q.1);
    let crossed = (p.0 * q.1, p.1 * q.0);
    if ![p, q, partial, crossed].into_iter().any(infinite) {
        return plain;
    }
    // the direction alone, of an infinite number; no NaNs in another
    let direction = |z: C| {
        let whole = infinite(z);
        let part = |v: f64| match whole {
            true => if v.is_infinite() { 1f64 } else { 0.0 }.copysign(v),
            false if v.is_nan() => 0f64.copysign(v),
            false => v,
        };
        (part(z.0), part(z.1))
    };
    let (re, im) = mul(direction(p), direction(q));
    (INF * re, INF * im)
}
