//! The functions of Python's `cmath` module, and the powers of complex
//! numbers: CPython's Modules/cmathmodule.c and Objects/complexobject.c.

use std::f64::consts::{E, FRAC_PI_2, LN_2, LN_10};

use super::super::calls::complex_div;
use super::super::dispatch;
use super::super::eval::{Args, type_name};
use super::super::namespace::builtin;
use super::super::pyobj::Obj;
use super::math::{asinh, double};
use crate::error::{ErrorKind, not_ported, raise};

type Cx = (f64, f64);

const LARGE: f64 = f64::MAX / 4.0;

fn log_large() -> f64 {
    LARGE.ln()
}

fn domain() -> ! {
    raise(ErrorKind::ValueError, "math domain error")
}

/// `ERANGE` for an infinite result.
fn bounded(z: Cx) -> Cx {
    if z.0.is_infinite() || z.1.is_infinite() {
        raise(ErrorKind::OverflowError, "math range error");
    }
    z
}

fn sqrt(z: Cx) -> Cx {
    if z.0 == 0.0 && z.1 == 0.0 {
        return (0.0, z.1);
    }
    let (ax, ay) = (z.0.abs(), z.1.abs());
    let s = if ax < f64::MIN_POSITIVE && ay < f64::MIN_POSITIVE {
        let up = 2.0f64.powi(53);
        let ax = ax * up;
        (ax + ax.hypot(ay * up)).sqrt() * 2.0f64.powi(-27)
    } else {
        let ax = ax / 8.0;
        2.0 * (ax + ax.hypot(ay / 8.0)).sqrt()
    };
    let d = ay / (2.0 * s);
    if z.0 >= 0.0 {
        (s, d.copysign(z.1))
    } else {
        (d, s.copysign(z.1))
    }
}

fn exp(z: Cx) -> Cx {
    bounded(if z.0 > log_large() {
        let l = (z.0 - 1.0).exp();
        (l * z.1.cos() * E, l * z.1.sin() * E)
    } else {
        let l = z.0.exp();
        (l * z.1.cos(), l * z.1.sin())
    })
}

fn cosh(z: Cx) -> Cx {
    bounded(if z.0.abs() > log_large() {
        let x = z.0 - 1.0f64.copysign(z.0);
        (z.1.cos() * x.cosh() * E, z.1.sin() * x.sinh() * E)
    } else {
        (z.1.cos() * z.0.cosh(), z.1.sin() * z.0.sinh())
    })
}

fn sinh(z: Cx) -> Cx {
    bounded(if z.0.abs() > log_large() {
        let x = z.0 - 1.0f64.copysign(z.0);
        (z.1.cos() * x.sinh() * E, z.1.sin() * x.cosh() * E)
    } else {
        (z.1.cos() * z.0.sinh(), z.1.sin() * z.0.cosh())
    })
}

fn tanh(z: Cx) -> Cx {
    if z.0.abs() > log_large() {
        let im = 4.0 * z.1.sin() * z.1.cos() * (-2.0 * z.0.abs()).exp();
        return (1.0f64.copysign(z.0), im);
    }
    let (tx, ty) = (z.0.tanh(), z.1.tan());
    let cx = 1.0 / z.0.cosh();
    let txty = tx * ty;
    let denom = 1.0 + txty * txty;
    (tx * (1.0 + ty * ty) / denom, ((ty / denom) * cx) * cx)
}

/// The functions of trigonometry by the hyperbolic ones: `f(i*z)/i`.
fn turned(f: fn(Cx) -> Cx, z: Cx) -> Cx {
    let s = f((-z.1, z.0));
    (s.1, -s.0)
}

fn small(z: Cx) {
    if z.0.abs() > LARGE || z.1.abs() > LARGE {
        not_ported("cmath's inverse functions of numbers so large");
    }
}

fn acos(z: Cx) -> Cx {
    small(z);
    let s1 = sqrt((1.0 - z.0, -z.1));
    let s2 = sqrt((1.0 + z.0, z.1));
    (
        2.0 * s1.0.atan2(s2.0),
        asinh(s2.0 * s1.1 - s2.1 * s1.0),
    )
}

fn acosh(z: Cx) -> Cx {
    small(z);
    let s1 = sqrt((z.0 - 1.0, z.1));
    let s2 = sqrt((z.0 + 1.0, z.1));
    (
        asinh(s1.0 * s2.0 + s1.1 * s2.1),
        2.0 * s1.1.atan2(s2.0),
    )
}

fn casinh(z: Cx) -> Cx {
    small(z);
    let s1 = sqrt((1.0 + z.1, -z.0));
    let s2 = sqrt((1.0 - z.1, z.0));
    (
        asinh(s1.0 * s2.1 - s2.0 * s1.1),
        z.1.atan2(s1.0 * s2.0 - s1.1 * s2.1),
    )
}

fn atanh(z: Cx) -> Cx {
    if z.0 < 0.0 || z.0 == 0.0 && z.0.is_sign_negative() {
        let r = atanh((-z.0, -z.1));
        return (-r.0, -r.1);
    }
    let ay = z.1.abs();
    let large = LARGE.sqrt();
    if z.0 > large || ay > large {
        let h = (z.0 / 2.0).hypot(z.1 / 2.0);
        return (z.0 / 4.0 / h / h, -FRAC_PI_2.copysign(-z.1));
    }
    if z.0 == 1.0 && ay < f64::MIN_POSITIVE.sqrt() {
        if ay == 0.0 {
            domain();
        }
        return (
            -(ay.sqrt() / ay.hypot(2.0).sqrt()).ln(),
            (2.0f64.atan2(-ay) / 2.0).copysign(z.1),
        );
    }
    let d = 1.0 - z.0;
    (
        (4.0 * z.0 / (d * d + ay * ay)).ln_1p() / 4.0,
        -(-2.0 * z.1).atan2(d * (1.0 + z.0) - ay * ay) / 2.0,
    )
}

fn log(z: Cx) -> Cx {
    let (ax, ay) = (z.0.abs(), z.1.abs());
    let re = if ax > LARGE || ay > LARGE {
        (ax / 2.0).hypot(ay / 2.0).ln() + LN_2
    } else if ax < f64::MIN_POSITIVE && ay < f64::MIN_POSITIVE {
        if ax == 0.0 && ay == 0.0 {
            domain();
        }
        let up = 2.0f64.powi(53);
        (ax * up).hypot(ay * up).ln() - 53.0 * LN_2
    } else {
        let h = ax.hypot(ay);
        if (0.71..=1.73).contains(&h) {
            let (am, an) = if ax > ay { (ax, ay) } else { (ay, ax) };
            ((am - 1.0) * (am + 1.0) + an * an).ln_1p() / 2.0
        } else {
            h.ln()
        }
    };
    (re, z.1.atan2(z.0))
}

/// `PyComplex_AsCComplex(o)`.
fn complex(o: &Obj) -> Cx {
    match o {
        Obj::Complex(re, im) => (*re, *im),
        Obj::Expr(_) | Obj::Inst(_) => {
            let complex = Obj::from_entry(builtin("complex").expect("a builtin"));
            match dispatch::call(&complex, vec![o.clone()], vec![]) {
                Obj::Complex(re, im) => (re, im),
                o => not_ported(format!("complex() giving a {}", type_name(&o))),
            }
        }
        o => (double(o), 0.0),
    }
}

fn finite(z: Cx) -> Cx {
    if !z.0.is_finite() || !z.1.is_finite() {
        not_ported("cmath's functions of numbers that are not finite");
    }
    z
}

/// `cmath.<name>(*args)`.
pub(super) fn call(name: &str, args: Args) -> Result<Obj, Args> {
    if !args.kw.is_empty() {
        return Err(args);
    }
    let f: fn(Cx) -> Cx = match name {
        "sqrt" => sqrt,
        "exp" => exp,
        "log" => log,
        "log10" => |z| {
            let r = log(z);
            (r.0 / LN_10, r.1 / LN_10)
        },
        "sin" => |z| turned(sinh, z),
        "cos" => |z| cosh((-z.1, z.0)),
        "tan" => |z| turned(tanh, z),
        "sinh" => sinh,
        "cosh" => cosh,
        "tanh" => tanh,
        "asin" => |z| turned(casinh, z),
        "acos" => acos,
        "atan" => |z| turned(atanh, z),
        "asinh" => casinh,
        "acosh" => acosh,
        "atanh" => atanh,
        "phase" | "polar" | "rect" | "isnan" | "isinf" | "isfinite" => |z| z,
        _ => return Err(args),
    };
    Ok(match (name, args.pos.as_slice()) {
        ("log", [x, base]) => {
            let (x, b) = (log(finite(complex(x))), log(finite(complex(base))));
            if b == (0.0, 0.0) {
                domain();
            }
            complex_div(x, b)
        }
        ("rect", [r, phi]) => {
            let (r, phi) = finite((double(r), double(phi)));
            if phi == 0.0 {
                Obj::Complex(r, r * phi)
            } else {
                Obj::Complex(r * phi.cos(), r * phi.sin())
            }
        }
        ("isnan", [z]) => {
            let z = complex(z);
            Obj::Bool(z.0.is_nan() || z.1.is_nan())
        }
        ("isinf", [z]) => {
            let z = complex(z);
            Obj::Bool(z.0.is_infinite() || z.1.is_infinite())
        }
        ("isfinite", [z]) => {
            let z = complex(z);
            Obj::Bool(z.0.is_finite() && z.1.is_finite())
        }
        ("phase", [z]) => {
            let z = finite(complex(z));
            Obj::Float(z.1.atan2(z.0))
        }
        ("polar", [z]) => {
            let z = finite(complex(z));
            let r = z.0.hypot(z.1);
            Obj::tuple(vec![Obj::Float(r), Obj::Float(z.1.atan2(z.0))])
        }
        ("rect", _) => raise(ErrorKind::TypeError, "rect expected 2 arguments"),
        (_, [z]) => {
            let r = f(finite(complex(z)));
            Obj::Complex(r.0, r.1)
        }
        _ => raise(
            ErrorKind::TypeError,
            format!("cmath.{name}() takes exactly one argument"),
        ),
    })
}

fn product(a: Cx, b: Cx) -> Cx {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

/// `complex_pow(v, w)`: `a**b` where one of them is complex, or a negative
/// float has a power that is no integer.
pub(in crate::parsing) fn pow(a: Cx, b: Cx) -> Obj {
    let zero = || -> ! {
        raise(
            ErrorKind::ZeroDivisionError,
            "zero to a negative or complex power",
        )
    };
    let r = if b.1 == 0.0 && b.0 == b.0.floor() && b.0.abs() <= 100.0 {
        // c_powu(x, n)
        let n = b.0.abs() as u32;
        let (mut r, mut p, mut mask) = ((1.0, 0.0), a, 1);
        while n >= mask {
            if n & mask != 0 {
                r = product(r, p);
            }
            mask <<= 1;
            p = product(p, p);
        }
        if b.0 > 0.0 {
            r
        } else if r == (0.0, 0.0) {
            zero()
        } else {
            match complex_div((1.0, 0.0), r) {
                Obj::Complex(re, im) => (re, im),
                _ => unreachable!("a complex number"),
            }
        }
    } else if a == (0.0, 0.0) {
        if b.1 != 0.0 || b.0 < 0.0 {
            zero();
        }
        (0.0, 0.0)
    } else {
        let vabs = a.0.hypot(a.1);
        let mut len = vabs.powf(b.0);
        let at = a.1.atan2(a.0);
        let mut phase = at * b.0;
        if b.1 != 0.0 {
            len *= (-at * b.1).exp();
            phase += b.1 * vabs.ln();
        }
        (len * phase.cos(), len * phase.sin())
    };
    if r.0.is_infinite() || r.1.is_infinite() {
        raise(ErrorKind::OverflowError, "complex exponentiation");
    }
    Obj::Complex(r.0, r.1)
}
