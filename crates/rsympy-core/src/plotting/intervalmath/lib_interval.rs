//! `sympy.plotting.intervalmath.lib_interval`: functions of intervals.
//!
//! SymPy calls numpy here. numpy has code of its own for some of these
//! functions, which differs in the last digit from one CPU to the next; the
//! recordings are made with it switched off (`oracle/suite/codec.py`), and
//! then numpy asks the C library, as [`super::libm`] does.

use std::f64::consts::FRAC_PI_2;

use super::interval::{everything, is_false, is_interval, is_number, of, valid};
use super::libm;
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, max, min, tup, v};

/// `lib_interval.name(*args)`.
pub(super) fn call(name: &str, args: &mut Args) -> Option<Obj> {
    match name {
        "imin" | "imax" | "And" | "Or" => {
            args.no_more_keywords();
            let args = std::mem::take(&mut args.pos);
            return Some(match name {
                "And" => reduce(&args, false),
                "Or" => reduce(&args, true),
                _ => extreme(name, &args),
            });
        }
        _ => {}
    }
    let function = match name {
        "Abs" => abs,
        "exp" => exp,
        "log" => log,
        "log10" => |x: &Obj| logarithm(x, f64::log10),
        "atan" => |x: &Obj| monotonic(x, f64::atan),
        "sin" => sin,
        "cos" => cos,
        "tan" => |x: &Obj| (v(sin(x)) / v(cos(x))).0,
        "sqrt" => sqrt,
        "sinh" => |x: &Obj| monotonic(x, f64::sinh),
        "cosh" => cosh,
        "tanh" => |x: &Obj| monotonic(x, f64::tanh),
        "asin" => |x: &Obj| inverse(x, f64::asin),
        "acos" => |x: &Obj| inverse(x, f64::acos),
        "ceil" => |x: &Obj| step(x, f64::ceil),
        "floor" => |x: &Obj| step(x, f64::floor),
        "acosh" => acosh,
        "asinh" => |x: &Obj| match sort(x) {
            X::Neither => not_implemented_error(),
            _ => monotonic(x, libm::asinh),
        },
        "atanh" => atanh,
        _ => return None,
    };
    let [x] = args.bind(["x"], 1);
    Some(function(&x.expect("required")))
}

/// The argument of a function.
enum X {
    Number(V),
    /// The start, the end and `is_valid`.
    Interval(f64, f64, V),
    Neither,
}

fn sort(x: &Obj) -> X {
    if is_number(x) {
        return X::Number(v(x));
    }
    if !is_interval(x) {
        return X::Neither;
    }
    let x = v(x);
    let bound = |name| match x.attr(name).0 {
        Obj::Float(x) => x,
        _ => unreachable!("the bounds are floats"),
    };
    X::Interval(bound("start"), bound("end"), x.attr("is_valid"))
}

/// `raise NotImplementedError`
fn unknown() -> ! {
    raise(ErrorKind::NotImplementedError, "")
}

/// `return NotImplementedError`: the class.
fn not_implemented_error() -> Obj {
    dispatch::object("builtins.NotImplementedError", true)
}

/// `interval(np.f(x))` of a Python number.
fn at(f: fn(f64) -> f64, x: &V) -> Obj {
    let y = match &x.0 {
        Obj::Bool(_) => not_ported("numpy's half precision result for a bool"),
        Obj::Float(x) => f(*x),
        // numpy's integers go from -2**63 to 2**64 - 1
        x if v(x).cmp("<", v(2).pow(64)) && v(x).cmp(">=", -v(2).pow(63)) => match (v(x) * 1.0).0 {
            Obj::Float(x) => f(x),
            _ => unreachable!("a float"),
        },
        _ => type_error("loop of ufunc does not support argument 0 of type int"),
    };
    of(y, y, Obj::Bool(true))
}

fn invalid() -> Obj {
    everything(Obj::Bool(false))
}

/// Python's `min(a, b)`.
fn py_min(a: f64, b: f64) -> f64 {
    if b < a { b } else { a }
}

/// Python's `max(a, b)`.
fn py_max(a: f64, b: f64) -> f64 {
    if b > a { b } else { a }
}

fn abs(x: &Obj) -> Obj {
    match sort(x) {
        X::Number(x) => valid(&x.abs(), &x.abs()),
        X::Interval(a, b, is_valid) if a < 0.0 && b > 0.0 => {
            of(0.0, py_max(a.abs(), b.abs()), is_valid.0)
        }
        X::Interval(a, b, _) => of(a.abs(), b.abs(), Obj::Bool(true)),
        X::Neither => unknown(),
    }
}

fn monotonic(x: &Obj, f: fn(f64) -> f64) -> Obj {
    match sort(x) {
        X::Number(x) => at(f, &x),
        X::Interval(a, b, is_valid) => of(f(a), f(b), is_valid.0),
        X::Neither => unknown(),
    }
}

pub(super) fn exp(x: &Obj) -> Obj {
    monotonic(x, f64::exp)
}

pub(super) fn log(x: &Obj) -> Obj {
    logarithm(x, f64::ln)
}

/// `log(x)` or `log10(x)`.
fn logarithm(x: &Obj, f: fn(f64) -> f64) -> Obj {
    match sort(x) {
        X::Number(x) if x.cmp("<=", 0) => invalid(),
        X::Number(x) => at(f, &x),
        X::Interval(_, _, is_valid) if !is_valid.truthy() => everything(is_valid.0),
        X::Interval(_, b, _) if b <= 0.0 => invalid(),
        X::Interval(a, _, _) if a <= 0.0 => everything(Obj::None),
        X::Interval(a, b, _) => of(f(a), f(b), Obj::Bool(true)),
        X::Neither => unknown(),
    }
}

/// `x // y`, as Python rounds it.
fn floordiv(x: f64, y: f64) -> f64 {
    match v(x).op("//", y).0 {
        Obj::Float(q) => q,
        _ => unreachable!("a float"),
    }
}

fn sin(x: &Obj) -> Obj {
    match sort(x) {
        X::Number(x) => at(f64::sin, &x),
        X::Interval(_, _, is_valid) if !is_valid.truthy() => of(-1.0, 1.0, is_valid.0),
        X::Interval(a, b, is_valid) => {
            periodic(f64::sin, a, b, is_valid, Obj::Bool(true), [1.0, 3.0])
        }
        X::Neither => unknown(),
    }
}

fn cos(x: &Obj) -> Obj {
    match sort(x) {
        // (SymPy's code says sin)
        X::Number(x) => at(f64::sin, &x),
        X::Interval(a, b, is_valid) if !(a.is_finite() && b.is_finite()) => {
            of(-1.0, 1.0, is_valid.0)
        }
        X::Interval(a, b, is_valid) => {
            let own = is_valid.0.clone();
            periodic(f64::cos, a, b, is_valid, own, [0.0, 2.0])
        }
        X::Neither => unknown(),
    }
}

/// `sin` or `cos` of an interval, which has a maximum at the start of the
/// quadrants `peaks[0] + 4*n` and a minimum at `peaks[1] + 4*n`. The result
/// is `turning` if the interval is in several quadrants, else `is_valid`.
fn periodic(f: fn(f64) -> f64, a: f64, b: f64, is_valid: V, turning: Obj, peaks: [f64; 2]) -> Obj {
    let (na, nb) = (floordiv(a, FRAC_PI_2), floordiv(b, FRAC_PI_2));
    let mut start = py_min(f(a), f(b));
    let mut end = py_max(f(a), f(b));
    if nb - na > 4.0 {
        return of(-1.0, 1.0, is_valid.0);
    }
    if na == nb {
        return of(start, end, is_valid.0);
    }
    let passes = |peak: f64| floordiv(na - peak, 4.0) != floordiv(nb - peak, 4.0);
    if passes(peaks[0]) {
        end = 1.0;
    }
    if passes(peaks[1]) {
        start = -1.0;
    }
    of(start, end, turning)
}

fn sqrt(x: &Obj) -> Obj {
    match sort(x) {
        X::Number(x) if x.cmp(">", 0) => at(f64::sqrt, &x),
        X::Number(_) => invalid(),
        X::Interval(_, b, _) if b < 0.0 => invalid(),
        X::Interval(a, _, _) if a < 0.0 => everything(Obj::None),
        X::Interval(a, b, is_valid) => of(a.sqrt(), b.sqrt(), is_valid.0),
        X::Neither => unknown(),
    }
}

/// `imin(*args)` or `imax(*args)`.
fn extreme(name: &str, args: &[Obj]) -> Obj {
    if !args.iter().all(|a| is_number(a) || is_interval(a)) {
        return not_implemented_error();
    }
    let good: Vec<&Obj> = args
        .iter()
        .filter(|a| is_number(a) || v(a).attr("is_valid").truthy())
        .collect();
    if good.is_empty() {
        let all_false = args.iter().all(|a| is_false(&v(a).attr("is_valid")));
        return everything(if all_false {
            Obj::Bool(false)
        } else {
            Obj::None
        });
    }
    let bound = |which: &str| {
        let bounds: Vec<V> = good
            .iter()
            .map(|a| if is_number(a) { v(a) } else { v(a).attr(which) })
            .collect();
        if name == "imin" {
            min(&bounds)
        } else {
            max(&bounds)
        }
    };
    valid(&bound("start"), &bound("end"))
}

fn cosh(x: &Obj) -> Obj {
    match sort(x) {
        X::Interval(a, b, is_valid) if a < 0.0 && b > 0.0 => {
            of(1.0, py_max(a.cosh(), b.cosh()), is_valid.0)
        }
        _ => monotonic(x, f64::cosh),
    }
}

/// `asin(x)` or `acos(x)`.
fn inverse(x: &Obj, f: fn(f64) -> f64) -> Obj {
    match sort(x) {
        X::Number(x) if x.abs().cmp(">", 1) => invalid(),
        X::Number(x) => at(f, &x),
        X::Interval(a, b, is_valid) if is_false(&is_valid) || a > 1.0 || b < -1.0 => invalid(),
        X::Interval(a, b, _) if a < -1.0 || b > 1.0 => everything(Obj::None),
        X::Interval(a, b, is_valid) => of(f(a), f(b), is_valid.0),
        // (the function ends without a return)
        X::Neither => Obj::None,
    }
}

/// `ceil(x)` or `floor(x)`.
fn step(x: &Obj, f: fn(f64) -> f64) -> Obj {
    match sort(x) {
        X::Number(V(Obj::Float(x))) => of(f(x), f(x), Obj::Bool(true)),
        // an integer of any size stays what it is
        X::Number(x) => valid(&x, &x),
        X::Interval(_, _, is_valid) if is_false(&is_valid) => invalid(),
        X::Interval(a, b, is_valid) => {
            let (a, b) = (f(a), f(b));
            of(a, b, if a == b { is_valid.0 } else { Obj::None })
        }
        X::Neither => not_implemented_error(),
    }
}

fn acosh(x: &Obj) -> Obj {
    match sort(x) {
        X::Number(x) if x.cmp("<", 1) => invalid(),
        X::Number(x) => at(libm::acosh, &x),
        X::Interval(_, b, _) if b < 1.0 => invalid(),
        X::Interval(a, _, _) if a < 1.0 => everything(Obj::None),
        X::Interval(a, b, is_valid) => of(libm::acosh(a), libm::acosh(b), is_valid.0),
        X::Neither => not_implemented_error(),
    }
}

fn atanh(x: &Obj) -> Obj {
    match sort(x) {
        X::Number(x) if x.abs().cmp(">=", 1) => invalid(),
        X::Number(x) => at(libm::atanh, &x),
        X::Interval(a, b, is_valid) if is_false(&is_valid) || a >= 1.0 || b <= -1.0 => invalid(),
        X::Interval(a, b, _) if a <= -1.0 || b >= 1.0 => everything(Obj::None),
        X::Interval(a, b, is_valid) => of(libm::atanh(a), libm::atanh(b), is_valid.0),
        X::Neither => not_implemented_error(),
    }
}

/// `And(*args)` (`strong` is `False`) or `Or(*args)` (`True`) of pairs of
/// three-valued truths: `strong` wins, then `None`.
fn reduce(args: &[Obj], strong: bool) -> Obj {
    let is_strong = |x: &V| matches!(x.0, Obj::Bool(b) if b == strong);
    let join = |a: V, b: V| {
        if is_strong(&a) || is_strong(&b) {
            Obj::Bool(strong)
        } else if a.is_none() || b.is_none() {
            Obj::None
        } else {
            Obj::Bool(!strong)
        }
    };
    let pair = |a: V, b: &Obj| {
        let b = v(b);
        tup(vec![join(a.at(0), b.at(0)), join(a.at(1), b.at(1))])
    };
    match args.split_first() {
        None => type_error("reduce() of empty iterable with no initial value"),
        Some((first, rest)) => rest.iter().fold(v(first), pair).0,
    }
}
