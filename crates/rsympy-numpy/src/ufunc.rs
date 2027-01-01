//! The functions that numpy applies to arrays item by item ("ufuncs"), with
//! the types it chooses for them.

use std::f64::consts::{LN_2, LOG2_E, PI};

use crate::array::{Buf, broadcast_shapes};
use crate::cmath::{self, C};
use crate::{DType, Error, FLOAT64, INT64, NdArray, Object, Result, Scalar, libm};

/// An argument of such a function.
#[derive(Clone, Debug)]
pub struct Operand<O> {
    pub array: NdArray<O>,
    /// A number of Python's own, whose type gives way to the array's.
    pub python: bool,
}

impl<O: Object> Operand<O> {
    pub fn array(array: NdArray<O>) -> Operand<O> {
        Operand {
            array,
            python: false,
        }
    }

    pub fn python(x: Scalar) -> Operand<O> {
        Operand {
            array: NdArray::scalar(x.dtype(), x),
            python: true,
        }
    }
}

const COMPARISONS: [&str; 6] = [
    "equal",
    "not_equal",
    "less",
    "less_equal",
    "greater",
    "greater_equal",
];

/// The functions of floats alone that take one number.
const FLOATING: [&str; 26] = [
    "sin", "cos", "tan", "arcsin", "arccos", "arctan", "sinh", "cosh", "tanh", "arcsinh",
    "arccosh", "arctanh", "exp", "exp2", "expm1", "log", "log2", "log10", "log1p", "sqrt", "cbrt",
    "rint", "deg2rad", "rad2deg", "fabs", "spacing",
];

/// Another name of the same function.
fn canonical(name: &str) -> &str {
    match name {
        "abs" => "absolute",
        "true_divide" => "divide",
        "mod" => "remainder",
        "pow" => "power",
        "conj" => "conjugate",
        "acos" => "arccos",
        "acosh" => "arccosh",
        "asin" => "arcsin",
        "asinh" => "arcsinh",
        "atan" => "arctan",
        "atanh" => "arctanh",
        "atan2" => "arctan2",
        "radians" => "deg2rad",
        "degrees" => "rad2deg",
        name => name,
    }
}

/// How many arrays the function takes; `None` if there is none of this name.
pub fn number_of_arguments(name: &str) -> Option<usize> {
    let name = canonical(name);
    if COMPARISONS.contains(&name) {
        return Some(2);
    }
    if FLOATING.contains(&name) {
        return Some(1);
    }
    Some(match name {
        "add" | "subtract" | "multiply" | "divide" | "floor_divide" | "remainder" | "fmod"
        | "power" | "float_power" | "maximum" | "minimum" | "fmax" | "fmin" | "arctan2"
        | "hypot" | "copysign" | "logaddexp" | "logaddexp2" | "logical_and" | "logical_or"
        | "logical_xor" | "bitwise_and" | "bitwise_or" | "bitwise_xor" | "left_shift"
        | "right_shift" | "gcd" | "lcm" | "heaviside" => 2,
        "negative" | "positive" | "absolute" | "sign" | "conjugate" | "square" | "reciprocal"
        | "logical_not" | "invert" | "isnan" | "isinf" | "isfinite" | "signbit" | "floor"
        | "ceil" | "trunc" => 1,
        _ => return None,
    })
}

pub fn is_ufunc(name: &str) -> bool {
    number_of_arguments(name).is_some()
}

fn unsupported(name: &str) -> Error {
    Error::type_error(format!(
        "ufunc '{name}' not supported for the input types, and the inputs could not be safely coerced to any supported types according to the casting rule ''safe''"
    ))
}

/// The type that the arguments have in common.
fn common_type<O: Object>(args: &[Operand<O>]) -> DType {
    let strong = args.iter().filter(|a| !a.python).map(|a| a.array.dtype());
    let weak = args.iter().filter(|a| a.python).map(|a| a.array.dtype());
    match strong.reduce(DType::promote) {
        Some(t) => weak.fold(t, DType::promote_python),
        None => weak.reduce(DType::promote).expect("an argument"),
    }
}

/// `x` and `y` item by item; a single item goes with all of the other.
fn zip<T: Clone, R>(x: &[T], y: &[T], f: impl Fn(&T, &T) -> R) -> Vec<R> {
    match (x, y) {
        ([x], y) => y.iter().map(|y| f(x, y)).collect(),
        (x, [y]) => x.iter().map(|x| f(x, y)).collect(),
        _ => x.iter().zip(y).map(|(x, y)| f(x, y)).collect(),
    }
}

/// `numpy.name(*args)`.
pub fn apply<O: Object>(name: &str, args: &[Operand<O>]) -> Result<NdArray<O>> {
    let name = canonical(name);
    match number_of_arguments(name) {
        None => return Err(Error::not_ported(format!("numpy.{name}"))),
        Some(n) if n != args.len() => {
            return Err(Error::type_error(format!(
                "{name}() takes from {n} to {} positional arguments but {} were given",
                n + 1,
                args.len()
            )));
        }
        _ => {}
    }
    let common = common_type(args);
    match args {
        [a] => {
            let (dtype, buf) = unary(name, common, &a.array.items())?;
            Ok(NdArray::new(a.array.shape().to_vec(), dtype, buf))
        }
        [a, b] => {
            let shape = broadcast_shapes(&[a.array.shape(), b.array.shape()])?;
            let kind = kernel_type(name, common)?;
            let size = crate::total(&shape, kind);
            let give = |a: &Operand<O>| -> Result<Buf<O>> {
                let from = a.array.dtype();
                if a.python && kind.is_integer() && from.is_integer() {
                    // (this has to fit)
                    let n = a.array.number(0).expect("a number");
                    return Ok(Buf::of(kind, vec![kind.cast(n, true)?; size.min(1)]));
                }
                let items = if a.array.size() == size || a.array.size() == 1 && size > 0 {
                    a.array.to_buf()
                } else {
                    a.array.broadcast_to(&shape)?.to_buf()
                };
                items.cast(from, kind)
            };
            if COMPARISONS.contains(&name)
                && kind.is_integer()
                && let Some(v) = compare_integers(name, a, b, &shape)?
            {
                return Ok(NdArray::bools(shape, v));
            }
            let (dtype, buf) = binary(name, kind, &give(a)?, &give(b)?)?;
            Ok(NdArray::new(shape, dtype, buf))
        }
        _ => unreachable!("one or two arguments"),
    }
}

/// `numpy.name(*args)` of single numbers of these types.
pub fn apply_scalars(name: &str, args: &[(DType, Scalar)]) -> Result<(DType, Scalar)> {
    let args: Vec<Operand<crate::NoObject>> = args
        .iter()
        .map(|(t, x)| Operand::array(NdArray::scalar(*t, *x)))
        .collect();
    let r = apply(name, &args)?;
    Ok((r.dtype(), r.number(0).expect("a number")))
}

/// Integers of two types, or numbers of Python's that do not fit the array's
/// type, are compared as they are.
fn compare_integers<O: Object>(
    name: &str,
    a: &Operand<O>,
    b: &Operand<O>,
    shape: &[usize],
) -> Result<Option<Vec<bool>>> {
    let whole = |a: &Operand<O>| a.array.dtype().is_integer() || a.array.dtype() == DType::Bool;
    if !whole(a) || !whole(b) || (a.array.dtype() == b.array.dtype()) {
        return Ok(None);
    }
    let values = |a: &Operand<O>| -> Result<Vec<i128>> {
        let a = a.array.broadcast_to(shape)?;
        let items = a.items();
        Ok((0..a.size())
            .map(|i| match items.number(a.dtype(), i) {
                Some(Scalar::Int(n)) => n,
                Some(Scalar::Bool(b)) => i128::from(b),
                _ => unreachable!("integers"),
            })
            .collect())
    };
    Ok(Some(zip(&values(a)?, &values(b)?, compared(name))))
}

fn compared<T: PartialOrd>(name: &str) -> impl Fn(&T, &T) -> bool + use<T> {
    let f: fn(&T, &T) -> bool = match name {
        "equal" => |x, y| x == y,
        "not_equal" => |x, y| x != y,
        "less" => |x, y| x < y,
        "less_equal" => |x, y| x <= y,
        "greater" => |x, y| x > y,
        _ => |x, y| x >= y,
    };
    f
}

/// The type that a function of two arguments works with.
fn kernel_type(name: &str, common: DType) -> Result<DType> {
    if common == DType::Object {
        return Ok(common);
    }
    let whole = common.is_integer() || common == DType::Bool;
    Ok(match name {
        "divide" if whole => FLOAT64,
        "float_power" => common.promote(FLOAT64),
        "power" | "floor_divide" | "remainder" | "fmod" if common == DType::Bool => DType::Int(8),
        "arctan2" | "hypot" | "copysign" | "logaddexp" | "logaddexp2" | "heaviside" => {
            if matches!(common, DType::Complex(_)) {
                return Err(unsupported(name));
            }
            common.floating()
        }
        "floor_divide" | "remainder" | "fmod" if matches!(common, DType::Complex(_)) => {
            return Err(unsupported(name));
        }
        "bitwise_and" | "bitwise_or" | "bitwise_xor" | "left_shift" | "right_shift" | "gcd"
        | "lcm"
            if !whole =>
        {
            return Err(unsupported(name));
        }
        "left_shift" | "right_shift" | "gcd" | "lcm" if common == DType::Bool => DType::Int(8),
        "logical_and" | "logical_or" | "logical_xor" => DType::Bool,
        _ => common,
    })
}

fn binary<O: Object>(name: &str, t: DType, a: &Buf<O>, b: &Buf<O>) -> Result<(DType, Buf<O>)> {
    let is_comparison = COMPARISONS.contains(&name);
    Ok(match (a, b) {
        (Buf::Object(x), Buf::Object(y)) => {
            let items: Result<Vec<O>> = zip(x, y, |x, y| match name {
                "logical_and" => Ok(if x.truthy() { y } else { x }.clone()),
                "logical_or" => Ok(if x.truthy() { x } else { y }.clone()),
                "maximum" | "minimum" | "fmax" | "fmin" => {
                    let op = if name.ends_with("max") || name == "maximum" {
                        "greater_equal"
                    } else {
                        "less_equal"
                    };
                    Ok(if O::binary(op, x, y)?.truthy() { x } else { y }.clone())
                }
                _ => O::binary(name, x, y),
            })
            .into_iter()
            .collect();
            let items = items?;
            if is_comparison {
                let bools = items.iter().map(Object::truthy).collect();
                return Ok((DType::Bool, Buf::Bool(bools)));
            }
            (DType::Object, Buf::Object(items))
        }
        (Buf::Bool(x), Buf::Bool(y)) => {
            let f: fn(&bool, &bool) -> bool = match name {
                "add" | "logical_or" | "bitwise_or" | "maximum" | "fmax" => |x, y| x | y,
                "multiply" | "logical_and" | "bitwise_and" | "minimum" | "fmin" => |x, y| x & y,
                "logical_xor" | "bitwise_xor" => |x, y| x ^ y,
                "subtract" => {
                    return Err(Error::type_error(
                        "numpy boolean subtract, the `-` operator, is not supported, use the bitwise_xor, the `^` operator, or the logical_xor function instead.",
                    ));
                }
                _ if is_comparison => {
                    return Ok((DType::Bool, Buf::Bool(zip(x, y, compared(name)))));
                }
                _ => return Err(Error::not_ported(format!("numpy.{name} of booleans"))),
            };
            (DType::Bool, Buf::Bool(zip(x, y, f)))
        }
        (Buf::Int(x), Buf::Int(y)) => {
            if is_comparison {
                let r = if t == DType::UInt(64) {
                    let f = compared::<u64>(name);
                    zip(x, y, |x, y| f(&(*x as u64), &(*y as u64)))
                } else {
                    zip(x, y, compared(name))
                };
                return Ok((DType::Bool, Buf::Bool(r)));
            }
            let r: Result<Vec<i64>> = match name {
                "add" => Ok(zip(x, y, |x, y| t.wrap(x.wrapping_add(*y)))),
                "subtract" => Ok(zip(x, y, |x, y| t.wrap(x.wrapping_sub(*y)))),
                "multiply" => Ok(zip(x, y, |x, y| t.wrap(x.wrapping_mul(*y)))),
                _ => zip(x, y, |x, y| integers(name, t, *x, *y).map(|n| t.wrap(n)))
                    .into_iter()
                    .collect(),
            };
            (t, Buf::Int(r?))
        }
        (Buf::Float(x), Buf::Float(y)) => {
            if is_comparison {
                return Ok((DType::Bool, Buf::Bool(zip(x, y, compared(name)))));
            }
            let mut r = match name {
                // (written out, so that the compiler makes vector code)
                "add" => zip(x, y, |x, y| x + y),
                "subtract" => zip(x, y, |x, y| x - y),
                "multiply" => zip(x, y, |x, y| x * y),
                "divide" => zip(x, y, |x, y| x / y),
                _ => {
                    let f = float_function(name)?;
                    zip(x, y, |x, y| f(*x, *y))
                }
            };
            if t != FLOAT64 {
                r.iter_mut().for_each(|x| *x = t.round(*x));
            }
            (t, Buf::Float(r))
        }
        (Buf::Complex(x), Buf::Complex(y)) => {
            if is_comparison {
                let r = zip(x, y, |x, y| complex_compare(name, *x, *y));
                return Ok((DType::Bool, Buf::Bool(r)));
            }
            let f: fn(C, C) -> C = match name {
                "add" => |x, y| (x.0 + y.0, x.1 + y.1),
                "subtract" => |x, y| (x.0 - y.0, x.1 - y.1),
                "multiply" => cmath::mul,
                "divide" => complex_divide,
                "power" | "float_power" => complex_power,
                "maximum" => |x, y| {
                    if x.0.is_nan() || x.1.is_nan() || complex_compare("greater_equal", x, y) {
                        x
                    } else {
                        y
                    }
                },
                "minimum" => |x, y| {
                    if x.0.is_nan() || x.1.is_nan() || complex_compare("less_equal", x, y) {
                        x
                    } else {
                        y
                    }
                },
                _ => {
                    return Err(Error::not_ported(format!(
                        "numpy.{name} of complex numbers"
                    )));
                }
            };
            let round = |z: C| (t.round(z.0), t.round(z.1));
            (t, Buf::Complex(zip(x, y, |x, y| round(f(*x, *y)))))
        }
        _ => unreachable!("both are of one type"),
    })
}

/// Functions of two integers that can fail or need care with a `uint64`.
fn integers(name: &str, t: DType, x: i64, y: i64) -> Result<i64> {
    let (a, b) = (t.int_value(x), t.int_value(y));
    Ok(match name {
        "floor_divide" | "remainder" | "fmod" if b == 0 => 0,
        "floor_divide" => (a / b - i128::from(a % b != 0 && (a < 0) != (b < 0))) as i64,
        "remainder" => {
            let m = a % b;
            (if m != 0 && (m < 0) != (b < 0) {
                m + b
            } else {
                m
            }) as i64
        }
        "fmod" => (a % b) as i64,
        "power" if b < 0 => {
            return Err(Error::value(
                "Integers to negative integer powers are not allowed.",
            ));
        }
        "power" => {
            let (mut r, mut p, mut n) = (1i64, x, b);
            while n > 0 {
                if n & 1 == 1 {
                    r = r.wrapping_mul(p);
                }
                p = p.wrapping_mul(p);
                n >>= 1;
            }
            r
        }
        "maximum" | "fmax" => a.max(b) as i64,
        "minimum" | "fmin" => a.min(b) as i64,
        "bitwise_and" => x & y,
        "bitwise_or" => x | y,
        "bitwise_xor" => x ^ y,
        "left_shift" if (0..i128::from(t.itemsize() as u8) * 8).contains(&b) => x << b,
        "left_shift" => 0,
        "right_shift" if (0..i128::from(t.itemsize() as u8) * 8).contains(&b) => (a >> b) as i64,
        "right_shift" => {
            if a < 0 {
                -1
            } else {
                0
            }
        }
        "gcd" | "lcm" => {
            let (mut g, mut h) = (a.abs(), b.abs());
            while h != 0 {
                (g, h) = (h, g % h);
            }
            match name {
                "gcd" => g as i64,
                _ if g == 0 => 0,
                _ => (a.abs() / g * b.abs()) as i64,
            }
        }
        _ => return Err(Error::not_ported(format!("numpy.{name} of integers"))),
    })
}

type Real2 = fn(f64, f64) -> f64;

fn float_function(name: &str) -> Result<Real2> {
    Ok(match name {
        "floor_divide" => |x, y| divmod(x, y).0,
        "remainder" => |x, y| divmod(x, y).1,
        "fmod" => |x, y| x % y,
        "power" | "float_power" => |x, y| if y == 2.0 { x * x } else { x.powf(y) },
        // (a nan wins)
        "maximum" => |x, y| if x >= y || x.is_nan() { x } else { y },
        "minimum" => |x, y| if x <= y || x.is_nan() { x } else { y },
        "fmax" => |x, y| if x >= y || y.is_nan() { x } else { y },
        "fmin" => |x, y| if x <= y || y.is_nan() { x } else { y },
        "arctan2" => f64::atan2,
        "hypot" => f64::hypot,
        "copysign" => f64::copysign,
        "heaviside" => |x, h| {
            if x.is_nan() {
                x
            } else if x == 0.0 {
                h
            } else if x < 0.0 {
                0.0
            } else {
                1.0
            }
        },
        "logaddexp" => |x, y| {
            let d = x - y;
            if x == y {
                x + LN_2
            } else if d > 0.0 {
                x + (-d).exp().ln_1p()
            } else if d <= 0.0 {
                y + d.exp().ln_1p()
            } else {
                d
            }
        },
        "logaddexp2" => |x, y| {
            let d = x - y;
            let log2_1p = |x: f64| LOG2_E * x.ln_1p();
            if x == y {
                x + 1.0
            } else if d > 0.0 {
                x + log2_1p((-d).exp2())
            } else if d <= 0.0 {
                y + log2_1p(d.exp2())
            } else {
                d
            }
        },
        "logical_and" | "logical_or" => unreachable!("of booleans"),
        _ => return Err(unsupported(name)),
    })
}

/// `npy_divmod`: the quotient and the remainder with the divisor's sign.
fn divmod(a: f64, b: f64) -> (f64, f64) {
    let mut m = a % b;
    if b == 0.0 {
        return (a / b, m);
    }
    let mut div = (a - m) / b;
    if m != 0.0 {
        if (b < 0.0) != (m < 0.0) {
            m += b;
            div -= 1.0;
        }
    } else {
        m = 0f64.copysign(b);
    }
    let floor = if div != 0.0 {
        let f = div.floor();
        if div - f > 0.5 { f + 1.0 } else { f }
    } else {
        0f64.copysign(a / b)
    };
    (floor, m)
}

/// `/` of complex numbers (Smith's algorithm).
pub(crate) fn complex_divide((a, b): C, (c, d): C) -> C {
    if c.abs() >= d.abs() {
        if c == 0.0 && d == 0.0 {
            return (a / c.abs(), b / c.abs());
        }
        let ratio = d / c;
        let scale = 1.0 / (c + d * ratio);
        ((a + b * ratio) * scale, (b - a * ratio) * scale)
    } else {
        let ratio = c / d;
        let scale = 1.0 / (d + c * ratio);
        ((a * ratio + b) * scale, (b * ratio - a) * scale)
    }
}

/// numpy's power of complex numbers.
fn complex_power(a: C, b: C) -> C {
    let (br, bi) = b;
    if b == (0.0, 0.0) {
        return (1.0, 0.0);
    }
    if a == (0.0, 0.0) {
        return if br > 0.0 {
            (0.0, 0.0)
        } else {
            (f64::NAN, f64::NAN)
        };
    }
    if bi == 0.0 && br > -100.0 && br < 100.0 && br == br.trunc() {
        match br as i64 {
            1 => return a,
            2 => return cmath::mul(a, a),
            3 => return cmath::mul(a, cmath::mul(a, a)),
            _ => {}
        }
        let n = br.abs() as u64;
        let (mut r, mut p, mut mask) = ((1.0, 0.0), a, 1u64);
        loop {
            if n & mask != 0 {
                r = cmath::mul(r, p);
            }
            mask <<= 1;
            if n < mask {
                break;
            }
            p = cmath::mul(p, p);
        }
        return if br < 0.0 {
            complex_divide((1.0, 0.0), r)
        } else {
            r
        };
    }
    cmath::cpow(a, b)
}

/// numpy orders complex numbers by the real part, then the imaginary one.
pub(crate) fn complex_compare(name: &str, x: C, y: C) -> bool {
    let sure = !x.1.is_nan() && !y.1.is_nan();
    match name {
        "equal" => x == y,
        "not_equal" => x != y,
        "less" => x.0 < y.0 && sure || x.0 == y.0 && x.1 < y.1,
        "less_equal" => x.0 < y.0 && sure || x.0 == y.0 && x.1 <= y.1,
        "greater" => complex_compare("less", y, x),
        _ => complex_compare("less_equal", y, x),
    }
}

/// `npy_hypot`-free size of a complex number, as numpy's own loop has it.
pub(crate) fn complex_abs((x, y): C) -> f64 {
    let (x, y) = (x.abs(), y.abs());
    if x.is_infinite() || y.is_infinite() {
        return f64::INFINITY;
    }
    if x.is_nan() || y.is_nan() {
        return f64::NAN;
    }
    let (large, small) = if x >= y { (x, y) } else { (y, x) };
    if large == 0.0 {
        return 0.0;
    }
    let scale = small / large;
    large * (scale * scale + 1.0).sqrt()
}

/// `numpy.sign(z)`: z/|z|.
fn complex_sign((x, y): C) -> C {
    let one = |x: f64| 1f64.copysign(x);
    let size = x.hypot(y);
    match (x.is_infinite(), y.is_infinite()) {
        _ if size.is_nan() => (f64::NAN, f64::NAN),
        (true, true) => (f64::NAN, f64::NAN),
        (true, false) => (one(x), 0.0),
        (false, true) => (0.0, one(y)),
        _ if size == 0.0 => (0.0, 0.0),
        _ => (x / size, y / size),
    }
}

fn real_function(name: &str) -> Option<fn(f64) -> f64> {
    Some(match name {
        "sin" => f64::sin,
        "cos" => f64::cos,
        "tan" => f64::tan,
        "arcsin" => f64::asin,
        "arccos" => f64::acos,
        "arctan" => f64::atan,
        "sinh" => f64::sinh,
        "cosh" => f64::cosh,
        "tanh" => f64::tanh,
        "arcsinh" => libm::asinh,
        "arccosh" => libm::acosh,
        "arctanh" => libm::atanh,
        "exp" => f64::exp,
        "exp2" => f64::exp2,
        "expm1" => f64::exp_m1,
        "log" => f64::ln,
        "log2" => f64::log2,
        "log10" => f64::log10,
        "log1p" => f64::ln_1p,
        "sqrt" => f64::sqrt,
        "cbrt" => f64::cbrt,
        "rint" => f64::round_ties_even,
        "fabs" => f64::abs,
        "deg2rad" => |x| x * (PI / 180.0),
        "rad2deg" => |x| x * (180.0 / PI),
        "spacing" => |x| {
            let next = f64::from_bits(x.to_bits() + 1);
            next - x
        },
        _ => return None,
    })
}

/// The functions of a float that give integers for integers.
fn plain_function(name: &str) -> Option<fn(f64) -> f64> {
    Some(match name {
        "negative" => |x| -x,
        "absolute" => f64::abs,
        "sign" => |x| {
            if x.is_nan() {
                x
            } else if x > 0.0 {
                1.0
            } else if x < 0.0 {
                -1.0
            } else {
                0.0
            }
        },
        "square" => |x| x * x,
        "reciprocal" => |x| 1.0 / x,
        "floor" => f64::floor,
        "ceil" => f64::ceil,
        "trunc" => f64::trunc,
        "positive" | "conjugate" => |x| x,
        _ => return None,
    })
}

fn complex_function(name: &str) -> Result<fn(C) -> C> {
    Ok(match name {
        "sin" => cmath::csin,
        "cos" => cmath::ccos,
        "tan" => cmath::ctan,
        "sinh" => cmath::csinh,
        "cosh" => cmath::ccosh,
        "tanh" => cmath::ctanh,
        "exp" => cmath::cexp,
        "log" => cmath::clog,
        "sqrt" => cmath::csqrt,
        "exp2" => |z| cmath::cexp((z.0 * LN_2, z.1 * LN_2)),
        "log2" => |z| {
            let (a, b) = cmath::clog(z);
            (a * LOG2_E, b * LOG2_E)
        },
        "log10" => |z| {
            let (a, b) = cmath::clog(z);
            (a * std::f64::consts::LOG10_E, b * std::f64::consts::LOG10_E)
        },
        "expm1" => |(x, y)| {
            let a = (y / 2.0).sin();
            (x.exp_m1() * y.cos() - 2.0 * a * a, x.exp() * y.sin())
        },
        "log1p" => |(x, y)| {
            let l = (x + 1.0).hypot(y);
            (l.ln(), y.atan2(x + 1.0))
        },
        "arcsin" | "arccos" | "arctan" | "arcsinh" | "arccosh" | "arctanh" => {
            return Err(Error::not_ported(format!(
                "numpy.{name} of a complex number"
            )));
        }
        "rint" => |(x, y)| (x.round_ties_even(), y.round_ties_even()),
        _ => return Err(unsupported(name)),
    })
}

fn unary<O: Object>(name: &str, t: DType, a: &Buf<O>) -> Result<(DType, Buf<O>)> {
    if let Buf::Object(v) = a {
        return match name {
            "isnan" | "isinf" | "isfinite" | "signbit" => Err(unsupported(name)),
            "logical_not" => {
                let v = v.iter().map(|x| O::from_scalar(Scalar::Bool(!x.truthy())));
                Ok((DType::Object, Buf::Object(v.collect())))
            }
            "square" => {
                let v: Result<_> = v.iter().map(|x| O::binary("multiply", x, x)).collect();
                Ok((DType::Object, Buf::Object(v?)))
            }
            "reciprocal" => {
                let one = O::from_scalar(Scalar::Int(1));
                let v: Result<_> = v.iter().map(|x| O::binary("divide", &one, x)).collect();
                Ok((DType::Object, Buf::Object(v?)))
            }
            _ => {
                let v: Result<_> = v.iter().map(|x| O::unary(name, x)).collect();
                Ok((DType::Object, Buf::Object(v?)))
            }
        };
    }
    if FLOATING.contains(&name) {
        let to = t.floating();
        let own;
        let a = if to == t {
            a
        } else {
            own = a.clone().cast(t, to)?;
            &own
        };
        return match a {
            Buf::Float(v) => {
                let f = real_function(name).ok_or_else(|| unsupported(name))?;
                let mut r: Vec<f64> = v.iter().map(|x| f(*x)).collect();
                if to != FLOAT64 {
                    r.iter_mut().for_each(|x| *x = to.round(*x));
                }
                Ok((to, Buf::Float(r)))
            }
            Buf::Complex(v) => {
                let f = complex_function(name)?;
                let r = v.iter().map(|z| {
                    let (x, y) = f(*z);
                    (to.round(x), to.round(y))
                });
                Ok((to, Buf::Complex(r.collect())))
            }
            _ => unreachable!("a floating type"),
        };
    }
    let bools = |v: Vec<bool>| Ok((DType::Bool, Buf::Bool(v)));
    match (name, a) {
        ("logical_not", _) => {
            let truths: Vec<bool> = (0..a.len())
                .map(|i| !a.number(t, i).expect("a number").truthy())
                .collect();
            bools(truths)
        }
        ("isnan" | "isinf", Buf::Bool(_) | Buf::Int(_)) => bools(vec![false; a.len()]),
        ("isfinite", Buf::Bool(_) | Buf::Int(_)) => bools(vec![true; a.len()]),
        ("isnan", Buf::Float(v)) => bools(v.iter().map(|x| x.is_nan()).collect()),
        ("isinf", Buf::Float(v)) => bools(v.iter().map(|x| x.is_infinite()).collect()),
        ("isfinite", Buf::Float(v)) => bools(v.iter().map(|x| x.is_finite()).collect()),
        ("isnan", Buf::Complex(v)) => {
            bools(v.iter().map(|z| z.0.is_nan() || z.1.is_nan()).collect())
        }
        ("isinf", Buf::Complex(v)) => bools(
            v.iter()
                .map(|z| z.0.is_infinite() || z.1.is_infinite())
                .collect(),
        ),
        ("isfinite", Buf::Complex(v)) => bools(
            v.iter()
                .map(|z| z.0.is_finite() && z.1.is_finite())
                .collect(),
        ),
        ("signbit", Buf::Float(v)) => bools(v.iter().map(|x| x.is_sign_negative()).collect()),
        ("signbit", _) => unary(name, FLOAT64, &a.clone().cast(t, FLOAT64)?),
        ("absolute", Buf::Complex(v)) => {
            let to = t.real();
            let r = v.iter().map(|z| to.round(complex_abs(*z))).collect();
            Ok((to, Buf::Float(r)))
        }
        (_, Buf::Bool(v)) => match name {
            "absolute" | "floor" | "ceil" | "trunc" => Ok((t, Buf::Bool(v.clone()))),
            "invert" => bools(v.iter().map(|x| !x).collect()),
            "conjugate" | "square" | "reciprocal" => {
                let to = DType::Int(8);
                unary(name, to, &a.clone().cast(t, to)?)
            }
            "negative" => Err(Error::type_error(
                "The numpy boolean negative, the `-` operator, is not supported, use the `~` operator or the logical_not function instead.",
            )),
            _ => Err(unsupported(name)),
        },
        (_, Buf::Int(v)) => {
            let unsigned = matches!(t, DType::UInt(_));
            let f: fn(i64) -> i64 = match name {
                "negative" => i64::wrapping_neg,
                "absolute" if !unsigned => i64::wrapping_abs,
                "sign" if !unsigned => i64::signum,
                "sign" => |x| i64::from(x != 0),
                "square" => |x| x.wrapping_mul(x),
                "invert" => |x| !x,
                "reciprocal" => |x| if x == 0 { i64::MIN } else { 1 / x },
                _ => |x| x,
            };
            Ok((t, Buf::Int(v.iter().map(|x| t.wrap(f(*x))).collect())))
        }
        (_, Buf::Float(v)) => {
            let f = plain_function(name).ok_or_else(|| unsupported(name))?;
            Ok((t, Buf::Float(v.iter().map(|x| t.round(f(*x))).collect())))
        }
        (_, Buf::Complex(v)) => {
            let f: fn(C) -> C = match name {
                "negative" => |z| (-z.0, -z.1),
                "sign" => complex_sign,
                "square" => |z| cmath::mul(z, z),
                "reciprocal" => |(a, b)| {
                    if b.abs() <= a.abs() {
                        let r = b / a;
                        let d = a + b * r;
                        (1.0 / d, -r / d)
                    } else {
                        let r = a / b;
                        let d = a * r + b;
                        (r / d, -1.0 / d)
                    }
                },
                "positive" => |z| z,
                "conjugate" => |z| (z.0, -z.1),
                _ => return Err(unsupported(name)),
            };
            let r = v.iter().map(|z| {
                let (x, y) = f(*z);
                (t.round(x), t.round(y))
            });
            Ok((t, Buf::Complex(r.collect())))
        }
        (_, Buf::Object(_)) => unreachable!("handled before"),
    }
}

/// `numpy.name.outer(a, b)`.
pub fn outer<O: Object>(name: &str, a: &NdArray<O>, b: &NdArray<O>) -> Result<NdArray<O>> {
    let mut shape: Vec<isize> = a.shape().iter().map(|n| *n as isize).collect();
    shape.extend(b.shape().iter().map(|_| 1));
    apply(
        name,
        &[
            Operand::array(a.reshape(&shape)?),
            Operand::array(b.clone()),
        ],
    )
}

/// `numpy.name.reduce(items)`: arrays that are put together one by one.
pub fn reduce_items<O: Object>(name: &str, items: Vec<Operand<O>>) -> Result<NdArray<O>> {
    let mut items = items.into_iter();
    let Some(first) = items.next() else {
        let empty = match canonical(name) {
            "add" | "logical_or" => 0,
            "multiply" | "logical_and" => 1,
            name => {
                return Err(Error::value(format!(
                    "zero-size array to reduction operation {name} which has no identity"
                )));
            }
        };
        return Ok(NdArray::scalar(INT64, Scalar::Int(empty)));
    };
    let mut total = first;
    for x in items {
        total = Operand::array(apply(name, &[total, x])?);
    }
    Ok(total.array)
}

/// Whether the function takes integers for floats.
pub fn makes_floats(name: &str) -> bool {
    FLOATING.contains(&canonical(name))
}

/// A function on numbers that are all `float64`.
#[derive(Clone, Copy)]
pub enum OnFloats {
    One(fn(f64) -> f64),
    Two(fn(f64, f64) -> f64),
}

/// The function of this name on `float64`, if it gives one: the same that
/// [`apply`] uses for an array.
pub fn on_floats(name: &str) -> Option<OnFloats> {
    let name = canonical(name);
    if let Some(f) = real_function(name) {
        return Some(OnFloats::One(f));
    }
    Some(match name {
        "add" => OnFloats::Two(|x, y| x + y),
        "subtract" => OnFloats::Two(|x, y| x - y),
        "multiply" => OnFloats::Two(|x, y| x * y),
        "divide" => OnFloats::Two(|x, y| x / y),
        name if let Some(f) = plain_function(name) => OnFloats::One(f),
        "power" | "maximum" | "minimum" | "arctan2" | "hypot" => {
            OnFloats::Two(float_function(name).ok()?)
        }
        _ => return None,
    })
}
