//! What the functions made by `lambdify` compute, without running Python:
//! the text that SymPy's own printer gives (`printing/python.rs`) is read by
//! the Python parser and worked out, operation by operation, on the same
//! kinds of numbers (Python's, numpy's, mpmath's), with the same functions of
//! the C library. The simple lambdas of a caller are worked out likewise.
//!
//! numpy has versions of `exp`, `tan`, `abs` of a complex number and others
//! for newer processors, whose last bit can differ from the C library's. Here
//! it is always the C library, which numpy uses on every other processor.

use rsympy_num::InOrder;
use std::rc::Rc;

use rsympy_mpf::ctx as mp;
use rsympy_mpf::pynum::{self, N};
use rsympy_num::Int;

use super::array::{Data, NdArray};
use super::cmath::{self, C};
use super::generated_numpy::{MATH_NAMES, NUMPY_NAMES};
use crate::error::{ErrorKind, not_ported, raise, raise_ctx};
use crate::expr::Expr;
use crate::parsing::ast::{Const, Kind, N as Ast, V as Field, chain, kind};
use crate::parsing::dispatch;
use crate::parsing::eval;
use crate::parsing::instance::Inst;
use crate::parsing::parser::parse_eval;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes_printing::doprint;
use crate::physics::pyval::{V, args, v};

/// How the recordings write what `lambdify` returned.
pub(crate) const LAMBDIFIED: &str = "Lambdified_";
/// numpy's own numbers in an object's state.
const SCALARS: [&str; 4] = [
    "numpy.float64",
    "numpy.complex128",
    "numpy.int64",
    "numpy.bool",
];

/// Whether an object's text is `path(args)`.
pub(crate) fn is_plain(path: &str) -> bool {
    path == LAMBDIFIED || SCALARS.contains(&path)
}

/// Whether objects of this kind are functions.
pub(crate) fn is_function(path: &str) -> bool {
    path == LAMBDIFIED
}

/// The type the recordings give with the text of such an object.
pub fn type_path(i: &Inst) -> &'static str {
    match i.path() {
        LAMBDIFIED => "builtins.function",
        path => path,
    }
}

/// A number, or an array of them.
#[derive(Clone, Debug)]
pub enum Value {
    /// Python's own, or a SymPy object.
    Py(Obj),
    /// `np.float64`, `np.complex128`, `np.int64`, `np.bool`.
    F(f64),
    C(C),
    I(i64),
    B(bool),
    /// `mpf` and `mpc`.
    Mp(mp::Value),
    Arr(NdArray),
    /// A list or tuple in the code.
    Items(Vec<Value>),
}

impl From<Obj> for Value {
    /// A Python value given to a function.
    fn from(o: Obj) -> Value {
        if let Some(a) = NdArray::read(&o) {
            return Value::Arr(a);
        }
        if let Obj::Inst(i) = &o
            && SCALARS.contains(&i.path())
        {
            return match (i.path(), &i.args()[0]) {
                ("numpy.float64", Obj::Float(x)) => Value::F(*x),
                ("numpy.complex128", Obj::Complex(x, y)) => Value::C((*x, *y)),
                ("numpy.int64", Obj::Int(n)) => Value::I(n.as_i64().expect("an int64")),
                ("numpy.bool", Obj::Bool(b)) => Value::B(*b),
                _ => panic!("a number of numpy's of another type"),
            };
        }
        Value::Py(o)
    }
}

impl Value {
    /// The object that a caller of the function gets.
    pub(crate) fn into_obj(self) -> Obj {
        let scalar = |i: usize, x: Obj| Obj::Inst(Inst::plain(SCALARS[i], vec![x]));
        match self {
            Value::Py(o) => o,
            Value::F(x) => scalar(0, Obj::Float(x)),
            Value::C((x, y)) => scalar(1, Obj::Complex(x, y)),
            Value::I(n) => scalar(2, Obj::Int(Int::from(n))),
            Value::B(b) => scalar(3, Obj::Bool(b)),
            Value::Arr(a) => a.obj(),
            Value::Items(items) if crate::parsing::numpy::on() => {
                Obj::tuple(items.into_iter().map(Value::into_obj).collect())
            }
            Value::Mp(x) if crate::parsing::numpy::on() => {
                crate::parsing::core::mpnum::from_value(&x)
            }
            Value::Mp(_) | Value::Items(_) => not_ported("a function that gives mpmath's numbers"),
        }
    }

    /// `np.array(self)[()]`.
    pub(crate) fn numpy(self) -> Value {
        match np(&self) {
            Some(x) => x.value(),
            None => self,
        }
    }

    /// Item `i` of an array as one of Python's numbers; any other value is
    /// the same for each `i`.
    pub(crate) fn python_item(&self, i: usize) -> Value {
        match self {
            Value::Arr(a) => Value::Py(match &a.data {
                Data::B(v) => Obj::Bool(v[i]),
                Data::I(v) => Obj::Int(Int::from(v[i])),
                Data::F(v) => Obj::Float(v[i]),
                Data::C(v) => Obj::Complex(v[i].0, v[i].1),
            }),
            other => other.clone(),
        }
    }
}

/// `x.item()` of one of numpy's numbers. With a SymPy object next to it, one
/// of these behaves like the number of Python's.
pub(crate) fn python_number(o: &Obj) -> Option<Obj> {
    match o {
        Obj::Inst(i) if SCALARS.contains(&i.path()) => i.args().first().cloned(),
        // (the other types, which only numpy itself makes)
        Obj::Inst(i) if crate::parsing::numpy::is_number(i.path()) => i.args().first().cloned(),
        _ => None,
    }
}

/// `np.float64(x)` as an object.
pub(crate) fn float64(x: f64) -> Obj {
    Obj::Inst(Inst::plain(SCALARS[0], vec![Obj::Float(x)]))
}

fn type_error(m: &str) -> ! {
    raise(ErrorKind::TypeError, m)
}

fn overflow() -> ! {
    raise(
        ErrorKind::OverflowError,
        "int too large to convert to float",
    )
}

fn int_to_float(n: &Int) -> f64 {
    n.to_f64()
        .filter(|x| x.is_finite())
        .unwrap_or_else(|| overflow())
}

fn mp_ok<T>(f: impl FnOnce() -> T) -> T {
    pynum::attempt(f).unwrap_or_else(|e| raise_ctx(e))
}

// ---------------------------------------------------------------------------
// numpy's numbers

/// A number in one of numpy's types, from the lowest to the highest.
#[derive(Clone, Copy, Debug)]
enum Np {
    B(bool),
    I(i64),
    F(f64),
    C(C),
}

impl Np {
    fn rank(self) -> u8 {
        match self {
            Np::B(_) => 0,
            Np::I(_) => 1,
            Np::F(_) => 2,
            Np::C(_) => 3,
        }
    }

    fn float(self) -> f64 {
        match self {
            Np::B(b) => f64::from(b),
            Np::I(n) => n as f64,
            Np::F(x) => x,
            Np::C(_) => unreachable!("the type is no lower"),
        }
    }

    fn complex(self) -> C {
        match self {
            Np::C(z) => z,
            x => (x.float(), 0.0),
        }
    }

    fn value(self) -> Value {
        match self {
            Np::B(b) => Value::B(b),
            Np::I(n) => Value::I(n),
            Np::F(x) => Value::F(x),
            Np::C(z) => Value::C(z),
        }
    }
}

/// `np.asarray(x)[()]` for a number; `None` for what becomes an `object`.
fn np(x: &Value) -> Option<Np> {
    Some(match x {
        Value::F(x) => Np::F(*x),
        Value::C(z) => Np::C(*z),
        Value::I(n) => Np::I(*n),
        Value::B(b) => Np::B(*b),
        Value::Py(Obj::Bool(b)) => Np::B(*b),
        Value::Py(Obj::Float(x)) => Np::F(*x),
        Value::Py(Obj::Complex(x, y)) => Np::C((*x, *y)),
        Value::Py(Obj::Int(n)) => match (n.as_i64(), n.as_u64()) {
            (Some(n), _) => Np::I(n),
            // (uint64, which every function here takes to float64)
            (None, Some(n)) => Np::F(n as f64),
            _ => return None,
        },
        _ => return None,
    })
}

/// numpy's `/` of complex numbers (Smith's algorithm).
pub fn numpy_div((a, b): C, (c, d): C) -> C {
    let (abs_c, abs_d) = (c.abs(), d.abs());
    if abs_c >= abs_d {
        if abs_c == 0.0 && abs_d == 0.0 {
            return (a / abs_c, b / abs_c);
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

/// `npy_divmod`: the quotient and the remainder with the divisor's sign.
fn numpy_divmod(a: f64, b: f64) -> (f64, f64) {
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

/// `np.mod(a, b)`.
pub fn numpy_mod(a: f64, b: f64) -> f64 {
    numpy_divmod(a, b).1
}

/// numpy's power of complex numbers.
fn numpy_cpow(a: C, b: C) -> C {
    let (br, bi) = b;
    if br == 0.0 && bi == 0.0 {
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
        let n = br as i64;
        match n {
            1 => return a,
            2 => return cmath::mul(a, a),
            3 => return cmath::mul(a, cmath::mul(a, a)),
            _ => {}
        }
        let r = small_power(a, n.unsigned_abs());
        return if br < 0.0 {
            numpy_div((1.0, 0.0), r)
        } else {
            r
        };
    }
    cmath::cpow(a, b)
}

/// `a**n` by squaring, from the lowest bit.
fn small_power(a: C, n: u64) -> C {
    let (mut r, mut p, mut mask) = ((1.0, 0.0), a, 1u64);
    loop {
        if n & mask != 0 {
            r = cmath::mul(r, p);
        }
        mask <<= 1;
        if n < mask {
            return r;
        }
        p = cmath::mul(p, p);
    }
}

fn numpy_binop(op: Kind, a: Np, b: Np) -> Value {
    match a.rank().max(b.rank()) {
        3 => {
            let (x, y) = (a.complex(), b.complex());
            Value::C(match op {
                Kind::Add => (x.0 + y.0, x.1 + y.1),
                Kind::Sub => (x.0 - y.0, x.1 - y.1),
                Kind::Mult => cmath::mul(x, y),
                Kind::Div => numpy_div(x, y),
                Kind::Pow => numpy_cpow(x, y),
                _ => type_error("ufunc not supported for the input types"),
            })
        }
        2 => {
            let (x, y) = (a.float(), b.float());
            Value::F(match op {
                Kind::Add => x + y,
                Kind::Sub => x - y,
                Kind::Mult => x * y,
                Kind::Div => x / y,
                Kind::Pow => x.powf(y),
                Kind::Mod => numpy_divmod(x, y).1,
                Kind::FloorDiv => numpy_divmod(x, y).0,
                _ => not_ported("this operator on numpy's floats"),
            })
        }
        1 => {
            let whole = |x: Np| match x {
                Np::I(n) => n,
                Np::B(b) => i64::from(b),
                _ => unreachable!("the type is no higher"),
            };
            let (x, y) = (whole(a), whole(b));
            Value::I(match op {
                Kind::Add => x.wrapping_add(y),
                Kind::Sub => x.wrapping_sub(y),
                Kind::Mult => x.wrapping_mul(y),
                Kind::Div => return Value::F(x as f64 / y as f64),
                Kind::Mod if y == 0 => 0,
                Kind::Mod => {
                    let m = x.wrapping_rem(y);
                    if m != 0 && (m < 0) != (y < 0) {
                        m + y
                    } else {
                        m
                    }
                }
                Kind::Pow if y < 0 => raise(
                    ErrorKind::ValueError,
                    "Integers to negative integer powers are not allowed.",
                ),
                Kind::Pow => {
                    let (mut r, mut p, mut n) = (1i64, x, y);
                    while n > 0 {
                        if n & 1 == 1 {
                            r = r.wrapping_mul(p);
                        }
                        p = p.wrapping_mul(p);
                        n >>= 1;
                    }
                    r
                }
                _ => not_ported("this operator on numpy's integers"),
            })
        }
        _ => not_ported("an operator on numpy's booleans"),
    }
}

// ---------------------------------------------------------------------------
// Python's numbers

/// `a ** b` of Python's complex numbers.
fn python_cpow(a: C, b: C) -> Obj {
    let r = if b.1 == 0.0 && b.0 == b.0.floor() && b.0.abs() <= 100.0 {
        // c_powi
        let n = b.0 as i64;
        if n > 0 {
            small_power(a, n.unsigned_abs())
        } else {
            let r = small_power(a, n.unsigned_abs());
            match crate::parsing::calls::complex_div((1.0, 0.0), r) {
                Obj::Complex(x, y) => (x, y),
                _ => unreachable!("a complex number"),
            }
        }
    } else if a == (0.0, 0.0) {
        if b.1 != 0.0 || b.0 < 0.0 {
            raise(
                ErrorKind::ZeroDivisionError,
                "zero to a negative or complex power",
            );
        }
        (0.0, 0.0)
    } else {
        let size = a.0.hypot(a.1);
        let mut len = size.powf(b.0);
        let at = a.1.atan2(a.0);
        let mut phase = at * b.0;
        if b.1 != 0.0 {
            len *= (-at * b.1).exp();
            phase += b.1 * size.ln();
        }
        (len * phase.cos(), len * phase.sin())
    };
    if r.0.is_infinite() || r.1.is_infinite() {
        raise(ErrorKind::OverflowError, "complex exponentiation");
    }
    Obj::Complex(r.0, r.1)
}

fn python_binop(op: Kind, a: &Obj, b: &Obj) -> Obj {
    if op == Kind::Pow && (matches!(a, Obj::Complex(..)) || matches!(b, Obj::Complex(..))) {
        let complex = |o: &Obj| match o {
            Obj::Complex(x, y) => Some((*x, *y)),
            Obj::Float(x) => Some((*x, 0.0)),
            Obj::Int(n) => Some((int_to_float(n), 0.0)),
            _ => None,
        };
        if let (Some(a), Some(b)) = (complex(a), complex(b)) {
            return python_cpow(a, b);
        }
    }
    if let (Kind::Div, Obj::Int(x), Obj::Int(y)) = (op, a, b)
        && !y.is_zero()
    {
        // rounded once, however large the two are
        return Obj::Float(int_div(x, y));
    }
    eval::binop(op, a, b)
}

/// `x / y` of Python's integers.
fn int_div(x: &Int, y: &Int) -> f64 {
    let small = |i: &Int| i.as_i64().filter(|v| v.unsigned_abs() <= 1 << 53);
    if let (Some(x), Some(y)) = (small(x), small(y)) {
        return x as f64 / y as f64;
    }
    use rsympy_mpf::{Rnd, from_int, mpf_div};
    let whole = |n: &Int| from_int(n, 0, Rnd::Nearest);
    let q = mpf_div(&whole(x), &whole(y), 53, Rnd::Nearest)
        .unwrap_or_else(|e| crate::error::raise_mpf(e));
    let q = pynum::to_f64(&q);
    if q.is_infinite() {
        raise(
            ErrorKind::OverflowError,
            "integer division result too large for a float",
        );
    }
    if q != 0.0 && q.abs() < f64::MIN_POSITIVE {
        not_ported("a quotient of integers below the smallest normal float");
    }
    q
}

// ---------------------------------------------------------------------------
// operators

fn to_mp(x: &Value) -> N {
    match x {
        Value::Mp(m) => N::V(m.clone()),
        Value::Py(Obj::Int(n)) => N::I(n.clone()),
        Value::Py(Obj::Bool(b)) => N::I(Int::from(i64::from(*b))),
        Value::Py(Obj::Float(x)) => N::F(*x),
        Value::Py(Obj::Complex(x, y)) => N::C(*x, *y),
        _ => not_ported("mpmath with a number of another library"),
    }
}

fn from_mp(x: N) -> Value {
    match x {
        N::V(m) => Value::Mp(m),
        N::I(n) => Value::Py(Obj::Int(n)),
        N::F(x) => Value::Py(Obj::Float(x)),
        N::C(x, y) => Value::Py(Obj::Complex(x, y)),
        N::Q(..) => not_ported("one of mpmath's fractions"),
    }
}

/// The items of a one- or more-dimensional array, one by one.
pub(super) fn item(a: &NdArray, i: usize) -> Value {
    match &a.data {
        Data::B(v) => Value::B(v[i]),
        Data::I(v) => Value::I(v[i]),
        Data::F(v) => Value::F(v[i]),
        Data::C(v) => Value::C(v[i]),
    }
}

/// An array of these numbers, which are all of one type; the number itself
/// for the shape `()`, as numpy gives.
fn collect(shape: &[usize], items: Vec<Value>) -> Value {
    if shape.is_empty() {
        return items.into_iter().next().expect("one item");
    }
    macro_rules! all {
        ($kind:ident) => {
            Data::$kind(
                items
                    .iter()
                    .map(|x| match x {
                        Value::$kind(x) => *x,
                        _ => not_ported("an array of several types of numbers"),
                    })
                    .collect(),
            )
        };
    }
    let data = match items.first() {
        None => not_ported("an operation on an empty array"),
        Some(Value::B(_)) => all!(B),
        Some(Value::I(_)) => all!(I),
        Some(Value::F(_)) => all!(F),
        Some(Value::C(_)) => all!(C),
        Some(_) => not_ported("an array of objects"),
    };
    Value::Arr(NdArray::new(shape.to_vec(), data))
}

/// `f` on the items of the arrays among `args`, broadcast together.
fn each(args: &[&Value], f: impl Fn(&[Value]) -> Value) -> Option<Value> {
    let mut shape: Option<&[usize]> = None;
    let mut arrays = false;
    for a in args {
        if let Value::Arr(a) = a {
            arrays = true;
            match shape {
                Some(s) if s == a.shape || a.shape.is_empty() => {}
                Some(s) if !s.is_empty() => not_ported("broadcasting arrays of two shapes"),
                _ => shape = Some(&a.shape),
            }
        }
    }
    if !arrays {
        return None;
    }
    let shape = shape.unwrap_or(&[]);
    let items = (0..shape.iter().product())
        .map(|i| {
            let row: Vec<Value> = args
                .iter()
                .map(|a| match a {
                    Value::Arr(a) => item(a, if a.shape.is_empty() { 0 } else { i }),
                    // (Python's numbers become numpy's next to an array)
                    other => (*other).clone().numpy(),
                })
                .collect();
            f(&row)
        })
        .collect();
    Some(collect(shape, items))
}

/// `a op b`.
pub(crate) fn binop(op: Kind, a: &Value, b: &Value) -> Value {
    if op == Kind::Pow
        && let Value::Arr(_) = a
        && let Some(r) = array_power(a, b)
    {
        return r;
    }
    if let Some(r) = each(&[a, b], |x| binop(op, &x[0], &x[1])) {
        return r;
    }
    match (a, b) {
        (Value::Items(_), _) | (_, Value::Items(_)) => not_ported("an operator on a list"),
        (Value::Py(x), Value::Py(y)) => Value::Py(python_binop(op, x, y)),
        (Value::Mp(_), _) | (_, Value::Mp(_)) => {
            let (x, y) = (to_mp(a), to_mp(b));
            from_mp(mp_ok(|| match op {
                Kind::Add => &x + &y,
                Kind::Sub => &x - &y,
                Kind::Mult => &x * &y,
                Kind::Div => &x / &y,
                Kind::Pow => x.pow(&y),
                _ => pynum::not_ported("this operator on mpmath's numbers"),
            }))
        }
        // `complex.__add__` knows a float64, which is a Python float too
        (Value::Py(x @ Obj::Complex(..)), Value::F(y)) => {
            Value::Py(python_binop(op, x, &Obj::Float(*y)))
        }
        _ => {
            if let (Value::Py(Obj::Int(n)), other) | (other, Value::Py(Obj::Int(n))) = (a, b)
                && n.as_i64().is_none()
            {
                // a Python integer takes numpy's type
                let x = Np::F(match other {
                    Value::F(_) | Value::C(_) => int_to_float(n),
                    _ => raise(ErrorKind::OverflowError, "Python int too large"),
                });
                let other = np(other).expect("one of numpy's");
                return if matches!(a, Value::Py(_)) {
                    numpy_binop(op, x, other)
                } else {
                    numpy_binop(op, other, x)
                };
            }
            match (np(a), np(b)) {
                (Some(x), Some(y)) => numpy_binop(op, x, y),
                _ => not_ported("an operator between numpy's numbers and SymPy's"),
            }
        }
    }
}

/// `np.sign(z)`: z/|z|.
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

/// `ndarray.__pow__` for the exponents it has a shorter way for.
fn array_power(a: &Value, b: &Value) -> Option<Value> {
    let exponent = match b {
        Value::Py(Obj::Float(_) | Obj::Int(_) | Obj::Complex(..)) => np(b)?,
        _ => return None,
    };
    let Value::Arr(array) = a else { return None };
    if matches!(array.data, Data::I(_) | Data::B(_)) {
        return None;
    }
    let (n, zero) = exponent.complex();
    if zero != 0.0 {
        return None;
    }
    if n == 2.0 {
        return Some(binop(Kind::Mult, a, a));
    }
    if n == 1.0 {
        return Some(a.clone());
    }
    if n == 0.5 {
        return Some(function("sqrt", std::slice::from_ref(a)));
    }
    if n == -1.0
        && let Data::F(v) = &array.data
    {
        // np.reciprocal
        let data = Data::F(v.iter().map(|x| 1.0 / x).collect());
        return Some(Value::Arr(NdArray::new(array.shape.clone(), data)));
    }
    None
}

fn unary(op: Kind, a: &Value) -> Value {
    if let Some(r) = each(&[a], |x| unary(op, &x[0])) {
        return r;
    }
    match (op, a) {
        (_, Value::Py(x)) => Value::Py(eval::unary(op, x)),
        (Kind::USub, Value::F(x)) => Value::F(-x),
        (Kind::USub, Value::C(z)) => Value::C((-z.0, -z.1)),
        (Kind::USub, Value::I(n)) => Value::I(n.wrapping_neg()),
        (Kind::USub, Value::Mp(x)) => Value::Mp(mp::neg(x)),
        _ => not_ported("this unary operator on a number"),
    }
}

/// `a < b` and the others.
fn compare(op: Kind, a: &Value, b: &Value) -> Value {
    if let Some(r) = each(&[a, b], |x| compare(op, &x[0], &x[1])) {
        return r;
    }
    match (a, b) {
        (Value::Py(x), Value::Py(y)) => Value::Py(eval::compare_op(op, x, y)),
        (Value::Mp(_), _) | (_, Value::Mp(_)) => {
            let (x, y) = (to_mp(a), to_mp(b));
            let (x, y) = (mp_ok(|| x.value()), mp_ok(|| y.value()));
            let r = match op {
                Kind::Eq => Ok(mp::eq(&x, &y)),
                Kind::NotEq => Ok(!mp::eq(&x, &y)),
                Kind::Lt => mp::lt(&x, &y),
                Kind::LtE => mp::le(&x, &y),
                Kind::Gt => mp::gt(&x, &y),
                Kind::GtE => mp::ge(&x, &y),
                _ => not_ported("this comparison"),
            };
            Value::Py(Obj::Bool(r.unwrap_or_else(|e| raise_ctx(e))))
        }
        _ => numpy_compare(op, a, b),
    }
}

/// `np.less(a, b)` and the others.
fn numpy_compare(op: Kind, a: &Value, b: &Value) -> Value {
    if let Some(r) = each(&[a, b], |x| numpy_compare(op, &x[0], &x[1])) {
        return r;
    }
    let (Some(x), Some(y)) = (np(a), np(b)) else {
        not_ported("comparing numpy's numbers with others")
    };
    let less =
        |a: C, b: C| (a.0 < b.0 && !a.1.is_nan() && !b.1.is_nan()) || (a.0 == b.0 && a.1 < b.1);
    let less_equal =
        |a: C, b: C| (a.0 < b.0 && !a.1.is_nan() && !b.1.is_nan()) || (a.0 == b.0 && a.1 <= b.1);
    let (rank, large) = (x.rank().max(y.rank()), 1i64 << 53);
    if let (Np::I(m), Np::I(n)) = (x, y)
        && (m.abs() > large || n.abs() > large)
        && rank == 1
    {
        not_ported("comparing large integers of numpy's");
    }
    // (for reals the imaginary parts are equal and leave the rest)
    let (x, y) = (x.complex(), y.complex());
    Value::B(match op {
        Kind::Eq => x == y,
        Kind::NotEq => x != y,
        Kind::Lt => less(x, y),
        Kind::LtE => less_equal(x, y),
        Kind::Gt => less(y, x),
        Kind::GtE => less_equal(y, x),
        _ => not_ported("this comparison"),
    })
}

fn truthy(x: &Value) -> bool {
    match x {
        Value::Py(o) => o.truthy(),
        Value::Mp(m) => mp::truthy(m),
        Value::B(b) => *b,
        Value::I(n) => *n != 0,
        Value::F(x) => *x != 0.0,
        Value::C(z) => z.0 != 0.0 || z.1 != 0.0,
        Value::Items(v) => !v.is_empty(),
        Value::Arr(a) if a.len() == 1 => truthy(&item(a, 0)),
        Value::Arr(_) => raise(
            ErrorKind::ValueError,
            "The truth value of an array with more than one element is ambiguous.",
        ),
    }
}

/// `complex(x)`.
pub(crate) fn complex(x: &Value) -> C {
    match x {
        Value::Py(Obj::Bool(b)) => (f64::from(*b), 0.0),
        Value::Py(Obj::Int(n)) => (int_to_float(n), 0.0),
        Value::Py(Obj::Float(x)) => (*x, 0.0),
        Value::Py(Obj::Complex(x, y)) => (*x, *y),
        Value::Py(o) => {
            let class = dispatch::object("builtins.complex", true);
            match dispatch::call(&class, vec![o.clone()], vec![]) {
                Obj::Complex(x, y) => (x, y),
                _ => unreachable!("complex() gives a complex number"),
            }
        }
        Value::Mp(m) => (pynum::to_f64(&m.real()), pynum::to_f64(&m.imag())),
        Value::Arr(a) if a.shape.is_empty() => a.complex()[0],
        Value::Arr(_) | Value::Items(_) => {
            type_error("only 0-dimensional arrays can be converted to Python scalars")
        }
        x => np(x).expect("one of numpy's").complex(),
    }
}

// ---------------------------------------------------------------------------
// numpy's functions

/// `np.name(*args)`.
pub(crate) fn function(name: &str, args: &[Value]) -> Value {
    match (name, args) {
        ("select", [conditions, choices, default]) => return select(conditions, choices, default),
        ("asarray", [x]) => return x.clone(),
        _ => {}
    }
    if args.iter().any(|a| matches!(a, Value::Items(_))) {
        not_ported(format!("numpy.{name} of a list"));
    }
    let refs: Vec<&Value> = args.iter().collect();
    if let Some(r) = each(&refs, |x| function(name, x)) {
        return r;
    }
    if let ("real" | "imag", [Value::Py(x)]) = (name, args) {
        // np.real(x) is x.real
        return Value::Py(match (name, x) {
            ("real", Obj::Complex(x, _)) => Obj::Float(*x),
            (_, Obj::Complex(_, y)) => Obj::Float(*y),
            ("real", Obj::Int(_) | Obj::Float(_)) => x.clone(),
            (_, Obj::Int(_)) => Obj::Int(Int::from(0)),
            (_, Obj::Float(_)) => Obj::Float(0.0),
            _ => not_ported("numpy's real and imag of this"),
        });
    }
    let numbers: Option<Vec<Np>> = args.iter().map(np).collect();
    let Some(numbers) = numbers else {
        if args
            .iter()
            .any(|a| !matches!(a, Value::Py(Obj::Int(_)) | Value::F(_) | Value::C(_)))
            // these ask the number itself (`__abs__`, `__floor__`, ...)
            || matches!(
                name,
                "abs" | "absolute" | "angle" | "ceil" | "conj" | "conjugate" | "floor" | "sign"
                    | "mod" | "remainder" | "minimum" | "maximum"
            )
        {
            not_ported(format!("numpy.{name} of this value"));
        }
        type_error("loop of ufunc does not support argument 0 of type int")
    };
    let unsupported = || -> ! { type_error("ufunc not supported for the input types") };
    match (name, &numbers[..]) {
        ("abs" | "absolute", [x]) => match *x {
            Np::C((x, y)) => Value::F(numpy_abs(x, y)),
            Np::F(x) => Value::F(x.abs()),
            Np::I(n) => Value::I(n.wrapping_abs()),
            Np::B(b) => Value::B(b),
        },
        ("real", [Np::C(z)]) => Value::F(z.0),
        ("imag", [Np::C(z)]) => Value::F(z.1),
        ("real", [x]) => x.value(),
        ("imag", [Np::F(_)]) => Value::F(0.0),
        ("imag", [Np::I(_)]) => Value::I(0),
        ("angle", [Np::C(z)]) => Value::F(z.1.atan2(z.0)),
        ("angle", [x]) => Value::F(0f64.atan2(x.float())),
        ("conj" | "conjugate", [Np::C(z)]) => Value::C((z.0, -z.1)),
        ("conj" | "conjugate", [x @ (Np::F(_) | Np::I(_))]) => x.value(),
        ("floor" | "ceil", [Np::C(_)]) => unsupported(),
        ("floor", [Np::F(x)]) => Value::F(x.floor()),
        ("ceil", [Np::F(x)]) => Value::F(x.ceil()),
        ("floor" | "ceil", [Np::I(n)]) => Value::I(*n),
        ("sign", [Np::F(x)]) => Value::F(if x.is_nan() {
            *x
        } else if *x > 0.0 {
            1.0
        } else if *x < 0.0 {
            -1.0
        } else {
            0.0
        }),
        ("sign", [Np::C(z)]) => Value::C(complex_sign(*z)),
        ("sign", [Np::I(n)]) => Value::I(n.signum()),
        ("rad2deg" | "deg2rad", [Np::C(_)]) => unsupported(),
        ("rad2deg", [x]) => Value::F(x.float() * (180.0 / std::f64::consts::PI)),
        ("deg2rad", [x]) => Value::F(x.float() * (std::f64::consts::PI / 180.0)),
        ("mod" | "remainder", [Np::C(_), _] | [_, Np::C(_)]) => unsupported(),
        ("mod" | "remainder", [x, y]) => numpy_binop(Kind::Mod, *x, *y),
        ("arctan2" | "hypot", [Np::C(_), _] | [_, Np::C(_)]) => unsupported(),
        ("arctan2", [x, y]) => Value::F(x.float().atan2(y.float())),
        ("hypot", [x, y]) => Value::F(x.float().hypot(y.float())),
        ("power" | "pow", [x, y]) => numpy_binop(Kind::Pow, *x, *y),
        ("less", [_, _]) => numpy_compare(Kind::Lt, &args[0], &args[1]),
        ("less_equal", [_, _]) => numpy_compare(Kind::LtE, &args[0], &args[1]),
        ("greater", [_, _]) => numpy_compare(Kind::Gt, &args[0], &args[1]),
        ("greater_equal", [_, _]) => numpy_compare(Kind::GtE, &args[0], &args[1]),
        ("equal", [_, _]) => numpy_compare(Kind::Eq, &args[0], &args[1]),
        ("not_equal", [_, _]) => numpy_compare(Kind::NotEq, &args[0], &args[1]),
        ("logical_not", [_]) => Value::B(!truthy(&args[0])),
        ("logical_and", [_, _]) => Value::B(truthy(&args[0]) && truthy(&args[1])),
        ("logical_or", [_, _]) => Value::B(truthy(&args[0]) || truthy(&args[1])),
        ("minimum" | "maximum", [x, y]) => match (x, y) {
            (Np::C(_), _) | (_, Np::C(_)) => {
                // (by the real parts, then by the imaginary ones)
                let (x, y) = (x.complex(), y.complex());
                let nan = |z: C| z.0.is_nan() || z.1.is_nan();
                let first = |a: f64, b: f64| if name == "minimum" { a < b } else { a > b };
                let stays = nan(x)
                    || first(x.0, y.0) && !y.1.is_nan()
                    || x.0 == y.0 && (first(x.1, y.1) || x.1 == y.1);
                Value::C(if stays { x } else { y })
            }
            (Np::I(x), Np::I(y)) => Value::I(if name == "minimum" {
                *x.min(y)
            } else {
                *x.max(y)
            }),
            (Np::B(_), Np::B(_)) => not_ported("the smallest of numpy's booleans"),
            _ => {
                let (x, y) = (x.float(), y.float());
                let first = if name == "minimum" { x <= y } else { x >= y };
                Value::F(if first || x.is_nan() { x } else { y })
            }
        },
        (_, [Np::C(z)]) => Value::C(match name {
            "sin" => cmath::csin(*z),
            "cos" => cmath::ccos(*z),
            "tan" => cmath::ctan(*z),
            "sinh" => cmath::csinh(*z),
            "cosh" => cmath::ccosh(*z),
            "tanh" => cmath::ctanh(*z),
            "exp" => cmath::cexp(*z),
            "log" => cmath::clog(*z),
            "sqrt" => cmath::csqrt(*z),
            _ => not_ported(format!("numpy.{name} of a complex number")),
        }),
        (_, [Np::B(_)]) => not_ported(format!("numpy.{name} of a boolean, in half precision")),
        (_, [x]) => {
            let x = x.float();
            Value::F(match name {
                "sin" => x.sin(),
                "cos" => x.cos(),
                "tan" => x.tan(),
                "sinh" => x.sinh(),
                "cosh" => x.cosh(),
                "tanh" => x.tanh(),
                "arcsin" => x.asin(),
                "arccos" => x.acos(),
                "arctan" => x.atan(),
                "exp" => x.exp(),
                "exp2" => x.exp2(),
                "expm1" => x.exp_m1(),
                "log" => x.ln(),
                "log2" => x.log2(),
                "log10" => x.log10(),
                "log1p" => x.ln_1p(),
                "sqrt" => x.sqrt(),
                "cbrt" => x.cbrt(),
                _ => not_ported(format!("numpy.{name}")),
            })
        }
        _ => not_ported(format!("numpy.{name} of {} arguments", args.len())),
    }
}

/// `np.abs` of a complex number, not `hypot`.
fn numpy_abs(x: f64, y: f64) -> f64 {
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

/// `np.select(conditions, choices, default=default)`.
fn select(conditions: &Value, choices: &Value, default: &Value) -> Value {
    let (Value::Items(conditions), Value::Items(choices)) = (conditions, choices) else {
        unreachable!("the printer writes two lists")
    };
    let mut all: Vec<&Value> = conditions.iter().collect();
    for c in conditions {
        let bool = matches!(c, Value::B(_) | Value::Py(Obj::Bool(_)))
            || matches!(c, Value::Arr(a) if matches!(a.data, Data::B(_)));
        if !bool {
            type_error("invalid entry in condlist: should be boolean ndarray");
        }
    }
    let values: Vec<&Value> = choices.iter().chain([default]).collect();
    let is_complex = values.iter().any(|x| match x {
        Value::Arr(a) => matches!(a.data, Data::C(_)),
        x => match np(x) {
            Some(x) => x.rank() == 3,
            None => not_ported("numpy.select of other objects"),
        },
    });
    // (the default is a nan, so nothing is an integer)
    let choose = |row: &[Value]| {
        let (conditions, values) = row.split_at(conditions.len());
        let i = conditions
            .iter()
            .position(truthy)
            .unwrap_or(values.len() - 1);
        let x = np(&values[i]).expect("checked");
        if is_complex {
            Value::C(x.complex())
        } else {
            Value::F(x.float())
        }
    };
    all.extend(&values);
    if let Some(r) = each(&all, choose) {
        return r;
    }
    let row: Vec<Value> = all.into_iter().cloned().collect();
    // np.full(()): an array still
    Value::Arr(match choose(&row) {
        Value::C(z) => NdArray::new(vec![], Data::C(vec![z])),
        Value::F(x) => NdArray::new(vec![], Data::F(vec![x])),
        _ => unreachable!("one of the two"),
    })
}

// ---------------------------------------------------------------------------
// code

/// The names the code is read with.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Module {
    Numpy,
    Mpmath,
    Sympy,
}

/// Python code ready to be worked out.
#[derive(Debug)]
enum Code {
    Value(Value),
    Name(String),
    Items(Vec<Code>),
    Call(String, Vec<Code>),
    /// `np.f.reduce((...))` and `functools.reduce(f, [...])`.
    Reduce(String, Vec<Code>),
    Bin(Kind, Box<Code>, Box<Code>),
    Unary(Kind, Box<Code>),
    Compare(Kind, Box<Code>, Box<Code>),
    If(Box<Code>, Box<Code>, Box<Code>),
    /// `builtins.sum(body for i in range(a, b) ...)`.
    Sum(Box<Code>, Vec<(String, Code, Code)>),
}

/// `ast` to [`Code`]; whatever the printers do not write is not ported.
fn compile(n: &Ast) -> Code {
    let what = kind(n);
    let node = n.borrow();
    let child = |name: &str| Box::new(compile(&node.child(name)));
    let ident = |n: &Ast, field: &str| match n.borrow().get(field) {
        Field::Str(s) => s.to_string(),
        _ => unreachable!("an identifier"),
    };
    let unported = || -> ! { not_ported(format!("{} in a numerical function", what.name())) };
    match what {
        Kind::Constant => match node.get("value") {
            Field::Const(c) => Code::Value(Value::Py(match c {
                Const::Int(i) => Obj::Int(i.clone()),
                Const::Float(x) => Obj::Float(*x),
                Const::Complex(x, y) => Obj::Complex(*x, *y),
                Const::True => Obj::Bool(true),
                Const::False => Obj::Bool(false),
                Const::None => Obj::None,
                Const::Str(s) => Obj::str(s),
                _ => unported(),
            })),
            _ => unported(),
        },
        Kind::Name => Code::Name(ident(n, "id")),
        Kind::Attribute => match kind(&node.child("value")) {
            // np.pi
            Kind::Name if matches!(&*ident(&node.child("value"), "id"), "np" | "numpy") => {
                Code::Name(ident(n, "attr"))
            }
            _ => unported(),
        },
        Kind::List | Kind::Tuple => {
            Code::Items(node.children("elts").iter().map(compile).collect())
        }
        // (the code is run by recursion)
        Kind::BinOp if chain(n).is_some_and(|(_, all)| all.len() > 1000) => unported(),
        Kind::BinOp => Code::Bin(kind(&node.child("op")), child("left"), child("right")),
        Kind::UnaryOp => Code::Unary(kind(&node.child("op")), child("operand")),
        Kind::Compare => match (&node.children("ops")[..], &node.children("comparators")[..]) {
            ([op], [right]) => Code::Compare(kind(op), child("left"), Box::new(compile(right))),
            _ => unported(),
        },
        Kind::IfExp => Code::If(child("test"), child("body"), child("orelse")),
        Kind::Call => {
            let func = node.child("func");
            let mut args: Vec<Ast> = node.children("args");
            for k in node.children("keywords") {
                match k.borrow().get("arg") {
                    Field::Str(s) if &**s == "default" => args.push(k.borrow().child("value")),
                    _ => unported(),
                }
            }
            if kind(&func) == Kind::Attribute {
                let of = func.borrow().child("value");
                let name = ident(&func, "attr");
                if kind(&of) == Kind::Name && ident(&of, "id") == "builtins" && name == "sum" {
                    return sum(&args[0]);
                }
                if name == "reduce" {
                    let of = match kind(&of) {
                        Kind::Name => ident(&of, "id"),
                        Kind::Attribute => ident(&of, "attr"),
                        _ => unported(),
                    };
                    return match compile(&args[0]) {
                        Code::Items(v) => Code::Reduce(of, v),
                        _ => unported(),
                    };
                }
            }
            let Code::Name(name) = compile(&func) else {
                unported()
            };
            if name == "reduce" {
                return match (compile(&args[0]), compile(&args[1])) {
                    (Code::Name(f), Code::Items(v)) => Code::Reduce(f, v),
                    _ => unported(),
                };
            }
            Code::Call(name, args.iter().map(compile).collect())
        }
        _ => unported(),
    }
}

/// `sum(body for i in range(a, b) for j in range(c, d))`.
fn sum(generator: &Ast) -> Code {
    let unported = || -> ! { not_ported("a sum of something else in a numerical function") };
    if kind(generator) != Kind::GeneratorExp {
        unported();
    }
    let node = generator.borrow();
    let loops = node
        .children("generators")
        .iter()
        .map(|g| {
            let g = g.borrow();
            match (compile(&g.child("target")), compile(&g.child("iter"))) {
                (Code::Name(i), Code::Call(range, mut ends))
                    if range == "range" && ends.len() == 2 =>
                {
                    let b = ends.pop().expect("two");
                    (i, ends.pop().expect("two"), b)
                }
                _ => unported(),
            }
        })
        .collect();
    Code::Sum(Box::new(compile(&node.child("elt"))), loops)
}

struct Names<'a> {
    module: Module,
    local: Vec<(&'a str, Value)>,
}

fn name_error(name: &str) -> ! {
    raise(
        ErrorKind::NameError,
        format!("name '{name}' is not defined"),
    )
}

impl<'a> Names<'a> {
    fn lookup(&self, name: &str) -> Value {
        if let Some((_, v)) = self.local.iter().rev().find(|(k, _)| *k == name) {
            return v.clone();
        }
        let float = |x: f64| Value::Py(Obj::Float(x));
        match (self.module, name) {
            (Module::Sympy, _) => match crate::parsing::namespace::default_global_obj(name) {
                Some(o) => Value::Py(o),
                None => not_ported(format!("the name {name} in a numerical function")),
            },
            (Module::Numpy, "pi") => float(std::f64::consts::PI),
            (Module::Numpy, "e") => float(std::f64::consts::E),
            (Module::Numpy, "nan") => float(f64::NAN),
            (Module::Numpy, "inf") => float(f64::INFINITY),
            (Module::Numpy, "euler_gamma") => float(0.577_215_664_901_532_9),
            (Module::Mpmath, "pi" | "e") => {
                let c = if name == "pi" {
                    mp::CtxConstant::Pi
                } else {
                    mp::CtxConstant::E
                };
                Value::Mp(c.value())
            }
            _ => not_ported(format!("the name {name} in a numerical function")),
        }
    }

    fn call(&self, name: &str, args: Vec<Value>) -> Value {
        rsympy_num::limit::tick();
        match self.module {
            Module::Numpy => function(name, &args),
            Module::Mpmath => mpmath_function(name, &args),
            Module::Sympy => {
                let args = args
                    .into_iter()
                    .map(|a| match a {
                        Value::Py(o) => o,
                        a if crate::parsing::numpy::on() => a.into_obj(),
                        _ => not_ported("numpy's numbers in a function of SymPy's"),
                    })
                    .collect();
                Value::Py(eval::call_global(name, args, vec![]))
            }
        }
    }

    fn eval(&mut self, code: &'a Code) -> Value {
        rsympy_num::limit::tick();
        match code {
            Code::Value(v) => v.clone(),
            Code::Name(name) => self.lookup(name),
            Code::Items(items) => Value::Items(items.iter().map(|x| self.eval(x)).collect()),
            Code::Call(name, args) => {
                if self.module == Module::Numpy && MATH_NAMES.contains(&&**name) {
                    not_ported(format!("math.{name}"));
                }
                if self.module == Module::Numpy && NUMPY_NAMES.binary_search(&&**name).is_err() {
                    name_error(name);
                }
                if self.module == Module::Numpy && name == "float" {
                    not_ported("float() in a numerical function");
                }
                let args = args.iter().map(|x| self.eval(x)).collect();
                self.call(name, args)
            }
            Code::Reduce(name, items) => {
                let items: Vec<Value> = items.iter().map(|x| self.eval(x)).collect();
                let mut items = items.into_iter();
                let Some(first) = items.next() else {
                    not_ported("reduce() of nothing");
                };
                let mut any = false;
                let r = items.fold(first, |a, b| {
                    any = true;
                    self.call(name, vec![a, b])
                });
                if !any {
                    not_ported("reduce() of one value");
                }
                r
            }
            Code::Bin(op, a, b) => {
                let (a, b) = (self.eval(a), self.eval(b));
                binop(*op, &a, &b)
            }
            Code::Unary(op, a) => {
                let a = self.eval(a);
                unary(*op, &a)
            }
            Code::Compare(op, a, b) => {
                let (a, b) = (self.eval(a), self.eval(b));
                compare(*op, &a, &b)
            }
            Code::If(test, a, b) => {
                let test = self.eval(test);
                self.eval(if truthy(&test) { a } else { b })
            }
            Code::Sum(body, loops) => {
                let mut sum = Sum::default();
                self.sum(body, loops, &mut sum);
                sum.result()
            }
        }
    }

    fn sum(&mut self, body: &'a Code, loops: &'a [(String, Code, Code)], sum: &mut Sum) {
        let Some(((i, a, b), rest)) = loops.split_first() else {
            let x = self.eval(body);
            return sum.add(x);
        };
        let mut end = |x: &'a Code| match self.eval(x) {
            Value::Py(Obj::Int(n)) => n
                .as_i64()
                .unwrap_or_else(|| not_ported("a sum over very large numbers")),
            Value::Py(Obj::Bool(b)) => i64::from(b),
            Value::I(n) => n,
            Value::Py(Obj::Expr(e)) if e.is_a(crate::generated::Tag::Integer) => e
                .p()
                .as_i64()
                .unwrap_or_else(|| not_ported("a sum over very large numbers")),
            _ => type_error("object cannot be interpreted as an integer"),
        };
        let (a, b) = (end(a), end(b));
        for n in a..b {
            self.local.push((i, Value::Py(Obj::Int(Int::from(n)))));
            self.sum(body, rest, sum);
            self.local.pop();
        }
    }
}

/// Python's `sum`, which adds floats with a correction (CPython 3.12 on).
#[derive(Default)]
struct Sum {
    total: Option<Value>,
    /// What rounding lost while the total and the items are Python's floats.
    lost: f64,
    /// Whether that is over, since another kind of number came.
    plain: bool,
}

impl Sum {
    fn add(&mut self, x: Value) {
        let total = self
            .total
            .take()
            .unwrap_or_else(|| Value::Py(Obj::Int(Int::from(0))));
        let next = match (&total, &x) {
            (Value::Py(Obj::Float(t)), Value::Py(Obj::Float(x))) if !self.plain => {
                let sum = t + x;
                self.lost += if t.abs() >= x.abs() {
                    (t - sum) + x
                } else {
                    (x - sum) + t
                };
                Value::Py(Obj::Float(sum))
            }
            (Value::Py(Obj::Float(t)), Value::Py(Obj::Int(n)))
                if !self.plain && n.as_i64().is_some() =>
            {
                Value::Py(Obj::Float(t + n.as_i64().expect("one") as f64))
            }
            (Value::Py(Obj::Float(_)), _) if !self.plain => {
                self.plain = true;
                binop(Kind::Add, &self.corrected(&total), &x)
            }
            (Value::Py(Obj::Int(_)), _) => binop(Kind::Add, &total, &x),
            _ => {
                self.plain = true;
                binop(Kind::Add, &total, &x)
            }
        };
        self.total = Some(next);
    }

    fn corrected(&self, total: &Value) -> Value {
        match total {
            Value::Py(Obj::Float(t)) if self.lost != 0.0 && self.lost.is_finite() => {
                Value::Py(Obj::Float(t + self.lost))
            }
            t => t.clone(),
        }
    }

    fn result(self) -> Value {
        match &self.total {
            None => Value::Py(Obj::Int(Int::from(0))),
            Some(t) if self.plain => t.clone(),
            Some(t) => self.corrected(t),
        }
    }
}

/// `mpmath.name(*args)`, at the precision of `mp`.
fn mpmath_function(name: &str, args: &[Value]) -> Value {
    let args: Vec<mp::Value> = args.iter().map(|a| mp_ok(|| to_mp(a).value())).collect();
    let result = match (name, &args[..]) {
        ("re", [x]) => Ok(mp::re(x)),
        ("im", [x]) => Ok(mp::im(x)),
        ("fabs" | "abs", [x]) => Ok(mp::fabs(x)),
        ("conj" | "conjugate", [x]) => Ok(mp::conj(x)),
        ("arg", [x]) => mp::arg(x),
        ("sign", [x]) => mp::sign(x),
        ("atan2", [y, x]) => mp::atan2(y, x),
        ("hypot", [x, y]) => mp::hypot(x, y),
        ("log", [x]) => mp::log(x, None),
        ("log", [x, b]) => mp::log(x, Some(b)),
        ("mpf", [x @ mp::Value::Mpf(_)]) => Ok(x.clone()),
        (_, [x]) => match mp::Builtin::from_name(name) {
            Some(f) => mp::builtin(f, x),
            None => not_ported(format!("mpmath.{name}")),
        },
        _ => not_ported(format!("mpmath.{name}")),
    };
    Value::Mp(result.unwrap_or_else(|e| raise_ctx(e)))
}

/// A function that can be called on numbers.
pub(crate) struct Function {
    params: Vec<String>,
    module: Module,
    code: Code,
}

impl Function {
    /// `f(*args)`.
    pub fn call(&self, args: Vec<Value>) -> Value {
        rsympy_num::limit::tick();
        if args.len() != self.params.len() {
            type_error("the function takes another number of arguments");
        }
        let mut names = Names {
            module: self.module,
            local: self.params.iter().map(|p| &**p).zip(args).collect(),
        };
        names.eval(&self.code)
    }

    /// The same for objects. `lambda x: x` gives the very object.
    pub fn call_on(&self, args: &[Obj]) -> Obj {
        if let Code::Name(name) = &self.code
            && args.len() == self.params.len()
            && let Some(i) = self.params.iter().position(|p| p == name)
        {
            return args[i].clone();
        }
        self.call(args.iter().cloned().map(Value::from).collect())
            .into_obj()
    }

    /// `arity(f)`.
    pub fn arity(&self) -> usize {
        self.params.len()
    }

    /// The one that an object of a recording (or of this file) is; `None`
    /// for other objects.
    pub fn of(o: &Obj) -> Option<Rc<Function>> {
        if let Obj::Lambda(f) = o {
            return f.numeric();
        }
        let i = o.as_inst()?;
        (i.path() == LAMBDIFIED).then(|| i.cached(|| lambdified(&i.args())))
    }

    /// `lambda x, y: ...`, without the `lambda`.
    pub(crate) fn of_lambda(source: &str) -> Function {
        let (params, body) = source
            .split_once(':')
            .unwrap_or_else(|| not_ported("this lambda"));
        let expression = parse_eval(body.trim_start());
        Function {
            params: params
                .split(',')
                .map(|p| p.trim().to_string())
                .filter(|p| !p.is_empty())
                .collect(),
            module: Module::Numpy,
            code: compile(&expression.borrow().child("body")),
        }
    }
}

/// `lambdify(args, expr, modules=modules, dummify=dummify)`.
fn lambdified(args: &[Obj]) -> Function {
    let [
        Obj::Tuple(params),
        Obj::Expr(expr),
        modules,
        Obj::Bool(dummify),
    ] = args
    else {
        not_ported("lambdify() of this")
    };
    let (module, printer) = match modules {
        Obj::None => (Module::Numpy, "NumPyPrinter"),
        Obj::Str(s) => match &**s {
            "numpy" => (Module::Numpy, "NumPyPrinter"),
            "mpmath" => (Module::Mpmath, "MpmathPrinter"),
            "sympy" => (Module::Sympy, "SymPyPrinter"),
            s => not_ported(format!("lambdify() for the module {s}")),
        },
        _ => not_ported("lambdify() for several modules"),
    };
    // `if hasattr(expr, "atoms")`: SymPy's own classes can have code of
    // their own (`implemented_function`), but not here
    let mut expr = expr.clone();
    let mut names = vec![String::new(); params.len()];
    let params: Vec<Expr> = params.iter().map(eval::sympify_expr).collect();
    // _EvaluatorPrinter._preprocess
    let any_dummy = params
        .iter()
        .any(|p| p.is_cls(crate::generated::ClassId::Dummy));
    let mut order: Vec<usize> = (0..params.len()).collect();
    if let [_, _, ..] = params[..] {
        let sorted = crate::compare::ordered(params.clone());
        order.in_order_by_key(|i| sorted.iter().position(|p| *p == params[*i]));
    }
    for &i in order.iter().rev() {
        let name = crate::physics::py::str(&Obj::Expr(params[i].clone()));
        if *dummify || any_dummy || !is_safe_identifier(&name) {
            let mut dummy = V(eval::call_global("Dummy", vec![], vec![]));
            names[i] = format!("_{}", dummy.attr("name").str());
            // uniquely_named_symbol(dummy.name, expr): the printers order
            // factors by the class too. SymPy's names are "Dummy_123"; with
            // zeros in front they stay in the order they were made in
            if expr.is_instance("sympy.core.expr.Expr") {
                let index = names[i].trim_start_matches("_Dummy_");
                names[i] = format!("Dummy_{index:0>20}");
                dummy = V(Obj::Expr(crate::symbol::symbol(&names[i])));
            }
            expr = v(expr)
                .m("xreplace", args![pair(&params[i], &dummy)])
                .expr();
        } else {
            names[i] = name;
        }
    }
    let settings = [
        ("fully_qualified_modules", Obj::Bool(false)),
        ("inline", Obj::Bool(true)),
        ("allow_unknown_functions", Obj::Bool(true)),
        ("user_functions", Obj::dict(vec![])),
    ];
    let settings = settings.map(|(k, v)| (k.to_string(), v)).to_vec();
    if expr.has_cls(crate::generated::ClassId::Subs) {
        not_ported("lambdify() of a Subs");
    }
    let text = match doprint(printer, &Obj::Expr(expr), &Obj::None, settings) {
        Obj::Str(s) => s,
        _ => not_ported("the declarations of a printer in a numerical function"),
    };
    // the names of the symbols are defined as well
    let expression = parse_eval(&format!("({text}\n)"));
    Function {
        params: names,
        module,
        code: compile(&expression.borrow().child("body")),
    }
}

fn pair(key: &Expr, value: &V) -> Obj {
    Obj::dict(vec![(Obj::Expr(key.clone()), value.0.clone())])
}

/// `ident.isidentifier() and not keyword.iskeyword(ident)`.
fn is_safe_identifier(name: &str) -> bool {
    const KEYWORDS: [&str; 35] = [
        "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class",
        "continue", "def", "del", "elif", "else", "except", "finally", "for", "from", "global",
        "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return",
        "try", "while", "with", "yield",
    ];
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
        && chars.all(|c| c == '_' || c.is_alphanumeric())
        && !KEYWORDS.contains(&name)
}

/// The name in numpy, if the object is one of numpy's functions.
fn numpy_function(f: &Obj) -> Option<&'static str> {
    match f {
        Obj::Entry(e) => e.target.strip_prefix("numpy."),
        _ => None,
    }
}

/// Whether `o` is an array or a number of numpy.
pub(crate) fn is_numpy(o: &Obj) -> bool {
    NdArray::read(o).is_some() || python_number(o).is_some()
}

/// Whether [`call`] is for this function on these arguments.
pub(crate) fn is_numerical(f: &Obj, args: &[Obj]) -> bool {
    if crate::parsing::numpy::on() && !matches!(f, Obj::Inst(_)) {
        return false;
    }
    if let Obj::Lambda(l) = f {
        // (what it captured can only be numpy)
        return (l.has_captured() || args.iter().any(is_numpy)) && l.numeric().is_some();
    }
    matches!(f, Obj::Inst(i) if is_function(i.path())) || numpy_function(f).is_some()
}

/// `f(*args)` for a function from `lambdify`, a lambda or one of numpy's.
pub(crate) fn call(f: &Obj, args: &[Obj]) -> Obj {
    // (with numpy there, only what `lambdify` made here is not Python's)
    if crate::parsing::numpy::on() && !matches!(f, Obj::Inst(i) if is_function(i.path())) {
        return eval::call(f, args.to_vec(), vec![]);
    }
    if let Some(name) = numpy_function(f) {
        let args: Vec<Value> = args.iter().cloned().map(Value::from).collect();
        return function(name, &args).into_obj();
    }
    match Function::of(f) {
        Some(function) => function.call_on(args),
        None => eval::call(f, args.to_vec(), vec![]),
    }
}

/// `lambdify(args, expr, modules=modules, dummify=dummify)`.
pub(crate) fn lambdify(args: Vec<Obj>, expr: Obj, modules: Obj, dummify: bool) -> Obj {
    let f = Obj::Inst(Inst::plain(
        LAMBDIFIED,
        vec![Obj::tuple(args), expr, modules, Obj::Bool(dummify)],
    ));
    // errors come now
    Function::of(&f);
    f
}
