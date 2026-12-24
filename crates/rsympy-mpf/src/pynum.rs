//! Python numbers as mpmath's context code sees them: ints, floats,
//! complexes, `mpq`s and mpf/mpc values in one type, [`N`], whose operators
//! dispatch as the Python ones do (`mpf * int` is not `mpf * mpf`), so a
//! function of `mpmath/functions/*.py` can be ported line by line.
//!
//! The operators raise like Python's do. A raise is an unwinding
//! [`CtxError`] ([`raise`]); [`attempt`] is `try`, and every public
//! function built on this module returns a [`CtxResult`] through it.

use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::panic::{self, AssertUnwindSafe};

use rsympy_num::Int;

use crate::ctx::{self, Builtin, CtxError, CtxResult, Mag, Num, Value};
use crate::hyper::HypParam;
use crate::mpc::Mpc;
use crate::mpf::*;

/// A Python number.
#[derive(Clone, Debug)]
pub enum N {
    I(Int),
    F(f64),
    C(f64, f64),
    /// `mpq`, reduced as mpmath reduces it.
    Q(Int, Int),
    V(Value),
}

// ---------------------------------------------------------------------
// exceptions

/// `raise e`.
pub fn raise(e: impl Into<CtxError>) -> ! {
    // (resume_unwind: no panic message, these are ordinary exceptions)
    panic::resume_unwind(Box::new(e.into()))
}

/// `raise NotPortedYet`.
pub fn not_ported(what: &'static str) -> ! {
    raise(CtxError::NotPorted(what))
}

/// `raise ctx.NoConvergence`.
pub fn no_convergence(m: impl Into<String>) -> ! {
    raise(CtxError::NoConvergence(m.into()))
}

/// `raise ValueError(m)`.
pub fn value_error(m: impl Into<String>) -> ! {
    raise(MpfError::Value(m.into()))
}

/// `raise NotImplementedError`.
pub fn not_implemented() -> ! {
    raise(MpfError::NotImplemented)
}

/// `try: f()`.
pub fn attempt<T>(f: impl FnOnce() -> T) -> CtxResult<T> {
    match panic::catch_unwind(AssertUnwindSafe(f)) {
        Ok(v) => Ok(v),
        Err(p) => match p.downcast::<CtxError>() {
            Ok(e) => Err(*e),
            Err(p) => panic::resume_unwind(p),
        },
    }
}

/// The value, or its exception.
pub fn ok<T, E: Into<CtxError>>(r: Result<T, E>) -> T {
    r.unwrap_or_else(|e| raise(e))
}

/// `try: f() except NotImplementedError: None`.
pub fn unless_not_implemented<T>(f: impl FnOnce() -> T) -> Option<T> {
    match attempt(f) {
        Ok(v) => Some(v),
        Err(CtxError::NotImplemented(_) | CtxError::Mpf(MpfError::NotImplemented)) => None,
        Err(e) => raise(e),
    }
}

/// `try: f() except NoConvergence: None`.
pub fn unless_no_convergence<T>(f: impl FnOnce() -> T) -> Option<T> {
    match attempt(f) {
        Ok(v) => Some(v),
        Err(CtxError::NoConvergence(_)) => None,
        Err(e) => raise(e),
    }
}

// ---------------------------------------------------------------------
// conversions

impl From<i64> for N {
    fn from(n: i64) -> N {
        N::I(Int::from(n))
    }
}
impl From<f64> for N {
    fn from(x: f64) -> N {
        N::F(x)
    }
}
impl From<Int> for N {
    fn from(n: Int) -> N {
        N::I(n)
    }
}
impl From<Value> for N {
    fn from(v: Value) -> N {
        N::V(v)
    }
}
impl From<&Value> for N {
    fn from(v: &Value) -> N {
        N::V(v.clone())
    }
}
impl From<Mpf> for N {
    fn from(v: Mpf) -> N {
        N::V(Value::Mpf(v))
    }
}
impl From<Mpc> for N {
    fn from(v: Mpc) -> N {
        N::V(Value::Mpc(v))
    }
}
impl From<&N> for N {
    fn from(v: &N) -> N {
        v.clone()
    }
}
impl From<(i64, i64)> for N {
    /// `ctx.mpq_p_q`, and the `(p, q)` tuples that `_convert_param` takes.
    fn from((p, q): (i64, i64)) -> N {
        q_new(&Int::from(p), &Int::from(q))
    }
}

/// `mpq(p, q)`.
fn q_new(p: &Int, q: &Int) -> N {
    let (p, q) = ok(ctx::mpq_reduce(p, q));
    N::Q(p, q)
}

/// `ctx.mpf(x)` for an int literal, exactly.
pub fn mpf_int(n: i64) -> N {
    N::from(from_int(&Int::from(n), 0, ROUND_FAST))
}

/// `x ** y` for Python floats.
fn float_pow(x: f64, y: f64) -> N {
    if x == 0.0 && y < 0.0 {
        raise(MpfError::ZeroDivision)
    }
    if x < 0.0 && x.is_finite() && y.is_finite() && y != y.floor() {
        // complex(x) ** complex(y)
        let len = x.abs().powf(y);
        let phase = 0f64.atan2(x) * y;
        return N::C(len * phase.cos(), len * phase.sin());
    }
    N::F(x.powf(y))
}

impl N {
    fn num(&self) -> Num {
        match self {
            N::I(n) => Num::Int(n.clone()),
            N::F(x) => Num::Float(*x),
            N::C(a, b) => Num::Complex(*a, *b),
            N::Q(p, q) => Num::Mpq(p.clone(), q.clone()),
            N::V(v) => Num::Val(v.clone()),
        }
    }

    /// `ctx.convert(x)`.
    pub fn value(&self) -> Value {
        match self {
            N::V(v) => v.clone(),
            _ => ok(ctx::convert(&self.num())),
        }
    }

    /// `ctx.convert(x)`, as an `N`.
    pub fn conv(&self) -> N {
        N::V(self.value())
    }

    /// `x._mpf_` (an `AttributeError` for an mpc).
    pub fn raw_mpf(&self) -> Mpf {
        match self.value() {
            Value::Mpf(x) => x,
            Value::Mpc(_) => raise(CtxError::Attribute(
                "'mpc' object has no attribute '_mpf_'".into(),
            )),
        }
    }

    /// `bool(x)`.
    pub fn truthy(&self) -> bool {
        match self {
            N::I(n) => !n.is_zero(),
            N::F(x) => *x != 0.0,
            N::C(a, b) => *a != 0.0 || *b != 0.0,
            N::Q(p, _) => !p.is_zero(),
            N::V(v) => ctx::truthy(v),
        }
    }

    /// `ctx._is_real_type(x)`.
    pub fn is_real(&self) -> bool {
        !matches!(self, N::C(..) | N::V(Value::Mpc(_)))
    }

    /// `ctx._re(x)`: `x.real` if it has one.
    pub fn re(&self) -> N {
        match self {
            N::V(v) => N::from(v.real()),
            N::C(a, _) => N::F(*a),
            _ => self.clone(),
        }
    }

    /// `ctx._im(x)`.
    pub fn im(&self) -> N {
        match self {
            N::V(v) => N::from(v.imag()),
            N::C(_, b) => N::F(*b),
            N::I(_) => N::from(0),
            N::F(_) => N::F(0.0),
            N::Q(..) => zero(),
        }
    }

    /// `x == y` between Python numbers.
    pub fn py_eq(&self, o: &N) -> bool {
        match (self, o) {
            (N::I(a), N::I(b)) => a == b,
            (N::Q(a, b), N::Q(c, d)) => a == c && b == d,
            (N::Q(a, b), N::I(n)) | (N::I(n), N::Q(a, b)) => *b == Int::ONE && a == n,
            (N::F(a), N::F(b)) => a == b,
            _ => ctx::eq(&self.value(), &o.value()),
        }
    }

    fn order(
        &self,
        o: &N,
        int: fn(&Int, &Int) -> bool,
        val: fn(&Value, &Value) -> CtxResult<bool>,
    ) -> bool {
        match (self, o) {
            (N::I(a), N::I(b)) => int(a, b),
            (N::Q(a, b), N::I(n)) => int(a, &(n * b)),
            (N::I(n), N::Q(a, b)) => int(&(n * b), a),
            (N::Q(a, b), N::Q(c, d)) => int(&(a * d), &(b * c)),
            // (mpq._cmp returns the class NotImplementedError, which is true)
            (N::Q(..), _) => true,
            _ => ok(val(&self.value(), &o.value())),
        }
    }

    /// `x ** y`.
    pub fn pow(&self, y: impl Into<N>) -> N {
        let y = y.into();
        match (self, &y) {
            (N::I(a), N::I(n)) if !n.is_negative() => {
                let n = n.as_i64().unwrap_or_else(|| not_ported("a huge int power"));
                N::I(a.pow(n as u64))
            }
            (N::Q(a, b), N::I(n)) => {
                let n = n.as_i64().unwrap_or_else(|| not_ported("a huge int power"));
                if n == 0 {
                    raise(MpfError::ZeroDivision)
                }
                let (a, b) = if n < 0 { (b, a) } else { (a, b) };
                N::Q(a.pow(n.unsigned_abs()), b.pow(n.unsigned_abs()))
            }
            (N::V(v), N::I(n)) => N::V(ok(ctx::pow_int(v, n))),
            (N::V(_), _) | (_, N::V(_)) => N::V(ok(ctx::pow(&self.value(), &y.value()))),
            (N::F(a), N::F(b)) if *a > 0.0 => N::F(a.powf(*b)),
            (N::I(_) | N::F(_), N::I(_) | N::F(_)) => {
                let float = |x: &N| match x {
                    N::I(n) => to_f64(&from_int(n, 53, Rnd::Nearest)),
                    N::F(x) => *x,
                    _ => unreachable!("matched"),
                };
                float_pow(float(self), float(&y))
            }
            _ => not_ported("a power of Python floats"),
        }
    }

    /// `abs(x)`.
    pub fn abs(&self) -> N {
        match self {
            N::I(n) => N::I(n.abs()),
            N::F(x) => N::F(x.abs()),
            N::C(a, b) => N::F(a.hypot(*b)),
            N::Q(p, q) => {
                if p.is_negative() {
                    N::Q(-p, q.clone())
                } else {
                    self.clone()
                }
            }
            N::V(v) => N::V(ctx::abs(v)),
        }
    }

    /// `+x`.
    pub fn pos(&self) -> N {
        match self {
            N::V(v) => N::V(ctx::pos(v)),
            _ => self.clone(),
        }
    }

    /// `int(x)`.
    pub fn int(&self) -> Int {
        match self {
            N::I(n) => n.clone(),
            N::Q(p, q) => ok(p.floor_div(q).map_err(|_| MpfError::ZeroDivision)),
            N::F(x) => ok(to_int(&from_float(*x, 0, ROUND_FAST), None)),
            N::C(..) | N::V(Value::Mpc(_)) => raise(CtxError::Type(
                "int() argument must be a string, a bytes-like object or a real number, not 'mpc'"
                    .into(),
            )),
            N::V(Value::Mpf(x)) => ok(to_int(x, None)),
        }
    }

    /// `int(x)` as an `i64`.
    pub fn small(&self) -> i64 {
        self.int()
            .as_i64()
            .unwrap_or_else(|| not_ported("an int that does not fit 64 bits"))
    }

    /// `x is an mpmath number`, for `type(z)(w)`: `w` as the same type.
    pub fn retype(&self, w: impl Into<N>) -> N {
        let w = w.into().value();
        match (self, w) {
            (N::V(Value::Mpc(_)), Value::Mpf(x)) => N::from((x, FZERO)),
            (_, w) => N::V(w),
        }
    }

    /// The parameter of a hypergeometric series `ctx.hypsum` with the type
    /// letter `flag` reads.
    pub fn hyp_param(&self, flag: char) -> HypParam {
        match (flag, self) {
            ('Z', N::I(n)) => HypParam::Z(n.clone()),
            ('Q', N::Q(p, q)) => HypParam::Q(p.clone(), q.clone()),
            ('R', N::V(Value::Mpf(x))) => HypParam::R(x.clone()),
            ('C', N::V(Value::Mpc(x))) => HypParam::C(x.clone()),
            // make_hyp_summator: raise ValueError
            _ => value_error("hypergeometric parameter type"),
        }
    }
}

// ---------------------------------------------------------------------
// operators

fn py_add(a: &N, b: &N) -> N {
    match (a, b) {
        (N::I(a), N::I(b)) => N::I(a + b),
        (N::Q(a, b), N::I(t)) | (N::I(t), N::Q(a, b)) => N::Q(a + &(b * t), b.clone()),
        (N::Q(a, b), N::Q(c, d)) => q_new(&(&(a * d) + &(b * c)), &(b * d)),
        (N::V(_), _) | (_, N::V(_)) => N::V(ctx::add(&a.value(), &b.value())),
        _ => float_op(a, b, |x, y| x + y),
    }
}

fn py_sub(a: &N, b: &N) -> N {
    match (a, b) {
        (N::I(a), N::I(b)) => N::I(a - b),
        (N::Q(a, b), N::I(t)) => N::Q(a - &(b * t), b.clone()),
        (N::I(t), N::Q(a, b)) => N::Q(&(b * t) - a, b.clone()),
        (N::Q(a, b), N::Q(c, d)) => q_new(&(&(a * d) - &(b * c)), &(b * d)),
        (N::V(_), _) | (_, N::V(_)) => N::V(ctx::sub(&a.value(), &b.value())),
        _ => float_op(a, b, |x, y| x - y),
    }
}

fn py_mul(a: &N, b: &N) -> N {
    match (a, b) {
        (N::I(a), N::I(b)) => N::I(a * b),
        (N::Q(a, b), N::I(t)) | (N::I(t), N::Q(a, b)) => q_new(&(a * t), b),
        (N::Q(a, b), N::Q(c, d)) => q_new(&(a * c), &(b * d)),
        (N::V(v), N::I(n)) | (N::I(n), N::V(v)) => N::V(ctx::mul_int(v, n)),
        (N::V(_), _) | (_, N::V(_)) => N::V(ctx::mul(&a.value(), &b.value())),
        _ => float_op(a, b, |x, y| x * y),
    }
}

fn py_div(a: &N, b: &N) -> N {
    match (a, b) {
        (N::Q(a, b), N::I(t)) => q_new(a, &(b * t)),
        (N::I(t), N::Q(a, b)) => q_new(&(b * t), a),
        (N::Q(a, b), N::Q(c, d)) => q_new(&(a * d), &(b * c)),
        (N::I(n), N::V(v)) => N::V(ok(ctx::rdiv_int(n, v))),
        (N::V(_), _) | (_, N::V(_)) => N::V(ok(ctx::div(&a.value(), &b.value()))),
        (_, N::I(b)) if b.is_zero() => raise(MpfError::ZeroDivision),
        (N::I(a), N::I(b)) => {
            let r = ok(from_rational(a, b, 53, Rnd::Nearest));
            N::F(to_f64(&r))
        }
        _ => float_op(a, b, |x, y| x / y),
    }
}

/// `float(x)` for an mpf.
pub fn to_f64(x: &Mpf) -> f64 {
    to_float(x, false, Rnd::Nearest).unwrap_or(f64::NAN)
}

/// An operation of two Python floats (or a float and an int).
fn float_op(a: &N, b: &N, f: fn(f64, f64) -> f64) -> N {
    let get = |x: &N| match x {
        N::F(x) => *x,
        N::I(n) => to_f64(&from_int(n, 53, Rnd::Nearest)),
        _ => not_ported("arithmetic of Python complexes"),
    };
    N::F(f(get(a), get(b)))
}

impl Neg for &N {
    type Output = N;
    fn neg(self) -> N {
        match self {
            N::I(n) => N::I(-n),
            N::F(x) => N::F(-x),
            N::C(a, b) => N::C(-a, -b),
            N::Q(p, q) => N::Q(-p, q.clone()),
            N::V(v) => N::V(ctx::neg(v)),
        }
    }
}
impl Neg for N {
    type Output = N;
    fn neg(self) -> N {
        -&self
    }
}

macro_rules! binop {
    ($($t:ident $m:ident $f:ident;)*) => {$(
        impl<T: Into<N>> $t<T> for &N {
            type Output = N;
            fn $m(self, o: T) -> N { $f(self, &o.into()) }
        }
        impl<T: Into<N>> $t<T> for N {
            type Output = N;
            fn $m(self, o: T) -> N { $f(&self, &o.into()) }
        }
        impl $t<&N> for i64 {
            type Output = N;
            fn $m(self, o: &N) -> N { $f(&self.into(), o) }
        }
        impl $t<N> for i64 {
            type Output = N;
            fn $m(self, o: N) -> N { $f(&self.into(), &o) }
        }
        impl $t<&N> for f64 {
            type Output = N;
            fn $m(self, o: &N) -> N { $f(&self.into(), o) }
        }
        impl $t<N> for f64 {
            type Output = N;
            fn $m(self, o: N) -> N { $f(&self.into(), &o) }
        }
    )*};
}
binop! {
    Add add py_add;
    Sub sub py_sub;
    Mul mul py_mul;
    Div div py_div;
}

impl PartialEq for N {
    fn eq(&self, o: &N) -> bool {
        self.py_eq(o)
    }
}
impl PartialEq<i64> for N {
    fn eq(&self, o: &i64) -> bool {
        self.py_eq(&N::from(*o))
    }
}
impl PartialEq<f64> for N {
    fn eq(&self, o: &f64) -> bool {
        self.py_eq(&N::from(*o))
    }
}

macro_rules! ord {
    ($($t:ty, $conv:expr;)*) => {$(
        impl PartialOrd<$t> for N {
            fn partial_cmp(&self, _o: &$t) -> Option<Ordering> {
                unreachable!("Python has no three-way comparison")
            }
            #[allow(clippy::redundant_closure_call)]
            fn lt(&self, o: &$t) -> bool { self.order(&$conv(o), |a, b| a < b, ctx::lt) }
            #[allow(clippy::redundant_closure_call)]
            fn le(&self, o: &$t) -> bool { self.order(&$conv(o), |a, b| a <= b, ctx::le) }
            #[allow(clippy::redundant_closure_call)]
            fn gt(&self, o: &$t) -> bool { self.order(&$conv(o), |a, b| a > b, ctx::gt) }
            #[allow(clippy::redundant_closure_call)]
            fn ge(&self, o: &$t) -> bool { self.order(&$conv(o), |a, b| a >= b, ctx::ge) }
        }
    )*};
}
ord! {
    N, |o: &N| o.clone();
    i64, |o: &i64| N::from(*o);
    f64, |o: &f64| N::from(*o);
}

/// Python's `max(a, b)`.
pub fn py_max(a: N, b: N) -> N {
    if b > a { b } else { a }
}

/// Python's `sum(xs)`.
pub fn py_sum<'a>(xs: impl IntoIterator<Item = &'a N>) -> N {
    xs.into_iter().fold(N::from(0), |s, x| s + x)
}

// ---------------------------------------------------------------------
// the context: constants and functions

/// `ctx.zero`.
pub fn zero() -> N {
    N::from(FZERO)
}
/// `ctx.one`.
pub fn one() -> N {
    N::from(FONE)
}
/// `ctx.inf`.
pub fn inf() -> N {
    N::from(FINF)
}
/// `ctx.ninf`.
pub fn ninf() -> N {
    N::from(FNINF)
}
/// `ctx.nan`.
pub fn nan() -> N {
    N::from(FNAN)
}
/// `ctx.j`.
pub fn j() -> N {
    N::from((FZERO, FONE))
}
/// `ctx.pi` at the working precision.
pub fn pi() -> N {
    N::V(ctx::CtxConstant::Pi.value())
}
/// `ctx.ln2`.
pub fn ln2() -> N {
    N::V(ctx::CtxConstant::Ln2.value())
}
/// `ctx.eps`.
pub fn eps() -> N {
    N::V(ctx::CtxConstant::Eps.value())
}
/// `ctx.euler`.
pub fn euler() -> N {
    let (p, r) = ctx::prec_rounding();
    N::from(crate::constants::mpf_euler(p, r))
}

macro_rules! unary {
    ($($name:ident $b:ident;)*) => {$(
        #[doc = concat!("`ctx.", stringify!($name), "(x)`.")]
        pub fn $name(x: &N) -> N {
            N::V(ok(ctx::builtin(Builtin::$b, &x.value())))
        }
    )*};
}
unary! {
    sqrt Sqrt; ln Ln; atan Atan; exp Exp; expj Expj; expjpi Expjpi;
    sin Sin; cos Cos; tan Tan; asin Asin; acos Acos; asinh Asinh;
    acosh Acosh; atanh Atanh; sinpi Sinpi; cospi Cospi; floor Floor;
    ceil Ceil; nint Nint; gamma Gamma; rgamma Rgamma;
    loggamma Loggamma; fac Factorial; cosh Cosh; sinh Sinh; tanh Tanh;
}

/// `ctx.isint(x)`.
pub fn isint(x: &N) -> bool {
    match x {
        N::I(_) => true,
        N::Q(p, q) => p.py_mod(q).is_ok_and(|r| r.is_zero()),
        _ => ctx::isint(&x.value(), false),
    }
}

/// `ctx.isnpint(x)`.
pub fn isnpint(x: &N) -> bool {
    match x {
        N::I(n) => !n.is_positive(),
        N::Q(p, q) => p.is_zero() || (*q == Int::ONE && !p.is_positive()),
        _ => ctx::isnpint(&x.value()),
    }
}

/// `ctx.isnan(x)`.
pub fn isnan(x: &N) -> bool {
    ctx::isnan(&x.value())
}

/// `ctx.isinf(x)`.
pub fn isinf(x: &N) -> bool {
    ctx::isinf(&x.value())
}

/// `ctx.mag(x)`: an int, or an mpf infinity or nan.
pub fn mag(x: &N) -> N {
    let int_mag = |n: &Int| {
        if n.is_zero() {
            ninf()
        } else {
            N::from(crate::intmath::bitcount(&n.abs()))
        }
    };
    match x {
        N::I(n) => int_mag(n),
        // p, q = x._mpq_: 1 + bitcount(abs(p)) - bitcount(q)
        N::Q(p, q) if !p.is_zero() => {
            N::from(1 + crate::intmath::bitcount(&p.abs()) - crate::intmath::bitcount(q))
        }
        _ => match ctx::mag(&x.value()) {
            Mag::Finite(n) => N::from(n),
            Mag::NegInf => ninf(),
            Mag::PosInf => inf(),
            Mag::Nan => nan(),
        },
    }
}

/// `ctx.nint_distance(x)`: the distance is an int or `-inf`.
pub fn nint_distance(x: &N) -> (Int, N) {
    let r = match x {
        N::I(n) => return (n.clone(), ninf()),
        N::Q(p, q) => ctx::nint_distance_mpq(p, q),
        _ => ctx::nint_distance(&x.value()),
    };
    let (n, d) = ok(r);
    (n, d.map_or_else(ninf, N::from))
}

/// `ctx._convert_param(x)`: the parameter and its type letter.
pub fn convert_param(x: &N) -> (N, char) {
    match ok(ctx::convert_param(&x.num())) {
        ctx::Converted::Param(p) => match p {
            HypParam::Z(n) => (N::I(n), 'Z'),
            HypParam::Q(p, q) => (N::Q(p, q), 'Q'),
            HypParam::R(x) => (N::from(x), 'R'),
            HypParam::C(x) => (N::from(x), 'C'),
        },
        ctx::Converted::Unknown(v) => (N::V(v), 'U'),
    }
}

/// `ctx.mpf(str(p/q))`: rounded to nearest, unlike a converted rational.
pub fn nearest(p: &Int, q: &Int) -> N {
    N::from(ok(from_rational(p, q, ctx::prec(), Rnd::Nearest)))
}

/// `ctx.sign(x)`.
pub fn sign(x: &N) -> N {
    N::V(ok(ctx::sign(&x.value())))
}

/// `ctx.arg(x)`.
pub fn arg(x: &N) -> N {
    N::V(ok(ctx::arg(&x.value())))
}

/// `ctx.conj(x)`.
pub fn conj(x: &N) -> N {
    N::V(ctx::conj(&x.value()))
}

/// `ctx.power(x, y)`.
pub fn power(x: &N, y: &N) -> N {
    x.conv().pow(y.conv())
}

/// `ctx.ldexp(x, n)`.
pub fn ldexp(x: &N, n: i64) -> N {
    N::V(ok(ctx::ldexp(&x.value(), n)))
}

/// `ctx.cos_sin(x)`.
pub fn cos_sin(x: &N) -> (N, N) {
    let (c, s) = ctx::cos_sin(&x.value());
    (N::V(c), N::V(s))
}

/// `ctx.cospi_sinpi(x)`.
pub fn cospi_sinpi(x: &N) -> (N, N) {
    let (c, s) = ctx::cospi_sinpi(&x.value());
    (N::V(c), N::V(s))
}

/// `ctx.psi(m, z)`.
pub fn psi(m: i64, z: &N) -> N {
    N::V(ok(crate::ctx_gamma::psi(&N::from(m).value(), &z.value())))
}

/// Runs `f` with the working precision `prec` (0: exactly) and rounding,
/// for the `prec=`/`exact=` arguments of `fmul` and the like.
fn at<T>(prec: i64, f: impl FnOnce(i64, Rnd) -> T) -> T {
    if prec == 0 {
        f(0, Rnd::Floor)
    } else {
        f(prec, ctx::rounding())
    }
}

/// `prec` for "exact" in [`fmul`], [`fneg`], ...
pub const EXACT: i64 = 0;

/// `ctx.fneg(x, prec=prec)`.
pub fn fneg(x: &N, prec: i64) -> N {
    at(prec, |p, r| match x.value() {
        Value::Mpf(x) => N::from(mpf_neg(&x, p, r)),
        Value::Mpc(x) => N::from(crate::mpc::mpc_neg(&x, p, r)),
    })
}

/// `ctx.fmul(x, y, prec=prec)`.
pub fn fmul(x: &N, y: &N, prec: i64) -> N {
    use crate::mpc::*;
    at(prec, |p, r| match (x.value(), y.value()) {
        (Value::Mpf(x), Value::Mpf(y)) => N::from(mpf_mul(&x, &y, p, r)),
        (Value::Mpf(x), Value::Mpc(y)) => N::from(mpc_mul_mpf(&y, &x, p, r)),
        (Value::Mpc(x), Value::Mpf(y)) => N::from(mpc_mul_mpf(&x, &y, p, r)),
        (Value::Mpc(x), Value::Mpc(y)) => N::from(mpc_mul(&x, &y, p, r)),
    })
}

/// `ctx.fadd(x, y, prec=prec)`.
pub fn fadd(x: &N, y: &N, prec: i64) -> N {
    use crate::mpc::*;
    at(prec, |p, r| match (x.value(), y.value()) {
        (Value::Mpf(x), Value::Mpf(y)) => N::from(mpf_add(&x, &y, p, r)),
        (Value::Mpf(x), Value::Mpc(y)) => N::from(mpc_add_mpf(&y, &x, p, r)),
        (Value::Mpc(x), Value::Mpf(y)) => N::from(mpc_add_mpf(&x, &y, p, r)),
        (Value::Mpc(x), Value::Mpc(y)) => N::from(mpc_add(&x, &y, p, r)),
    })
}

/// `ctx.fsub(x, y, prec=prec)`.
pub fn fsub(x: &N, y: &N, prec: i64) -> N {
    use crate::mpc::*;
    at(prec, |p, r| match (x.value(), y.value()) {
        (Value::Mpf(x), Value::Mpf(y)) => N::from(mpf_sub(&x, &y, p, r)),
        (Value::Mpf(x), Value::Mpc(y)) => N::from(mpc_sub(&(x, FZERO), &y, p, r)),
        (Value::Mpc(x), Value::Mpf(y)) => N::from(mpc_sub_mpf(&x, &y, p, r)),
        (Value::Mpc(x), Value::Mpc(y)) => N::from(mpc_sub(&x, &y, p, r)),
    })
}

/// `ctx.fdiv(x, y, prec=prec)`.
pub fn fdiv(x: &N, y: &N, prec: i64) -> N {
    use crate::mpc::*;
    at(prec, |p, r| match (x.value(), y.value()) {
        (Value::Mpf(x), Value::Mpf(y)) => N::from(ok(mpf_div(&x, &y, p, r))),
        (Value::Mpf(x), Value::Mpc(y)) => N::from(ok(mpc_div(&(x, FZERO), &y, p, r))),
        (Value::Mpc(x), Value::Mpf(y)) => N::from(ok(mpc_div_mpf(&x, &y, p, r))),
        (Value::Mpc(x), Value::Mpc(y)) => N::from(ok(mpc_div(&x, &y, p, r))),
    })
}

/// `ctx.fsum(terms)`.
pub fn fsum(terms: &[N]) -> N {
    let (prec, rnd) = ctx::prec_rounding();
    let (mut real, mut imag) = (Vec::new(), Vec::new());
    for t in terms {
        match t.value() {
            Value::Mpf(x) => real.push(x),
            Value::Mpc((re, im)) => {
                real.push(re);
                imag.push(im);
            }
        }
    }
    let s = mpf_sum(&real, prec, rnd, false);
    if imag.is_empty() {
        N::from(s)
    } else {
        N::from((s, mpf_sum(&imag, prec, rnd, false)))
    }
}

/// `ctx.fprod(factors)`.
pub fn fprod(factors: &[N]) -> N {
    factors.iter().fold(one(), |v, p| v * p).pos()
}

/// Calls `f` with ten more bits, as `defun_wrapped` does, and rounds.
pub fn wrapped(f: impl FnOnce() -> N) -> N {
    // (the result is `+retval`: an int becomes neither mpf nor rounded)
    ctx::extraprec(10, f).pos()
}
