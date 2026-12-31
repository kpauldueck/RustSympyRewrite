//! The value and the derivative of an expression at a point, worked out from
//! the expression alone. None of the rules that made an answer are used here,
//! so a mistake in one of them cannot hide itself.

use std::cmp::Ordering;

use rsympy_core::Expr;
use rsympy_mpf::ctx::{self, CtxConstant, CtxError, CtxResult, Mag, Value};
use rsympy_mpf::pynum::{self, N};
use rsympy_mpf::{Mpf, Rnd, ctx_gamma, from_float, from_rational, special};
use rsympy_num::Int;

/// Why there is no value.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum No {
    /// Not defined there, or too large, or exactly where a function jumps.
    Here,
    /// Something this module does not know, and what.
    Never(String),
}

pub(super) type Got<T> = Result<T, No>;

impl From<CtxError> for No {
    fn from(e: CtxError) -> No {
        match e {
            CtxError::Mpf(_) | CtxError::NoConvergence(_) => No::Here,
            CtxError::Attribute(name) => No::Never(name),
            other => No::Never(other.to_string()),
        }
    }
}

/// The derivative by the variable.
#[derive(Clone, Debug)]
pub(super) enum Slope {
    /// The variable is not in it, or it is a step.
    Zero,
    Is(Value),
    Unknown,
}

/// A value with its derivative.
#[derive(Clone, Debug)]
pub(super) struct Dual {
    pub v: Value,
    pub d: Slope,
}

/// Where: numbers for the symbols, and which of them the derivative is by.
pub(super) struct Place<'a> {
    pub at: &'a [(Expr, Value)],
    pub by: Option<&'a Expr>,
}

pub(super) fn int(n: i64) -> Value {
    ctx::convert_int(&Int::from(n))
}

pub(super) fn float(x: f64) -> Value {
    Value::Mpf(from_float(x, 53, Rnd::Nearest))
}

fn real(x: Mpf) -> Value {
    Value::Mpf(x)
}

/// It as a double, `nan` if it is not real or too large.
pub(super) fn as_f64(x: &Mpf) -> f64 {
    pynum::to_f64(x)
}

fn is_zero(v: &Value) -> bool {
    !ctx::truthy(v)
}

/// About `log2(abs(v))`; `None` if that is no small number.
fn size(v: &Value) -> Option<i64> {
    match ctx::mag(v) {
        Mag::Finite(n) => Some(n),
        _ if is_zero(v) => Some(i64::MIN / 4),
        _ => None,
    }
}

/// Functions grow beyond all memory for larger ones.
const LARGEST: i64 = 1 << 11;

fn not_huge(v: &Value) -> Got<()> {
    match size(v) {
        Some(n) if n < LARGEST => Ok(()),
        _ => Err(No::Here),
    }
}

/// `v` is so near to one of the axes that rounding may have put it on the wrong
/// side of a cut there.
fn near_axis(v: &Value) -> bool {
    let Value::Mpc((re, im)) = v else {
        return false;
    };
    let (re, im) = (real(re.clone()), real(im.clone()));
    if is_zero(&re) || is_zero(&im) {
        return false;
    }
    match (size(&re), size(&im)) {
        (Some(a), Some(b)) => (a - b).abs() > ctx::prec() / 2,
        _ => true,
    }
}

/// For functions with a cut along the negative numbers.
fn off_cut(v: &Value) -> Got<()> {
    let negative = matches!(v, Value::Mpc((re, _)) if as_f64(re) <= 0.0);
    let on = negative && near_axis(v);
    (!on).then_some(()).ok_or(No::Here)
}

/// For functions with other cuts along the axes.
fn off_axes(v: &Value) -> Got<()> {
    (!near_axis(v)).then_some(()).ok_or(No::Here)
}

/// The number if it is real; what is left of rounding counts as none.
pub(super) fn real_part(v: &Value) -> Option<Mpf> {
    let im = real(v.imag());
    if is_zero(&im) {
        return Some(v.real());
    }
    let whole = size(v)?;
    let small = size(&im)? < (whole - ctx::prec() / 2).max(-ctx::prec() / 2);
    small.then(|| v.real())
}

fn order(a: &Value, b: &Value) -> Got<Ordering> {
    let (Some(a), Some(b)) = (real_part(a), real_part(b)) else {
        return Err(No::Here);
    };
    let d = ctx::sub(&real(a.clone()), &real(b));
    let noise = size(&d).is_some_and(|n| n < -ctx::prec() / 2);
    let sign = as_f64(&d.real());
    Ok(match sign {
        _ if noise || is_zero(&d) => Ordering::Equal,
        s if s < 0.0 => Ordering::Less,
        _ => Ordering::Greater,
    })
}

fn plus(a: &Slope, b: &Slope) -> Slope {
    match (a, b) {
        (Slope::Unknown, _) | (_, Slope::Unknown) => Slope::Unknown,
        (Slope::Zero, s) | (s, Slope::Zero) => s.clone(),
        (Slope::Is(a), Slope::Is(b)) => Slope::Is(ctx::add(a, b)),
    }
}

/// `f * d`, where `f` is only worked out if it matters.
fn times(f: impl FnOnce() -> CtxResult<Value>, d: &Slope) -> Slope {
    match d {
        Slope::Zero => Slope::Zero,
        Slope::Unknown => Slope::Unknown,
        Slope::Is(d) => match f() {
            Ok(f) => Slope::Is(ctx::mul(&f, d)),
            Err(_) => Slope::Unknown,
        },
    }
}

fn special(name: &str, args: &[&Value]) -> CtxResult<Value> {
    let args: Vec<N> = args.iter().map(|&v| N::from(v)).collect();
    let unknown = || Err(CtxError::Attribute(name.to_string()));
    special::call(name, &args).unwrap_or_else(unknown)
}

fn minus_one(v: &Value) -> Value {
    ctx::sub(v, &int(1))
}

fn square(v: &Value) -> Value {
    ctx::mul(v, v)
}

fn pi() -> Value {
    CtxConstant::Pi.value()
}

/// `2/sqrt(pi)`
fn erf_factor() -> CtxResult<Value> {
    ctx::div(&int(2), &ctx::sqrt(&pi())?)
}

/// `1/sqrt(1 + sign*v**2)`
fn arc(v: &Value, sign: i64) -> CtxResult<Value> {
    let below = ctx::add(&int(1), &ctx::mul(&int(sign), &square(v)));
    ctx::div(&int(1), &ctx::sqrt(&below)?)
}

/// `sqrt(1 - m*sin(phi)**2)`
fn elliptic(phi: &Value, m: &Value) -> CtxResult<Value> {
    let s = square(&ctx::sin(phi)?);
    ctx::sqrt(&ctx::sub(&int(1), &ctx::mul(m, &s)))
}

impl Place<'_> {
    pub fn dual(&self, e: &Expr) -> Got<Dual> {
        rsympy_num::limit::tick();
        let constant = |v: Value| Ok(Dual { v, d: Slope::Zero });
        if let Some(q) = e.as_rational() {
            let (prec, rnd) = (ctx::prec(), Rnd::Nearest);
            let v = from_rational(q.numer(), q.denom(), prec, rnd).map_err(|_| No::Here)?;
            return constant(real(v));
        }
        if let Some((x, _)) = e.as_float() {
            return match ctx::isfinite(&real(x.clone())) {
                true => constant(real(x.clone())),
                false => Err(No::Here),
            };
        }
        if let Some((_, v)) = self.at.iter().find(|(s, _)| s == e) {
            let d = match self.by {
                Some(x) if x == e => Slope::Is(int(1)),
                _ => Slope::Zero,
            };
            return Ok(Dual { v: v.clone(), d });
        }
        match (e.class_name(), e.args()) {
            ("Pi", []) => constant(pi()),
            ("Exp1", []) => constant(CtxConstant::E.value()),
            ("GoldenRatio", []) => constant(CtxConstant::Phi.value()),
            ("EulerGamma", []) => constant(pynum::euler().value()),
            ("ImaginaryUnit", []) => constant(ctx::j()),
            ("Infinity" | "NegativeInfinity" | "ComplexInfinity" | "NaN", []) => Err(No::Here),
            ("Add", args) => {
                let mut sum = self.dual(&args[0])?;
                for a in &args[1..] {
                    let a = self.dual(a)?;
                    sum.v = ctx::add(&sum.v, &a.v);
                    sum.d = plus(&sum.d, &a.d);
                }
                Ok(sum)
            }
            ("Mul", args) => {
                let mut whole = self.dual(&args[0])?;
                for a in &args[1..] {
                    let a = self.dual(a)?;
                    let left = times(|| Ok(a.v.clone()), &whole.d);
                    let right = times(|| Ok(whole.v.clone()), &a.d);
                    whole.d = plus(&left, &right);
                    whole.v = ctx::mul(&whole.v, &a.v);
                }
                Ok(whole)
            }
            ("Pow", [b, n]) => self.power(b, n),
            ("Piecewise", pieces) => {
                for piece in pieces {
                    let [e, condition] = piece.args() else {
                        break;
                    };
                    if self.holds(condition)? {
                        return self.dual(e);
                    }
                }
                Err(No::Here)
            }
            ("Max" | "Min", args) => {
                let largest = e.class_name() == "Max";
                let mut best = self.dual(&args[0])?;
                for a in &args[1..] {
                    let a = self.dual(a)?;
                    if (order(&a.v, &best.v)? == Ordering::Greater) == largest {
                        best = a;
                    }
                }
                Ok(best)
            }
            // Of functions such as re(x), with real numbers for x.
            ("Derivative", [inner, by]) => match by.args() {
                [x, n] if n.as_int().and_then(|n| n.as_i64()) == Some(1) => {
                    let slope = Place {
                        at: self.at,
                        by: Some(x),
                    }
                    .dual(inner)?
                    .d;
                    match slope {
                        Slope::Zero => constant(int(0)),
                        Slope::Is(v) => Ok(Dual {
                            v,
                            d: Slope::Unknown,
                        }),
                        Slope::Unknown => Err(No::Never("Derivative".into())),
                    }
                }
                _ => Err(No::Never("Derivative".into())),
            },
            (name, args) if args.iter().any(|a| a.class_name() == "Tuple") => {
                Err(No::Never(name.to_string()))
            }
            (name, [a]) => self.one(name, self.dual(a)?),
            (name, [a, b]) => self.two(name, self.dual(a)?, self.dual(b)?),
            ("lerchphi", [z, s, a]) => {
                let parts = [self.dual(z)?, self.dual(s)?, self.dual(a)?];
                for p in &parts {
                    small(&p.v)?;
                    off_axes(&p.v)?;
                }
                let v = special("lerchphi", &[&parts[0].v, &parts[1].v, &parts[2].v])?;
                let d = parts
                    .iter()
                    .fold(Slope::Zero, |d, p| plus(&d, &step_slope(&p.d)));
                finite(Dual { v, d })
            }
            (name, _) => Err(No::Never(name.to_string())),
        }
    }

    fn power(&self, base: &Expr, exponent: &Expr) -> Got<Dual> {
        let (b, n) = (self.dual(base)?, self.dual(exponent)?);
        if let Some(k) = exponent.as_int() {
            let grows = size(&b.v)
                .unwrap_or(0)
                .saturating_mul(k.as_i64().ok_or(No::Here)?);
            if grows > 1 << 40 {
                return Err(No::Here);
            }
            let v = ctx::pow_int(&b.v, k)?;
            let below = k - 1;
            let slope = || {
                let p = ctx::pow_int(&b.v, &below)?;
                Ok(ctx::mul_int(&p, k))
            };
            return Ok(Dual {
                v,
                d: times(slope, &b.d),
            });
        }
        if is_zero(&b.v) {
            // (0 to a positive power; its derivative is another matter)
            return match order(&n.v, &int(0))? {
                Ordering::Greater => Ok(Dual {
                    v: int(0),
                    d: both_zero(&b.d, &n.d),
                }),
                _ => Err(No::Here),
            };
        }
        off_cut(&b.v)?;
        let log = ctx::ln(&b.v)?;
        not_huge(&ctx::mul(&log, &n.v))?;
        let v = ctx::pow(&b.v, &n.v)?;
        let by_base = times(|| ctx::div(&ctx::mul(&v, &n.v), &b.v), &b.d);
        let by_exponent = times(|| Ok(ctx::mul(&v, &log)), &n.d);
        Ok(Dual {
            d: plus(&by_base, &by_exponent),
            v,
        })
    }

    /// Functions of one argument.
    fn one(&self, name: &str, a: Dual) -> Got<Dual> {
        let z = &a.v;
        let one = int(1);
        let over = |b: Value| ctx::div(&one, &b);
        let (v, d) = match name {
            "exp" => {
                not_huge(z)?;
                let v = ctx::exp(z)?;
                (v.clone(), times(|| Ok(v), &a.d))
            }
            "log" => {
                if is_zero(z) {
                    return Err(No::Here);
                }
                off_cut(z)?;
                (ctx::ln(z)?, times(|| over(z.clone()), &a.d))
            }
            "sin" | "cos" | "tan" | "cot" | "sec" | "csc" => {
                not_huge(z)?;
                let (sin, cos) = (ctx::sin(z)?, ctx::cos(z)?);
                match name {
                    "sin" => (sin, times(|| Ok(cos), &a.d)),
                    "cos" => (cos, times(|| Ok(ctx::neg(&sin)), &a.d)),
                    "tan" => (ctx::div(&sin, &cos)?, times(|| over(square(&cos)), &a.d)),
                    "cot" => {
                        let slope = || Ok(ctx::neg(&over(square(&sin))?));
                        (ctx::div(&cos, &sin)?, times(slope, &a.d))
                    }
                    "sec" => {
                        let slope = || ctx::div(&sin, &square(&cos));
                        (over(cos.clone())?, times(slope, &a.d))
                    }
                    _ => {
                        let slope = || Ok(ctx::neg(&ctx::div(&cos, &square(&sin))?));
                        (over(sin.clone())?, times(slope, &a.d))
                    }
                }
            }
            "sinh" | "cosh" | "tanh" | "coth" | "sech" | "csch" => {
                not_huge(z)?;
                let (sinh, cosh) = (ctx::sinh(z)?, ctx::cosh(z)?);
                match name {
                    "sinh" => (sinh, times(|| Ok(cosh), &a.d)),
                    "cosh" => (cosh, times(|| Ok(sinh), &a.d)),
                    "tanh" => (ctx::tanh(z)?, times(|| over(square(&cosh)), &a.d)),
                    "coth" => {
                        let slope = || Ok(ctx::neg(&over(square(&sinh))?));
                        (ctx::div(&cosh, &sinh)?, times(slope, &a.d))
                    }
                    "sech" => {
                        let slope = || Ok(ctx::neg(&ctx::div(&sinh, &square(&cosh))?));
                        (over(cosh.clone())?, times(slope, &a.d))
                    }
                    _ => {
                        let slope = || Ok(ctx::neg(&ctx::div(&cosh, &square(&sinh))?));
                        (over(sinh.clone())?, times(slope, &a.d))
                    }
                }
            }
            // (functions of 1/z in SymPy as here)
            "acot" | "asec" | "acsc" | "acoth" | "asech" | "acsch" => {
                if is_zero(z) {
                    return Err(No::Here);
                }
                let inner = Dual {
                    v: over(z.clone())?,
                    d: times(|| Ok(ctx::neg(&over(square(z))?)), &a.d),
                };
                let name = match name {
                    "acot" => "atan",
                    "asec" => "acos",
                    "acsc" => "asin",
                    "acoth" => "atanh",
                    "asech" => "acosh",
                    _ => "asinh",
                };
                return self.one(name, inner);
            }
            "asin" => {
                off_axes(z)?;
                (ctx::asin(z)?, times(|| arc(z, -1), &a.d))
            }
            "acos" => {
                off_axes(z)?;
                (ctx::acos(z)?, times(|| Ok(ctx::neg(&arc(z, -1)?)), &a.d))
            }
            "asinh" => {
                off_axes(z)?;
                (ctx::asinh(z)?, times(|| arc(z, 1), &a.d))
            }
            "acosh" => {
                off_axes(z)?;
                let slope = || {
                    let (below, above) = (minus_one(z), ctx::add(z, &one));
                    over(ctx::mul(&ctx::sqrt(&below)?, &ctx::sqrt(&above)?))
                };
                (ctx::acosh(z)?, times(slope, &a.d))
            }
            "atan" => {
                off_axes(z)?;
                let slope = || over(ctx::add(&one, &square(z)));
                (ctx::atan(z)?, times(slope, &a.d))
            }
            "atanh" => {
                off_axes(z)?;
                let slope = || over(ctx::sub(&one, &square(z)));
                (ctx::atanh(z)?, times(slope, &a.d))
            }
            // the variable is real, so these have a derivative too
            "Abs" => {
                let v = ctx::fabs(z);
                let slope = match &a.d {
                    Slope::Is(d) if !is_zero(&v) => {
                        let turned = ctx::mul(&ctx::conj(z), d);
                        Slope::Is(ctx::div(&ctx::re(&turned), &v)?)
                    }
                    Slope::Is(_) => Slope::Unknown,
                    other => other.clone(),
                };
                (v, slope)
            }
            "re" | "im" | "conjugate" => {
                let f: fn(&Value) -> Value = match name {
                    "re" => ctx::re,
                    "im" => ctx::im,
                    _ => ctx::conj,
                };
                let slope = match &a.d {
                    Slope::Is(d) => Slope::Is(f(d)),
                    other => other.clone(),
                };
                (f(z), slope)
            }
            "sign" | "arg" => {
                // (steps along the real numbers)
                let step = real_part(z).is_some() && !is_zero(z);
                let slope = if step { Slope::Zero } else { step_slope(&a.d) };
                off_cut(z)?;
                let v = if name == "sign" {
                    ctx::sign(z)?
                } else {
                    ctx::arg(z)?
                };
                (v, slope)
            }
            "floor" | "ceiling" => {
                let x = real(real_part(z).ok_or(No::Here)?);
                let nearest = ctx::sub(&x, &ctx::nint(&x)?);
                if size(&nearest).is_some_and(|n| n < -ctx::prec() / 2) && !is_zero(&nearest) {
                    return Err(No::Here);
                }
                let v = if name == "floor" {
                    ctx::floor(&x)?
                } else {
                    ctx::ceil(&x)?
                };
                (v, Slope::Zero)
            }
            "Heaviside" => {
                return self.two(
                    name,
                    a,
                    Dual {
                        v: ctx::div(&one, &int(2))?,
                        d: Slope::Zero,
                    },
                );
            }
            "sinc" => {
                if is_zero(z) {
                    return Err(No::Here);
                }
                not_huge(z)?;
                let v = ctx::div(&ctx::sin(z)?, z)?;
                let slope = || ctx::div(&ctx::sub(&ctx::cos(z)?, &v), z);
                (v.clone(), times(slope, &a.d))
            }
            "gamma" | "factorial" => {
                small(z)?;
                let z = if name == "gamma" {
                    z.clone()
                } else {
                    ctx::add(z, &one)
                };
                let v = ctx::gamma(&z)?;
                let slope = || Ok(ctx::mul(&v, &ctx::digamma(&z)?));
                (v.clone(), times(slope, &a.d))
            }
            "harmonic" => {
                small(z)?;
                (ctx::harmonic(z)?, step_slope(&a.d))
            }
            "loggamma" => {
                small(z)?;
                off_cut(z)?;
                (ctx::loggamma(z)?, times(|| ctx::digamma(z), &a.d))
            }
            "LambertW" => {
                off_cut(z)?;
                if is_zero(z) {
                    return Ok(Dual { v: int(0), d: a.d });
                }
                let w = ctx_gamma::lambertw(z, &int(0))?;
                let slope = || ctx::div(&w, &ctx::mul(z, &ctx::add(&one, &w)));
                (w.clone(), times(slope, &a.d))
            }
            "erf" | "erfc" | "erfi" | "Ei" | "li" | "Si" | "Ci" | "Shi" | "Chi" | "fresnels"
            | "fresnelc" => {
                small(z)?;
                off_axes(z)?;
                let v = special(&name.to_lowercase(), &[z])?;
                let slope = || {
                    let gauss = |sign: i64| {
                        let e = ctx::exp(&ctx::mul(&int(sign), &square(z)))?;
                        Ok(ctx::mul(&erf_factor()?, &e))
                    };
                    let half = || ctx::div(&ctx::mul(&pi(), &square(z)), &int(2));
                    match name {
                        "erf" => gauss(-1),
                        "erfc" => gauss(-1).map(|v| ctx::neg(&v)),
                        "erfi" => gauss(1),
                        "Ei" => ctx::div(&ctx::exp(z)?, z),
                        "li" => over(ctx::ln(z)?),
                        "Si" => ctx::div(&ctx::sin(z)?, z),
                        "Ci" => ctx::div(&ctx::cos(z)?, z),
                        "Shi" => ctx::div(&ctx::sinh(z)?, z),
                        "Chi" => ctx::div(&ctx::cosh(z)?, z),
                        "fresnels" => ctx::sin(&half()?),
                        _ => ctx::cos(&half()?),
                    }
                };
                (v, times(slope, &a.d))
            }
            "elliptic_k" | "elliptic_e" => {
                off_axes(z)?;
                let name = if name == "elliptic_k" {
                    "ellipk"
                } else {
                    "ellipe"
                };
                (special(name, &[z])?, step_slope(&a.d))
            }
            "zeta" => {
                small(z)?;
                (special("zeta", &[z])?, step_slope(&a.d))
            }
            _ => return Err(No::Never(name.to_string())),
        };
        finite(Dual { v, d })
    }

    /// Functions of two.
    fn two(&self, name: &str, a: Dual, b: Dual) -> Got<Dual> {
        let (s, z) = (&a.v, &b.v);
        // the derivative by the second, if the first does not change
        let by_second = |f: &dyn Fn() -> CtxResult<Value>| match a.d {
            Slope::Zero => times(f, &b.d),
            _ => Slope::Unknown,
        };
        let (v, d) = match name {
            "log" => {
                let (top, below) = (self.one("log", a)?, self.one("log", b)?);
                let v = ctx::div(&top.v, &below.v)?;
                let first = times(|| ctx::div(&int(1), &below.v), &top.d);
                let second = times(|| Ok(ctx::neg(&ctx::div(&v, &below.v)?)), &below.d);
                (v.clone(), plus(&first, &second))
            }
            "atan2" => {
                let (Some(y), Some(x)) = (real_part(s), real_part(z)) else {
                    return Err(No::Here);
                };
                let (y, x) = (real(y), real(x));
                let all = ctx::add(&square(&y), &square(&x));
                let first = times(|| ctx::div(&x, &all), &a.d);
                let second = times(|| Ok(ctx::neg(&ctx::div(&y, &all)?)), &b.d);
                (ctx::atan2(&y, &x)?, plus(&first, &second))
            }
            "Heaviside" => match order(s, &int(0))? {
                Ordering::Less => (int(0), Slope::Zero),
                Ordering::Greater => (int(1), Slope::Zero),
                Ordering::Equal => (z.clone(), step_slope(&a.d)),
            },
            "polylog" => {
                off_axes(z)?;
                small(s)?;
                let slope = || ctx::div(&special("polylog", &[&minus_one(s), z])?, z);
                (special("polylog", &[s, z])?, by_second(&slope))
            }
            "polygamma" => {
                small(z)?;
                let m = real_part(s).map(|m| as_f64(&m)).ok_or(No::Here)?;
                if m.fract() != 0.0 || !(0.0..50.0).contains(&m) {
                    return Err(No::Here);
                }
                let psi = |m: i64| pynum::attempt(|| pynum::psi(m, &N::from(z)).value());
                (psi(m as i64)?, by_second(&|| psi(m as i64 + 1)))
            }
            "uppergamma" | "lowergamma" => {
                small(s)?;
                small(z)?;
                off_cut(z)?;
                let sign = if name == "uppergamma" { -1 } else { 1 };
                let slope = || {
                    let e = ctx::exp(&ctx::neg(z))?;
                    let v = ctx::mul(&ctx::pow(z, &minus_one(s))?, &e);
                    Ok(ctx::mul(&int(sign), &v))
                };
                let v = match sign {
                    -1 => special("gammainc", &[s, z])?,
                    _ => special("gammainc", &[s, &int(0), z])?,
                };
                (v, by_second(&slope))
            }
            "expint" => {
                small(s)?;
                small(z)?;
                off_cut(z)?;
                let slope = || Ok(ctx::neg(&special("expint", &[&minus_one(s), z])?));
                (special("expint", &[s, z])?, by_second(&slope))
            }
            "elliptic_f" | "elliptic_e" => {
                off_axes(s)?;
                off_axes(z)?;
                let first = name == "elliptic_f";
                let mp = if first { "ellipf" } else { "ellipe" };
                let slope = || match (first, elliptic(s, z)?) {
                    (true, root) => ctx::div(&int(1), &root),
                    (false, root) => Ok(root),
                };
                let d = match b.d {
                    Slope::Zero => times(slope, &a.d),
                    _ => Slope::Unknown,
                };
                (special(mp, &[s, z])?, d)
            }
            "besselj" | "bessely" | "besseli" | "besselk" => {
                small(s)?;
                small(z)?;
                off_cut(z)?;
                (
                    special(name, &[s, z])?,
                    plus(&step_slope(&a.d), &step_slope(&b.d)),
                )
            }
            "zeta" => {
                small(s)?;
                small(z)?;
                (
                    special(name, &[s, z])?,
                    plus(&step_slope(&a.d), &step_slope(&b.d)),
                )
            }
            // sum(1/k**m, (k, 1, n))
            "harmonic" => {
                small(s)?;
                small(z)?;
                if order(z, &int(1))?.is_le() {
                    return Err(No::Here);
                }
                let rest = special("zeta", &[z, &ctx::add(s, &int(1))])?;
                let v = ctx::sub(&special("zeta", &[z])?, &rest);
                (v, plus(&step_slope(&a.d), &step_slope(&b.d)))
            }
            "binomial" => {
                small(s)?;
                small(z)?;
                // (SymPy and mpmath do not agree on negative numbers below)
                if order(z, &int(0))?.is_lt() || order(s, &int(0))?.is_lt() {
                    return Err(No::Here);
                }
                let one = int(1);
                let below = [ctx::add(z, &one), ctx::add(&ctx::sub(s, z), &one)];
                let below = ctx::mul(&ctx::rgamma(&below[0])?, &ctx::rgamma(&below[1])?);
                let v = ctx::mul(&ctx::gamma(&ctx::add(s, &one))?, &below);
                (v, plus(&step_slope(&a.d), &step_slope(&b.d)))
            }
            "beta" => {
                small(s)?;
                small(z)?;
                (
                    special(name, &[s, z])?,
                    plus(&step_slope(&a.d), &step_slope(&b.d)),
                )
            }
            _ => return Err(No::Never(name.to_string())),
        };
        finite(Dual { v, d })
    }

    /// Whether a condition holds.
    fn holds(&self, e: &Expr) -> Got<bool> {
        let endless = |e: &Expr| match e.class_name() {
            "Infinity" => 1,
            "NegativeInfinity" => -1,
            _ => 0,
        };
        let compare = |a: &Expr, b: &Expr| match (endless(a), endless(b)) {
            (0, 0) => order(&self.dual(a)?.v, &self.dual(b)?.v),
            (0, end) | (end, 0) => {
                let other = if endless(a) == 0 { a } else { b };
                real_part(&self.dual(other)?.v).ok_or(No::Here)?;
                Ok(if (end > 0) == (endless(a) == 0) {
                    Ordering::Less
                } else {
                    Ordering::Greater
                })
            }
            (a, b) => Ok(a.cmp(&b)),
        };
        Ok(match (e.class_name(), e.args()) {
            ("BooleanTrue", []) => true,
            ("BooleanFalse", []) => false,
            ("Not", [a]) => !self.holds(a)?,
            ("And", args) => {
                for a in args {
                    if !self.holds(a)? {
                        return Ok(false);
                    }
                }
                true
            }
            ("Or", args) => {
                for a in args {
                    if self.holds(a)? {
                        return Ok(true);
                    }
                }
                false
            }
            ("StrictLessThan", [a, b]) => compare(a, b)?.is_lt(),
            ("LessThan", [a, b]) => compare(a, b)?.is_le(),
            ("StrictGreaterThan", [a, b]) => compare(a, b)?.is_gt(),
            ("GreaterThan", [a, b]) => compare(a, b)?.is_ge(),
            (name @ ("Equality" | "Unequality"), [a, b]) => {
                let d = ctx::sub(&self.dual(a)?.v, &self.dual(b)?.v);
                let same = is_zero(&d) || size(&d).is_some_and(|n| n < -ctx::prec() / 2);
                same == (name == "Equality")
            }
            (name, _) => return Err(No::Never(name.to_string())),
        })
    }
}

fn both_zero(a: &Slope, b: &Slope) -> Slope {
    match (a, b) {
        (Slope::Zero, Slope::Zero) => Slope::Zero,
        _ => Slope::Unknown,
    }
}

/// The derivative of a function whose own is not known here.
fn step_slope(d: &Slope) -> Slope {
    both_zero(d, &Slope::Zero)
}

/// Series of special functions take too long for large arguments.
fn small(v: &Value) -> Got<()> {
    match size(v) {
        Some(n) if n < 12 => Ok(()),
        _ => Err(No::Here),
    }
}

fn finite(d: Dual) -> Got<Dual> {
    match ctx::isfinite(&d.v) {
        true => Ok(d),
        false => Err(No::Here),
    }
}
