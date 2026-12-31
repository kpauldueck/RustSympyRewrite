//! `sympy.simplify.simplify.nsimplify`: a simple representation for a
//! number, or the Floats of an expression replaced by Rationals
//! ([`real_to_rational`]).

use rsympy_mpf::ctx::{self as mp, Num, Value};
use rsympy_mpf::identification::{IdentifyOptions, identify, pslq};
use rsympy_num::{InOrder, Int, PyDict};

use crate::basic::{Pattern, SubsArgs, atoms, subs};
use crate::error::{ErrorKind, catch, not_ported, raise, raise_ctx, reraise};
use crate::evalf::{Chop, EvalfOptions, Mpm, evalf, evalf_with, to_mpmath};
use crate::expr::Expr;
use crate::exprtools::{py_ge, py_lt};
use crate::generated::ClassId as C;
use crate::numbers::{decimal_rational_prec, float_from_f64, float_to_rational, s};
use crate::ops;

/// The `tolerance` argument.
#[derive(Clone, Debug)]
pub enum Tolerance {
    Float(f64),
    /// A Python int (as an Integer) or a SymPy number.
    Number(Expr),
}

impl Tolerance {
    /// What SymPy makes of it as an operand.
    fn to_expr(&self) -> Expr {
        match self {
            Tolerance::Float(x) => float_from_f64(*x),
            Tolerance::Number(e) => e.clone(),
        }
    }

    /// `1/tolerance`.
    fn inverse(&self) -> Expr {
        let zero = match self {
            Tolerance::Float(x) => *x == 0.0,
            // (a Python int; 1/S.Zero is zoo)
            Tolerance::Number(e) => e.is_cls(C::Zero),
        };
        if zero {
            raise(ErrorKind::ZeroDivisionError, "division by zero");
        }
        match self {
            Tolerance::Float(x) => float_from_f64(1.0 / x),
            Tolerance::Number(e) => ops::div(&s::one(), e),
        }
    }

    /// As `mpmath.identify` takes it; `None` for 0.
    fn to_mpmath(&self) -> Option<Num> {
        match self {
            Tolerance::Float(0.0) => None,
            Tolerance::Float(x) => Some(Num::Float(*x)),
            Tolerance::Number(e) if !e.truthy() => None,
            Tolerance::Number(e) => Some(match (e.as_int(), e.as_float()) {
                (Some(i), _) => Num::Int(i.clone()),
                (_, Some((m, _))) => Num::Val(Value::Mpf(m.clone())),
                _ => not_ported("nsimplify with a tolerance of this type"),
            }),
        }
    }
}

/// The `rational_conversion` argument.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RationalConversion {
    /// The decimal digits of a Float.
    #[default]
    Base10,
    /// Its exact binary value.
    Exact,
}

/// The keyword arguments of [`nsimplify`], with their defaults.
#[derive(Clone, Debug, Default)]
pub struct NsimplifyOptions {
    pub constants: Vec<Expr>,
    pub tolerance: Option<Tolerance>,
    pub full: bool,
    pub rational: Option<bool>,
    pub rational_conversion: RationalConversion,
}

/// `f.limit_denominator(max_denominator)`, as `Fraction` does it.
pub fn limit_denominator(f: &Expr, max_denominator: &Int) -> Expr {
    if *max_denominator < 1 {
        raise(
            ErrorKind::ValueError,
            "max_denominator should be at least 1",
        );
    }
    let (p, q) = (f.p(), f.q());
    if q <= *max_denominator {
        return f.clone();
    }
    let (mut p0, mut q0, mut p1, mut q1) = (Int::ZERO, Int::ONE, Int::ONE, Int::ZERO);
    let (mut n, mut d) = (p.clone(), q.clone());
    loop {
        let (a, rest) = n.div_mod(&d).expect("the denominator is larger");
        let q2 = &q0 + &(&a * &q1);
        if q2 > *max_denominator {
            break;
        }
        (p0, p1) = (p1.clone(), &p0 + &(&a * &p1));
        (q0, q1) = (q1, q2);
        (n, d) = (d, rest);
    }
    let k = (max_denominator - &q0).floor_div(&q1).expect("not zero");
    // Determine which of the candidates (p0+k*p1)/(q0+k*q1) and p1/q1 is
    // closer to self.
    if (Int::from(2) * &d) * (&q0 + &(&k * &q1)) <= q {
        Expr::rational(p1, q1)
    } else {
        Expr::rational(&p0 + &(&k * &p1), &q0 + &(&k * &q1))
    }
}

/// `nsimplify(expr, constants, tolerance, full, rational,
/// rational_conversion)`.
pub fn nsimplify(expr: &Expr, options: &NsimplifyOptions) -> Expr {
    // sympify(as_int(expr))
    if expr.is_Integer() {
        return expr.clone();
    }
    if expr.is_cls(C::Infinity) || expr.is_cls(C::NegativeInfinity) {
        return expr.clone();
    }
    // (`xreplace` with the infinities puts what contains one together again,
    // which evaluates it)
    let infinities: PyDict<Expr, Expr> = [s::infinity(), s::negative_infinity()]
        .into_iter()
        .map(|e| (e.clone(), e))
        .collect();
    let expr = &expr.xreplace(&infinities);
    if options.rational == Some(true) || !expr.free_symbols().is_empty() {
        return real_to_rational(
            expr,
            options.tolerance.as_ref(),
            options.rational_conversion,
        );
    }

    // SymPy's default tolerance for Rationals is 15; other numbers may have
    // lower tolerances set, so use them to pick the largest tolerance if
    // None was given
    let tolerance = options.tolerance.clone().unwrap_or_else(|| {
        let floats = atoms(expr, &[Pattern::Class(C::Float)]);
        let dps = floats
            .iter()
            .map(|f| rsympy_mpf::prec_to_dps(f.as_float().expect("a Float").1))
            .chain([15])
            .min()
            .expect("not empty");
        // 10**-dps, as Python's int power gives it
        Tolerance::Float(10f64.powf(-(dps as f64)))
    });
    let prec = 30;
    let bprec = (prec as f64 * 3.33) as i64;

    let mut constants: Vec<(String, Value)> = Vec::new();
    for constant in &options.constants {
        let v = evalf(constant, prec);
        if !v.is_Float() {
            raise(ErrorKind::ValueError, "constants must be real-valued");
        }
        let v = mpmath_value(&v, bprec);
        let name = constant.to_string();
        match constants.iter_mut().find(|(k, _)| *k == name) {
            Some(known) => known.1 = v,
            None => constants.push((name, v)),
        }
    }

    // identify takes them from a dict in this order
    constants.in_order_by(|a, b| a.0.cmp(&b.0));

    let chop = EvalfOptions {
        chop: Chop::Yes,
        ..EvalfOptions::default()
    };
    let exprval = evalf_with(expr, prec, &chop);
    let (mut re, mut im) = exprval.as_real_imag();

    // safety check to make sure that this evaluated to a number
    if !(re.is_Number() && im.is_Number()) {
        return expr.clone();
    }

    let real = Real {
        bprec,
        prec,
        tolerance: tolerance.to_mpmath(),
        full: options.full,
        constants,
    };
    let parts = catch(|| {
        [&re, &im].map(|x| {
            if x.truthy() {
                real.nsimplify(x)
            } else {
                x.clone()
            }
        })
    });
    match parts {
        Ok([r, i]) => (re, im) = (r, i),
        Err(e) if e.kind.is_subclass_of(ErrorKind::ValueError) => {
            if options.rational.is_none() {
                return real_to_rational(expr, None, options.rational_conversion);
            }
            return expr.clone();
        }
        Err(e) => reraise(e),
    }

    let rv = ops::add(&re, &ops::mul(&im, &s::imaginary_unit()));
    // if there was a change or rational is explicitly not wanted return the
    // value, else return the Rational representation
    if rv != *expr || options.rational == Some(false) {
        return rv;
    }
    real_to_rational(expr, None, options.rational_conversion)
}

/// `x._to_mpmath(prec)` as an mpmath number.
pub(crate) fn mpmath_value(x: &Expr, prec: i64) -> Value {
    match to_mpmath(x, prec, true) {
        Mpm::Int(i) => mp::convert_int(&i),
        Mpm::Mpf(m) => Value::Mpf(m),
        Mpm::Mpc(re, im) => Value::Mpc((re, im)),
    }
}

/// What `nsimplify_real` in `nsimplify` closes over.
struct Real {
    bprec: i64,
    prec: i64,
    tolerance: Option<Num>,
    full: bool,
    constants: Vec<(String, Value)>,
}

impl Real {
    /// `nsimplify_real(x)`.
    fn nsimplify(&self, x: &Expr) -> Expr {
        let xv = mpmath_value(x, self.bprec);
        // We'll be happy with low precision if a simple fraction
        if self.tolerance.is_none() && !self.full {
            let pair = [xv.clone(), mp::one()];
            let rat = mp::workdps(15, || pslq(&pair, None, 1000, 100));
            if let Some(rat) = rat.unwrap_or_else(|e| raise_ctx(e)) {
                if rat[0].is_zero() {
                    not_ported("nsimplify: a Rational with the denominator 0");
                }
                return Expr::rational(-&rat[1], rat[0].clone());
            }
        }
        mp::workdps(self.prec, || {
            let options = IdentifyOptions {
                constants: self.constants.clone(),
                tol: self.tolerance.clone(),
                full: self.full,
                ..IdentifyOptions::default()
            };
            let found = identify(&xv, &options).unwrap_or_else(|e| raise_ctx(e));
            let Some(newexpr) = found.first().filter(|f| !f.is_empty()) else {
                raise(ErrorKind::ValueError, "no formula found");
            };
            let expr = crate::sympify::sympify_str(newexpr, crate::ctx::evaluate());
            // don't let x become 0
            if !expr.truthy() {
                raise(ErrorKind::ValueError, "the formula is 0");
            }
            if expr.is_finite() == Some(false) && !mp::isinf(&xv) {
                raise(ErrorKind::ValueError, "the formula is not finite");
            }
            expr
        })
    }
}

/// `_real_to_rational(expr, tolerance, rational_conversion)`: replaces all
/// reals in `expr` with rationals.
pub fn real_to_rational(
    expr: &Expr,
    tolerance: Option<&Tolerance>,
    rational_conversion: RationalConversion,
) -> Expr {
    let one = s::one();
    let mut reduce_num = None;
    let mut above = None;
    if let Some(t) = tolerance {
        let value = t.to_expr();
        if py_lt(&value, &one) {
            let n = crate::functions::call(C::Ceiling, vec![t.inverse()]);
            let Some(n) = n.as_int() else {
                raise(ErrorKind::TypeError, "the tolerance is no number");
            };
            reduce_num = Some(n.clone());
        } else if py_ge(&value, &one) {
            above = Some(value);
        }
    }
    let mut reps = Vec::new();
    for fl in atoms(expr, &[Pattern::Class(C::Float)]) {
        let r = if let Some(n) = &reduce_num {
            limit_denominator(&float_to_rational(&fl), n)
        } else if let Some(t) = &above {
            let n = crate::rounding::round(&ops::div(&fl, t), None);
            let r = ops::mul(t, &n);
            let r = if r.is_Float() {
                float_to_rational(&r)
            } else {
                r
            };
            let max = crate::rounding::expr_int(t);
            limit_denominator(&r, &max)
        } else if rational_conversion == RationalConversion::Exact {
            float_to_rational(&fl)
        } else {
            float_base10(&fl)
        };
        reps.push((fl, r));
    }
    subs(expr, SubsArgs::Unordered(reps), true)
}

/// The Rational that has a Float's decimal digits.
fn float_base10(fl: &Expr) -> Expr {
    let options = NsimplifyOptions {
        rational: Some(false),
        ..NsimplifyOptions::default()
    };
    let r = nsimplify(fl, &options);
    // e.g. log(3).n() -> log(3) instead of a Rational
    if fl.truthy() && !r.truthy() {
        return float_to_rational(fl);
    }
    if r.is_Rational() {
        return r;
    }
    if !fl.truthy() {
        return s::zero();
    }
    let negative = fl.is_extended_negative() == Some(true);
    let fl = if negative { ops::neg(fl) } else { fl.clone() };
    let log = |x: &Value| mp::log(x, None).unwrap_or_else(|e| raise_ctx(e));
    let (m, _) = fl.as_float().expect("a Float");
    let ten = mp::convert_int(&Int::from(10));
    let digits = mp::div(&log(&Value::Mpf(m.clone())), &log(&ten));
    let digits = digits.unwrap_or_else(|e| raise_ctx(e)).real();
    let digits = rsympy_mpf::to_int(&digits, None).unwrap_or_else(|e| crate::error::raise_mpf(e));
    let d = ops::pow(&Expr::integer(10), &Expr::integer(digits));
    // (a number from 1 to 10, or close to it)
    let r = decimal_rational_prec(&ops::div(&fl, &d).to_string());
    let (r, _) = r.expect("no large exponent");
    ops::mul(&if negative { ops::neg(&r) } else { r }, &d)
}
