//! The `_eval_rewrite_as_<target>` and `_eval_expand_trig` methods of
//! `trigonometric.py`, as registry entries.

use super::reciprocal::{self, rewrite_reciprocal};
use super::special::cos_rewrite_sqrt;
use super::*;
use crate::functions::piecewise::piecewise;
use crate::functions::special::bessel::{besselj, jn};
use crate::functions::{ExpandFn, RewriteFn, call_with};
use crate::rewrite::rewrite;

/// `x.rewrite(target, **hints)`.
fn rw(x: &Expr, target: &str, hints: &Hints) -> Expr {
    rewrite(x, &[], target, true, hints)
}

fn one() -> Expr {
    s::one()
}

fn i() -> Expr {
    s::imaginary_unit()
}

/// `besselj(p/2, x)`.
fn bessel_half(p: i64, x: &Expr) -> Expr {
    besselj(&Expr::rational(p, 2), x)
}

/// `Piecewise((value, Ne(x, 0)), (1, True))`.
fn unless_zero(value: Expr, x: &Expr) -> Expr {
    let ne = crate::relational::unequality(x, &s::zero());
    piecewise(vec![(value, ne), (one(), s::true_())])
}

/// `And(Eq(im(x), 0), Eq(Mod(x, period), 0))`.
fn real_multiple(x: &Expr, period: &Expr) -> Expr {
    let zero = s::zero();
    crate::logic::boolalg::and(vec![
        crate::relational::equality(&crate::functions::im(x), &zero),
        crate::relational::equality(&crate::functions::mod_(x, period), &zero),
    ])
}

fn half_pi() -> Expr {
    pi_times(1, 2)
}

/// `cls(x, evaluate=False)`.
fn unevaluated(cls: C, x: Expr) -> Expr {
    call_with(cls, vec![x], Some(false))
}

/// `cos(x - pi/2, evaluate=False)`: `sin(x)` in terms of `cos`.
fn shifted_cos(x: &Expr) -> Expr {
    unevaluated(C::Cos, x - half_pi())
}

/// `(exp(-arg*I), exp(arg*I))`, where a trigonometric or hyperbolic `arg`
/// is rewritten to `exp` first.
fn exponentials(arg: &Expr, hints: &Hints) -> (Expr, Expr) {
    let arg = if arg.is_a(Tag::TrigonometricFunction) || arg.is_a(Tag::HyperbolicFunction) {
        rw(&one_arg(arg.cls(), arg.arg(0)), "exp", hints)
    } else {
        arg.clone()
    };
    (exp(&(-&arg * i())), exp(&(&arg * i())))
}

/// `(x**-I, x**I)` for `arg = log(x)`.
fn powers_of_log(arg: &Expr) -> Option<(Expr, Expr)> {
    let x = arg.is_cls(C::Log).then(|| arg.arg(0))?;
    Some((x.pow(&-i()), x.pow(&i())))
}

/// `y` unless it still has a `cos`.
fn without_cos(y: Expr) -> Option<Expr> {
    (!y.has_cls(C::Cos)).then_some(y)
}

/// `sqrt(x**2)/x`.
fn sx2x(x: &Expr) -> Expr {
    sqrt(&sq(x)) / x
}

/// `x*sqrt(1/x**2)`.
fn x_root_inverse_square(x: &Expr) -> Expr {
    x * sqrt(&(one() / sq(x)))
}

/// `I*x + sqrt(1 - x**2)`.
fn log_argument(x: &Expr) -> Expr {
    i() * x + sqrt(&(one() - sq(x)))
}

/// `I/arg + sqrt(1 - 1/arg**2)`.
fn log_argument_of_inverse(arg: &Expr) -> Expr {
    i() / arg + sqrt(&(one() - one() / sq(arg)))
}

/// Rows `Class target => |self, arg, hints| result;`.
macro_rules! rewrites {
    ($($owner:literal $target:literal => |$e:pat_param, $x:ident, $h:pat_param| $body:expr;)*) => {
        &[$(($owner, $target, |$e: &Expr, args: &[Expr], $h: &Hints| -> Option<Expr> {
            let $x = &args[0];
            $body
        })),*]
    };
}

/// The ported rewrites: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = rewrites! {
    // to Bessel functions
    "sin" "besselj" => |_, x, _| Some(sqrt(&(s::pi() * x / 2)) * bessel_half(1, x));
    "cos" "besselj" => |_, x, _| {
        let v = sqrt(&(s::pi() * x / 2)) * bessel_half(-1, x);
        Some(unless_zero(v, x))
    };
    "tan" "besselj" => |_, x, _| Some(bessel_half(1, x) / bessel_half(-1, x));
    "cot" "besselj" => |_, x, _| Some(bessel_half(-1, x) / bessel_half(1, x));
    "sec" "besselj" => |_, x, _| {
        let v = one() / (sqrt(&(s::pi() * x)) / sqrt(&int(2)) * bessel_half(-1, x));
        Some(unless_zero(v, x))
    };
    "csc" "besselj" => |_, x, _| {
        Some(sqrt(&(int(2) / s::pi())) * (one() / (sqrt(x) * bessel_half(1, x))))
    };
    "sinc" "jn" => |_, x, _| Some(jn(&int(0), x));
    // sin
    "sin" "exp" => |_, x, _| {
        let (n, p) = exponentials(x, &Hints::default());
        Some((p - n) / (int(2) * i()))
    };
    "sin" "Pow" => |_, x, _| {
        let (n, p) = powers_of_log(x)?;
        Some(i() * n / 2 - i() * p / 2)
    };
    "sin" "cos" => |_, x, _| Some(shifted_cos(x));
    "sin" "tan" => |_, x, _| {
        let tan_half = tan(&(s::half() * x));
        Some(int(2) * &tan_half / (one() + sq(&tan_half)))
    };
    "sin" "sincos" => |_, x, _| Some(sin(x) * cos(x) / cos(x));
    "sin" "pow" => |e, _x, h| Some(rw(&rw(e, "cos", h), "pow", h));
    "sin" "sqrt" => |e, _x, h| Some(rw(&rw(e, "cos", h), "sqrt", h));
    "sin" "csc" => |_, x, _| Some(one() / csc(x));
    "sin" "sec" => |_, x, _| Some(one() / unevaluated(C::Sec, x - half_pi()));
    "sin" "sinc" => |_, x, _| Some(x * one_arg(C::Sinc, x));
    "sin" "cot" => |_, x, _| {
        let cot_half = cot(&(s::half() * x));
        Some(piecewise(vec![
            (s::zero(), real_multiple(x, &s::pi())),
            (int(2) * &cot_half / (one() + sq(&cot_half)), s::true_()),
        ]))
    };
    "sinc" "sin" => |_, x, _| Some(piecewise(vec![
        (sin(x) / x, crate::relational::unequality(x, &s::zero())),
        (one(), s::true_()),
    ]));
    // cos
    "cos" "cot" => |_, x, _| {
        let cot_half = sq(&cot(&(s::half() * x)));
        Some(piecewise(vec![
            (one(), real_multiple(x, &pi_times(2, 1))),
            ((&cot_half - 1) / (&cot_half + 1), s::true_()),
        ]))
    };
    "cos" "exp" => |_, x, h| {
        let (n, p) = exponentials(x, h);
        Some((p + n) / 2)
    };
    "cos" "Pow" => |_, x, _| {
        let (n, p) = powers_of_log(x)?;
        Some(p / 2 + n / 2)
    };
    "cos" "sin" => |_, x, _| Some(unevaluated(C::Sin, x + half_pi()));
    "cos" "tan" => |_, x, _| {
        let tan_half = sq(&tan(&(s::half() * x)));
        Some((one() - &tan_half) / (one() + &tan_half))
    };
    "cos" "sincos" => |_, x, _| Some(sin(x) * cos(x) / sin(x));
    "cos" "pow" => |_, x, h| cos_rewrite_sqrt(x, h);
    "cos" "sqrt" => |_, x, h| cos_rewrite_sqrt(x, h);
    "cos" "sec" => |_, x, _| Some(one() / sec(x));
    "cos" "csc" => |_, x, h| Some(one() / rw(&sec(x), "csc", h));
    // tan
    "tan" "Pow" => |_, x, _| {
        let (n, p) = powers_of_log(x)?;
        Some(i() * (&n - &p) / (&n + &p))
    };
    "tan" "exp" => |_, x, _| {
        let (n, p) = exponentials(x, &Hints::default());
        Some(i() * (&n - &p) / (&n + &p))
    };
    "tan" "sin" => |_, x, _| Some(int(2) * sq(&sin(x)) / sin(&(int(2) * x)));
    "tan" "cos" => |_, x, _| Some(shifted_cos(x) / cos(x));
    "tan" "sincos" => |_, x, _| Some(sin(x) / cos(x));
    "tan" "cot" => |_, x, _| Some(one() / cot(x));
    "tan" "sec" => |_, x, h| Some(rw(&sin(x), "sec", h) / rw(&cos(x), "sec", h));
    "tan" "csc" => |_, x, h| Some(rw(&sin(x), "csc", h) / rw(&cos(x), "csc", h));
    "tan" "pow" => |e, _x, h| without_cos(rw(&rw(e, "cos", h), "pow", h));
    "tan" "sqrt" => |e, _x, h| without_cos(rw(&rw(e, "cos", h), "sqrt", h));
    // cot
    "cot" "exp" => |_, x, h| {
        let (n, p) = exponentials(x, h);
        Some(i() * (&p + &n) / (&p - &n))
    };
    "cot" "Pow" => |_, x, _| {
        let (n, p) = powers_of_log(x)?;
        Some(-i() * (&n + &p) / (&n - &p))
    };
    "cot" "sin" => |_, x, _| Some(sin(&(int(2) * x)) / (int(2) * sq(&sin(x))));
    "cot" "cos" => |_, x, _| Some(cos(x) / shifted_cos(x));
    "cot" "sincos" => |_, x, _| Some(cos(x) / sin(x));
    "cot" "tan" => |_, x, _| Some(one() / tan(x));
    "cot" "sec" => |_, x, h| Some(rw(&cos(x), "sec", h) / rw(&sin(x), "sec", h));
    "cot" "csc" => |_, x, h| Some(rw(&cos(x), "csc", h) / rw(&sin(x), "csc", h));
    "cot" "pow" => |e, _x, h| without_cos(rw(&rw(e, "cos", h), "pow", h));
    "cot" "sqrt" => |e, _x, h| without_cos(rw(&rw(e, "cos", h), "sqrt", h));
    // sec and csc
    "ReciprocalTrigonometricFunction" "exp" => |e, x, _| rewrite_reciprocal(e, "exp", x);
    "ReciprocalTrigonometricFunction" "Pow" => |e, x, _| rewrite_reciprocal(e, "Pow", x);
    "ReciprocalTrigonometricFunction" "pow" => |e, x, _| rewrite_reciprocal(e, "pow", x);
    "ReciprocalTrigonometricFunction" "sqrt" => |e, x, _| rewrite_reciprocal(e, "sqrt", x);
    "sec" "cot" => |_, x, _| {
        let cot_half_sq = sq(&cot(&(x / 2)));
        Some((&cot_half_sq + 1) / (&cot_half_sq - 1))
    };
    "sec" "cos" => |_, x, _| Some(one() / cos(x));
    "sec" "sincos" => |_, x, _| Some(sin(x) / (cos(x) * sin(x)));
    "sec" "sin" => |_, x, h| Some(one() / rw(&cos(x), "sin", h));
    "sec" "tan" => |_, x, h| Some(one() / rw(&cos(x), "tan", h));
    "sec" "csc" => |_, x, _| Some(unevaluated(C::Csc, half_pi() - x));
    "csc" "sin" => |_, x, _| Some(one() / sin(x));
    "csc" "sincos" => |_, x, _| Some(cos(x) / (sin(x) * cos(x)));
    "csc" "cot" => |_, x, _| {
        let cot_half = cot(&(x / 2));
        Some((one() + sq(&cot_half)) / (int(2) * &cot_half))
    };
    "csc" "cos" => |_, x, h| Some(one() / rw(&sin(x), "cos", h));
    "csc" "sec" => |_, x, _| Some(unevaluated(C::Sec, half_pi() - x));
    "csc" "tan" => |_, x, h| Some(one() / rw(&sin(x), "tan", h));
    // asin
    "asin" "acos" => |_, x, _| Some(half_pi() - acos(x));
    "asin" "atan" => |_, x, _| {
        Some(int(2) * atan(&(x / (one() + sqrt(&(one() - sq(x)))))))
    };
    "asin" "log" => |_, x, _| Some(-i() * log(&log_argument(x)));
    "asin" "tractable" => |_, x, _| Some(-i() * log(&log_argument(x)));
    "asin" "acot" => |_, x, _| Some(int(2) * acot(&((one() + sqrt(&(one() - sq(x)))) / x)));
    "asin" "asec" => |_, x, _| Some(half_pi() - asec(&(one() / x)));
    "asin" "acsc" => |_, x, _| Some(acsc(&(one() / x)));
    // acos
    "acos" "log" => |_, x, _| Some(half_pi() + i() * log(&log_argument(x)));
    "acos" "tractable" => |_, x, _| Some(half_pi() + i() * log(&log_argument(x)));
    "acos" "asin" => |_, x, _| Some(half_pi() - asin(x));
    "acos" "atan" => |_, x, _| {
        let a = atan(&(sqrt(&(one() - sq(x))) / x));
        Some(a + half_pi() * (one() - x_root_inverse_square(x)))
    };
    "acos" "acot" => |_, x, _| {
        Some(half_pi() - int(2) * acot(&((one() + sqrt(&(one() - sq(x)))) / x)))
    };
    "acos" "asec" => |_, x, _| Some(asec(&(one() / x)));
    "acos" "acsc" => |_, x, _| Some(half_pi() - acsc(&(one() / x)));
    // atan
    "atan" "log" => |_, x, _| atan_log(x);
    "atan" "tractable" => |_, x, _| atan_log(x);
    "atan" "asin" => |_, x, _| {
        Some(sx2x(x) * (half_pi() - asin(&(one() / sqrt(&(one() + sq(x)))))))
    };
    "atan" "acos" => |_, x, _| Some(sx2x(x) * acos(&(one() / sqrt(&(one() + sq(x))))));
    "atan" "acot" => |_, x, _| Some(acot(&(one() / x)));
    "atan" "asec" => |_, x, _| Some(sx2x(x) * asec(&sqrt(&(one() + sq(x)))));
    "atan" "acsc" => |_, x, _| {
        Some(sx2x(x) * (half_pi() - acsc(&sqrt(&(one() + sq(x))))))
    };
    // acot
    "acot" "log" => |_, x, _| acot_log(x);
    "acot" "tractable" => |_, x, _| acot_log(x);
    "acot" "asin" => |_, x, _| {
        Some(x_root_inverse_square(x) * (half_pi() - asin(&acot_ratio(x))))
    };
    "acot" "acos" => |_, x, _| Some(x_root_inverse_square(x) * acos(&acot_ratio(x)));
    "acot" "atan" => |_, x, _| Some(atan(&(one() / x)));
    "acot" "asec" => |_, x, _| {
        Some(x_root_inverse_square(x) * asec(&sqrt(&((one() + sq(x)) / sq(x)))))
    };
    "acot" "acsc" => |_, x, _| {
        let v = acsc(&sqrt(&((one() + sq(x)) / sq(x))));
        Some(x_root_inverse_square(x) * (half_pi() - v))
    };
    // asec
    "asec" "log" => |_, x, _| Some(half_pi() + i() * log(&log_argument_of_inverse(x)));
    "asec" "tractable" => |_, x, _| Some(half_pi() + i() * log(&log_argument_of_inverse(x)));
    "asec" "asin" => |_, x, _| Some(half_pi() - asin(&(one() / x)));
    "asec" "acos" => |_, x, _| Some(acos(&(one() / x)));
    "asec" "atan" => |_, x, _| {
        let sx2x = sx2x(x);
        Some(half_pi() * (one() - &sx2x) + &sx2x * atan(&sqrt(&(sq(x) - 1))))
    };
    "asec" "acot" => |_, x, _| {
        let sx2x = sx2x(x);
        Some(half_pi() * (one() - &sx2x) + &sx2x * acot(&(one() / sqrt(&(sq(x) - 1)))))
    };
    "asec" "acsc" => |_, x, _| Some(half_pi() - acsc(x));
    // acsc
    "acsc" "log" => |_, x, _| Some(-i() * log(&log_argument_of_inverse(x)));
    "acsc" "tractable" => |_, x, _| Some(-i() * log(&log_argument_of_inverse(x)));
    "acsc" "asin" => |_, x, _| Some(asin(&(one() / x)));
    "acsc" "acos" => |_, x, _| Some(half_pi() - acos(&(one() / x)));
    "acsc" "atan" => |_, x, _| Some(sx2x(x) * (half_pi() - atan(&sqrt(&(sq(x) - 1)))));
    "acsc" "acot" => |_, x, _| {
        Some(sx2x(x) * (half_pi() - acot(&(one() / sqrt(&(sq(x) - 1))))))
    };
    "acsc" "asec" => |_, x, _| Some(half_pi() - asec(x));
};

/// `atan._eval_rewrite_as_log(x)`: `I/2*(log(1 - I*x) - log(1 + I*x))`.
fn atan_log(x: &Expr) -> Option<Expr> {
    let ix = i() * x;
    Some(i() / 2 * (log(&(one() - &ix)) - log(&(one() + &ix))))
}

/// `acot._eval_rewrite_as_log(x)`: `I/2*(log(1 - I/x) - log(1 + I/x))`.
fn acot_log(x: &Expr) -> Option<Expr> {
    let ix = i() / x;
    Some(i() / 2 * (log(&(one() - &ix)) - log(&(one() + &ix))))
}

/// `sqrt(-arg**2)/sqrt(-arg**2 - 1)`.
fn acot_ratio(x: &Expr) -> Expr {
    let m = -sq(x);
    sqrt(&m) / sqrt(&(&m - 1))
}

/// The ported `_eval_expand_trig` methods: (defining class, hint,
/// function).
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[
    ("sin", "trig", expand::sin_expand_trig),
    ("cos", "trig", expand::cos_expand_trig),
    ("tan", "trig", expand::tan_expand_trig),
    ("cot", "trig", expand::cot_expand_trig),
    (
        "ReciprocalTrigonometricFunction",
        "trig",
        reciprocal::expand_trig,
    ),
];
