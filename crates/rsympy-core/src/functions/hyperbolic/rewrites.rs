//! Every `_eval_rewrite_as_<target>` of the hyperbolic functions and their
//! inverses.

use super::{cosh, coth, half_i_pi, int, one_arg, reciprocal, sinh, sqrt, square, tanh};
use crate::expr::Expr;
use crate::functions::{Hints, RewriteFn, call_with, exp, log, sin};
use crate::generated::ClassId as C;
use crate::numbers::s;

/// A table of rewrites: `"class" => "target": |arg| expression`, the body
/// of `class._eval_rewrite_as_target(arg)`, then the targets
/// `ReciprocalHyperbolicFunction` passes on to `_reciprocal_of`.
macro_rules! rewrites {
    ($($cls:literal => $target:literal: |$x:ident| $body:expr;)*
     reciprocal: $($rtarget:literal)*) => {
        &[$(($cls, $target, {
            fn rewrite(_e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
                let $x = &args[0];
                Some($body)
            }
            rewrite as RewriteFn
        }),)* $(("ReciprocalHyperbolicFunction", $rtarget, {
            fn rewrite(e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
                reciprocal::rewrite(e, $rtarget, &args[0])
            }
            rewrite as RewriteFn
        })),*]
    };
}

/// `cls(x, evaluate=False)`.
fn raw(cls: C, x: Expr) -> Expr {
    call_with(cls, vec![x], Some(false))
}

fn i() -> Expr {
    s::imaginary_unit()
}

fn pi() -> Expr {
    s::pi()
}

/// `I*x`.
fn i_times(x: &Expr) -> Expr {
    i() * x
}

/// `1/x`.
fn inv(x: &Expr) -> Expr {
    int(1) / x
}

/// `S.Half*x`.
fn half(x: &Expr) -> Expr {
    s::half() * x
}

fn asinh(x: &Expr) -> Expr {
    one_arg(C::Asinh, x)
}

fn acosh(x: &Expr) -> Expr {
    one_arg(C::Acosh, x)
}

fn atanh(x: &Expr) -> Expr {
    one_arg(C::Atanh, x)
}

/// `(exp(x) - exp(-x))/2`.
fn sinh_exp(x: &Expr) -> Expr {
    (exp(x) - exp(&-x)) / 2
}

/// `(exp(x) + exp(-x))/2`.
fn cosh_exp(x: &Expr) -> Expr {
    (exp(x) + exp(&-x)) / 2
}

/// `(exp(x) - exp(-x))/(exp(x) + exp(-x))`.
fn tanh_exp(x: &Expr) -> Expr {
    let (neg_exp, pos_exp) = (exp(&-x), exp(x));
    (&pos_exp - &neg_exp) / (&pos_exp + &neg_exp)
}

/// `(exp(x) + exp(-x))/(exp(x) - exp(-x))`.
fn coth_exp(x: &Expr) -> Expr {
    let (neg_exp, pos_exp) = (exp(&-x), exp(x));
    (&pos_exp + &neg_exp) / (&pos_exp - &neg_exp)
}

fn asinh_log(x: &Expr) -> Expr {
    log(&(x + sqrt(&(square(x) + 1))))
}

fn acosh_log(x: &Expr) -> Expr {
    log(&(x + sqrt(&(x + 1)) * sqrt(&(x - 1))))
}

fn atanh_log(x: &Expr) -> Expr {
    (log(&(int(1) + x)) - log(&(int(1) - x))) / 2
}

fn acoth_log(x: &Expr) -> Expr {
    (log(&(int(1) + inv(x))) - log(&(int(1) - inv(x)))) / 2
}

fn asech_log(x: &Expr) -> Expr {
    log(&(inv(x) + sqrt(&(inv(x) - 1)) * sqrt(&(inv(x) + 1))))
}

fn acsch_log(x: &Expr) -> Expr {
    log(&(inv(x) + sqrt(&(inv(&square(x)) + 1))))
}

/// `sqrt(a)/sqrt(b)`.
fn sqrt_ratio(a: &Expr, b: &Expr) -> Expr {
    sqrt(a) / sqrt(b)
}

fn acosh_atanh(x: &Expr) -> Expr {
    let sxm1 = sqrt(&(x - 1));
    let s1mx = sqrt(&(int(1) - x));
    let sx2m1 = sqrt(&(square(x) - 1));
    pi() / 2 * &sxm1 / &s1mx * (int(1) - x * sqrt(&inv(&square(x))))
        + sxm1 * sqrt(&(x + 1)) / &sx2m1 * atanh(&(sx2m1 / x))
}

fn atanh_asinh(x: &Expr) -> Expr {
    let x2 = square(x);
    let f = sqrt(&inv(&(&x2 - 1)));
    pi() * x / (int(2) * sqrt(&-&x2)) - sqrt(&-x) * sqrt(&(int(1) - &x2)) / sqrt(x) * &f * asinh(&f)
}

fn acoth_asinh(x: &Expr) -> Expr {
    let xm1 = x - 1;
    pi() * i() / 2
        * (sqrt(&(&xm1 / x)) * sqrt(&(x / &xm1)) - sqrt(&(int(1) + inv(x))) * sqrt(&(x / (x + 1))))
        + x * sqrt(&inv(&square(x))) * asinh(&sqrt(&inv(&(square(x) - 1))))
}

fn asech_asinh(x: &Expr) -> Expr {
    let v = i() * raw(C::Asinh, i() / x) + half(&pi());
    sqrt_ratio(&(inv(x) - 1), &(int(1) - inv(x))) * v
}

fn asech_atanh(x: &Expr) -> Expr {
    let half_i = || i() / 2;
    i() * pi()
        * (int(1)
            - sqrt(x) * sqrt(&inv(x))
            - half_i() * sqrt(&-x) / sqrt(x)
            - half_i() * sqrt(&square(x)) / sqrt(&-square(x)))
        + sqrt(&inv(&(x + 1))) * sqrt(&(x + 1)) * atanh(&sqrt(&(int(1) - square(x))))
}

fn acsch_acosh(x: &Expr) -> Expr {
    let ix = i() / x;
    let v = sqrt_ratio(&(int(1) - &ix), &(&ix - 1)) * raw(C::Acosh, ix);
    i() * (v - half(&pi()))
}

fn acsch_atanh(x: &Expr) -> Expr {
    let arg2 = square(x);
    let arg2p1 = &arg2 + 1;
    let v = sqrt(&-square(&arg2p1)) / &arg2p1 * atanh(&sqrt(&arg2p1));
    sqrt(&-&arg2) / x * (half(&pi()) - v)
}

/// The ported `_eval_rewrite_as_<target>` methods: (defining class,
/// target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = rewrites! {
    "sinh" => "tractable": |x| sinh_exp(x);
    "sinh" => "exp": |x| sinh_exp(x);
    "sinh" => "sin": |x| -i() * sin(&i_times(x));
    "sinh" => "csc": |x| -i() / one_arg(C::Csc, &i_times(x));
    "sinh" => "cosh": |x| -i() * cosh(&(x + half_i_pi()));
    "sinh" => "tanh": |x| {
        let t = tanh(&half(x));
        int(2) * &t / (int(1) - square(&t))
    };
    "sinh" => "coth": |x| {
        let t = coth(&half(x));
        int(2) * &t / (square(&t) - 1)
    };
    "sinh" => "csch": |x| inv(&one_arg(C::Csch, x));

    "cosh" => "tractable": |x| cosh_exp(x);
    "cosh" => "exp": |x| cosh_exp(x);
    "cosh" => "cos": |x| raw(C::Cos, i_times(x));
    "cosh" => "sec": |x| inv(&raw(C::Sec, i_times(x)));
    "cosh" => "sinh": |x| -i() * raw(C::Sinh, x + half_i_pi());
    "cosh" => "tanh": |x| {
        let t = square(&tanh(&half(x)));
        (int(1) + &t) / (int(1) - &t)
    };
    "cosh" => "coth": |x| {
        let t = square(&coth(&half(x)));
        (&t + 1) / (&t - 1)
    };
    "cosh" => "sech": |x| inv(&one_arg(C::Sech, x));

    "tanh" => "tractable": |x| tanh_exp(x);
    "tanh" => "exp": |x| tanh_exp(x);
    "tanh" => "tan": |x| -i() * raw(C::Tan, i_times(x));
    "tanh" => "cot": |x| -i() / raw(C::Cot, i_times(x));
    "tanh" => "sinh": |x| i() * sinh(x) / raw(C::Sinh, half_i_pi() - x);
    "tanh" => "cosh": |x| i() * raw(C::Cosh, half_i_pi() - x) / cosh(x);
    "tanh" => "coth": |x| inv(&coth(x));

    "coth" => "tractable": |x| coth_exp(x);
    "coth" => "exp": |x| coth_exp(x);
    "coth" => "sinh": |x| -i() * raw(C::Sinh, half_i_pi() - x) / sinh(x);
    "coth" => "cosh": |x| -i() * cosh(x) / raw(C::Cosh, half_i_pi() - x);
    "coth" => "tanh": |x| inv(&tanh(x));

    "csch" => "sin": |x| i() / raw(C::Sin, i_times(x));
    "csch" => "csc": |x| i() * raw(C::Csc, i_times(x));
    "csch" => "cosh": |x| i() / raw(C::Cosh, x + i_times(&pi()) / 2);
    "csch" => "sinh": |x| inv(&sinh(x));

    "sech" => "cos": |x| inv(&raw(C::Cos, i_times(x)));
    "sech" => "sec": |x| raw(C::Sec, i_times(x));
    "sech" => "sinh": |x| i() / raw(C::Sinh, x + i_times(&pi()) / 2);
    "sech" => "cosh": |x| inv(&cosh(x));

    "asinh" => "log": |x| asinh_log(x);
    "asinh" => "tractable": |x| asinh_log(x);
    "asinh" => "atanh": |x| atanh(&(x / sqrt(&(int(1) + square(x)))));
    "asinh" => "acosh": |x| {
        let ix = i_times(x);
        i() * (sqrt_ratio(&(int(1) - &ix), &(&ix - 1)) * acosh(&ix) - pi() / 2)
    };
    "asinh" => "asin": |x| -i() * raw(C::Asin, i_times(x));
    "asinh" => "acos": |x| i() * raw(C::Acos, i_times(x)) - i_times(&pi()) / 2;

    "acosh" => "log": |x| acosh_log(x);
    "acosh" => "tractable": |x| acosh_log(x);
    "acosh" => "acos": |x| {
        sqrt_ratio(&(x - 1), &(int(1) - x)) * one_arg(C::Acos, x)
    };
    "acosh" => "asin": |x| {
        sqrt_ratio(&(x - 1), &(int(1) - x)) * (pi() / 2 - one_arg(C::Asin, x))
    };
    "acosh" => "asinh": |x| {
        sqrt_ratio(&(x - 1), &(int(1) - x)) * (pi() / 2 + i() * raw(C::Asinh, i_times(x)))
    };
    "acosh" => "atanh": |x| acosh_atanh(x);

    "atanh" => "log": |x| atanh_log(x);
    "atanh" => "tractable": |x| atanh_log(x);
    "atanh" => "asinh": |x| atanh_asinh(x);

    "acoth" => "log": |x| acoth_log(x);
    "acoth" => "tractable": |x| acoth_log(x);
    "acoth" => "atanh": |x| atanh(&inv(x));
    "acoth" => "asinh": |x| acoth_asinh(x);

    "asech" => "log": |x| asech_log(x);
    "asech" => "tractable": |x| asech_log(x);
    "asech" => "acosh": |x| acosh(&inv(x));
    "asech" => "asinh": |x| asech_asinh(x);
    "asech" => "atanh": |x| asech_atanh(x);
    "asech" => "acsch": |x| {
        let v = pi() / 2 - i() * raw(C::Acsch, i_times(x));
        sqrt_ratio(&(inv(x) - 1), &(int(1) - inv(x))) * v
    };

    "acsch" => "log": |x| acsch_log(x);
    "acsch" => "tractable": |x| acsch_log(x);
    "acsch" => "asinh": |x| asinh(&inv(x));
    "acsch" => "acosh": |x| acsch_acosh(x);
    "acsch" => "atanh": |x| acsch_atanh(x);

    reciprocal: "exp" "tractable" "tanh" "coth"
};
