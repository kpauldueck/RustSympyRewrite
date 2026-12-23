//! The series methods of the trigonometric functions and their inverses:
//! `taylor_term`, `_eval_nseries`, `_eval_as_leading_term` and
//! `_eval_aseries`.

use rsympy_num::Int;

use super::{pi_times, sq};
use crate::functions::combnumbers::bernoulli;
use crate::functions::factorials::{math_factorial, rf};
use crate::functions::{call, cos, im, log, re, sin};
use crate::series::hooks::prelude::*;
use crate::series::hooks::{
    Cut, RootPoint, im_side, leading_by_log, leading_on_branch, nseries_at_root_point,
    nseries_by_log, nseries_on_branch, re_side, two_sided, value_at_zero,
};

/// `factorial(n)`.
fn factorial(n: i64) -> Expr {
    Expr::integer(math_factorial(&Int::from(n)))
}

/// `(-1)**k`.
fn alternating(k: i64) -> Expr {
    int(if k % 2 == 0 { 1 } else { -1 })
}

/// `2**k`.
fn power_of_2(k: i64) -> Expr {
    ops::pow(&int(2), &int(k))
}

/// `cls.taylor_term(n, x, *previous)` for the class `cls` of this module.
pub(super) fn taylor_term(cls: C, n: i64, x: &Expr, previous: &[Expr]) -> Expr {
    let power = || ops::pow(x, &int(n));
    // previous_terms[-2], when there are at least `least` terms
    let before =
        |least: usize| (previous.len() >= least).then(|| previous[previous.len() - 2].clone());
    let odd = n % 2 != 0;
    let i = s::imaginary_unit;

    // the term of order 0, and the parity of the other nonzero terms
    let odd_terms = !matches!(cls, C::Cos | C::Sec | C::Asec | C::Acsc);
    if n == 0 {
        match cls {
            C::Cot | C::Csc => return s::one() / x,
            C::Acos | C::Acot => return pi_times(1, 2),
            C::Asec => return i() * log(&(int(2) / x)),
            C::Acsc => return pi_times(1, 2) - i() * log(&int(2)) + i() * log(x),
            _ => {}
        }
    }
    if n < 0 || odd != odd_terms {
        return s::zero();
    }
    match cls {
        C::Sin | C::Cos => match before(3) {
            Some(p) => -p * sq(x) / int(n * (n - 1)),
            None => alternating(n / 2) * power() / factorial(n),
        },
        C::Tan => {
            let b = power_of_2(n + 1);
            alternating((n - 1) / 2) * &b * (&b - 1) * bernoulli(&int(n + 1), None)
                / factorial(n + 1)
                * power()
        }
        C::Cot => {
            alternating((n + 1) / 2) * power_of_2(n + 1) * bernoulli(&int(n + 1), None)
                / factorial(n + 1)
                * power()
        }
        C::Sec => alternating(n / 2) * call(C::Euler, vec![int(n)]) / factorial(n) * power(),
        C::Csc => {
            let k = n / 2 + 1;
            alternating(k - 1)
                * 2
                * (power_of_2(2 * k - 1) - 1)
                * bernoulli(&int(2 * k), None)
                * power()
                / factorial(2 * k)
        }
        C::Asin | C::Acos => {
            if n > 2
                && let Some(p) = before(2)
            {
                return p * int((n - 2) * (n - 2)) / int(n * (n - 1)) * sq(x);
            }
            let k = (n - 1) / 2;
            let r = rf(&s::half(), &int(k));
            let r = if cls == C::Acos { -r } else { r };
            r / factorial(k) * power() / n
        }
        C::Atan => alternating((n - 1) / 2) * power() / n,
        C::Acot => alternating((n + 1) / 2) * power() / n,
        C::Asec | C::Acsc => {
            let k = n / 2;
            if n > 2
                && let Some(p) = before(3)
            {
                return p * int((n - 1) * (n - 2)) * sq(x) / int(4 * k * k);
            }
            let r = rf(&s::half(), &int(k)) * n;
            // factorial(k) * n // 2 * n // 2
            let half_n_times = |f: Int| {
                (&f * &Int::from(n))
                    .floor_div(&Int::from(2))
                    .expect("2 is not 0")
            };
            let f = half_n_times(half_n_times(math_factorial(&Int::from(k))));
            let unit = if cls == C::Asec { -i() } else { i() };
            unit * r / Expr::integer(f) * power() / 4
        }
        _ => unreachable!("no taylor_term in this class"),
    }
}

// ---------------------------------------------------------------------------
// trigonometric functions

/// `_eval_as_leading_term` of `sin`, `cos`, `tan`, `cot`, `sec` and `csc`.
pub(super) fn leading_term(e: &Expr, x: &Expr, _logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let cls = e.cls();
    let arg = e.arg(0);
    let pi = s::pi();
    let half_pi = pi_times(1, 2);
    let mut x0 = value_at_zero(arg, x);
    // the zero or pole of the function in units of pi (of pi/2 for tan and
    // cot)
    let n = match cls {
        C::Cos | C::Sec => (&x0 + &half_pi) / &pi,
        C::Tan | C::Cot => int(2) * &x0 / &pi,
        _ => &x0 / &pi,
    };
    if yes(n.is_integer()) {
        let sign = || ops::pow(&s::negative_one(), &n);
        let lt = |rest: Expr| leading(&rest, x);
        return match cls {
            C::Sin => sign() * lt(arg - &n * &pi),
            C::Csc => sign() / lt(arg - &n * &pi),
            C::Cos => sign() * lt(arg - &n * &pi + &half_pi),
            C::Sec => sign() / lt(arg - &n * &pi + &half_pi),
            _ => {
                let lt = lt(arg - &n * &pi / 2);
                match (cls == C::Tan, yes(n.is_even())) {
                    (true, true) => lt,
                    (true, false) => int(-1) / lt,
                    (false, true) => s::one() / lt,
                    (false, false) => -lt,
                }
            }
        };
    }
    if is(&x0, C::ComplexInfinity) {
        x0 = limit_from(arg, x, cdir);
    }
    if is_any(&x0, &[C::Infinity, C::NegativeInfinity]) {
        return if matches!(cls, C::Sin | C::Cos) {
            crate::accumbounds::unit()
        } else {
            crate::accumbounds::whole()
        };
    }
    if yes(x0.is_finite()) {
        func(e, &x0)
    } else {
        e.clone()
    }
}

/// `_eval_nseries` of `sin` and `cos`.
fn sin_cos_nseries(e: &Expr, x: &Expr, n: i64, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let mut arg = e.arg(0).clone();
    if let Some(logx) = logx {
        arg = arg.subs(&log(x), logx);
    }
    let arg0 = at_zero(&arg, x);
    if arg0.has_cls(C::NaN) || arg0.has_cls(C::ComplexInfinity) {
        cannot_expand(e);
    }
    function_eval_nseries(e, x, n, logx, cdir)
}

/// `i and i.is_Integer`.
fn nonzero_integer(i: &Expr) -> bool {
    i.truthy() && i.is_Integer()
}

/// `_eval_nseries` of the trigonometric functions.
pub(super) fn nseries(e: &Expr, x: &Expr, n: i64, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let arg = e.arg(0);
    match e.cls() {
        C::Sin | C::Cos => sin_cos_nseries(e, x, n, logx, cdir),
        C::Tan => {
            if nonzero_integer(&(limit_at_zero(arg, x) * 2 / s::pi())) {
                return plain_nseries(&e.rewrite("cos"), x, n, logx);
            }
            function_eval_nseries(e, x, n, logx, &s::zero())
        }
        C::Cot => {
            let other = if nonzero_integer(&(limit_at_zero(arg, x) / s::pi())) {
                "cos"
            } else {
                "tan"
            };
            plain_nseries(&e.rewrite(other), x, n, logx)
        }
        C::Sec => plain_nseries(&(s::one() / cos(arg)), x, n, logx),
        C::Csc => plain_nseries(&(s::one() / sin(arg)), x, n, logx),
        // (the variable is replaced by the argument, as in SymPy)
        C::Sinc => plain_nseries(&(sin(arg) / arg), arg, n, logx),
        _ => unreachable!("not a trigonometric function"),
    }
}

// ---------------------------------------------------------------------------
// inverse functions

/// What the inverse functions do on their branch cuts.
fn cut(e: &Expr, x0: &Expr, dir: &dyn Fn() -> Expr) -> Cut {
    let one = s::one();
    let positive = || yes(x0.is_positive());
    let negative = || yes(x0.is_negative());
    match e.cls() {
        // (-oo, -1) U (1, oo)
        C::Asin if yes((&one - sq(x0)).is_negative()) => two_sided(
            im_side(&dir()),
            (negative(), |v| -s::pi() - v),
            (positive(), |v| s::pi() - v),
        ),
        C::Acos if yes((&one - sq(x0)).is_negative()) => two_sided(
            im_side(&dir()),
            (negative(), |v| int(2) * s::pi() - v),
            (positive(), |v| -v),
        ),
        // (-I*oo, -I) U (I, I*oo)
        C::Atan if yes((&one + sq(x0)).is_negative()) => {
            let side = re_side(&dir());
            let im0 = im(x0);
            two_sided(
                side,
                (yes(im0.is_positive()), |v| v - s::pi()),
                (yes(im0.is_negative()), |v| v + s::pi()),
            )
        }
        // [-I, I]
        C::Acot if yes(x0.is_imaginary()) && yes((&one + sq(x0)).is_positive()) => {
            let side = re_side(&dir());
            let im0 = im(x0);
            two_sided(
                side,
                (yes(im0.is_negative()), |v| v - s::pi()),
                (yes(im0.is_positive()), |v| v + s::pi()),
            )
        }
        // (-1, 1)
        C::Asec if yes(x0.is_real()) && yes((&one - sq(x0)).is_positive()) => two_sided(
            im_side(&dir()),
            (positive(), |v| -v),
            (negative(), |v| int(2) * s::pi() - v),
        ),
        C::Acsc if yes(x0.is_real()) && yes((&one - sq(x0)).is_positive()) => two_sided(
            im_side(&dir()),
            (positive(), |v| s::pi() - v),
            (negative(), |v| -s::pi() - v),
        ),
        _ => Cut::Same,
    }
}

/// `_eval_as_leading_term` of the inverse functions.
pub(super) fn inverse_leading_term(
    e: &Expr,
    x: &Expr,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    let cls = e.cls();
    let arg = e.arg(0);
    let x0 = value_at_zero(arg, x);
    if is(&x0, C::NaN) {
        return func(e, &leading(arg, x));
    }
    if matches!(cls, C::Asin | C::Atan) && yes(x0.is_zero()) {
        return leading(arg, x);
    }
    let reciprocal = || leading(&(s::one() / arg), x);
    if cls == C::Acot && is(&x0, C::ComplexInfinity) {
        return reciprocal();
    }

    // Handling branch points
    let i = s::imaginary_unit();
    let by_log = || leading_by_log(e, x, logx, cdir);
    let one = s::one();
    match cls {
        C::Acos | C::Asec if x0 == one => {
            let distance = if cls == C::Acos { one - arg } else { arg - one };
            return sqrt(&int(2)) * sqrt(&leading(&distance, x));
        }
        C::Acos if is_any(&x0, &[C::NegativeOne, C::ComplexInfinity]) => return by_log(),
        C::Asec if is_any(&x0, &[C::NegativeOne, C::Zero]) => return by_log(),
        _ => {}
    }
    let is_branch_point = match cls {
        C::Asin => is_any(&x0, &[C::NegativeOne, C::One, C::ComplexInfinity]),
        C::Atan => x0 == -&i || is_any(&x0, &[C::ImaginaryUnit, C::ComplexInfinity]),
        C::Acot => x0 == -&i || is_any(&x0, &[C::ImaginaryUnit, C::Zero]),
        C::Acsc => is_any(&x0, &[C::NegativeOne, C::One, C::Zero]),
        _ => false,
    };
    if is_branch_point {
        return default_expand(&by_log());
    }
    if cls == C::Acsc && is(&x0, C::ComplexInfinity) {
        return reciprocal();
    }

    // Handling points lying on branch cuts
    leading_on_branch(e, (x, logx, cdir), &x0, cut, default_expand)
}

/// The branch points `1` and `-1` of `asin`, `acos`, `asec` and `acsc`.
fn root_point(e: &Expr, arg0: &Expr) -> Option<RootPoint> {
    let one = s::one();
    let arg = e.arg(0);
    let at_one = is(arg0, C::One);
    if !at_one && !is(arg0, C::NegativeOne) {
        return None;
    }
    Some(match (e.cls(), at_one) {
        (cls @ (C::Asin | C::Acos), true) => RootPoint {
            near: |t| s::one() - sq(t),
            distance: one - arg,
            value: Some(if cls == C::Asin {
                pi_times(1, 2)
            } else {
                s::zero()
            }),
        },
        (cls @ (C::Asin | C::Acos), false) => RootPoint {
            near: |t| s::negative_one() + sq(t),
            distance: one + arg,
            value: Some(if cls == C::Asin {
                pi_times(-1, 2)
            } else {
                s::pi()
            }),
        },
        (C::Asec | C::Acsc, true) => RootPoint {
            near: |t| s::one() + sq(t),
            distance: s::negative_one() + arg,
            value: None,
        },
        (C::Asec | C::Acsc, false) => RootPoint {
            near: |t| s::negative_one() - sq(t),
            distance: s::negative_one() - arg,
            value: None,
        },
        _ => return None,
    })
}

/// `_eval_nseries` of the inverse functions.
pub(super) fn inverse_nseries(
    e: &Expr,
    x: &Expr,
    n: i64,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    let cls = e.cls();
    let arg = e.arg(0);
    let arg0 = at_zero(arg, x);
    // Handling branch points
    if let Some(point) = root_point(e, &arg0) {
        return nseries_at_root_point(e, x, n, logx, point);
    }
    if !matches!(cls, C::Atan | C::Acot) {
        return nseries_on_branch(e, (x, n, logx, cdir), &arg0, cut);
    }

    let i = s::imaginary_unit();
    if arg0 == i || arg0 == -i {
        return nseries_by_log(e, x, n, logx, cdir);
    }
    let res = function_eval_nseries(e, x, n, logx, &s::zero());
    let at_infinity = is(&arg0, C::ComplexInfinity);
    if cls == C::Acot && at_infinity {
        return res;
    }
    let ndir = dir_or_right(arg, x, cdir);
    let zero = s::zero();
    if cls == C::Atan && at_infinity {
        return if ops::gt(&re(&ndir), &zero).truthy() {
            res - s::pi()
        } else {
            res
        };
    }
    if cls == C::Acot && yes(arg0.is_zero()) {
        return if ops::lt(&re(&ndir), &zero).truthy() {
            res - s::pi()
        } else {
            res
        };
    }
    match cut(e, &arg0, &|| ndir.clone()) {
        Cut::Same => res,
        Cut::Other(f) => f(&res),
        Cut::Along => nseries_by_log(e, x, n, logx, cdir),
    }
}

/// `_eval_aseries` of `atan` and `acot`.
pub(super) fn inverse_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    logx: Option<&Expr>,
) -> Expr {
    let at_infinity = is_any(&args0[0], &[C::Infinity, C::NegativeInfinity]);
    let atan = call(C::Atan, vec![s::one() / e.arg(0)]);
    match e.cls() {
        C::Atan if at_infinity => plain_nseries(&(pi_times(1, 2) - atan), x, n, logx),
        C::Acot if at_infinity => plain_nseries(&atan, x, n, logx),
        _ => crate::series::protocol::function_eval_aseries(e, args0),
    }
}
