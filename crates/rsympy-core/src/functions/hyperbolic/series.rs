//! The series methods of the hyperbolic functions and their inverses:
//! `taylor_term`, `_eval_nseries` and `_eval_as_leading_term`.

use rsympy_num::Int;

use super::{cosh, half_i_pi, i_pi, sinh, square};
use crate::functions::combnumbers::bernoulli;
use crate::functions::{call, im, log};
use crate::order::contains;
use crate::series::outside::limit;
use crate::series::hooks::prelude::*;
use crate::series::hooks::{
    Cut, RootPoint, im_side, leading_by_log, leading_on_branch, nseries_at_root_point,
    nseries_by_log, nseries_on_branch, re_side, two_sided, value_at_zero,
};

/// `factorial(n)`.
fn factorial(n: i64) -> Int {
    (1..=n).fold(Int::ONE, |f, k| &f * &Int::from(k))
}

/// `RisingFactorial(S.Half, k)`.
fn rising_half(k: i64) -> Expr {
    (0..k).fold(s::one(), |r, j| r * Expr::rational(2 * j + 1, 2))
}

/// `cls.taylor_term(n, x, *previous)` for the class `cls` of this module.
pub fn taylor_term(cls: C, n: i64, x: &Expr, previous: &[Expr]) -> Expr {
    let power = || ops::pow(x, &int(n));
    let x2 = || ops::pow(x, &int(2));
    // previous_terms[-2], when there are at least `least` terms
    let before =
        |least: usize| (previous.len() >= least).then(|| previous[previous.len() - 2].clone());
    let odd = n % 2 != 0;

    // the term of order 0, and the parity of the other nonzero terms
    let (zeroth, odd_terms) = match cls {
        C::Sinh | C::Tanh | C::Asinh | C::Atanh => (None, true),
        C::Cosh | C::Sech => (None, false),
        C::Coth | C::Csch => (Some(int(1) / x), true),
        C::Acosh => (Some(half_i_pi()), true),
        C::Acoth => (Some(-half_i_pi()), true),
        C::Asech | C::Acsch => (Some(log(&(int(2) / x))), false),
        _ => unreachable!("not a hyperbolic function"),
    };
    if n == 0
        && let Some(t) = zeroth
    {
        return t;
    }
    if n < 0 || odd != odd_terms {
        return s::zero();
    }
    match cls {
        C::Sinh | C::Cosh => match before(3) {
            Some(p) => p * x2() / int(n * (n - 1)),
            None => power() / Expr::integer(factorial(n)),
        },
        C::Atanh | C::Acoth => power() / n,
        C::Asinh | C::Acosh => {
            if n > 2
                && let Some(p) = before(2)
            {
                let p = if cls == C::Asinh { -p } else { p };
                return p * int((n - 2) * (n - 2)) / int(n * (n - 1)) * x2();
            }
            let k = (n - 1) / 2;
            let (r, f) = (rising_half(k), Expr::integer(factorial(k)));
            if cls == C::Asinh {
                int(1 - 2 * (k % 2)) * r / f * power() / n
            } else {
                -r / f * s::imaginary_unit() * power() / n
            }
        }
        C::Asech | C::Acsch => {
            let k = n / 2;
            if n > 2
                && let Some(p) = before(3)
            {
                let p = if cls == C::Acsch { -p } else { p };
                return p * int((n - 1) * (n - 2)) * x2() / int(4 * k * k);
            }
            let r = rising_half(k) * n;
            // factorial(k) * n // 2 * n // 2
            let half_n_times = |f: Int| {
                let f = (&f * &Int::from(n)).floor_div(&Int::from(2));
                f.expect("2 is not 0")
            };
            let f = half_n_times(half_n_times(factorial(k)));
            let sign = if cls == C::Asech { -1 } else { 2 * (k % 2) - 1 };
            int(sign) * r / Expr::integer(f) * power() / 4
        }
        C::Sech => call(C::Euler, vec![int(n)]) / Expr::integer(factorial(n)) * power(),
        _ => {
            let b = bernoulli(&int(n + 1), None);
            let f = Expr::integer(factorial(n + 1));
            let a = ops::pow(&int(2), &int(n + 1));
            match cls {
                C::Tanh => &a * (&a - 1) * b / f * power(),
                C::Coth => a * b / f * power(),
                _ => int(2) * (int(1) - ops::pow(&int(2), &int(n))) * b / f * power(),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// hyperbolic functions

/// `_eval_as_leading_term` of the hyperbolic functions.
pub(super) fn leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let cls = e.cls();
    match cls {
        C::Csch => return own_leading_term(&(s::one() / sinh(e.arg(0))), x, logx, cdir),
        C::Sech => return own_leading_term(&(s::one() / cosh(e.arg(0))), x, logx, cdir),
        C::Tanh | C::Coth => {
            let arg = leading(e.arg(0), x);
            let vanishes = arg.free_symbols().contains(x)
                && contains(&big_o(&s::one(), x), &arg) == Some(true);
            return match (vanishes, cls == C::Tanh) {
                (true, true) => arg,
                (true, false) => s::one() / arg,
                (false, _) => func(e, &arg),
            };
        }
        _ => {}
    }
    let arg = as_leading_term(e.arg(0), x, logx, cdir);
    let mut arg0 = at_zero(&arg, x);
    if is(&arg0, C::NaN) {
        let dir = if yes(cdir.is_negative()) { "-" } else { "+" };
        arg0 = limit(&arg, x, &s::zero(), dir);
    }
    if yes(arg0.is_zero()) {
        if cls == C::Sinh { arg } else { s::one() }
    } else if yes(arg0.is_finite()) {
        func(e, &arg0)
    } else {
        e.clone()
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
        // (-I*oo, -I) U (I, I*oo)
        C::Asinh if yes((&one + square(x0)).is_negative()) => {
            let side = re_side(&dir());
            let im0 = im(x0);
            two_sided(
                side,
                (yes(im0.is_positive()), |v| -v + i_pi()),
                (yes(im0.is_negative()), |v| -v - i_pi()),
            )
        }
        // (-I, I)
        C::Acsch if yes(x0.is_imaginary()) && yes((&one + square(x0)).is_positive()) => {
            let side = re_side(&dir());
            let im0 = im(x0);
            two_sided(
                side,
                (yes(im0.is_negative()), |v| -v + i_pi()),
                (yes(im0.is_positive()), |v| -v - i_pi()),
            )
        }
        // (-oo, 1)
        C::Acosh if yes((x0 - &one).is_negative()) => match im_side(&dir()) {
            None => Cut::Along,
            Some(true) => Cut::Same,
            Some(false) if yes((x0 + &one).is_negative()) => Cut::Other(|v| v - int(2) * i_pi()),
            Some(false) => Cut::Other(|v| -v),
        },
        // (-oo, 0] U (1, oo)
        C::Asech if negative() || yes((&one - x0).is_negative()) => match im_side(&dir()) {
            None => Cut::Along,
            Some(false) => Cut::Same,
            Some(true) if positive() || yes((x0 + &one).is_negative()) => Cut::Other(|v| -v),
            Some(true) => Cut::Other(|v| v - int(2) * i_pi()),
        },
        // (-oo, -1] U [1, oo)
        C::Atanh if yes((&one - square(x0)).is_negative()) => two_sided(
            im_side(&dir()),
            (negative(), |v| v - i_pi()),
            (positive(), |v| v + i_pi()),
        ),
        // [-1, 1]
        C::Acoth if yes(x0.is_real()) && yes((&one - square(x0)).is_positive()) => two_sided(
            im_side(&dir()),
            (positive(), |v| v + i_pi()),
            (negative(), |v| v - i_pi()),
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
    let at_infinity = is(&x0, C::ComplexInfinity);
    if matches!(cls, C::Asinh | C::Atanh) && yes(x0.is_zero()) {
        return leading(arg, x);
    }
    if cls == C::Acoth && at_infinity {
        return leading(&(s::one() / arg), x);
    }

    // Handling branch points
    let is_branch_point = match cls {
        C::Asinh => {
            x0 == -s::imaginary_unit() || is_any(&x0, &[C::ImaginaryUnit, C::ComplexInfinity])
        }
        C::Acsch => x0 == -s::imaginary_unit() || is_any(&x0, &[C::ImaginaryUnit, C::Zero]),
        C::Acosh | C::Asech => is_any(
            &x0,
            &[C::NegativeOne, C::Zero, C::One, C::ComplexInfinity],
        ),
        C::Atanh => is_any(&x0, &[C::NegativeOne, C::One, C::ComplexInfinity]),
        _ => is_any(&x0, &[C::NegativeOne, C::One, C::Zero]),
    };
    if is_branch_point {
        return leading_by_log(e, x, logx, cdir);
    }
    if is(&x0, C::NaN) {
        let expr = func(e, &leading(arg, x));
        return if yes(expr.is_finite()) {
            expr
        } else {
            e.clone()
        };
    }
    if cls == C::Acsch && at_infinity {
        return leading(&(s::one() / arg), x);
    }

    // Handling points lying on branch cuts
    leading_on_branch(e, (x, logx, cdir), &x0, cut, Expr::clone)
}

/// The branch points of `asech` (`1` and `-1`) and `acsch` (`I` and `-I`).
fn root_point(e: &Expr, arg0: &Expr) -> Option<RootPoint> {
    let one = s::one();
    let i = s::imaginary_unit();
    let arg = e.arg(0);
    match e.cls() {
        C::Asech if is(arg0, C::One) => Some(RootPoint {
            near: |t| s::one() - square(t),
            distance: one - arg,
            value: Some(s::zero()),
        }),
        C::Asech if is(arg0, C::NegativeOne) => Some(RootPoint {
            near: |t| s::negative_one() + square(t),
            distance: one + arg,
            value: Some(i_pi()),
        }),
        C::Acsch if *arg0 == i => Some(RootPoint {
            near: |t| s::imaginary_unit() + square(t),
            distance: -i + arg,
            value: Some(-half_i_pi()),
        }),
        C::Acsch if *arg0 == -&i => Some(RootPoint {
            near: |t| -s::imaginary_unit() + square(t),
            distance: i + arg,
            value: Some(half_i_pi()),
        }),
        _ => None,
    }
}

/// `_eval_nseries` of the inverse functions.
pub(super) fn inverse_nseries(
    e: &Expr,
    x: &Expr,
    n: i64,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    let arg0 = at_zero(e.arg(0), x);
    // Handling branch points
    if let Some(point) = root_point(e, &arg0) {
        return nseries_at_root_point(e, x, n, logx, point);
    }
    let is_branch_point = match e.cls() {
        C::Asinh => arg0 == s::imaginary_unit() || arg0 == -s::imaginary_unit(),
        C::Acosh | C::Atanh | C::Acoth => is_any(&arg0, &[C::One, C::NegativeOne]),
        _ => false,
    };
    if is_branch_point {
        return nseries_by_log(e, x, n, logx, cdir);
    }
    nseries_on_branch(e, (x, n, logx, cdir), &arg0, cut)
}
