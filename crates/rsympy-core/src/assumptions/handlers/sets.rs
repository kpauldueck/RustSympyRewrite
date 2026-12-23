//! `sympy.assumptions.handlers.sets`: membership of the number sets
//! (`Q.integer`, `Q.rational`, `Q.real`, ...).

use super::common::{
    ask_all, ask_any, ask_not, askq, base_exp, exponent_of_e, prec, test_closed_group, yes,
};
use super::ntheory::{differs, rounded};
use super::{Handled, Unhandled};
use crate::assumptions::{P, ask, q, q2};
use crate::error::{ErrorKind, catch_kind};
use crate::evalf::evalf;
use crate::expr::Expr;
use crate::functions;
use crate::generated::ClassId as C;
use crate::generated_assumptions::MATRIX_BASE;
use crate::logic::boolalg::{and, not, or};
use crate::numbers::{py_eq, s};
use crate::ops;

fn two() -> Expr {
    Expr::integer(2)
}

/// `x/I/pi`.
fn over_i_pi(x: &Expr) -> Expr {
    ops::div(&ops::div(x, &s::imaginary_unit()), &s::pi())
}

/// `ask(~Q.nonzero(x), assumptions)` if `x` has the property, else None:
/// what a function that is transcendental (or irrational) but at 0 has.
fn only_at_zero(p: P, x: &Expr, a: &Expr) -> Handled {
    if yes(p, x, a) {
        return Ok(ask_not(P::Nonzero, x, a));
    }
    Ok(None)
}

// IntegerPredicate

/// `_IntegerPredicate_number(expr, assumptions)`.
fn integer_number(expr: &Expr) -> Handled {
    let same = catch_kind(ErrorKind::TypeError, || {
        differs(expr, &rounded(expr)) == Some(true)
    });
    Ok(Some(same == Some(true)))
}

/// - Integer + Integer       -> Integer
/// - Integer + !Integer      -> !Integer
/// - !Integer + !Integer -> ?
pub fn integer_add(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return integer_number(expr);
    }
    Ok(test_closed_group(expr, a, P::Integer))
}

pub fn integer_pow(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return integer_number(expr);
    }
    let (base, exp) = base_exp(expr);
    let nonzero_base = not(&q(P::Zero, base));
    if ask_all(
        &[nonzero_base.clone(), q(P::Finite, base), q(P::Zero, exp)],
        a,
    ) == Some(true)
    {
        return Ok(Some(true));
    }
    if ask_all(&[q(P::Integer, base), q(P::Integer, exp)], a) == Some(true)
        && ask_any(
            &[
                q(P::Positive, exp),
                and(vec![q(P::Nonnegative, exp), nonzero_base]),
                q(P::Zero, &ops::sub(base, &s::one())),
                q(P::Zero, &ops::add(base, &s::one())),
            ],
            a,
        ) == Some(true)
    {
        return Ok(Some(true));
    }
    Ok(None)
}

/// - Integer*Integer      -> Integer
/// - Integer*Irrational   -> !Integer
/// - Odd/Even             -> !Integer
/// - Integer*Rational     -> ?
pub fn integer_mul(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return integer_number(expr);
    }
    let mut output = true;
    for arg in expr.args() {
        if !yes(P::Integer, arg, a) {
            if arg.is_Rational() {
                if arg.q() == rsympy_num::Int::small(2) {
                    return Ok(askq(P::Even, &ops::mul(&two(), expr), a));
                }
                // `if ~(arg.q & 1):` always holds
                return Ok(None);
            } else if yes(P::Irrational, arg, a) {
                if output {
                    output = false;
                } else {
                    return Ok(None);
                }
            } else {
                return Ok(None);
            }
        }
    }
    Ok(Some(output))
}

pub fn integer_abs(expr: &Expr, a: &Expr) -> Handled {
    Ok(yes(P::Integer, expr.arg(0), a).then_some(true))
}

/// `Determinant`, `MatrixElement` and `Trace`: what holds of all elements of
/// the matrix.
pub fn of_elements(p: P, expr: &Expr, a: &Expr) -> Handled {
    Ok(askq(p, expr.arg(0), a))
}

// RationalPredicate

/// - Rational + Rational     -> Rational
/// - Rational + !Rational    -> !Rational
/// - !Rational + !Rational   -> ?
pub fn rational_add(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() && expr.as_real_imag().1.truthy() {
        return Ok(Some(false));
    }
    Ok(test_closed_group(expr, a, P::Rational))
}

/// - Rational ** Integer      -> Rational
/// - Irrational ** Rational   -> Irrational
/// - Rational ** Irrational   -> ?
pub fn rational_pow(expr: &Expr, a: &Expr) -> Handled {
    let always = s::true_();
    let (base, exp) = base_exp(expr);
    if *base == s::exp1() {
        if yes(P::Rational, exp, a) {
            return Ok(askq(P::Zero, exp, a));
        }
        return Ok(None);
    }

    let is_exp_integer = askq(P::Integer, exp, a);
    if is_exp_integer == Some(true) {
        if yes(P::Rational, base, a) {
            let is_base_zero = askq(P::Zero, base, a);
            if is_base_zero == Some(false) {
                return Ok(Some(true));
            }
            if is_base_zero == Some(true) && yes(P::Positive, exp, &always) {
                return Ok(Some(true));
            }
        }
        if askq(P::Algebraic, base, a) == Some(false) {
            return Ok(askq(P::Zero, exp, a));
        }
        if yes(P::Irrational, base, a)
            && ask(&q2(P::Eq, exp, &s::negative_one()), &always) == Some(true)
        {
            return Ok(Some(false));
        }
        return Ok(None);
    } else if yes(P::Rational, exp, a) {
        if yes(P::Prime, base, a) && is_exp_integer == Some(false) {
            return Ok(Some(false));
        }
        if yes(P::Zero, base, &always) && yes(P::Positive, exp, &always) {
            return Ok(Some(true));
        }
        if ask(&q2(P::Eq, base, &s::one()), &always) == Some(true) {
            return Ok(Some(true));
        }
    }
    Ok(None)
}

/// `asin`, `atan`, `cos`, `sin`, `tan` and `exp`.
pub fn rational_sin(expr: &Expr, a: &Expr) -> Handled {
    only_at_zero(P::Rational, expr.arg(0), a)
}

/// `acot` and `cot`.
pub fn rational_cot(expr: &Expr, a: &Expr) -> Handled {
    Ok(yes(P::Rational, expr.arg(0), a).then_some(false))
}

/// `acos` and `log`.
pub fn rational_log(expr: &Expr, a: &Expr) -> Handled {
    only_at_one(P::Rational, expr.arg(0), a)
}

/// `ask(~Q.nonzero(x - 1), assumptions)` if `x` has the property.
fn only_at_one(p: P, x: &Expr, a: &Expr) -> Handled {
    if yes(p, x, a) {
        return Ok(ask_not(P::Nonzero, &ops::sub(x, &s::one()), a));
    }
    Ok(None)
}

// IrrationalPredicate

pub fn irrational_basic(expr: &Expr, a: &Expr) -> Handled {
    let real = askq(P::Real, expr, a);
    if real == Some(true) {
        return Ok(askq(P::Rational, expr, a).map(|rational| !rational));
    }
    Ok(real)
}

// RealPredicate

/// Whether the number `x` evaluates to 0: `None` if that couldn't be shown
/// for sure.
fn evaluates_to_zero(x: &Expr) -> Handled {
    // let as_real_imag() work first since the expression may
    // be simpler to evaluate
    let x = evalf(x, 2);
    Ok((prec(&x) != 1).then(|| !x.truthy()))
}

/// `_RealPredicate_number(expr, assumptions)`.
fn real_number(expr: &Expr) -> Handled {
    evaluates_to_zero(&expr.as_real_imag().1)
}

/// - Real + Real              -> Real
/// - Real + (Complex & !Real) -> !Real
pub fn real_add(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return real_number(expr);
    }
    Ok(test_closed_group(expr, a, P::Real))
}

/// - Real*Real               -> Real
/// - Real*Imaginary          -> !Real
/// - Imaginary*Imaginary     -> Real
pub fn real_mul(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return real_number(expr);
    }
    let mut result = true;
    for arg in expr.args() {
        if yes(P::Real, arg, a) {
        } else if yes(P::Imaginary, arg, a) {
            result = !result;
        } else {
            return Ok(None);
        }
    }
    Ok(Some(result))
}

/// The value of `exp(x)`: `ask(Q.integer(x/I/pi) | Q.real(x))`.
fn real_exponential(x: &Expr, a: &Expr) -> Handled {
    let query = or(vec![q(P::Integer, &over_i_pi(x)), q(P::Real, x)]);
    Ok(ask(&query, a))
}

/// - Real**Integer              -> Real
/// - Positive**Real             -> Real
/// - Negative**Real             -> ?
/// - Real**(Integer/Even)       -> Real if base is nonnegative
/// - Real**(Integer/Odd)        -> Real
/// - Imaginary**(Integer/Even)  -> Real
/// - Imaginary**(Integer/Odd)   -> not Real
/// - Imaginary**Real            -> ? since Real could be 0 (giving real) or 1
///   (giving imaginary)
/// - b**Imaginary               -> Real if log(b) is imaginary and b != 0 and
///   exponent != integer multiple of I*pi/log(b)
/// - Real**Real                 -> ? e.g. sqrt(-1) is imaginary and sqrt(2)
///   is not
pub fn real_pow(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return real_number(expr);
    }
    let (base, exp) = base_exp(expr);
    if *base == s::exp1() {
        return real_exponential(exp, a);
    }

    if let Some(x) = exponent_of_e(base) {
        if yes(P::Imaginary, x, a) && yes(P::Imaginary, exp, a) {
            return Ok(Some(true));
        }
        // If the i = (exp's arg)/(I*pi) is an integer or half-integer
        // multiple of I*pi then 2*i will be an integer. In addition,
        // exp(i*I*pi) = (-1)**i so the overall realness of the expr
        // can be determined by replacing exp(i*I*pi) with (-1)**i.
        let i = over_i_pi(x);
        if yes(P::Integer, &ops::mul(&two(), &i), a) {
            let power = ops::pow(&ops::pow(&s::negative_one(), &i), exp);
            return Ok(askq(P::Real, &power, a));
        }
        return Ok(None);
    }

    if yes(P::Imaginary, base, a) && yes(P::Integer, exp, a) {
        return Ok(askq(P::Odd, exp, a).map(|odd| !odd));
    }

    if yes(P::Imaginary, exp, a) {
        let log = functions::call(C::Log, vec![base.clone()]);
        let imlog = askq(P::Imaginary, &log, a);
        if imlog.is_some() {
            // I**i -> real, log(I) is imag;
            // (2*I)**i -> complex, log(2*I) is not imag
            return Ok(imlog);
        }
    }

    if yes(P::Real, base, a) && yes(P::Real, exp, a) {
        if askq(P::Zero, base, a) != Some(false) {
            return Ok(yes(P::Positive, exp, a).then_some(true));
        }
        if exp.is_Rational() && yes(P::Even, &Expr::integer(exp.q()), a) {
            return Ok(askq(P::Positive, base, a));
        } else if yes(P::Integer, exp, a) {
            return Ok(Some(true));
        } else if yes(P::Positive, base, a) {
            return Ok(Some(true));
        }
    }
    Ok(None)
}

/// `cos` and `sin`.
pub fn real_cos(expr: &Expr, a: &Expr) -> Handled {
    Ok(yes(P::Real, expr.arg(0), a).then_some(true))
}

pub fn real_exp(expr: &Expr, a: &Expr) -> Handled {
    real_exponential(expr.arg(0), a)
}

pub fn real_log(expr: &Expr, a: &Expr) -> Handled {
    Ok(askq(P::Positive, expr.arg(0), a))
}

// HermitianPredicate

/// `isinstance(expr, MatrixBase)`.
fn is_matrix_base(expr: &Expr) -> bool {
    MATRIX_BASE[expr.cls() as usize]
}

pub fn hermitian_object(expr: &Expr, a: &Expr) -> Handled {
    if is_matrix_base(expr) {
        return Ok(None);
    }
    Ok(askq(P::Real, expr, a))
}

/// The sum handlers of `Q.hermitian` and `Q.antihermitian`: closed under
/// addition.
pub fn hermitian_add(p: P, expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return Err(Unhandled);
    }
    Ok(test_closed_group(expr, a, p))
}

/// The product handlers of `Q.hermitian` (`result` starts true) and
/// `Q.antihermitian` (false). As long as there is at most only one
/// noncommutative term:
///
/// - Hermitian*Hermitian         -> Hermitian
/// - Hermitian*Antihermitian     -> Antihermitian
/// - Antihermitian*Antihermitian -> Hermitian
pub fn hermitian_mul(mut result: bool, expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return Err(Unhandled);
    }
    let mut nccount = 0;
    for arg in expr.args() {
        if yes(P::Antihermitian, arg, a) {
            result = !result;
        } else if !yes(P::Hermitian, arg, a) {
            return Ok(None);
        }
        if ask_not(P::Commutative, arg, a) == Some(true) {
            nccount += 1;
            if nccount > 1 {
                return Ok(None);
            }
        }
    }
    Ok(Some(result))
}

/// Hermitian**Integer -> Hermitian
pub fn hermitian_pow(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return Err(Unhandled);
    }
    let (base, exp) = base_exp(expr);
    if *base == s::exp1() {
        if yes(P::Hermitian, exp, a) {
            return Ok(Some(true));
        }
        return Err(Unhandled);
    }
    if yes(P::Hermitian, base, a) && yes(P::Integer, exp, a) {
        return Ok(Some(true));
    }
    Err(Unhandled)
}

/// `cos`, `sin` and `exp`.
pub fn hermitian_cos(expr: &Expr, a: &Expr) -> Handled {
    if yes(P::Hermitian, expr.arg(0), a) {
        return Ok(Some(true));
    }
    Err(Unhandled)
}

// ComplexPredicate

pub fn complex_pow(expr: &Expr, a: &Expr) -> Handled {
    if *expr.arg(0) == s::exp1() {
        return Ok(Some(true));
    }
    Ok(test_closed_group(expr, a, P::Complex))
}

// ImaginaryPredicate

/// `_Imaginary_number(expr, assumptions)`.
fn imaginary_number(expr: &Expr) -> Handled {
    evaluates_to_zero(&expr.as_real_imag().0)
}

/// - Imaginary + Imaginary -> Imaginary
/// - Imaginary + Complex   -> ?
/// - Imaginary + Real      -> !Imaginary
pub fn imaginary_add(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return imaginary_number(expr);
    }
    let mut reals = 0;
    for arg in expr.args() {
        if yes(P::Imaginary, arg, a) {
        } else if yes(P::Real, arg, a) {
            reals += 1;
        } else {
            return Ok(None);
        }
    }
    if reals == 0 {
        return Ok(Some(true));
    }
    if reals == 1 || reals == expr.args().len() {
        // two reals could sum 0 thus giving an imaginary
        return Ok(Some(false));
    }
    Ok(None)
}

/// - Real*Imaginary      -> Imaginary
/// - Imaginary*Imaginary -> Real
pub fn imaginary_mul(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return imaginary_number(expr);
    }
    let mut result = false;
    // (`reals` is never counted, so `if reals == len(expr.args)` is for a
    // product without args)
    for arg in expr.args() {
        if yes(P::Imaginary, arg, a) {
            result = !result;
        } else if !yes(P::Real, arg, a) {
            return Ok(None);
        }
    }
    Ok(Some(result))
}

/// The value of `exp(x)`: `ask(Q.integer(2*a) & ~Q.integer(a))` for
/// `a = x/I/pi`.
fn imaginary_exponential(x: &Expr, a: &Expr) -> Handled {
    let i = over_i_pi(x);
    let query = and(vec![
        q(P::Integer, &ops::mul(&two(), &i)),
        not(&q(P::Integer, &i)),
    ]);
    Ok(ask(&query, a))
}

/// - Imaginary**Odd        -> Imaginary
/// - Imaginary**Even       -> Real
/// - b**Imaginary          -> !Imaginary if exponent is an integer multiple
///   of I*pi/log(b)
/// - Imaginary**Real       -> ?
/// - Positive**Real        -> Real
/// - Negative**Integer     -> Real
/// - Negative**(Integer/2) -> Imaginary
/// - Negative**Real        -> not Imaginary if exponent is not Rational
pub fn imaginary_pow(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return imaginary_number(expr);
    }
    let (base, exp) = base_exp(expr);
    if *base == s::exp1() {
        return imaginary_exponential(exp, a);
    }

    if let Some(x) = exponent_of_e(base)
        && yes(P::Imaginary, x, a)
    {
        if yes(P::Imaginary, exp, a) {
            return Ok(Some(false));
        }
        let i = over_i_pi(x);
        if yes(P::Integer, &ops::mul(&two(), &i), a) {
            let power = ops::pow(&ops::pow(&s::negative_one(), &i), exp);
            return Ok(askq(P::Imaginary, &power, a));
        }
    }

    if yes(P::Imaginary, base, a) && yes(P::Integer, exp, a) {
        return Ok(askq(P::Odd, exp, a));
    }

    if yes(P::Imaginary, exp, a) {
        let log = functions::call(C::Log, vec![base.clone()]);
        if askq(P::Imaginary, &log, a).is_some() {
            // I**i -> real; (2*I)**i -> complex ==> not imaginary
            return Ok(Some(false));
        }
    }

    if ask(&and(vec![q(P::Real, base), q(P::Real, exp)]), a) == Some(true) {
        if yes(P::Positive, base, a) {
            return Ok(Some(false));
        }
        let rat = askq(P::Rational, exp, a);
        if rat != Some(true) {
            return Ok(rat);
        }
        if yes(P::Integer, exp, a) {
            return Ok(Some(false));
        }
        let half = askq(P::Integer, &ops::mul(&two(), exp), a);
        if half == Some(true) {
            return Ok(askq(P::Negative, base, a));
        }
        return Ok(half);
    }
    Ok(None)
}

pub fn imaginary_log(expr: &Expr, a: &Expr) -> Handled {
    let x = expr.arg(0);
    if yes(P::Real, x, a) {
        return Ok(yes(P::Positive, x, a).then_some(false));
    }
    // XXX it should be enough to do
    // return ask(Q.nonpositive(expr.args[0]), assumptions)
    // but ask(Q.nonpositive(exp(x)), Q.imaginary(x)) -> None;
    // it should return True since exp(x) will be either 0 or complex
    if let Some(e) = exponent_of_e(x) {
        let i = s::imaginary_unit();
        if *e == i || *e == ops::neg(&i) {
            return Ok(Some(true));
        }
    }
    Ok((askq(P::Imaginary, x, a) == Some(false)).then_some(false))
}

pub fn imaginary_exp(expr: &Expr, a: &Expr) -> Handled {
    imaginary_exponential(expr.arg(0), a)
}

pub fn imaginary_of_number(expr: &Expr) -> Handled {
    Ok(Some(!py_eq(&expr.as_real_imag().1, &s::zero())))
}

// AntihermitianPredicate

pub fn antihermitian_object(expr: &Expr, a: &Expr) -> Handled {
    if is_matrix_base(expr) {
        return Ok(None);
    }
    if yes(P::Zero, expr, a) {
        return Ok(Some(true));
    }
    Ok(askq(P::Imaginary, expr, a))
}

/// - Hermitian**Integer  -> !Antihermitian
/// - Antihermitian**Even -> !Antihermitian
/// - Antihermitian**Odd  -> Antihermitian
pub fn antihermitian_pow(expr: &Expr, a: &Expr) -> Handled {
    if expr.is_number() {
        return Err(Unhandled);
    }
    let (base, exp) = base_exp(expr);
    if yes(P::Hermitian, base, a) {
        if yes(P::Integer, exp, a) {
            return Ok(Some(false));
        }
    } else if yes(P::Antihermitian, base, a) {
        if yes(P::Even, exp, a) {
            return Ok(Some(false));
        } else if yes(P::Odd, exp, a) {
            return Ok(Some(true));
        }
    }
    Err(Unhandled)
}

// AlgebraicPredicate

pub fn algebraic_pow(expr: &Expr, a: &Expr) -> Handled {
    let (base, exp) = base_exp(expr);
    if *base == s::exp1() {
        return only_at_zero(P::Algebraic, exp, a);
    }
    if *base == s::pi() {
        return Ok((yes(P::Integer, exp, a) && yes(P::Positive, exp, a)).then_some(false));
    }
    let exp_rational = askq(P::Rational, exp, a);
    let base_algebraic = askq(P::Algebraic, base, a);
    let exp_algebraic = askq(P::Algebraic, exp, a);
    if base_algebraic == Some(true) && exp_algebraic == Some(true) {
        if exp_rational == Some(true) {
            return Ok(Some(true));
        }
        // Check based on the Gelfond-Schneider theorem:
        // If the base is algebraic and not equal to 0 or 1, and the exponent
        // is irrational,then the result is transcendental.
        let query = and(vec![
            q2(P::Ne, base, &s::zero()),
            q2(P::Ne, base, &s::one()),
        ]);
        if ask(&query, &s::true_()) == Some(true) && exp_rational == Some(false) {
            return Ok(Some(false));
        }
    }
    Ok(None)
}

/// `asin`, `atan`, `cos`, `sin`, `tan` and `exp`.
pub fn algebraic_sin(expr: &Expr, a: &Expr) -> Handled {
    only_at_zero(P::Algebraic, expr.arg(0), a)
}

/// `acot` and `cot`.
pub fn algebraic_cot(expr: &Expr, a: &Expr) -> Handled {
    Ok(yes(P::Algebraic, expr.arg(0), a).then_some(false))
}

/// `acos` and `log`.
pub fn algebraic_log(expr: &Expr, a: &Expr) -> Handled {
    only_at_one(P::Algebraic, expr.arg(0), a)
}
