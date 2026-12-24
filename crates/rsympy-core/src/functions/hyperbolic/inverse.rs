//! `InverseHyperbolicFunction`: `asinh`, `acosh`, `atanh`, `acoth`,
//! `asech` and `acsch`.

use std::cell::OnceCell;

use super::{half_i_pi, i_pi, int, one_arg, pi_times, series, sqrt, square, yes};
use crate::assume::{fuzzy_and, fuzzy_not, fuzzy_or};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::exponential::{argument_index_error, match_real_imag};
use crate::functions::trigonometric::imaginary_unit_as_coefficient;
use crate::functions::{FunctionClass, Head, abs, default_eval_is, log};
use crate::generated::ClassId as C;
use crate::numbers::s;

/// One class of this module: its SymPy name, its head, its inverse and its
/// methods. `$fdiff` maps the argument to the derivative; `$eval_is` maps
/// the argument and a fact the class has a handler of its own for.
macro_rules! inverse_heads {
    ($($name:literal $head:ident $cls:ident inverse $inv:ident,
       $eval:path, $fdiff:expr, $eval_is:path;)*) => {$(
        #[doc = concat!("The head of `", $name, "`.")]
        pub struct $head;

        impl Head for $head {
            fn class_id(&self) -> C {
                C::$cls
            }

            fn eval(&self, args: &[Expr]) -> Option<Expr> {
                $eval(&args[0])
            }

            fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
                if argindex == 1 {
                    let fdiff: fn(&Expr) -> Expr = $fdiff;
                    fdiff(e.arg(0))
                } else {
                    argument_index_error(e, argindex)
                }
            }

            fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
                FunctionClass::Defined(C::$inv)
            }

            fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
                match e.handler_owner(fact) {
                    Some(o) if o.starts_with(concat!($name, ".")) => $eval_is(e.arg(0), fact),
                    _ => default_eval_is(e, fact),
                }
            }

            crate::series::hooks::series_hooks! {
                taylor_term = series::taylor_term;
                nseries = series::inverse_nseries;
                leading_term = series::inverse_leading_term;
            }
        }
    )*};
}

inverse_heads! {
    "asinh" AsinhHead Asinh inverse Sinh, asinh_eval,
        |x| int(1) / sqrt(&(square(x) + 1)), asinh_is;
    "acosh" AcoshHead Acosh inverse Cosh, acosh_eval,
        |x| int(1) / (sqrt(&(x - 1)) * sqrt(&(x + 1))), acosh_is;
    "atanh" AtanhHead Atanh inverse Tanh, atanh_eval,
        |x| int(1) / (int(1) - square(x)), atanh_is;
    "acoth" AcothHead Acoth inverse Coth, acoth_eval,
        |x| int(1) / (int(1) - square(x)), acoth_is;
    "asech" AsechHead Asech inverse Sech, asech_eval,
        |x| int(-1) / (x * sqrt(&(int(1) - square(x)))), asech_is;
    "acsch" AcschHead Acsch inverse Csch, acsch_eval,
        |x| int(-1) / (square(x) * sqrt(&(int(1) + int(1) / square(x)))), acsch_is;
}

fn no_handler(fact: Fact) -> ! {
    unreachable!("no handler of its own for {fact:?}")
}

fn i() -> Expr {
    s::imaginary_unit()
}

/// `log(1 + sqrt(2))`.
fn log_1_sqrt2() -> Expr {
    log(&(int(1) + sqrt(&int(2))))
}

/// `arg` in a table of `_acosh_table()` and its like.
struct Table(OnceCell<Vec<(Expr, Expr)>>);

impl Table {
    const fn new() -> Table {
        Table(OnceCell::new())
    }

    fn get(&self, arg: &Expr, build: fn() -> Vec<(Expr, Expr)>) -> Option<Expr> {
        let table = self
            .0
            .get_or_init(|| crate::ctx::with_evaluate(true, build));
        table.iter().find(|(k, _)| k == arg).map(|(_, v)| v.clone())
    }
}

/// `sqrt(n)`.
fn root(n: i64) -> Expr {
    sqrt(&int(n))
}

/// The value of a table with real and imaginary keys: `cst_table[arg]*I`
/// for an extended real `arg`.
fn times_i_if_real(arg: &Expr, v: Expr) -> Expr {
    if yes(arg.is_extended_real()) {
        v * i()
    } else {
        v
    }
}

// ---------------------------------------------------------------------------
// asinh

/// `asinh.eval(arg)`.
fn asinh_eval(arg: &Expr) -> Option<Expr> {
    let asinh = |x: &Expr| one_arg(C::Asinh, x);
    if arg.is_Number() {
        if arg.is_cls(C::NaN) || arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(arg.clone());
        } else if yes(arg.is_zero()) {
            return Some(s::zero());
        } else if arg.is_cls(C::One) {
            return Some(log(&(root(2) + 1)));
        } else if arg.is_cls(C::NegativeOne) {
            return Some(log(&(root(2) - 1)));
        } else if yes(arg.is_negative()) {
            return Some(-asinh(&-arg));
        }
    } else {
        if arg.is_cls(C::ComplexInfinity) {
            return Some(s::complex_infinity());
        }
        if yes(arg.is_zero()) {
            return Some(s::zero());
        }
        if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
            return Some(i() * one_arg(C::Asin, &i_coeff));
        } else if arg.could_extract_minus_sign() {
            return Some(-asinh(&-arg));
        }
    }

    if arg.is_cls(C::Sinh) && arg.arg(0).is_number() {
        let z = arg.arg(0);
        if yes(z.is_real()) {
            return Some(z.clone());
        }
        if let Some((_, im)) = match_real_imag(z) {
            let f = one_arg(C::Floor, &((im + s::pi() / 2) / s::pi()));
            let m = z - i() * s::pi() * &f;
            return f.is_even().map(|even| if even { m } else { -m });
        }
    }
    None
}

fn asinh_is(x: &Expr, fact: Fact) -> Option<bool> {
    match fact {
        Fact::Zero => x.is_zero(),
        Fact::ExtendedReal => x.is_extended_real(),
        Fact::Finite => x.is_finite(),
        _ => no_handler(fact),
    }
}

// ---------------------------------------------------------------------------
// acosh

/// `_acosh_table()`.
fn acosh_table() -> Vec<(Expr, Expr)> {
    let (s2, s3, s5) = (root(2), root(3), root(5));
    let log_i = |c: Expr| log(&(c * (int(1) + &s2)));
    let pi = pi_times;
    vec![
        (i(), log_i(i())),
        (-i(), log_i(-i())),
        (s::half(), pi(1, 3)),
        (Expr::rational(-1, 2), pi(2, 3)),
        (&s2 / 2, pi(1, 4)),
        (-&s2 / 2, pi(3, 4)),
        (int(1) / &s2, pi(1, 4)),
        (int(-1) / &s2, pi(3, 4)),
        (&s3 / 2, pi(1, 6)),
        (-&s3 / 2, pi(5, 6)),
        ((&s3 - 1) / root(8), pi(5, 12)),
        (-(&s3 - 1) / root(8), pi(7, 12)),
        (sqrt(&(int(2) + &s2)) / 2, pi(1, 8)),
        (-sqrt(&(int(2) + &s2)) / 2, pi(7, 8)),
        (sqrt(&(int(2) - &s2)) / 2, pi(3, 8)),
        (-sqrt(&(int(2) - &s2)) / 2, pi(5, 8)),
        ((int(1) + &s3) / (int(2) * &s2), pi(1, 12)),
        (-(int(1) + &s3) / (int(2) * &s2), pi(11, 12)),
        ((&s5 + 1) / 4, pi(1, 5)),
        (-(&s5 + 1) / 4, pi(4, 5)),
    ]
}

/// `acosh.eval(arg)`.
fn acosh_eval(arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(s::infinity());
        } else if yes(arg.is_zero()) {
            return Some(half_i_pi());
        } else if arg.is_cls(C::One) {
            return Some(s::zero());
        } else if arg.is_cls(C::NegativeOne) {
            return Some(i_pi());
        }
    }

    if arg.is_number() {
        thread_local!(static TABLE: Table = const { Table::new() });
        if let Some(v) = TABLE.with(|t| t.get(arg, acosh_table)) {
            return Some(times_i_if_real(arg, v));
        }
    }

    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::complex_infinity());
    }
    if *arg == i() * s::infinity() {
        return Some(s::infinity() + half_i_pi());
    }
    if *arg == -i() * s::infinity() {
        return Some(s::infinity() - half_i_pi());
    }

    if yes(arg.is_zero()) {
        return Some(i_pi() * s::half());
    }

    if arg.is_cls(C::Cosh) && arg.arg(0).is_number() {
        let z = arg.arg(0);
        if yes(z.is_real()) {
            return Some(abs(z));
        }
        if let Some((r, im)) = match_real_imag(z) {
            let f = one_arg(C::Floor, &(im / s::pi()));
            let m = z - i() * s::pi() * &f;
            match f.is_even() {
                Some(true) => {
                    if yes(r.is_nonnegative()) {
                        return Some(m);
                    } else if yes(r.is_negative()) {
                        return Some(-m);
                    }
                }
                Some(false) => {
                    let m = m - i_pi();
                    if yes(r.is_nonpositive()) {
                        return Some(-m);
                    } else if yes(r.is_positive()) {
                        return Some(m);
                    }
                }
                None => {}
            }
        }
    }
    None
}

fn acosh_is(x: &Expr, fact: Fact) -> Option<bool> {
    match fact {
        Fact::Zero => yes((x - 1).is_zero()).then_some(true),
        Fact::ExtendedReal => fuzzy_and([x.is_extended_real(), (x - 1).is_extended_nonnegative()]),
        Fact::Finite => x.is_finite(),
        _ => no_handler(fact),
    }
}

// ---------------------------------------------------------------------------
// atanh

/// `atanh.eval(arg)`.
fn atanh_eval(arg: &Expr) -> Option<Expr> {
    let atan = |x: &Expr| one_arg(C::Atan, x);
    let atanh = |x: &Expr| one_arg(C::Atanh, x);
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if yes(arg.is_zero()) {
            return Some(s::zero());
        } else if arg.is_cls(C::One) {
            return Some(s::infinity());
        } else if arg.is_cls(C::NegativeOne) {
            return Some(s::negative_infinity());
        } else if arg.is_cls(C::Infinity) {
            return Some(-i() * atan(arg));
        } else if arg.is_cls(C::NegativeInfinity) {
            return Some(i() * atan(&-arg));
        } else if yes(arg.is_negative()) {
            return Some(-atanh(&-arg));
        }
    } else {
        if arg.is_cls(C::ComplexInfinity) {
            return Some(i() * crate::accumbounds::half_turn());
        }
        if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
            return Some(i() * atan(&i_coeff));
        } else if arg.could_extract_minus_sign() {
            return Some(-atanh(&-arg));
        }
    }

    if yes(arg.is_zero()) {
        return Some(s::zero());
    }

    if arg.is_cls(C::Tanh) && arg.arg(0).is_number() {
        let z = arg.arg(0);
        if yes(z.is_real()) {
            return Some(z.clone());
        }
        if let Some((_, im)) = match_real_imag(z) {
            let f = one_arg(C::Floor, &(int(2) * im / s::pi()));
            let even = f.is_even();
            let m = z - i() * &f * s::pi() / 2;
            return even.map(|even| if even { m } else { m - half_i_pi() });
        }
    }
    None
}

fn atanh_is(x: &Expr, fact: Fact) -> Option<bool> {
    match fact {
        Fact::Zero => yes(x.is_zero()).then_some(true),
        Fact::ExtendedReal => fuzzy_and([
            x.is_extended_real(),
            (int(1) - x).is_nonnegative(),
            (x + 1).is_nonnegative(),
        ]),
        Fact::Finite => not_plus_minus_one(x),
        Fact::Imaginary => x.is_imaginary(),
        _ => no_handler(fact),
    }
}

/// `_eval_is_finite` of `atanh` and `acoth`.
fn not_plus_minus_one(x: &Expr) -> Option<bool> {
    fuzzy_not(fuzzy_or([(x - 1).is_zero(), (x + 1).is_zero()]))
}

// ---------------------------------------------------------------------------
// acoth

/// `acoth.eval(arg)`.
fn acoth_eval(arg: &Expr) -> Option<Expr> {
    let acoth = |x: &Expr| one_arg(C::Acoth, x);
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(s::zero());
        } else if yes(arg.is_zero()) {
            return Some(half_i_pi());
        } else if arg.is_cls(C::One) {
            return Some(s::infinity());
        } else if arg.is_cls(C::NegativeOne) {
            return Some(s::negative_infinity());
        } else if yes(arg.is_negative()) {
            return Some(-acoth(&-arg));
        }
    } else {
        if arg.is_cls(C::ComplexInfinity) {
            return Some(s::zero());
        }
        if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
            return Some(-i() * one_arg(C::Acot, &i_coeff));
        } else if arg.could_extract_minus_sign() {
            return Some(-acoth(&-arg));
        }
    }

    yes(arg.is_zero()).then(|| i_pi() * s::half())
}

fn acoth_is(x: &Expr, fact: Fact) -> Option<bool> {
    match fact {
        Fact::ExtendedReal => fuzzy_and([
            x.is_extended_real(),
            fuzzy_or([
                (x - 1).is_extended_nonnegative(),
                (x + 1).is_extended_nonpositive(),
            ]),
        ]),
        Fact::Finite => not_plus_minus_one(x),
        _ => no_handler(fact),
    }
}

// ---------------------------------------------------------------------------
// asech

/// `_asech_table()`.
fn asech_table() -> Vec<(Expr, Expr)> {
    let (s2, s5, s6) = (root(2), root(5), root(6));
    let pi = pi_times;
    let mut table = vec![
        (i(), -half_i_pi() + log_1_sqrt2()),
        (-i(), half_i_pi() + log_1_sqrt2()),
        (&s6 - &s2, pi(1, 12)),
        (&s2 - &s6, pi(11, 12)),
        (&s5 - 1, pi(1, 5)),
        (int(1) - &s5, pi(4, 5)),
        (int(1) + &s5, pi(2, 5)),
        (int(-1) - &s5, pi(3, 5)),
        (&s6 + &s2, pi(5, 12)),
        (-&s6 - &s2, pi(7, 12)),
        (i() * s::infinity(), -half_i_pi()),
        (i() * s::negative_infinity(), half_i_pi()),
    ];
    // the keys k and -k, with the values pi*p/q and pi*(q - p)/q
    let two_s5 = int(2) / &s5;
    for (k, p, q) in [
        (sqrt(&(int(2) - &two_s5)), 1, 10),
        (int(2) / sqrt(&(int(2) + &s2)), 1, 8),
        (int(2) / root(3), 1, 6),
        (s2.clone(), 1, 4),
        (sqrt(&(int(2) + &two_s5)), 3, 10),
        (int(2), 1, 3),
        (sqrt(&(int(2) * (int(2) + &s2))), 3, 8),
    ] {
        table.push((-&k, pi(q - p, q)));
        table.push((k, pi(p, q)));
    }
    table
}

/// `asech.eval(arg)`.
fn asech_eval(arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(half_i_pi());
        } else if yes(arg.is_zero()) {
            return Some(s::infinity());
        } else if arg.is_cls(C::One) {
            return Some(s::zero());
        } else if arg.is_cls(C::NegativeOne) {
            return Some(i_pi());
        }
    }

    if arg.is_number() {
        thread_local!(static TABLE: Table = const { Table::new() });
        if let Some(v) = TABLE.with(|t| t.get(arg, asech_table)) {
            return Some(times_i_if_real(arg, v));
        }
    }

    if arg.is_cls(C::ComplexInfinity) {
        return Some(i() * crate::accumbounds::half_turn());
    }

    yes(arg.is_zero()).then(s::infinity)
}

fn asech_is(x: &Expr, fact: Fact) -> Option<bool> {
    match fact {
        Fact::ExtendedReal => fuzzy_and([
            x.is_extended_real(),
            x.is_nonnegative(),
            (int(1) - x).is_nonnegative(),
        ]),
        Fact::Finite => fuzzy_not(x.is_zero()),
        _ => no_handler(fact),
    }
}

// ---------------------------------------------------------------------------
// acsch

/// `_acsch_table()`.
fn acsch_table() -> Vec<(Expr, Expr)> {
    let (s2, s5, s6) = (root(2), root(5), root(6));
    let two_i = || i() * int(2);
    let two_s5 = int(2) / &s5;
    let pi = pi_times;
    vec![
        (i(), pi(-1, 2)),
        (i() * (&s2 + &s6), pi(-1, 12)),
        (i() * (int(1) + &s5), pi(-1, 10)),
        (two_i() / sqrt(&(int(2) - &s2)), pi(-1, 8)),
        (two_i(), pi(-1, 6)),
        (i() * sqrt(&(int(2) + &two_s5)), pi(-1, 5)),
        (i() * &s2, pi(-1, 4)),
        (i() * (&s5 - 1), pi(-3, 10)),
        (two_i() / root(3), pi(-1, 3)),
        (two_i() / sqrt(&(int(2) + &s2)), pi(-3, 8)),
        (i() * sqrt(&(int(2) - &two_s5)), pi(-2, 5)),
        (i() * (&s6 - &s2), pi(-5, 12)),
        (int(2), -i() * log(&((int(1) + &s5) / 2))),
    ]
}

/// `acsch.eval(arg)`.
fn acsch_eval(arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(s::zero());
        } else if yes(arg.is_zero()) {
            return Some(s::complex_infinity());
        } else if arg.is_cls(C::One) {
            return Some(log_1_sqrt2());
        } else if arg.is_cls(C::NegativeOne) {
            return Some(-log_1_sqrt2());
        }
    }

    if arg.is_number() {
        thread_local!(static TABLE: Table = const { Table::new() });
        if let Some(v) = TABLE.with(|t| t.get(arg, acsch_table)) {
            return Some(v * i());
        }
    }

    if arg.is_cls(C::ComplexInfinity) || yes(arg.is_infinite()) {
        return Some(s::zero());
    }
    if yes(arg.is_zero()) {
        return Some(s::complex_infinity());
    }
    arg.could_extract_minus_sign()
        .then(|| -one_arg(C::Acsch, &-arg))
}

fn acsch_is(x: &Expr, fact: Fact) -> Option<bool> {
    match fact {
        Fact::Zero => x.is_infinite(),
        Fact::ExtendedReal => x.is_extended_real(),
        Fact::Finite => fuzzy_not(x.is_zero()),
        _ => no_handler(fact),
    }
}
