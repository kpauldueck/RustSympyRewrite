//! `sympy.assumptions.refine`: simplifying an expression that holds only
//! under assumptions.

use super::{P, ask, is_predicate, q};
use crate::expr::Expr;
use crate::functions::{Hints, call};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::and;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::power::pow;

/// `refine(expr, assumptions)` for a SymPy object.
pub fn refine(expr: &Expr, assumptions: &Expr) -> Expr {
    let mut expr = expr.clone();
    if !expr.is_Atom() {
        let args = expr.args().iter().map(|a| refine(a, assumptions));
        expr = expr.func(args.collect());
    }
    if let Some(ref_expr) = eval_refine(&expr, assumptions) {
        return ref_expr;
    }
    // handlers_dict, by type(expr).__name__
    let handler: fn(&Expr, &Expr) -> Option<Expr> = match expr.class_name() {
        "Abs" => refine_abs,
        "Pow" => refine_pow,
        "atan2" => refine_atan2,
        "re" => refine_re,
        "im" => refine_im,
        "arg" => refine_arg,
        "sign" => refine_sign,
        "MatrixElement" => crate::error::not_ported("refine of a MatrixElement"),
        _ => return expr,
    };
    match handler(&expr, assumptions) {
        None => expr,
        Some(new_expr) if new_expr == expr => expr,
        Some(new_expr) if !new_expr.is_a(Tag::Expr) => new_expr,
        Some(new_expr) => refine(&new_expr, assumptions),
    }
}

/// `expr._eval_refine(assumptions)`, for the classes that have it.
fn eval_refine(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    if expr.is_a(Tag::Symbol) || is_predicate(expr) {
        Some(expr.clone())
    } else if expr.is_a(Tag::Boolean) {
        let truth = ask(expr, assumptions)?;
        Some(if truth { s::true_() } else { s::false_() })
    } else if expr.is_cls(C::Exp) {
        exp_eval_refine(expr)
    } else if expr.is_cls(C::Pow) {
        pow_eval_refine(expr, assumptions)
    } else {
        None
    }
}

/// `exp._eval_refine(assumptions)`, which does not look at the assumptions.
fn exp_eval_refine(expr: &Expr) -> Option<Expr> {
    let i = s::imaginary_unit();
    let arg = expr.arg(0);
    if !arg.is_Mul() {
        return None;
    }
    let ioo = ops::mul(&i, &s::infinity());
    if *arg == ioo || *arg == ops::neg(&ioo) {
        return Some(s::nan());
    }
    let coeff = arg.as_coefficient(&ops::mul(&s::pi(), &i))?;
    let given = |p: P, e: &Expr| ask(&q(p, e), &s::true_()) == Some(true);
    if !given(P::Integer, &ops::mul(&Expr::integer(2), &coeff)) {
        return None;
    }
    if given(P::Even, &coeff) {
        return Some(s::one());
    } else if given(P::Odd, &coeff) {
        return Some(s::negative_one());
    }
    let shifted = ops::add(&coeff, &s::half());
    if given(P::Even, &shifted) {
        Some(ops::neg(&i))
    } else if given(P::Odd, &shifted) {
        Some(i)
    } else {
        None
    }
}

/// `Pow._eval_refine(assumptions)`.
fn pow_eval_refine(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    let given = |p: P, e: &Expr| ask(&q(p, e), assumptions) == Some(true);
    let (b, e) = expr.as_base_exp();
    if given(P::Integer, &e) && b.could_extract_minus_sign() {
        if given(P::Even, &e) {
            return Some(pow(&ops::neg(&b), &e));
        } else if given(P::Odd, &e) {
            return Some(ops::neg(&pow(&ops::neg(&b), &e)));
        }
    }
    None
}

/// `refine_abs(expr, assumptions)`.
pub fn refine_abs(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    let is = |p: P, e: &Expr| ask(&q(p, e), assumptions);
    let arg = expr.arg(0);
    if is(P::Real, arg) == Some(true) && is(P::Negative, arg) == Some(false) {
        // if it's nonnegative
        return Some(arg.clone());
    }
    if is(P::Negative, arg) == Some(true) {
        return Some(ops::neg(arg));
    }
    // arg is Mul
    if !arg.is_Mul() {
        return None;
    }
    let mut non_abs = Vec::new();
    let mut in_abs = Vec::new();
    for i in arg.args().iter().map(|a| refine(&ops::abs(a), assumptions)) {
        if i.is_cls(C::Abs) {
            in_abs.push(i.arg(0).clone());
        } else {
            non_abs.push(i);
        }
    }
    Some(ops::mul(&mul(non_abs), &call(C::Abs, vec![mul(in_abs)])))
}

/// `refine_Pow(expr, assumptions)`.
pub fn refine_pow(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    let given = |p: P, e: &Expr| ask(&q(p, e), assumptions) == Some(true);
    let one = s::one();
    let (base, exp) = (expr.arg(0), expr.arg(1));
    if base.is_cls(C::Abs) && given(P::Real, base.arg(0)) && given(P::Even, exp) {
        return Some(ops::pow(base.arg(0), exp));
    }
    if !given(P::Real, base) {
        return None;
    }
    if base.is_number() {
        if given(P::Even, exp) {
            return Some(ops::pow(&ops::abs(base), exp));
        }
        if given(P::Odd, exp) {
            let sign = call(C::Sign, vec![base.clone()]);
            return Some(ops::mul(&sign, &ops::pow(&ops::abs(base), exp)));
        }
    }
    if exp.is_a(Tag::Rational) && base.is_cls(C::Pow) {
        let e = ops::mul(base.arg(1), exp);
        return Some(ops::pow(&ops::abs(base.arg(0)), &e));
    }
    if !base.is_cls(C::NegativeOne) || !exp.is_Add() {
        return None;
    }

    // For powers of (-1) we can remove
    //  - even terms
    //  - pairs of odd terms
    //  - a single odd term + 1
    //  - A numerical constant N can be replaced with mod(N,2)
    let mut new = expr.clone();
    let (coeff, mut terms) = exp.as_coeff_add();
    let initial_number_of_terms = terms.len();
    let mut odd_terms = 0;
    terms.retain(|t| {
        if given(P::Even, t) {
            return false;
        }
        let odd = given(P::Odd, t);
        odd_terms += usize::from(odd);
        !odd
    });
    let two = Expr::integer(2);
    let new_coeff = if odd_terms % 2 == 1 {
        ops::rem(&ops::add(&coeff, &one), &two)
    } else {
        ops::rem(&coeff, &two)
    };
    if new_coeff != coeff || terms.len() < initial_number_of_terms {
        if !terms.contains(&new_coeff) {
            terms.push(new_coeff);
        }
        new = ops::pow(base, &crate::add::add(terms));
        if !new.is_Pow() {
            crate::error::not_ported("refine_Pow: a power of -1 that is a number");
        }
    }

    // Handle (-1)**((-1)**n/2 + m/2)
    let mut e2 = ops::mul(&two, new.arg(1));
    if given(P::Even, &e2) && e2.could_extract_minus_sign() {
        e2 = ops::mul(&e2, new.arg(0));
    }
    if e2.is_Add() {
        let (i, p) = (e2.arg(0), new_rawargs(&e2.args()[1..]));
        if p.is_Pow() && p.arg(0).is_cls(C::NegativeOne) && given(P::Integer, p.arg(1)) {
            let i = ops::div(&ops::add(i, &one), &two);
            let exp = if given(P::Even, &i) {
                p.arg(1).clone()
            } else if given(P::Odd, &i) {
                ops::add(p.arg(1), &one)
            } else {
                ops::add(p.arg(1), &i)
            };
            return Some(ops::pow(new.arg(0), &exp));
        }
    }
    (new != *expr).then_some(new)
}

/// `Add._new_rawargs(*args)`.
fn new_rawargs(args: &[Expr]) -> Expr {
    match args {
        [x] => x.clone(),
        args => crate::add::from_args(args.to_vec(), None),
    }
}

/// `refine_atan2(expr, assumptions)`.
pub fn refine_atan2(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    let (y, x) = (expr.arg(0), expr.arg(1));
    let given = |y_is: P, x_is: P| {
        ask(&and(vec![q(y_is, y), q(x_is, x)]), assumptions) == Some(true)
    };
    let atan = || call(C::Atan, vec![ops::div(y, x)]);
    let pi = s::pi();
    let half_pi = |pi: &Expr| ops::div(pi, &Expr::integer(2));
    Some(if given(P::Real, P::Positive) {
        atan()
    } else if given(P::Negative, P::Negative) {
        ops::sub(&atan(), &pi)
    } else if given(P::Positive, P::Negative) {
        ops::add(&atan(), &pi)
    } else if given(P::Zero, P::Negative) {
        pi
    } else if given(P::Positive, P::Zero) {
        half_pi(&pi)
    } else if given(P::Negative, P::Zero) {
        half_pi(&ops::neg(&pi))
    } else if given(P::Zero, P::Zero) {
        s::nan()
    } else {
        expr.clone()
    })
}

/// `refine_re(expr, assumptions)`.
pub fn refine_re(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    let arg = expr.arg(0);
    if ask(&q(P::Real, arg), assumptions) == Some(true) {
        return Some(arg.clone());
    }
    if ask(&q(P::Imaginary, arg), assumptions) == Some(true) {
        return Some(s::zero());
    }
    refine_reim(expr, assumptions)
}

/// `refine_im(expr, assumptions)`.
pub fn refine_im(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    let arg = expr.arg(0);
    if ask(&q(P::Real, arg), assumptions) == Some(true) {
        return Some(s::zero());
    }
    if ask(&q(P::Imaginary, arg), assumptions) == Some(true) {
        return Some(ops::mul(&ops::neg(&s::imaginary_unit()), arg));
    }
    refine_reim(expr, assumptions)
}

/// `refine_arg(expr, assumptions)`.
pub fn refine_arg(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    let rg = expr.arg(0);
    if ask(&q(P::Positive, rg), assumptions) == Some(true) {
        return Some(s::zero());
    }
    if ask(&q(P::Negative, rg), assumptions) == Some(true) {
        return Some(s::pi());
    }
    None
}

/// `_refine_reim(expr, assumptions)`.
fn refine_reim(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    let expanded = expr.expand(true, &Hints::flags(&[("complex", true)]));
    if expanded == *expr {
        return None;
    }
    let refined = refine(&expanded, assumptions);
    // Best to leave the expression as is
    (refined != expanded).then_some(refined)
}

/// `refine_sign(expr, assumptions)`.
pub fn refine_sign(expr: &Expr, assumptions: &Expr) -> Option<Expr> {
    let given = |p: P, e: &Expr| ask(&q(p, e), assumptions) == Some(true);
    let always = |p: P, e: &Expr| ask(&q(p, e), &s::true_()) == Some(true);
    let arg = expr.arg(0);
    if given(P::Zero, arg) {
        return Some(s::zero());
    }
    if always(P::Real, arg) {
        if given(P::Positive, arg) {
            return Some(s::one());
        }
        if given(P::Negative, arg) {
            return Some(s::negative_one());
        }
    }
    if always(P::Imaginary, arg) {
        let (_, arg_im) = arg.as_real_imag();
        if given(P::Positive, &arg_im) {
            return Some(s::imaginary_unit());
        }
        if given(P::Negative, &arg_im) {
            return Some(ops::neg(&s::imaginary_unit()));
        }
    }
    Some(expr.clone())
}
