//! `tan` and `cot`.

use rsympy_num::Int;

use super::*;

/// The head of `tan`.
pub struct TanHead;

impl Head for TanHead {
    fn class_id(&self) -> C {
        C::Tan
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        tan_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            s::one() + e.powi(2)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Atan)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        if !e
            .handler_owner(fact)
            .is_some_and(|o| o.starts_with("tan._eval_is_"))
        {
            return trig_eval_is(e, fact);
        }
        let x = e.arg(0);
        let real_off_pole =
            || yes(x.is_real()) && (x / s::pi() - s::half()).is_integer() == Some(false);
        match fact {
            // FIXME: currently tan(pi/2) return zoo
            Fact::ExtendedReal => x.is_extended_real(),
            Fact::Real | Fact::Complex => real_off_pole().then_some(true),
            Fact::Finite => (real_off_pole() || yes(x.is_imaginary())).then_some(true),
            Fact::Zero => {
                let (rest, pi_mult) = peeloff_pi(x);
                if yes(rest.is_zero()) {
                    return pi_mult.is_integer();
                }
                None
            }
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(tan(&conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        let (re, im) = trig_as_real_imag(e, deep, hints);
        if !im.truthy() {
            return Some((tan(&re), s::zero()));
        }
        let (re2, im2) = (int(2) * re, int(2) * im);
        let denom = cos(&re2) + cosh(&im2);
        Some((sin(&re2) / &denom, sinh(&im2) / &denom))
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        nseries = series::nseries;
        leading_term = series::leading_term;
    }
}

/// `tan(n*pi/10)` for `n` in 1..=4: the `table10` of `tan.eval`.
fn table10(n: i64) -> Expr {
    let s5 = sqrt(&int(5));
    sqrt(&match n {
        1 => int(1) - int(2) * s5 / 5,
        2 => int(5) - int(2) * s5,
        3 => int(1) + int(2) * s5 / 5,
        _ => int(5) + int(2) * s5,
    })
}

/// `cos(narg), cos(narg - pi/2)`, when neither stays a `cos`.
fn cos_sin_values(narg: &Expr) -> Option<(Expr, Expr)> {
    let (c, s) = (cos(narg), cos(&(narg - pi_times(1, 2))));
    (!c.is_cls(C::Cos) && !s.is_cls(C::Cos)).then_some((c, s))
}

/// The part of `tan.eval` and `cot.eval` for a Rational `pi_coeff` that is
/// not an integer; the outer `None` goes on with the rest of `eval`.
fn eval_at_pi_multiple(arg: &Expr, pi_coeff: &Expr, is_tan: bool) -> Option<Option<Expr>> {
    let func = if is_tan { tan } else { cot };
    let pi = s::pi();
    let q = pi_coeff.q();
    let p = pi_coeff.p().py_mod(&q).expect("q > 0");
    let small_q = q.as_i64();

    // ensure simplified results are returned for n*pi/5, n*pi/10
    if matches!(small_q, Some(5 | 10)) {
        if !is_tan {
            return Some(Some(tan(&(pi_times(1, 2) - arg))));
        }
        let n = 10 * p.as_i64().expect("p < q") / small_q.expect("5 or 10");
        return Some(Some(if n > 5 { -table10(10 - n) } else { table10(n) }));
    }
    let even_q = q.py_mod(&Int::small(2)).expect("2 > 0").is_zero();
    if even_q && (is_tan || q > Int::small(2)) {
        let narg = pi_coeff * &pi * 2;
        if let Some((cresult, sresult)) = cos_sin_values(&narg) {
            if is_tan && sresult.is_cls(C::Zero) {
                return Some(Some(s::complex_infinity()));
            }
            let (a, b) = (s::one() / &sresult, cresult / &sresult);
            return Some(Some(if is_tan { a - b } else { a + b }));
        }
    }
    if let Some((a, b)) = small_q.and_then(table2) {
        let part = |k: i64| func(&(Expr::integer(p.clone()) * &pi / k));
        let (nvala, nvalb) = (part(a), part(b));
        let prod = s::one() + &nvala * &nvalb;
        return Some(Some(if is_tan {
            (nvala - nvalb) / prod
        } else {
            prod / (nvalb - nvala)
        }));
    }
    let narg = (ops::rem(&(pi_coeff + s::half()), &s::one()) - s::half()) * &pi;
    // see cos() to specify which expressions should  be
    // expanded automatically in terms of radicals
    if let Some((cresult, sresult)) = cos_sin_values(&narg) {
        let (num, den) = if is_tan {
            (sresult, cresult)
        } else {
            (cresult, sresult)
        };
        if den.is_cls(C::Zero) {
            return Some(Some(s::complex_infinity()));
        }
        return Some(Some(num / den));
    }
    (narg != *arg).then(|| Some(func(&narg)))
}

/// `tan.eval(arg)`.
fn tan_eval(arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if yes(arg.is_zero()) {
            return Some(s::zero());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(crate::accumbounds::whole());
        }
    }

    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }

    if arg.is_cls(C::AccumulationBounds) {
        let poles = [pi_times(1, 2), pi_times(3, 2)];
        let (min, max, meets) = shifted_bounds(arg, &s::pi(), &[&poles]);
        return Some(if meets[0] {
            crate::accumbounds::whole()
        } else {
            crate::accumbounds::new(&tan(&min), &tan(&max))
        });
    }

    if arg.could_extract_minus_sign() {
        return Some(-tan(&-arg));
    }

    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        return Some(s::imaginary_unit() * call(C::Tanh, vec![i_coeff]));
    }

    if let Some(pi_coeff) = pi_coeff(arg) {
        if yes(pi_coeff.is_integer()) {
            return Some(s::zero());
        }

        if !pi_coeff.is_Rational() {
            let narg = &pi_coeff * s::pi();
            return (narg != *arg).then(|| tan(&narg));
        }

        if let Some(v) = eval_at_pi_multiple(arg, &pi_coeff, true) {
            return v;
        }
    }

    if arg.is_Add() {
        let (x, m) = peeloff_pi(arg);
        if m.truthy() {
            let tanm = tan(&(m * s::pi()));
            return Some(if tanm.is_cls(C::ComplexInfinity) {
                -cot(&x)
            } else {
                tan(&x) // tanm == 0
            });
        }
    }

    if yes(arg.is_zero()) {
        return Some(s::zero());
    }

    let one = s::one();
    let x = arg.args().first()?;
    Some(match arg.cls() {
        C::Atan => x.clone(),
        C::Atan2 => x / arg.arg(1),
        C::Asin => x / sqrt(&(one - sq(x))),
        C::Acos => sqrt(&(one - sq(x))) / x,
        C::Acot => one / x,
        C::Acsc => &one / (sqrt(&(&one - &one / sq(x))) * x),
        C::Asec => sqrt(&(&one - &one / sq(x))) * x,
        _ => return None,
    })
}

/// The head of `cot`.
pub struct CotHead;

impl Head for CotHead {
    fn class_id(&self) -> C {
        C::Cot
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        cot_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            s::negative_one() - e.powi(2)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn inverse(&self, _e: &Expr, _argindex: usize) -> FunctionClass {
        FunctionClass::Defined(C::Acot)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        if !e
            .handler_owner(fact)
            .is_some_and(|o| o.starts_with("cot._eval_is_"))
        {
            return trig_eval_is(e, fact);
        }
        let x = e.arg(0);
        let real_off_pole = || yes(x.is_real()) && (x / s::pi()).is_integer() == Some(false);
        match fact {
            Fact::ExtendedReal => x.is_extended_real(),
            Fact::Real | Fact::Complex => real_off_pole().then_some(true),
            Fact::Finite => (real_off_pole() || yes(x.is_imaginary())).then_some(true),
            Fact::Zero => {
                let (rest, pimult) = peeloff_pi(x);
                if pimult.truthy() && yes(rest.is_zero()) {
                    return (pimult - s::half()).is_integer();
                }
                None
            }
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(cot(&conjugate(e.arg(0))))
    }

    fn as_real_imag(&self, e: &Expr, deep: bool, hints: &Hints) -> RealImag {
        let (re, im) = trig_as_real_imag(e, deep, hints);
        if !im.truthy() {
            return Some((cot(&re), s::zero()));
        }
        let (re2, im2) = (int(2) * re, int(2) * im);
        let denom = cos(&re2) - cosh(&im2);
        Some((-sin(&re2) / &denom, sinh(&im2) / &denom))
    }

    fn eval_subs(&self, e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
        let arg = e.arg(0);
        let argnew = arg.subs(old, new);
        // (what a Float makes of pi is no integer, unless it is 0)
        let float = argnew.is_cls(C::Float) && argnew.truthy();
        if *arg != argnew && !float && yes((&argnew / s::pi()).is_integer()) {
            return Some(s::complex_infinity());
        }
        Some(cot(&argnew))
    }

    crate::series::hooks::series_hooks! {
        taylor_term = series::taylor_term;
        nseries = series::nseries;
        leading_term = series::leading_term;
    }
}

/// `cot.eval(arg)`.
fn cot_eval(arg: &Expr) -> Option<Expr> {
    if arg.is_Number() {
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        }
        if yes(arg.is_zero()) {
            return Some(s::complex_infinity());
        } else if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
            return Some(crate::accumbounds::whole());
        }
    }

    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    }

    if arg.is_cls(C::AccumulationBounds) {
        return Some(-tan(&(arg + pi_times(1, 2))));
    }

    if arg.could_extract_minus_sign() {
        return Some(-cot(&-arg));
    }

    if let Some(i_coeff) = imaginary_unit_as_coefficient(arg) {
        return Some(-s::imaginary_unit() * call(C::Coth, vec![i_coeff]));
    }

    if let Some(pi_coeff) = pi_coeff(arg) {
        if yes(pi_coeff.is_integer()) {
            return Some(s::complex_infinity());
        }

        if !pi_coeff.is_Rational() {
            let narg = &pi_coeff * s::pi();
            return (narg != *arg).then(|| cot(&narg));
        }

        if let Some(v) = eval_at_pi_multiple(arg, &pi_coeff, false) {
            return v;
        }
    }

    if arg.is_Add() {
        let (x, m) = peeloff_pi(arg);
        if m.truthy() {
            let cotm = cot(&(m * s::pi()));
            return Some(if cotm.is_cls(C::ComplexInfinity) {
                cot(&x)
            } else {
                -tan(&x) // cotm == 0
            });
        }
    }

    if yes(arg.is_zero()) {
        return Some(s::complex_infinity());
    }

    let one = s::one();
    let x = arg.args().first()?;
    Some(match arg.cls() {
        C::Acot => x.clone(),
        C::Atan => one / x,
        C::Atan2 => arg.arg(1) / x,
        C::Asin => sqrt(&(one - sq(x))) / x,
        C::Acos => x / sqrt(&(one - sq(x))),
        C::Acsc => sqrt(&(&one - &one / sq(x))) * x,
        C::Asec => &one / (sqrt(&(&one - &one / sq(x))) * x),
        _ => return None,
    })
}
