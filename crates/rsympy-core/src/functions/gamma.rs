//! `sympy.functions.special.gamma_functions`: `gamma`, `loggamma`,
//! `polygamma`, `digamma`, `trigamma`, `lowergamma`, `uppergamma` and
//! `multigamma`.

mod series;

use rsympy_num::Int;

use crate::add::add;
use crate::assume::{fuzzy_and, fuzzy_not};
use crate::error::{ErrorKind, raise};
use crate::evalf::as_int_nonstrict as intlike;
use crate::expand::expand_func;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::combnumbers::harmonic;
use crate::functions::complexes::unpolarify;
use crate::functions::exponential::argument_index_error;
use crate::functions::factorials::{factorial, int, minus_one_to, no, rf, small, sqrt, yes};
use crate::functions::special::errors::{ei, erf, erfc, expint};
use crate::functions::special::hyper::meijerg;
use crate::functions::special::{evalfs, sum_over};
use crate::functions::zeta::{zeta, zeta1};
use crate::functions::{
    Head, HintValue, Hints, call, call_with, conjugate, cos, default_eval_is, exp, log, sin,
};
use crate::generated::ClassId as C;
use crate::numbers::{py_eq, s};
use crate::ops::{self, reflected};
use crate::symbol::dummy;

/// `gamma(x)`.
pub fn gamma(x: &Expr) -> Expr {
    call(C::Gamma, vec![x.clone()])
}

/// `loggamma(x)`.
pub fn loggamma(x: &Expr) -> Expr {
    call(C::Loggamma, vec![x.clone()])
}

/// `polygamma(n, z)`.
pub fn polygamma(n: &Expr, z: &Expr) -> Expr {
    call(C::Polygamma, vec![n.clone(), z.clone()])
}

/// `polygamma(0, z)`, which `digamma(z)` evaluates to.
pub fn digamma_of(z: &Expr) -> Expr {
    polygamma(&s::zero(), z)
}

/// `lowergamma(a, x)`.
pub fn lowergamma(a: &Expr, x: &Expr) -> Expr {
    call(C::Lowergamma, vec![a.clone(), x.clone()])
}

/// `uppergamma(a, x)`.
pub fn uppergamma(a: &Expr, x: &Expr) -> Expr {
    call(C::Uppergamma, vec![a.clone(), x.clone()])
}

/// `floor(x)`.
fn floor(x: &Expr) -> Expr {
    call(C::Floor, vec![x.clone()])
}

/// `log(2*pi)/2`.
fn half_log_2pi() -> Expr {
    log(&(int(2) * s::pi())) / 2
}

/// `x <= 0` as a truth value (raising for an undecided relation).
fn le_zero(x: &Expr) -> bool {
    ops::le(x, &s::zero()).truthy()
}

// ---------------------------------------------------------------------------
// gamma

/// The head of `gamma`.
pub struct GammaHead;

impl Head for GammaHead {
    fn class_id(&self) -> C {
        C::Gamma
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if !arg.is_Number() {
            return None;
        }
        if arg.is_cls(C::NaN) {
            return Some(s::nan());
        } else if arg.is_cls(C::Infinity) {
            return Some(s::infinity());
        } else if intlike(arg) {
            return Some(if yes(arg.is_positive()) {
                factorial(&(arg - 1))
            } else {
                s::complex_infinity()
            });
        } else if arg.is_Rational() && arg.q() == 2 {
            let mut n = small(&arg.p().abs(), "gamma") / 2;
            let positive = arg.p().is_positive();
            let mut coeff = Int::ONE;
            if !positive {
                n += 1;
                if n & 1 != 0 {
                    coeff = -coeff;
                }
            }
            let k = n;
            for i in (3..2 * k).step_by(2) {
                coeff = &coeff * &Int::from(i);
            }
            let two_n = int(Int::from(2).pow(n as u64));
            let root = sqrt(&s::pi());
            return Some(if positive {
                int(coeff) * root / two_n
            } else {
                two_n * root / int(coeff)
            });
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 1 {
            argument_index_error(e, argindex);
        }
        gamma(e.arg(0)) * digamma_of(e.arg(0))
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(gamma(&conjugate(e.arg(0))))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        match e.handler_owner(fact) {
            Some("gamma._eval_is_real") => {
                if yes(x.is_nonpositive()) && yes(x.is_integer()) {
                    return Some(false);
                }
                if intlike(x) && le_zero(x) {
                    return Some(false);
                }
                (yes(x.is_positive()) || yes(x.is_noninteger())).then_some(true)
            }
            Some("gamma._eval_is_positive") => {
                if yes(x.is_positive()) {
                    Some(true)
                } else if yes(x.is_noninteger()) {
                    floor(x).is_even()
                } else {
                    None
                }
            }
            _ => default_eval_is(e, fact),
        }
    }

    crate::series::hooks::series_hooks! {
        nseries = |e, x, n, logx, _| series::gamma_nseries(e, x, n, logx);
        leading_term = |e, x, _, _| series::gamma_leading_term(e, x);
    }
}

/// `gamma._eval_expand_func()`.
pub(crate) fn gamma_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let arg = e.arg(0);
    if arg.is_Rational() && arg.p().abs() > arg.q() {
        let x = crate::symbol::dummy(Some("x"), &[]);
        let (n, p) = arg.p().div_mod(&arg.q()).expect("q > 0");
        let shifted = gamma(&(&x + &int(n)));
        return gamma_expand_func(&shifted, _h).subs(&x, &Expr::rational(p, arg.q()));
    }
    if arg.is_Add() {
        let (mut coeff, mut tail) = arg.as_coeff_add();
        if coeff.truthy() && !coeff.is_Rational() {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'q'", coeff.class_name()),
            );
        }
        if coeff.truthy() && coeff.q() != 1 {
            let intpart = floor(&coeff);
            tail.insert(0, &coeff - &intpart);
            coeff = intpart;
        }
        let c = arg.is_commutative();
        let tail = crate::construct::assoc_from_args(C::Add, tail, Some(c));
        return gamma(&tail) * rf(&tail, &coeff);
    }
    gamma(arg)
}

/// `gamma._eval_rewrite_as_tractable(z)`: `exp(loggamma(z))`.
pub(crate) fn gamma_rewrite_tractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(exp(&loggamma(&args[0])))
}

/// `gamma._eval_rewrite_as_factorial(z)`: `factorial(z - 1)`.
pub(crate) fn gamma_rewrite_factorial(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(factorial(&(&args[0] - 1)))
}

// ---------------------------------------------------------------------------
// lowergamma and uppergamma

/// The head of `lowergamma`.
pub struct LowergammaHead;

/// The head of `uppergamma`.
pub struct UppergammaHead;

/// `S.NegativeOne**(-a)/factorial(-a)` times `c*pi*I*n`.
fn branch_term(c: i64, n: &Expr, a: &Expr) -> Expr {
    int(c) * s::pi() * s::imaginary_unit() * n * minus_one_to(&-a) / factorial(&-a)
}

/// `exp(2*pi*I*n*a)`.
fn branch_phase(n: &Expr, a: &Expr) -> Expr {
    exp(&(int(2) * s::pi() * s::imaginary_unit() * n * a))
}

/// `sum(x**k/factorial(k) for k in range(a))`, as one `Add`.
fn exp_sum(x: &Expr, a: &Expr) -> Expr {
    add((0..small(&a.p(), "lowergamma"))
        .map(|k| ops::pow(x, &int(k)) / factorial(&int(k)))
        .collect())
}

impl Head for LowergammaHead {
    fn class_id(&self) -> C {
        C::Lowergamma
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (a, x) = (&args[0], &args[1]);
        if x.is_cls(C::Zero) {
            return Some(s::zero());
        }
        let (nx, n) = x.extract_branch_factor();
        let n_zero = n.is_cls(C::Zero);
        if yes(a.is_integer()) && yes(a.is_positive()) {
            let nx = unpolarify(x, false);
            if nx != *x {
                return Some(lowergamma(a, &nx));
            }
        } else if yes(a.is_integer()) && yes(a.is_nonpositive()) {
            if !n_zero {
                return Some(branch_term(2, &n, a) + lowergamma(a, &nx));
            }
        } else if !n_zero {
            return Some(branch_phase(&n, a) * lowergamma(a, &nx));
        }

        // Special values.
        if a.is_Number() {
            if a.is_cls(C::One) {
                return Some(s::one() - exp(&-x));
            } else if a.is_cls(C::Half) {
                return Some(sqrt(&s::pi()) * erf(&sqrt(x)));
            } else if a.is_Integer() {
                let b = a - 1;
                if yes(b.is_positive()) {
                    return Some(factorial(&b) - exp(&-x) * factorial(&b) * exp_sum(x, a));
                }
            } else if (int(2) * a).is_Integer() {
                let half = s::half();
                if yes((a - 1).is_positive()) {
                    let terms = (1..small(&(a + &half).p(), "lowergamma"))
                        .map(|k| ops::pow(x, &(int(k) - &half)) / gamma(&(&half + k)))
                        .collect();
                    let first = lowergamma(&half, x) / sqrt(&s::pi());
                    return Some(gamma(a) * (first - exp(&-x) * add(terms)));
                }
                let end = Expr::rational(3, 2) - a;
                let terms = (1..small(&end.p(), "lowergamma"))
                    .map(|k| ops::pow(x, &(a + k - 1)) * gamma(a) / gamma(&(a + k)))
                    .collect();
                return Some(
                    minus_one_to(&(&half - a)) * s::pi() * erf(&sqrt(x)) / gamma(&(s::one() - a))
                        + exp(&-x) * add(terms),
                );
            }
        }
        yes(x.is_zero()).then(s::zero)
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (a, z) = (e.arg(0), e.arg(1));
        match argindex {
            2 => exp(&-unpolarify(z, false)) * ops::pow(z, &(a - 1)),
            1 => gamma(a) * digamma_of(a) - log(z) * uppergamma(a, z) - order_derivative_term(a, z),
            _ => argument_index_error(e, argindex),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        incomplete_conjugate(e)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("lowergamma._eval_is_zero") => yes(e.arg(1).is_zero()).then_some(true),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        Some(evalfs::incomplete_gamma(e, prec))
    }

    crate::series::hooks::series_hooks! {
        aseries = |e, n, args0, x, _| series::lowergamma_aseries(e, n, args0, x);
    }
}

/// `lowergamma._eval_conjugate` and `uppergamma._eval_conjugate`.
fn incomplete_conjugate(e: &Expr) -> Option<Expr> {
    let (a, x) = (e.arg(0), e.arg(1));
    (!x.is_cls(C::Zero) && !x.is_cls(C::NegativeInfinity))
        .then(|| call(e.cls(), vec![conjugate(a), conjugate(x)]))
}

/// `meijerg([], [1, 1], [0, 0, a], [], z)`.
fn order_derivative_term(a: &Expr, z: &Expr) -> Expr {
    let (one, zero) = (s::one(), s::zero());
    meijerg(
        &[],
        &[one.clone(), one],
        &[zero.clone(), zero, a.clone()],
        &[],
        z,
    )
}

/// `lowergamma._eval_rewrite_as_uppergamma(s, x)`.
pub(crate) fn lowergamma_rewrite_uppergamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(gamma(&args[0]) - uppergamma(&args[0], &args[1]))
}

impl Head for UppergammaHead {
    fn class_id(&self) -> C {
        C::Uppergamma
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (a, z) = (&args[0], &args[1]);
        let re_positive = || yes(crate::functions::re(a).is_positive());
        if z.is_Number() {
            if z.is_cls(C::NaN) {
                return Some(s::nan());
            } else if z.is_cls(C::Infinity) {
                return Some(s::zero());
            } else if yes(z.is_zero()) && re_positive() {
                return Some(gamma(a));
            }
        }

        // We extract branching information here. C/f lowergamma.
        let (nx, n) = z.extract_branch_factor();
        let n_zero = n.is_cls(C::Zero);
        if yes(a.is_integer()) && yes(a.is_positive()) {
            let nx = unpolarify(z, false);
            if *z != nx {
                return Some(uppergamma(a, &nx));
            }
        } else if yes(a.is_integer()) && yes(a.is_nonpositive()) {
            if !n_zero {
                return Some(branch_term(-2, &n, a) + uppergamma(a, &nx));
            }
        } else if !n_zero {
            let phase = branch_phase(&n, a);
            return Some(gamma(a) * (s::one() - &phase) + phase * uppergamma(a, &nx));
        }

        // Special values.
        if a.is_Number() {
            if a.is_cls(C::Zero) && yes(z.is_positive()) {
                return Some(-ei(&-z));
            } else if a.is_cls(C::One) {
                return Some(exp(&-z));
            } else if a.is_cls(C::Half) {
                return Some(sqrt(&s::pi()) * erfc(&sqrt(z)));
            } else if a.is_Integer() {
                let b = a - 1;
                if yes(b.is_positive()) {
                    return Some(exp(&-z) * factorial(&b) * exp_sum(z, a));
                }
                return Some(expint(&-&b, z) * ops::pow(&unpolarify(z, false), &(b + 1)));
            } else if (int(2) * a).is_Integer() {
                let half = s::half();
                if yes((a - 1).is_positive()) {
                    let terms = (0..small(&(a - &half).p(), "uppergamma"))
                        .map(|k| gamma(&(-&half - k)) * (-z).powi(k) / gamma(&(s::one() - a)))
                        .collect();
                    let sign = minus_one_to(&(a - Expr::rational(3, 2)));
                    return Some(
                        gamma(a) * erfc(&sqrt(z)) + sign * exp(&-z) * sqrt(z) * add(terms),
                    );
                }
                let terms = (0..small(&(&half - a).p(), "uppergamma"))
                    .map(|k| z.powi(k) * gamma(a) / gamma(&(a + k + 1)))
                    .collect();
                return Some(
                    minus_one_to(&(&half - a)) * s::pi() * erfc(&sqrt(z)) / gamma(&(s::one() - a))
                        - ops::pow(z, a) * exp(&-z) * add(terms),
                );
            }
        }
        if yes(a.is_zero()) && yes(z.is_positive()) {
            return Some(-ei(&-z));
        }
        (yes(z.is_zero()) && re_positive()).then(|| gamma(a))
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (a, z) = (e.arg(0), e.arg(1));
        match argindex {
            2 => -exp(&-unpolarify(z, false)) * ops::pow(z, &(a - 1)),
            1 => uppergamma(a, z) * log(z) + order_derivative_term(a, z),
            _ => argument_index_error(e, argindex),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        incomplete_conjugate(e)
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        Some(evalfs::incomplete_gamma(e, prec))
    }
}

/// `uppergamma._eval_rewrite_as_lowergamma(s, x)`.
pub(crate) fn uppergamma_rewrite_lowergamma(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(gamma(&args[0]) - lowergamma(&args[0], &args[1]))
}

/// `lowergamma._eval_rewrite_as_expint(s, x)`.
pub(crate) fn lowergamma_rewrite_expint(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a = &args[0];
    Some(if yes(a.is_integer()) && yes(a.is_nonpositive()) {
        e.clone()
    } else {
        e.rewrite("uppergamma").rewrite("expint")
    })
}

/// `uppergamma._eval_rewrite_as_expint(s, x)`.
pub(crate) fn uppergamma_rewrite_expint(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (a, x) = (&args[0], &args[1]);
    Some(expint(&(s::one() - a), x) * ops::pow(x, a))
}

/// `uppergamma._eval_rewrite_as_tractable(s, x)`.
pub(crate) fn uppergamma_rewrite_tractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(exp(&loggamma(&args[0])) - lowergamma(&args[0], &args[1]))
}

// ---------------------------------------------------------------------------
// polygamma

/// The head of `polygamma`.
pub struct PolygammaHead;

impl Head for PolygammaHead {
    fn class_id(&self) -> C {
        C::Polygamma
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (n, z) = (&args[0], &args[1]);
        if n.is_cls(C::NaN) || z.is_cls(C::NaN) {
            return Some(s::nan());
        } else if z.is_cls(C::Infinity) {
            return Some(if yes(n.is_zero()) {
                s::infinity()
            } else {
                s::zero()
            });
        } else if z.is_Integer() && !z.p().is_positive() {
            return Some(s::complex_infinity());
        } else if n.is_cls(C::NegativeOne) {
            return Some(loggamma(z) - half_log_2pi());
        } else if yes(n.is_zero()) {
            if z.is_cls(C::NegativeInfinity)
                || z.extract_multiplicatively(&s::imaginary_unit())
                    .is_some_and(|c| c.is_cls(C::Infinity) || c.is_cls(C::NegativeInfinity))
            {
                return Some(s::infinity());
            } else if z.is_Integer() {
                return Some(harmonic(&(z - 1)) - s::euler_gamma());
            } else if z.is_Rational() && z.q() <= 6 {
                // only expand for small denominators to avoid creating long expressions
                let e = call_with(C::Polygamma, vec![s::zero(), z.clone()], Some(false));
                return Some(expand_func(&e, true));
            }
        } else if yes(n.is_integer()) && yes(n.is_nonnegative()) {
            let nz = unpolarify(z, false);
            if *z != nz {
                return Some(polygamma(n, &nz));
            }
            let n1 = n + 1;
            if z.is_Integer() {
                return Some(minus_one_to(&n1) * factorial(n) * zeta(&n1, z));
            } else if z.is_cls(C::Half) {
                return Some(
                    minus_one_to(&n1) * factorial(n) * (ops::pow(&int(2), &n1) - 1) * zeta1(&n1),
                );
            }
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 2 {
            argument_index_error(e, argindex);
        }
        polygamma(&(e.arg(0) + 1), e.arg(1))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let (n, z) = (e.arg(0), e.arg(1));
        match e.handler_owner(fact) {
            Some("polygamma._eval_is_real") => {
                (yes(n.is_positive()) && yes(z.is_positive())).then_some(true)
            }
            Some("polygamma._eval_is_complex") => {
                let is_negative_integer = fuzzy_and([z.is_negative(), z.is_integer()]);
                fuzzy_and([z.is_complex(), fuzzy_not(is_negative_integer)])
            }
            Some("polygamma._eval_is_positive") => {
                if yes(n.is_positive()) {
                    if yes(n.is_odd()) && yes(z.is_real()) {
                        return Some(true);
                    }
                    if yes(n.is_even()) && yes(z.is_positive()) {
                        return Some(false);
                    }
                }
                None
            }
            Some("polygamma._eval_is_negative") => {
                if yes(n.is_positive()) {
                    if yes(n.is_even()) && yes(z.is_positive()) {
                        return Some(true);
                    }
                    if yes(n.is_odd()) && yes(z.is_real()) {
                        return Some(false);
                    }
                }
                None
            }
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        use rsympy_mpf::ctx as mp;
        if !e.args().iter().all(Expr::is_number) {
            return None;
        }
        let s_ = mpmath_arg(e.arg(0), prec + 12);
        let z = mpmath_arg(e.arg(1), prec + 12);
        if mp::isint(&z, false) && mp::isnpint(&z) {
            return Some(s::complex_infinity());
        }
        if !(mp::isint(&s_, false) && matches!(&s_, mp::Value::Mpf(m) if m.sign == 0)) {
            return Some(evalfs::polygamma(e.arg(0), e.arg(1), prec));
        }
        let res = mp::workprec(prec + 12, || rsympy_mpf::ctx_gamma::psi(&s_, &z));
        let res = res.unwrap_or_else(|e| crate::error::raise_ctx(e));
        Some(crate::evalf::from_mpmath(&res, prec))
    }

    crate::series::hooks::series_hooks! {
        leading_term = |e, x, logx, _| series::polygamma_leading_term(e, x, logx);
        aseries = series::polygamma_aseries;
    }
}

/// `x._to_mpmath(prec)` as an mpmath number.
pub(crate) fn mpmath_arg(x: &Expr, prec: i64) -> rsympy_mpf::ctx::Value {
    use crate::evalf::Mpm;
    use rsympy_mpf::ctx as mp;
    match crate::evalf::to_mpmath(x, prec, true) {
        Mpm::Int(i) => mp::convert_int(&i),
        Mpm::Mpf(m) => mp::Value::Mpf(m),
        Mpm::Mpc(re, im) => mp::Value::Mpc((re, im)),
    }
}

/// `polygamma._eval_expand_func()`.
pub(crate) fn polygamma_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (n, mut z) = (e.arg(0).clone(), e.arg(1).clone());
    let zero = s::zero();

    if n.is_Integer() && !n.p().is_negative() {
        if z.is_Add() {
            let coeff = z.arg(0).clone();
            if coeff.is_Integer() {
                let e = -(&n + 1);
                let c = small(&coeff.p(), "polygamma._eval_expand_func");
                let tail = if c > 0 {
                    add((1..=c).map(|i| ops::pow(&(&z - i), &e)).collect())
                } else {
                    -add((0..-c).map(|i| ops::pow(&(&z + i), &e)).collect())
                };
                return polygamma(&n, &(&z - &coeff)) + minus_one_to(&n) * factorial(&n) * tail;
            }
        } else if z.is_Mul() {
            let (coeff, rest) = crate::mul::as_two_terms(&z);
            z = rest;
            if coeff.is_Integer() && coeff.p().is_positive() {
                let c = small(&coeff.p(), "polygamma._eval_expand_func");
                let tail = add((0..c)
                    .map(|i| polygamma(&n, &(&z + &Expr::rational(i, coeff.p()))))
                    .collect());
                return if n.is_cls(C::Zero) {
                    tail / &coeff + log(&coeff)
                } else {
                    tail / ops::pow(&coeff, &(&n + 1))
                };
            }
            z = z * coeff;
        }
    }

    if py_eq(&n, &zero) && z.is_Rational() {
        let (p, q) = (int(z.p()), int(z.q()));
        let pi = s::pi();
        // Reference:
        //   Values of the polygamma functions at rational arguments, J. Choi, 2007
        let cot = call(C::Cot, vec![&p * &pi / &q]);
        let terms = (1..small(&z.q(), "polygamma._eval_expand_func"))
            .map(|k| {
                let c = cos(&(int(2 * k) * &pi * &p / &q));
                let sn = sin(&(reflected::mul(&int(k), &pi) / &q));
                c * log(&(int(2) * sn))
            })
            .collect();
        let part_1 = -s::euler_gamma() - &pi * &cot / 2 - log(&q) + add(terms);
        if z.p().is_positive() {
            let n = floor(&z);
            let z0 = &z - &n;
            let t = (0..small(&n.p(), "polygamma._eval_expand_func"))
                .map(|k| s::one() / (&z0 + k))
                .collect();
            return part_1 + add(t);
        } else if z.p().is_negative() {
            let n = floor(&(s::one() - &z));
            let z0 = &z + &n;
            let t = (0..small(&n.p(), "polygamma._eval_expand_func"))
                .map(|k| s::one() / (&z0 - 1 - k))
                .collect();
            return part_1 - add(t);
        }
    }

    if py_eq(&n, &s::negative_one()) {
        return loggamma(&z) - half_log_2pi();
    }
    if no(n.is_integer()) || no(n.is_nonnegative()) {
        let sym = dummy(Some("s"), &[]);
        let n1 = &n + 1;
        let dzt = zeta(&sym, &z).diff(&sym).subs(&sym, &n1);
        let m = -&n;
        return (dzt + (s::euler_gamma() + digamma_of(&m)) * zeta(&n1, &z)) / gamma(&m);
    }
    polygamma(&n, &z)
}

/// `polygamma._eval_rewrite_as_zeta(n, z)`.
pub(crate) fn polygamma_rewrite_zeta(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n, z) = (&args[0], &args[1]);
    let n1 = n + 1;
    (yes(n.is_integer()) && yes(n.is_positive()))
        .then(|| minus_one_to(&n1) * factorial(n) * zeta(&n1, z))
}

/// `polygamma._eval_rewrite_as_harmonic(n, z)`.
pub(crate) fn polygamma_rewrite_harmonic(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n, z) = (&args[0], &args[1]);
    if !yes(n.is_integer()) {
        return None;
    }
    Some(if yes(n.is_zero()) {
        harmonic(&(z - 1)) - s::euler_gamma()
    } else {
        let n1 = n + 1;
        let h = call(C::Harmonic, vec![z - 1, n1.clone()]);
        minus_one_to(&n1) * factorial(n) * (zeta1(&n1) - h)
    })
}

// ---------------------------------------------------------------------------
// digamma and trigamma

/// The head of `digamma` (`polygamma(0, z)`) and `trigamma`
/// (`polygamma(1, z)`).
pub struct GammaOrderHead(pub C);

/// `polygamma(order, e.args[0])` for an unevaluated `digamma` or `trigamma`.
fn as_polygamma(e: &Expr) -> Expr {
    polygamma(&int(i64::from(e.is_cls(C::Trigamma))), e.arg(0))
}

impl Head for GammaOrderHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let order = i64::from(self.0 == C::Trigamma);
        Some(polygamma(&int(order), &args[0]))
    }

    /// `polygamma(order, z).fdiff()`, whose argument index is 2 whatever
    /// `argindex` was.
    fn fdiff(&self, e: &Expr, _argindex: usize) -> Expr {
        let p = as_polygamma(e);
        if !p.is_cls(C::Polygamma) {
            // (polygamma never evaluates to another function here)
            raise(
                ErrorKind::AttributeError,
                format!("{:?} object has no attribute 'fdiff'", p.cls()),
            );
        }
        PolygammaHead.fdiff(&p, 2)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some(
                "digamma._eval_is_real"
                | "digamma._eval_is_positive"
                | "digamma._eval_is_negative"
                | "trigamma._eval_is_real"
                | "trigamma._eval_is_positive"
                | "trigamma._eval_is_negative",
            ) => as_polygamma(e).is(fact),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let nprec = rsympy_mpf::prec_to_dps(prec);
        Some(crate::evalf::evalf(&as_polygamma(e), nprec))
    }

    crate::series::hooks::series_hooks! {
        leading_term = |e, x, _, _| series::gamma_order_leading_term(e, x);
        aseries = series::gamma_order_aseries;
    }
}

/// `digamma._eval_expand_func` and `trigamma._eval_expand_func`:
/// `polygamma(order, z).expand(func=True)`.
pub(crate) fn digamma_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let mut h = Hints::default();
    h.set("func", HintValue::Bool(true));
    as_polygamma(e).expand(true, &h)
}

/// `digamma._eval_rewrite_as_polygamma(z)` (and `trigamma`'s).
pub(crate) fn digamma_rewrite_polygamma(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(as_polygamma(e))
}

/// `digamma._eval_rewrite_as_harmonic(z)`.
pub(crate) fn digamma_rewrite_harmonic(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(harmonic(&(&args[0] - 1)) - s::euler_gamma())
}

/// `trigamma._eval_rewrite_as_zeta(z)`: `zeta(2, z)`.
pub(crate) fn trigamma_rewrite_zeta(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(zeta(&int(2), &args[0]))
}

/// `trigamma._eval_rewrite_as_harmonic(z)`.
pub(crate) fn trigamma_rewrite_harmonic(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let h = call(C::Harmonic, vec![&args[0] - 1, int(2)]);
    Some(-h + s::pi().powi(2) / 6)
}

// ---------------------------------------------------------------------------
// loggamma

/// The head of `loggamma`.
pub struct LoggammaHead;

impl Head for LoggammaHead {
    fn class_id(&self) -> C {
        C::Loggamma
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let z = &args[0];
        if yes(z.is_integer()) {
            if yes(z.is_nonpositive()) {
                return Some(s::infinity());
            } else if yes(z.is_positive()) {
                return Some(log(&gamma(z)));
            }
        } else if yes(z.is_rational()) {
            let (p, q) = z.as_numer_denom();
            // Half-integral values:
            if yes(p.is_positive()) && py_eq(&q, &int(2)) {
                let g = sqrt(&s::pi()) * ops::pow(&int(2), &(s::one() - &p)) * gamma(&p);
                return Some(log(&(g / gamma(&((&p + 1) * s::half())))));
            }
        }

        if z.is_cls(C::Infinity) {
            Some(s::infinity())
        } else if ops::abs(z).is_cls(C::Infinity) {
            Some(s::complex_infinity())
        } else if z.is_cls(C::NaN) {
            Some(s::nan())
        } else {
            None
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 1 {
            argument_index_error(e, argindex);
        }
        digamma_of(e.arg(0))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let z = e.arg(0);
        match e.handler_owner(fact) {
            Some("loggamma._eval_is_real") => {
                if yes(z.is_positive()) {
                    Some(true)
                } else if yes(z.is_nonpositive()) {
                    Some(false)
                } else {
                    None
                }
            }
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let z = e.arg(0);
        (!z.is_cls(C::Zero) && !z.is_cls(C::NegativeInfinity)).then(|| loggamma(&conjugate(z)))
    }

    crate::series::hooks::series_hooks! {
        nseries = |e, x, n, logx, _| series::loggamma_nseries(e, x, n, logx);
        aseries = series::loggamma_aseries;
    }
}

/// `loggamma._eval_expand_func()`.
pub(crate) fn loggamma_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let z = e.arg(0);
    if z.is_Rational() {
        // General rational arguments (u + p/q)
        // Split z as n + p/q with p < q
        let (n, p) = z.p().div_mod(&z.q()).expect("q > 0");
        if p.is_positive() {
            let (n, p, q) = (int(n), int(p), int(z.q()));
            let first = loggamma(&(&p / &q));
            let k = dummy(Some("k"), &[]);
            let one = s::one();
            if n.is_cls(C::Zero) {
                return first;
            } else if n.p().is_positive() {
                let term = log(&((&k - 1) * &q + p));
                return first - &n * log(&q) + sum_over(&term, &k, &one, &n);
            }
            let term = log(&(&k * &q - p));
            return first - &n * log(&q) + s::pi() * s::imaginary_unit() * &n
                - sum_over(&term, &k, &one, &-&n);
        }
    }
    e.clone()
}

/// `loggamma._eval_rewrite_as_intractable(z)`: `log(gamma(z))`.
pub(crate) fn loggamma_rewrite_intractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(log(&gamma(&args[0])))
}

// ---------------------------------------------------------------------------
// multigamma

/// The head of `multigamma`.
pub struct MultigammaHead;

impl Head for MultigammaHead {
    fn class_id(&self) -> C {
        C::Multigamma
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (x, p) = (&args[0], &args[1]);
        if no(p.is_positive()) || no(p.is_integer()) {
            raise(
                ErrorKind::ValueError,
                "Order parameter p must be positive integer.",
            );
        }
        let k = dummy(Some("k"), &[]);
        let factor = gamma(&(x + (s::one() - &k) / 2));
        let limits = crate::containers::tuple(vec![k, s::one(), p.clone()]);
        let product = crate::concrete::with_limits(C::Product, &factor, &[limits]);
        let power = ops::pow(&s::pi(), &(p * (p - 1) / 4));
        Some((power * product).doit(&Hints::default()))
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex != 2 {
            argument_index_error(e, argindex);
        }
        let (x, p) = (e.arg(0), e.arg(1));
        let k = dummy(Some("k"), &[]);
        let term = digamma_of(&(x + (s::one() - &k) / 2));
        call(C::Multigamma, vec![x.clone(), p.clone()]) * sum_over(&term, &k, &s::one(), p)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        if e.handler_owner(fact) != Some("multigamma._eval_is_real") {
            return default_eval_is(e, fact);
        }
        let (x, p) = (e.arg(0), e.arg(1));
        let y = int(2) * x;
        // (`(y <= (p - 1)) is True` never holds for a SymPy object, but the
        // relation is made)
        let below = || ops::le(&y, &(p - 1));
        if yes(y.is_integer()) {
            below();
        }
        if intlike(&y) && below().truthy() {
            return Some(false);
        }
        (ops::gt(&y, &(p - 1)).truthy() || yes(y.is_noninteger())).then_some(true)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(
            C::Multigamma,
            vec![conjugate(e.arg(0)), e.arg(1).clone()],
        ))
    }
}
