//! `sympy.functions.elementary.complexes`: `re`, `im`, `sign`, `Abs`,
//! `arg`, `conjugate`, `transpose`, `adjoint`, and the polar numbers
//! (`polar_lift`, `periodic_argument`, `unbranched_argument`,
//! `principal_branch`, `polarify`, `unpolarify`).
//!
//! The series methods and `sign._eval_simplify`
//! are not ported, nor are results that need `Piecewise`, `Heaviside` or
//! `DiracDelta`.

mod series;
use std::cell::RefCell;
use std::collections::HashMap;

use crate::add::add;
use crate::assume::{fuzzy_not, fuzzy_or};
use crate::basic::{Pattern, SubsArgs, atoms, has};
use crate::complexparts::RealImag;
use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::exprtools::{factor_terms, py_ge, py_gt};
use crate::facts::Fact;
use crate::functions::exponential::{argument_index_error, equal_zero, is_exp};
use crate::functions::{
    Head, Hints, abs, adjoint, arg, call, call_with, conjugate, default_eval_is, eval_adjoint_of,
    eval_conjugate_of, eval_transpose_of, exp, head_of, im, log, re, sign, transpose,
};
use crate::generated::{ClassId as C, Method, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::power::pow;

fn i() -> Expr {
    s::imaginary_unit()
}

/// `x is True` for a fact.
fn yes(x: Option<bool>) -> bool {
    x == Some(true)
}

/// `self.as_coefficient(expr)`: `c` with `self == c*expr` and no `expr` in
/// `c`, or `None`.
pub fn as_coefficient(e: &Expr, expr: &Expr) -> Option<Expr> {
    let r = e.extract_multiplicatively(expr)?;
    (r.truthy() && !r.has(expr)).then_some(r)
}

/// `S.One` or `S.NegativeOne`.
fn is_unit(e: &Expr) -> bool {
    e.is_Number()
        && (crate::numbers::py_eq(e, &s::one()) || crate::numbers::py_eq(e, &s::negative_one()))
}

// ---------------------------------------------------------------------------
// re and im

/// The head of `re`.
pub struct ReHead;

/// The head of `im`.
pub struct ImHead;

/// The class, its first argument, its period (of polar numbers), and the
/// state `eval` can depend on.
type PartKey = (C, Expr, Option<Expr>, bool, bool);

thread_local! {
    static PARTS: RefCell<HashMap<PartKey, Option<Expr>>> = RefCell::new(HashMap::new());
}

/// How many values the cache holds before it starts anew.
const PARTS_MAX: usize = 2000;

/// `clear_cache()`, for the values that [`cached`] keeps.
pub(crate) fn clear_parts() {
    PARTS.with(|c| c.borrow_mut().clear());
}

/// `eval` under the `@cacheit` of `Application.__new__`. The parts of nested
/// sums and powers ask for each other again and again, so without the cache
/// the work grows exponentially. The arguments of complex numbers need
/// their numeric values, and integrals by G-functions ask for the same ones
/// at every step.
fn cached(
    cls: C,
    arg: &Expr,
    period: Option<&Expr>,
    eval: impl FnOnce() -> Option<Expr>,
) -> Option<Expr> {
    if arg.is_Atom() || !ctx::evaluate() {
        return eval();
    }
    let (powers, distribute) = (ctx::exp_is_pow(), ctx::distribute());
    let key = (cls, arg.clone(), period.cloned(), powers, distribute);
    if let Some(v) = PARTS.with(|c| c.borrow().get(&key).cloned()) {
        return v;
    }
    let v = eval();
    PARTS.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() >= PARTS_MAX {
            c.clear();
        }
        c.insert(key, v.clone());
    });
    v
}

fn re_im_cached(arg: &Expr, imag: bool) -> Option<Expr> {
    let cls = if imag { C::Im } else { C::Re };
    cached(cls, arg, None, || re_im_eval(arg, imag))
}

/// `re.eval(arg)` (`imag` false) and `im.eval(arg)`, which differ in what
/// they do with each term.
fn re_im_eval(arg: &Expr, imag: bool) -> Option<Expr> {
    if arg.is_cls(C::NaN) || arg.is_cls(C::ComplexInfinity) {
        return Some(s::nan());
    } else if yes(arg.is_extended_real()) {
        return Some(if imag { s::zero() } else { arg.clone() });
    } else if yes(arg.is_imaginary()) || yes(ops::mul(&i(), arg).is_extended_real()) {
        return Some(if imag {
            ops::mul(&ops::neg(&i()), arg)
        } else {
            s::zero()
        });
    } else if arg.is_Matrix() {
        let (re, im) = crate::matrices::expressions::as_real_imag(arg);
        return Some(if imag { im } else { re });
    } else if arg.is_cls(C::Conjugate) {
        let a = arg.arg(0);
        return Some(if imag { ops::neg(&im(a)) } else { re(a) });
    }

    let (mut included, mut reverted, mut excluded) = (Vec::new(), Vec::new(), Vec::new());
    let args = arg.add_args();
    let n = args.len();
    for term in args {
        let coeff = as_coefficient(&term, &i());

        if let Some(coeff) = coeff {
            if !yes(coeff.is_extended_real()) {
                reverted.push(coeff);
            } else if imag {
                excluded.push(coeff);
            }
        } else if !term.has(&i()) && yes(term.is_extended_real()) {
            // (its imaginary part is 0)
            if !imag {
                excluded.push(term);
            }
        } else {
            // Try to do some advanced expansion.  If
            // impossible, don't try to do re(arg) again
            // (because this is what we are trying to do now).
            let hints = Hints(vec![(
                "ignore".to_string(),
                crate::functions::HintValue::Expr(arg.clone()),
            )]);
            match term.as_real_imag_with(true, &hints) {
                Some((r, m)) => excluded.push(if imag { m } else { r }),
                None => included.push(term),
            }
        }
    }

    if n != included.len() {
        let (a, b, c) = (add(included), add(reverted), add(excluded));
        return Some(if imag {
            ops::add(&ops::add(&im(&a), &re(&b)), &c)
        } else {
            ops::add(&ops::sub(&re(&a), &im(&b)), &c)
        });
    }
    None
}

/// `_eval_is_algebraic`, `_eval_is_zero`, `_eval_is_finite`,
/// `_eval_is_complex` of `re` and `im`.
fn re_im_eval_is(e: &Expr, fact: Fact, owner: &str) -> Option<bool> {
    let a = e.arg(0);
    match e.handler_owner(fact) {
        Some(o) if o.starts_with(owner) => {}
        _ => return default_eval_is(e, fact),
    }
    match fact {
        Fact::Algebraic => a.is_algebraic(),
        // is_imaginary implies nonzero
        Fact::Zero if e.is_cls(C::Re) => fuzzy_or([a.is_imaginary(), a.is_zero()]),
        Fact::Zero => a.is_extended_real(),
        Fact::Finite | Fact::Complex => yes(a.is_finite()).then_some(true),
        _ => default_eval_is(e, fact),
    }
}

/// `re._eval_derivative(x)` and `im._eval_derivative(x)`: `this` the
/// function itself, `other` the other one.
fn re_im_eval_derivative(
    e: &Expr,
    x: &Expr,
    this: fn(&Expr) -> Expr,
    other: fn(&Expr) -> Expr,
) -> Option<Expr> {
    let a = e.arg(0);
    if yes(x.is_extended_real()) || yes(a.is_extended_real()) {
        return Some(this(&a.diff(x)));
    }
    if yes(x.is_imaginary()) || yes(a.is_imaginary()) {
        let minus_i = ops::neg(&s::imaginary_unit());
        return Some(ops::mul(&minus_i, &other(&a.diff(x))));
    }
    None
}

impl Head for ReHead {
    fn class_id(&self) -> C {
        C::Re
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        re_im_cached(&args[0], false)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        re_im_eval_is(e, fact, "re.")
    }

    fn as_real_imag(&self, e: &Expr, _deep: bool, _hints: &Hints) -> RealImag {
        Some((e.clone(), s::zero()))
    }

    /// `re._eval_derivative(x)`.
    fn eval_derivative(&self, e: &Expr, x: &Expr) -> Option<Expr> {
        re_im_eval_derivative(e, x, re, im)
    }
}

impl Head for ImHead {
    fn class_id(&self) -> C {
        C::Im
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        re_im_cached(&args[0], true)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        re_im_eval_is(e, fact, "im.")
    }

    fn as_real_imag(&self, e: &Expr, _deep: bool, _hints: &Hints) -> RealImag {
        Some((e.clone(), s::zero()))
    }

    /// `im._eval_derivative(x)`.
    fn eval_derivative(&self, e: &Expr, x: &Expr) -> Option<Expr> {
        re_im_eval_derivative(e, x, im, re)
    }
}

/// `re._eval_rewrite_as_im(arg)`: `arg - I*im(arg)`.
pub(crate) fn re_rewrite_im(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(ops::sub(e.arg(0), &ops::mul(&i(), &im(e.arg(0)))))
}

/// `im._eval_rewrite_as_re(arg)`: `-I*(arg - re(arg))`.
pub(crate) fn im_rewrite_re(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let d = ops::sub(e.arg(0), &re(e.arg(0)));
    Some(ops::mul(&ops::neg(&i()), &d))
}

// ---------------------------------------------------------------------------
// sign

/// The head of `sign`.
pub struct SignHead;

impl Head for SignHead {
    fn class_id(&self) -> C {
        C::Sign
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        sign_eval(&args[0])
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let a = e.arg(0);
        match e.handler_owner(fact) {
            Some("sign._eval_is_nonnegative") => yes(a.is_nonnegative()).then_some(true),
            Some("sign._eval_is_nonpositive") => yes(a.is_nonpositive()).then_some(true),
            Some("sign._eval_is_imaginary") => a.is_imaginary(),
            Some("sign._eval_is_integer") => a.is_extended_real(),
            Some("sign._eval_is_zero") => a.is_zero(),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_abs(&self, e: &Expr) -> Option<Expr> {
        yes(fuzzy_not(e.arg(0).is_zero())).then(s::one)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(sign(&conjugate(e.arg(0))))
    }

    fn eval_power(&self, e: &Expr, other: &Expr) -> Option<Expr> {
        (yes(fuzzy_not(e.arg(0).is_zero())) && yes(other.is_integer()) && yes(other.is_even()))
            .then(s::one)
    }

    /// `sign._eval_derivative(x)`.
    fn eval_derivative(&self, e: &Expr, x: &Expr) -> Option<Expr> {
        let a = e.arg(0);
        let at = if yes(a.is_extended_real()) {
            a.clone()
        } else if yes(a.is_imaginary()) {
            ops::mul(&ops::neg(&s::imaginary_unit()), a)
        } else {
            return None;
        };
        let two_da = ops::mul(&Expr::integer(2), &a.diff(x));
        Some(ops::mul(&two_da, &call(C::DiracDelta, vec![at])))
    }

    crate::series::hooks::series_hooks! {
        nseries = |e, x, _, _, cdir| series::sign_nseries(e, x, cdir);
    }
}

/// `sign.eval(arg)`.
fn sign_eval(arg: &Expr) -> Option<Expr> {
    // handle what we can
    if arg.is_Mul() {
        let (c, args) = arg.as_coeff_mul();
        let n = args.len();
        let mut unk = Vec::new();
        let mut sg = sign(&c);
        for a in args {
            if yes(a.is_extended_negative()) {
                sg = ops::neg(&sg);
            } else if yes(a.is_extended_positive()) {
                // pass
            } else if yes(a.is_imaginary()) {
                let ai = im(&a);
                if ai.is_comparable() {
                    // i.e. a = I*real
                    sg = ops::mul(&sg, &i());
                    if yes(ai.is_extended_negative()) {
                        // can't use sign(ai) here since ai might not be
                        // a Number
                        sg = ops::neg(&sg);
                    }
                } else {
                    unk.push(a);
                }
            } else {
                unk.push(a);
            }
        }
        if c.is_cls(C::One) && unk.len() == n {
            return None;
        }
        return Some(ops::mul(&sg, &sign(&crate::mul::new_rawargs(arg, unk))));
    }
    if arg.is_cls(C::NaN) {
        return Some(s::nan());
    }
    if yes(arg.is_zero()) {
        // it may be an Expr that is zero
        return Some(s::zero());
    }
    if yes(arg.is_extended_positive()) {
        return Some(s::one());
    }
    if yes(arg.is_extended_negative()) {
        return Some(s::negative_one());
    }
    if arg.is_cls(C::Sign) {
        return Some(arg.clone());
    }
    if yes(arg.is_imaginary()) {
        if arg.is_Pow() && arg.arg(1).is_cls(C::Half) {
            // we catch this because non-trivial sqrt args are not expanded
            // e.g. sqrt(1-sqrt(2)) --x-->  to I*sqrt(sqrt(2) - 1)
            return Some(i());
        }
        let arg2 = ops::mul(&ops::neg(&i()), arg);
        if yes(arg2.is_extended_positive()) {
            return Some(i());
        }
        if yes(arg2.is_extended_negative()) {
            return Some(ops::neg(&i()));
        }
    }
    None
}

/// `sign._eval_rewrite_as_Piecewise(arg)`.
pub(crate) fn sign_rewrite_piecewise(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    if yes(args[0].is_extended_real()) {
        // Piecewise((1, arg > 0), (-1, arg < 0), (0, True))
        let (a, zero) = (&args[0], s::zero());
        return Some(super::piecewise::piecewise(vec![
            (s::one(), ops::gt(a, &zero)),
            (s::negative_one(), ops::lt(a, &zero)),
            (zero, s::true_()),
        ]));
    }
    None
}

/// `sign._eval_rewrite_as_Abs(arg)`.
pub(crate) fn sign_rewrite_abs(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    // Piecewise((0, Eq(arg, 0)), (arg / Abs(arg), True))
    let a = &args[0];
    Some(super::piecewise::piecewise(vec![
        (s::zero(), crate::relational::equality(a, &s::zero())),
        (ops::div(a, &ops::abs(a)), s::true_()),
    ]))
}

/// `sign._eval_rewrite_as_Heaviside(arg)`: `Heaviside(arg)*2 - 1`.
pub(crate) fn sign_rewrite_heaviside(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    yes(args[0].is_extended_real()).then(|| {
        let h = call(C::Heaviside, vec![args[0].clone()]);
        ops::sub(&ops::mul(&h, &Expr::integer(2)), &s::one())
    })
}

// ---------------------------------------------------------------------------
// Abs

/// The head of `Abs`.
pub struct AbsHead;

impl Head for AbsHead {
    fn class_id(&self) -> C {
        C::Abs
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        abs_eval(&args[0])
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            sign(e.arg(0))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let a = e.arg(0);
        match e.handler_owner(fact) {
            Some(o) if o.starts_with("Abs.") => {}
            _ => return default_eval_is(e, fact),
        }
        let if_real = |f: fn(&Expr) -> Option<bool>| {
            if yes(a.is_extended_real()) {
                f(a)
            } else {
                None
            }
        };
        match fact {
            Fact::Real => yes(a.is_finite()).then_some(true),
            Fact::Integer => if_real(Expr::is_integer),
            Fact::ExtendedNonzero | Fact::ExtendedPositive => fuzzy_not(a.is_zero()),
            Fact::Zero => a.is_zero(),
            Fact::Rational => if_real(Expr::is_rational),
            Fact::Even => if_real(Expr::is_even),
            Fact::Odd => if_real(Expr::is_odd),
            Fact::Algebraic => a.is_algebraic(),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_power(&self, e: &Expr, exponent: &Expr) -> Option<Expr> {
        let a = e.arg(0);
        if yes(a.is_extended_real()) && yes(exponent.is_integer()) {
            if yes(exponent.is_even()) {
                return Some(ops::pow(a, exponent));
            } else if !exponent.is_cls(C::NegativeOne) && exponent.is_Integer() {
                let p = ops::pow(a, &ops::sub(exponent, &s::one()));
                return Some(ops::mul(&p, e));
            }
        }
        None
    }

    /// `Abs._eval_derivative(x)`.
    fn eval_derivative(&self, e: &Expr, x: &Expr) -> Option<Expr> {
        let a = e.arg(0);
        if yes(a.is_extended_real()) || yes(a.is_imaginary()) {
            return Some(ops::mul(&a.diff(x), &sign(&conjugate(a))));
        }
        let term = |part: &Expr| ops::mul(part, &part.diff(x));
        let sum = ops::add(&term(&re(a)), &term(&im(a)));
        Some(ops::div(&sum, &abs(a)).rewrite("sign"))
    }

    crate::series::hooks::series_hooks! {
        nseries = |e, x, n, logx, _| series::abs_nseries(e, x, n, logx);
    }
}

/// `arg._eval_Abs()` when `arg` has the method.
fn eval_abs_hook(arg: &Expr) -> Option<Expr> {
    if let Some(m) = arg.as_mat() {
        // RepMatrix._eval_Abs
        return Some(m.abs().to_expr());
    }
    match arg.method_owner(Method::Eval_Abs) {
        "" => None,
        _ if arg.is_a(Tag::Application) => head_of(arg).eval_abs(arg),
        "Quantity" => Some(arg.clone()),
        "RepMatrix" => Some(arg.as_mat().expect("a matrix").abs().to_expr()),
        o => not_ported(format!("{o}._eval_Abs")),
    }
}

/// `sqrt(x)`.
fn sqrt(x: &Expr) -> Expr {
    pow(x, &s::half())
}

/// `Abs.eval(arg)`.
fn abs_eval(arg: &Expr) -> Option<Expr> {
    use crate::simplify::signsimp;

    if let Some(obj) = eval_abs_hook(arg) {
        return Some(obj);
    }
    if !arg.is_a(Tag::Expr) {
        raise(
            ErrorKind::TypeError,
            format!("Bad argument type for Abs(): {}", arg.class_name()),
        );
    }

    // handle what we can
    let arg = &signsimp(arg, Some(false));
    let (n, d) = arg.as_numer_denom();
    if !d.free_symbols().is_empty() && n.free_symbols().is_empty() {
        return Some(ops::div(&abs(&n), &abs(&d)));
    }

    if arg.is_Mul() {
        let mut known = Vec::new();
        let mut unk = Vec::new();
        for t in arg.args() {
            if t.is_Pow() && yes(t.arg(1).is_integer()) && yes(t.arg(1).is_negative()) {
                let bnew = abs(t.arg(0));
                if bnew.is_cls(C::Abs) {
                    unk.push(t.clone());
                } else {
                    known.push(pow(&bnew, t.arg(1)));
                }
            } else {
                let tnew = abs(t);
                if tnew.is_cls(C::Abs) {
                    unk.push(t.clone());
                } else {
                    known.push(tnew);
                }
            }
        }
        let known = mul(known);
        let unk = if unk.is_empty() {
            s::one()
        } else {
            call_with(C::Abs, vec![mul(unk)], Some(false))
        };
        return Some(ops::mul(&known, &unk));
    }
    if arg.is_cls(C::NaN) {
        return Some(s::nan());
    }
    if arg.is_cls(C::ComplexInfinity) {
        return Some(s::infinity());
    }

    if arg.is_Pow() {
        let (base, exponent) = arg.as_base_exp();
        if yes(base.is_extended_real()) {
            if yes(exponent.is_integer()) {
                if yes(exponent.is_even()) {
                    return Some(arg.clone());
                }
                if base.is_cls(C::NegativeOne) {
                    return Some(s::one());
                }
                return Some(ops::pow(&abs(&base), &exponent));
            }
            if yes(base.is_extended_nonnegative()) {
                return Some(ops::pow(&base, &re(&exponent)));
            }
            if yes(base.is_extended_negative()) {
                let e = ops::mul(&ops::neg(&s::pi()), &im(&exponent));
                return Some(ops::mul(
                    &ops::pow(&ops::neg(&base), &re(&exponent)),
                    &exp(&e),
                ));
            }
            return None;
        } else if !base.has_a(Tag::Symbol) {
            // complex base
            // express base**exponent as exp(exponent*log(base))
            let (a, b) = log(&base).as_real_imag();
            let z = ops::add(&a, &ops::mul(&i(), &b));
            return Some(exp(&re(&ops::mul(&exponent, &z))));
        }
    }
    if is_exp(arg) {
        return Some(exp(&re(arg.arg(0))));
    }
    if arg.is_cls(C::AppliedUndef) {
        if yes(arg.is_positive()) {
            return Some(arg.clone());
        } else if yes(arg.is_negative()) {
            return Some(ops::neg(arg));
        }
        return None;
    }
    if arg.is_Add()
        && has(
            arg,
            &[
                Pattern::Expr(s::infinity()),
                Pattern::Expr(s::negative_infinity()),
            ],
        )
    {
        let (r, m) = arg.as_real_imag();
        if yes(r.is_infinite()) || yes(m.is_infinite()) {
            return Some(s::infinity());
        }
    }
    if yes(arg.is_zero()) {
        return Some(s::zero());
    }
    if yes(arg.is_extended_nonnegative()) {
        return Some(arg.clone());
    }
    if yes(arg.is_extended_nonpositive()) {
        return Some(ops::neg(arg));
    }
    if yes(arg.is_imaginary()) {
        let arg2 = ops::mul(&ops::neg(&i()), arg);
        if yes(arg2.is_extended_nonnegative()) {
            return Some(arg2);
        }
    }
    if yes(arg.is_extended_real()) {
        return None;
    }
    // reject result if all new conjugates are just wrappers around
    // an expression that was already in the arg
    let conj = signsimp(&conjugate(arg), Some(false));
    let conjugates = |e: &Expr| atoms(e, &[Pattern::Class(C::Conjugate)]);
    let old = conjugates(arg);
    let mut new_conj = conjugates(&conj);
    new_conj.retain(|c| !old.contains(c));
    if !new_conj.is_empty() && new_conj.iter().all(|i| arg.has(i.arg(0))) {
        return None;
    }
    if *arg != conj && *arg != ops::neg(&conj) {
        let mut rule = crate::py::PyDict::new();
        for a in atoms(arg, &[Pattern::Class(C::Abs)]) {
            rule.insert(a, crate::symbol::dummy(None, &[(Fact::Real, true)]));
        }
        let abs_free_arg = arg.xreplace(&rule);
        let unk: Vec<Expr> = abs_free_arg
            .free_symbols()
            .into_iter()
            .filter(|a| a.is_extended_real().is_none())
            .collect();
        if unk.is_empty() || !unk.iter().all(|u| conj.has(&conjugate(u))) {
            return Some(sqrt(&expand_mul(&ops::mul(arg, &conj), true)));
        }
    }
    None
}

/// `Abs._eval_rewrite_as_Heaviside(arg)`, for real `arg` only (Heaviside is
/// not defined for complex arguments).
pub(crate) fn abs_rewrite_heaviside(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a = &args[0];
    yes(a.is_extended_real()).then(|| {
        let h = |x: &Expr| call(C::Heaviside, vec![x.clone()]);
        ops::mul(a, &ops::sub(&h(a), &h(&ops::neg(a))))
    })
}

/// `Abs._eval_rewrite_as_Piecewise(arg)`.
pub(crate) fn abs_rewrite_piecewise(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let arg = &args[0];
    let abs_by_sign = |a: Expr| {
        let cond = ops::ge(&a, &s::zero());
        Some(super::piecewise::piecewise(vec![
            (a.clone(), cond),
            (ops::neg(&a), s::true_()),
        ]))
    };
    if yes(arg.is_extended_real()) {
        // Piecewise((arg, arg >= 0), (-arg, True))
        abs_by_sign(arg.clone())
    } else if yes(arg.is_imaginary()) {
        // Piecewise((I*arg, I*arg >= 0), (-I*arg, True))
        abs_by_sign(ops::mul(&s::imaginary_unit(), arg))
    } else {
        None
    }
}

/// `Abs._eval_rewrite_as_sign(arg)`: `arg/sign(arg)`.
pub(crate) fn abs_rewrite_sign(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(ops::div(&args[0], &sign(&args[0])))
}

/// `Abs._eval_rewrite_as_conjugate(arg)`: `sqrt(arg*conjugate(arg))`.
pub(crate) fn abs_rewrite_conjugate(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(sqrt(&ops::mul(&args[0], &conjugate(&args[0]))))
}

// ---------------------------------------------------------------------------
// arg

/// The head of `arg`.
pub struct ArgHead;

impl Head for ArgHead {
    fn class_id(&self) -> C {
        C::Arg
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        cached(C::Arg, &args[0], None, || arg_eval(&args[0]))
    }

    /// `arg._eval_derivative(t)`.
    fn eval_derivative(&self, e: &Expr, t: &Expr) -> Option<Expr> {
        let (x, y) = e.arg(0).as_real_imag();
        let num = ops::sub(&ops::mul(&x, &y.diff(t)), &ops::mul(&y, &x.diff(t)));
        let two = Expr::integer(2);
        let den = ops::add(&ops::pow(&x, &two), &ops::pow(&y, &two));
        Some(ops::div(&num, &den))
    }

    crate::series::hooks::series_hooks! {
        nseries = |e, x, n, _, cdir| series::arg_nseries(e, x, n, cdir);
        leading_term = |e, x, _, cdir| series::arg_leading_term(e, x, cdir);
    }
}

/// `atan2(y, x)`.
fn atan2(y: &Expr, x: &Expr) -> Expr {
    call(C::Atan2, vec![y.clone(), x.clone()])
}

/// `arg.eval(arg)`.
fn arg_eval(z: &Expr) -> Option<Expr> {
    let arg_ = match arg_simplified(z) {
        Ok(known) => return known,
        Err(arg_) => arg_,
    };
    let (x, y) = arg_.as_real_imag();
    let rv = atan2(&y, &x);
    if rv.is_number() {
        return Some(rv);
    }
    if arg_ != *z {
        return Some(call_with(C::Arg, vec![arg_], Some(false)));
    }
    None
}

/// Whether `arg(z)` is one of `values`, for a number `z`.
fn arg_is_one_of(z: &Expr, values: &[Expr]) -> Option<Expr> {
    let pick = |a: &Expr| values.iter().find(|v| crate::numbers::py_eq(a, v)).cloned();
    if !z.is_Atom()
        && !z.has_cls(C::Float)
        && let Err(arg_) = arg_simplified(z)
    {
        let (mut x, mut y) = arg_.as_real_imag();
        if x.has_cls(C::Re) && y.has_cls(C::Im) {
            // (the logarithm of these two, which takes long, is none of them)
            return pick(&super::trigonometric::atan2_known(&mut y, &mut x)?);
        }
    }
    pick(&arg(z))
}

/// `arg.eval(z)` up to the use of `atan2`: its value, or the expression with
/// the same argument that `atan2` is asked for.
fn arg_simplified(z: &Expr) -> Result<Option<Expr>, Expr> {
    let mut a = z;
    for k in 0..3 {
        if a.is_cls(C::Arg) {
            a = a.arg(0);
            if k == 2 {
                return Ok(Some(s::nan()));
            }
        } else {
            if k == 2 && yes(a.is_extended_real()) {
                return Ok(Some(s::nan()));
            }
            break;
        }
    }
    if z.is_cls(C::ExpPolar) {
        return Ok(Some(periodic_argument(z, &s::infinity())));
    } else if is_exp(z) {
        let mut i_ = im(z.arg(0));
        if i_.is_comparable() {
            let two_pi = ops::mul(&Expr::integer(2), &s::pi());
            i_ = ops::rem(&i_, &two_pi);
            if py_gt(&i_, &s::pi()) {
                i_ = ops::sub(&i_, &two_pi);
            }
            return Ok(Some(i_));
        }
    }

    let arg_ = if !z.is_Atom() {
        let (c, mut arg_) = factor_terms(z, false, false, false, true).as_coeff_Mul(false);
        if arg_.is_Mul() {
            arg_ = mul(arg_
                .args()
                .iter()
                .map(|a| {
                    let sg = sign(a);
                    if is_unit(&sg) { sg } else { a.clone() }
                })
                .collect());
        }
        ops::mul(&sign(&c), &arg_)
    } else {
        z.clone()
    };
    if atoms(&arg_, &[Pattern::Tag(Tag::AppliedUndef)])
        .iter()
        .any(|i| i.is_extended_positive().is_none())
    {
        return Ok(None);
    }
    Err(arg_)
}

/// `arg._eval_rewrite_as_atan2(arg)`.
pub(crate) fn arg_rewrite_atan2(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (x, y) = e.arg(0).as_real_imag();
    Some(atan2(&y, &x))
}

// ---------------------------------------------------------------------------
// conjugate, transpose, adjoint

/// The head of `conjugate`.
pub struct ConjugateHead;

impl Head for ConjugateHead {
    fn class_id(&self) -> C {
        C::Conjugate
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        eval_conjugate_of(&args[0])
    }

    fn inverse(&self, _e: &Expr, argindex: usize) -> crate::functions::FunctionClass {
        // (it takes no argindex; 1 stands for calling it without one)
        if argindex != 1 {
            raise(
                ErrorKind::TypeError,
                "conjugate.inverse() takes 1 positional argument but 2 were given",
            );
        }
        crate::functions::FunctionClass::Defined(C::Conjugate)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("conjugate._eval_is_algebraic") => e.arg(0).is_algebraic(),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval_abs(&self, e: &Expr) -> Option<Expr> {
        Some(call_with(C::Abs, vec![e.arg(0).clone()], Some(true)))
    }

    fn eval_adjoint(&self, e: &Expr) -> Option<Expr> {
        Some(transpose(e.arg(0)))
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(e.arg(0).clone())
    }

    fn eval_transpose(&self, e: &Expr) -> Option<Expr> {
        Some(adjoint(e.arg(0)))
    }

    /// `conjugate._eval_derivative(x)`.
    fn eval_derivative(&self, e: &Expr, x: &Expr) -> Option<Expr> {
        if yes(x.is_real()) {
            Some(conjugate(&e.arg(0).diff(x)))
        } else if yes(x.is_imaginary()) {
            Some(ops::neg(&conjugate(&e.arg(0).diff(x))))
        } else {
            None
        }
    }
}

/// The head of `transpose`.
pub struct TransposeHead;

impl Head for TransposeHead {
    fn class_id(&self) -> C {
        C::Transpose
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        eval_transpose_of(&args[0])
    }

    fn eval_adjoint(&self, e: &Expr) -> Option<Expr> {
        Some(conjugate(e.arg(0)))
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(adjoint(e.arg(0)))
    }

    fn eval_transpose(&self, e: &Expr) -> Option<Expr> {
        Some(e.arg(0).clone())
    }
}

/// The head of `adjoint`.
pub struct AdjointHead;

impl Head for AdjointHead {
    fn class_id(&self) -> C {
        C::Adjoint
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        if let Some(obj) = eval_adjoint_of(&args[0]) {
            return Some(obj);
        }
        eval_transpose_of(&args[0]).map(|obj| conjugate(&obj))
    }

    fn eval_adjoint(&self, e: &Expr) -> Option<Expr> {
        Some(e.arg(0).clone())
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(transpose(e.arg(0)))
    }

    fn eval_transpose(&self, e: &Expr) -> Option<Expr> {
        Some(conjugate(e.arg(0)))
    }
}

// ---------------------------------------------------------------------------
// polar numbers

/// `polar_lift(x)`.
pub fn polar_lift(x: &Expr) -> Expr {
    call(C::PolarLift, vec![x.clone()])
}

/// `exp_polar(x)`.
pub fn exp_polar(x: &Expr) -> Expr {
    call(C::ExpPolar, vec![x.clone()])
}

/// `periodic_argument(ar, period)`.
pub fn periodic_argument(ar: &Expr, period: &Expr) -> Expr {
    call(C::PeriodicArgument, vec![ar.clone(), period.clone()])
}

/// `unbranched_argument(arg)`: `periodic_argument(arg, oo)`.
pub fn unbranched_argument(a: &Expr) -> Expr {
    periodic_argument(a, &s::infinity())
}

/// `principal_branch(x, period)`.
pub fn principal_branch(x: &Expr, period: &Expr) -> Expr {
    call(C::PrincipalBranch, vec![x.clone(), period.clone()])
}

/// The head of `polar_lift`.
pub struct PolarLiftHead;

impl Head for PolarLiftHead {
    fn class_id(&self) -> C {
        C::PolarLift
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        cached(C::PolarLift, &args[0], None, || polar_lift_eval(&args[0]))
    }

    /// Careful! any evalf of polar numbers is flaky.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        crate::functions::eval_evalf_of(e.arg(0), prec)
    }

    /// Abs is never a polar number.
    fn eval_abs(&self, e: &Expr) -> Option<Expr> {
        Some(call_with(C::Abs, vec![e.arg(0).clone()], Some(true)))
    }
}

/// `polar_lift.eval(arg)`.
fn polar_lift_eval(z: &Expr) -> Option<Expr> {
    if z.is_number() {
        // In general we want to affirm that something is known,
        // e.g. `not ar.has(argument) and not ar.has(atan)`
        // but for now we will just be more restrictive and
        // see that it has evaluated to one of the known values.
        let half_pi = ops::div(&s::pi(), &Expr::integer(2));
        let minus_half_pi = ops::neg(&half_pi);
        let known = [s::zero(), half_pi, minus_half_pi, s::pi()];
        if let Some(ar) = arg_is_one_of(z, &known) {
            return Some(ops::mul(&exp_polar(&ops::mul(&i(), &ar)), &ops::abs(z)));
        }
    }

    let args = z.mul_args();
    let n = args.len();
    let (mut included, mut excluded, mut positive) = (Vec::new(), Vec::new(), Vec::new());
    for a in args {
        if yes(a.is_polar()) {
            included.push(a);
        } else if yes(a.is_positive()) {
            positive.push(a);
        } else {
            excluded.push(a);
        }
    }
    if excluded.len() < n {
        if !excluded.is_empty() {
            included.extend(positive);
            return Some(ops::mul(&mul(included), &polar_lift(&mul(excluded))));
        } else if !included.is_empty() {
            included.extend(positive);
            return Some(mul(included));
        } else {
            return Some(ops::mul(&mul(positive), &exp_polar(&s::zero())));
        }
    }
    None
}

/// The head of `periodic_argument`.
pub struct PeriodicArgumentHead;

impl Head for PeriodicArgumentHead {
    fn class_id(&self) -> C {
        C::PeriodicArgument
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (x, period) = (&args[0], &args[1]);
        cached(C::PeriodicArgument, x, Some(period), || {
            periodic_argument_eval(x, period)
        })
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let (z, period) = (e.arg(0), e.arg(1));
        if period.is_cls(C::Infinity) {
            let Some(unbranched) = getunbranched(z) else {
                return Some(e.clone());
            };
            return crate::functions::eval_evalf_of(&unbranched, prec);
        }
        let ub = crate::functions::eval_evalf_of(&periodic_argument(z, &s::infinity()), prec)
            .unwrap_or_else(|| not_ported("periodic_argument._eval_evalf of None"));
        let n = ceiling_of_period(&ub, period);
        crate::functions::eval_evalf_of(&ops::sub(&ub, &n), prec)
    }
}

/// `ceiling(unbranched/period - S.Half)*period`.
fn ceiling_of_period(unbranched: &Expr, period: &Expr) -> Expr {
    let q = ops::sub(&ops::div(unbranched, period), &s::half());
    ops::mul(&call(C::Ceiling, vec![q]), period)
}

/// `periodic_argument._getunbranched(ar)`.
fn getunbranched(ar: &Expr) -> Option<Expr> {
    let mut unbranched = s::zero();
    for a in ar.mul_args() {
        let part = if !yes(a.is_polar()) {
            arg(&a)
        } else if a.is_cls(C::ExpPolar) {
            a.arg(0).as_real_imag().1
        } else if a.is_Pow() {
            let (r, m) = a.arg(1).as_real_imag();
            let base = a.arg(0);
            ops::add(
                &ops::mul(&r, &unbranched_argument(base)),
                &ops::mul(&m, &log(&ops::abs(base))),
            )
        } else if a.is_cls(C::PolarLift) {
            arg(a.arg(0))
        } else {
            return None;
        };
        unbranched = ops::add(&unbranched, &part);
    }
    Some(unbranched)
}

/// `periodic_argument.eval(ar, period)`: evaluates the argument on the
/// Riemann surface of the logarithm, and then reduces.
fn periodic_argument_eval(ar: &Expr, period: &Expr) -> Option<Expr> {
    // NOTE evidently this means it is a rather bad idea to use this with
    // period != 2*pi and non-polar numbers.
    if !yes(period.is_extended_positive()) {
        return None;
    }
    let infinite = period.is_cls(C::Infinity);
    if infinite && ar.is_cls(C::PrincipalBranch) {
        return Some(periodic_argument(ar.arg(0), ar.arg(1)));
    }
    if ar.is_cls(C::PolarLift) && py_ge(period, &ops::mul(&Expr::integer(2), &s::pi())) {
        return Some(periodic_argument(ar.arg(0), period));
    }
    if ar.is_Mul() {
        let newargs: Vec<Expr> = ar
            .args()
            .iter()
            .filter(|x| !yes(x.is_positive()))
            .cloned()
            .collect();
        if newargs.len() != ar.args().len() {
            return Some(periodic_argument(&mul(newargs), period));
        }
    }
    let unbranched = getunbranched(ar)?;
    if [C::PeriodicArgument, C::Atan2, C::Atan]
        .iter()
        .any(|&c| unbranched.has_cls(c))
    {
        return None;
    }
    if infinite {
        return Some(unbranched);
    }
    let n = ceiling_of_period(&unbranched, period);
    (!n.has_cls(C::Ceiling)).then(|| ops::sub(&unbranched, &n))
}

/// The head of `principal_branch`.
pub struct PrincipalBranchHead;

impl Head for PrincipalBranchHead {
    fn class_id(&self) -> C {
        C::PrincipalBranch
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let (x, period) = (&args[0], &args[1]);
        cached(C::PrincipalBranch, x, Some(period), || {
            principal_branch_eval(x, period)
        })
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let (z, period) = (e.arg(0), e.arg(1));
        let p = crate::functions::eval_evalf_of(&periodic_argument(z, period), prec)
            .unwrap_or_else(|| not_ported("principal_branch._eval_evalf of None"));
        if py_gt(&ops::abs(&p), &s::pi()) || p == ops::neg(&s::pi()) {
            return Some(e.clone()); // Cannot evalf for this argument.
        }
        let v = ops::mul(&ops::abs(z), &exp(&ops::mul(&i(), &p)));
        crate::functions::eval_evalf_of(&v, prec)
    }
}

/// `principal_branch.eval(x, period)`.
fn principal_branch_eval(x: &Expr, period: &Expr) -> Option<Expr> {
    if x.is_cls(C::PolarLift) {
        return Some(principal_branch(x.arg(0), period));
    }
    if period.is_cls(C::Infinity) {
        return Some(x.clone());
    }
    let ub = unbranched_argument(x);
    let barg = periodic_argument(x, period);
    if ub != barg && !ub.has_cls(C::PeriodicArgument) && !barg.has_cls(C::PeriodicArgument) {
        let pl = polar_lift(x);
        let pl = crate::simplify::replace_cls(&pl, C::PolarLift, &|args| {
            if args[0].is_Symbol() {
                args[0].clone()
            } else {
                polar_lift(&args[0])
            }
        });
        // Recompute unbranched argument
        let ub = unbranched_argument(&pl);
        if !pl.has_cls(C::PolarLift) {
            let mut res = if ub != barg {
                let e = ops::mul(&i(), &ops::sub(&barg, &ub));
                ops::mul(&exp_polar(&e), &pl)
            } else {
                pl
            };
            if !yes(res.is_polar()) && !res.has_cls(C::ExpPolar) {
                res = ops::mul(&res, &exp_polar(&s::zero()));
            }
            return Some(res);
        }
    }

    // c, m = x.as_coeff_mul(*x.free_symbols)
    let free = x.free_symbols();
    let (mut c, m): (Expr, Vec<Expr>) = if free.is_empty() {
        (x.clone(), vec![])
    } else if x.is_Mul() {
        let deps: Vec<Pattern> = free.into_iter().map(Pattern::Expr).collect();
        let (l1, l2): (Vec<Expr>, Vec<Expr>) =
            x.args().iter().cloned().partition(|a| has(a, &deps));
        (crate::mul::new_rawargs(x, l2), l1)
    } else {
        (s::one(), vec![x.clone()])
    };
    let mut others = Vec::new();
    for y in m {
        if yes(y.is_positive()) {
            c = ops::mul(&c, &y);
        } else {
            others.push(y);
        }
    }
    let m = others;
    let ar = periodic_argument(&c, period);
    if ar.has_cls(C::PeriodicArgument) {
        return None;
    }
    if ar.is_number()
        && (unbranched_argument(&c) != ar || (equal_zero(&ar) && !m.is_empty() && c != s::one()))
    {
        if equal_zero(&ar) {
            return Some(ops::mul(&ops::abs(&c), &principal_branch(&mul(m), period)));
        }
        let e = exp_polar(&ops::mul(&i(), &ar));
        return Some(ops::mul(
            &principal_branch(&ops::mul(&e, &mul(m)), period),
            &ops::abs(&c),
        ));
    }
    if ar.is_number() {
        let half = ops::div(period, &Expr::integer(2));
        if (crate::relational::lt(&ops::abs(&ar), &half).is_cls(C::BooleanTrue) || ar == half)
            && m.is_empty()
        {
            return Some(ops::mul(&exp_polar(&ops::mul(&ar, &i())), &ops::abs(&c)));
        }
    }
    None
}

/// `_polarify(eq, lift, pause)`.
fn polarify_node(eq: &Expr, lift: bool, pause: bool) -> Expr {
    if yes(eq.is_polar()) {
        return eq.clone();
    }
    if eq.is_number() && !pause {
        return polar_lift(eq);
    }
    if eq.is_Symbol() && !pause && lift {
        return polar_lift(eq);
    } else if eq.is_Atom() {
        return eq.clone();
    } else if eq.is_Add() {
        let r = eq.func(
            eq.args()
                .iter()
                .map(|a| polarify_node(a, lift, true))
                .collect(),
        );
        return if lift { polar_lift(&r) } else { r };
    } else if eq.is_Pow() && eq.arg(0).is_cls(C::Exp1) {
        return eq.func(vec![s::exp1(), polarify_node(eq.arg(1), lift, false)]);
    } else if eq.is_Function() {
        return eq.func(
            eq.args()
                .iter()
                .map(|a| polarify_node(a, lift, false))
                .collect(),
        );
    } else if eq.is_cls(C::Integral) {
        // Don't lift the integration variable
        let func = polarify_node(eq.arg(0), lift, pause);
        let limits: Vec<Expr> = eq.args()[1..]
            .iter()
            .map(|limit| {
                let (var, rest) = limit.args().split_first().expect("a variable");
                let mut parts = vec![polarify_node(var, false, pause)];
                parts.extend(rest.iter().map(|a| polarify_node(a, lift, pause)));
                crate::containers::tuple(parts)
            })
            .collect();
        return crate::concrete::with_limits(C::Integral, &func, &limits);
    }
    eq.func(
        eq.args()
            .iter()
            .map(|a| {
                if a.is_a(Tag::Expr) {
                    polarify_node(a, lift, pause)
                } else {
                    a.clone()
                }
            })
            .collect(),
    )
}

/// `polarify(eq, subs, lift)`: turns all numbers into their polar
/// equivalents (standard choice of argument), and with `subs` every free
/// symbol into a polar Dummy, returning what replaces each (`{dummy:
/// symbol}`, in the order of `free_symbols`).
pub fn polarify(eq: &Expr, subs: bool, lift: bool) -> (Expr, Option<Vec<(Expr, Expr)>>) {
    let subs = subs && !lift;
    let eq = polarify_node(eq, lift, false);
    if !subs {
        return (eq, None);
    }
    let reps: Vec<(Expr, Expr)> = eq
        .free_symbols()
        .into_iter()
        .map(|s| {
            let d = crate::symbol::dummy(s.name(), &[(Fact::Polar, true)]);
            (s, d)
        })
        .collect();
    let eq = crate::basic::subs(&eq, SubsArgs::Unordered(reps.clone()), false);
    (eq, Some(reps.into_iter().map(|(s, r)| (r, s)).collect()))
}

/// `_unpolarify(eq, exponents_only, pause)`.
fn unpolarify_node(eq: &Expr, exponents_only: bool, pause: bool) -> Expr {
    if eq.is_Atom() {
        return eq.clone();
    }

    if !pause {
        if eq.is_cls(C::ExpPolar) {
            return exp(&unpolarify_node(eq.arg(0), exponents_only, false));
        }
        if eq.is_cls(C::PrincipalBranch) && *eq.arg(1) == ops::mul(&Expr::integer(2), &s::pi()) {
            return unpolarify_node(eq.arg(0), exponents_only, false);
        }
        let relational = || {
            eq.is_Relational()
                && (!matches!(eq.cls(), C::Equality | C::Unequality)
                    || eq.args().iter().any(equal_zero))
        };
        if eq.is_Add() || eq.is_Mul() || eq.is_Boolean() || relational() {
            return eq.func(
                eq.args()
                    .iter()
                    .map(|x| unpolarify_node(x, exponents_only, false))
                    .collect(),
            );
        }
        if eq.is_cls(C::PolarLift) {
            return unpolarify_node(eq.arg(0), exponents_only, false);
        }
    }

    if eq.is_Pow() {
        let expo = unpolarify_node(eq.arg(1), exponents_only, false);
        let base = unpolarify_node(
            eq.arg(0),
            exponents_only,
            !(yes(expo.is_integer()) && !pause),
        );
        return ops::pow(&base, &expo);
    }

    let unbranched =
        eq.is_Function() && crate::generated_function::FUNCTION_INFO[eq.cls() as usize].unbranched;
    let pause = if unbranched { exponents_only } else { true };
    eq.func(
        eq.args()
            .iter()
            .map(|x| unpolarify_node(x, exponents_only, pause))
            .collect(),
    )
}

/// `unpolarify(eq, exponents_only=exponents_only)`: turns polar numbers
/// into the ordinary ones they project to, where that does not change the
/// meaning.
pub fn unpolarify(eq: &Expr, exponents_only: bool) -> Expr {
    let mut eq = eq.clone();
    let mut res;
    loop {
        res = unpolarify_node(&eq, exponents_only, exponents_only);
        if res == eq {
            break;
        }
        eq = res;
    }
    // Finally, replacing Exp(0) by 1 is always correct.
    // So is polar_lift(0) -> 0.
    if res.is_Atom() {
        // (nothing to replace)
        return res;
    }
    let zero = s::zero();
    crate::basic::subs(
        &res,
        SubsArgs::Unordered(vec![
            (exp_polar(&zero), s::one()),
            (polar_lift(&zero), s::zero()),
        ]),
        false,
    )
}

/// `unpolarify(eq, subs)`: `unpolarify(eq.subs(subs))`.
pub fn unpolarify_subs(eq: &Expr, subs: Vec<(Expr, Expr)>) -> Expr {
    unpolarify(
        &crate::basic::subs(eq, SubsArgs::Unordered(subs), false),
        false,
    )
}
