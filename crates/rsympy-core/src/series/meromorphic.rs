//! `Expr.is_meromorphic(x, a)` and the `_eval_is_meromorphic` of the core
//! classes and the functions.

use crate::assume::{fuzzy_and, fuzzy_group, fuzzy_not, fuzzy_or};
use crate::basic::{Pattern, has_free};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::power;
use crate::sets;

fn yes(v: Option<bool>) -> bool {
    v == Some(true)
}

/// `e.is_meromorphic(x, a)`: whether `e` is meromorphic in the symbol `x`
/// at the point `a`; a quick test that may return `None`.
pub fn is_meromorphic(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    if !x.is_symbol() {
        raise(
            ErrorKind::TypeError,
            format!("{x} should be of symbol type"),
        );
    }
    eval_is_meromorphic(e, x, a)
}

/// `e._eval_is_meromorphic(x, a)`, dispatched on the class of `e`.
pub fn eval_is_meromorphic(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    let group = || fuzzy_group(e.args().iter().map(|t| is_meromorphic(t, x, a)), true);
    if e.is_Add() || e.is_Mul() {
        return group();
    }
    if e.is_Pow() {
        return pow_is_meromorphic(e, x, a);
    }
    if e.is_a(Tag::AtomicExpr) {
        // (not self.is_Number or self.is_finite) and not an AccumBounds
        return if e.is_Number() {
            e.is_finite()
        } else {
            Some(true)
        };
    }
    match e.cls() {
        C::Piecewise => piecewise_is_meromorphic(e, x, a),
        C::Lowergamma | C::Uppergamma => incomplete_gamma_is_meromorphic(e, x, a),
        _ if e.is_instance("sympy.functions.special.bessel.BesselBase") => {
            bessel_is_meromorphic(e, x, a)
        }
        _ if e.is_a(Tag::Function) => function_is_meromorphic(e, x, a),
        _ => expr_is_meromorphic(e, x),
    }
}

/// `Expr._eval_is_meromorphic(x, a)`.
fn expr_is_meromorphic(e: &Expr, x: &Expr) -> Option<bool> {
    if !e.is_a(Tag::Expr) {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute '_eval_is_meromorphic'",
                e.class_name()
            ),
        );
    }
    (e == x || !has_free(e, &[Pattern::Expr(x.clone())])).then_some(true)
}

/// `Pow._eval_is_meromorphic(x, a)`.
fn pow_is_meromorphic(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    // f**g is meromorphic if g is an integer and f is meromorphic.
    // E**(log(f)*g) is meromorphic if log(f)*g is meromorphic
    // and finite.
    let (base, exp) = (e.arg(0), e.arg(1));
    let base_merom = eval_is_meromorphic(base, x, a);
    // (`is_Integer` is false or true, never None)
    if exp.is_Integer() {
        return base_merom;
    }

    let exp_merom = eval_is_meromorphic(exp, x, a);
    match base_merom {
        // f**g = E**(log(f)*g) may be meromorphic if the
        // singularities of log(f) and g cancel each other
        Some(false) => return yes(exp_merom).then_some(false),
        None => return None,
        Some(true) => {}
    }

    let b = base.subs(x, a);
    // b is extended complex as base is meromorphic.
    // log(base) is finite and meromorphic when b != 0, zoo.
    let b_zero = b.is_zero();
    let log_defined = if yes(b_zero) {
        Some(false)
    } else {
        fuzzy_and([b.is_finite(), fuzzy_not(b_zero)])
    };
    match log_defined {
        // zero or pole of base: `exp_integer`
        Some(false) => return Some(false),
        None => return None,
        Some(true) => {}
    }

    if !yes(exp_merom) {
        return exp_merom;
    }
    exp.subs(x, a).is_finite()
}

/// `Function._eval_is_meromorphic(x, a)`.
fn function_is_meromorphic(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    let Some((arg, rest)) = e.args().split_first() else {
        return Some(true);
    };
    if rest.iter().any(|arg| arg.has(x)) {
        return Some(false);
    }
    if !yes(eval_is_meromorphic(arg, x, a)) {
        return None;
    }
    fuzzy_not(is_singular(e.cls(), &arg.subs(x, a)))
}

/// `cls._singularities` of a function class.
enum Singularities {
    /// None, True or False.
    Known(Option<bool>),
    /// The singular points.
    At(Vec<Expr>),
}

/// `cls._singularities`.
fn singularities(c: C) -> Singularities {
    let is_a = |tag: Tag| crate::generated::CLASSES[c as usize].tags >> tag as u8 & 1 == 1;
    let zoo = s::complex_infinity;
    let i = s::imaginary_unit;
    Singularities::At(match c {
        // non-holomorphic
        C::Re | C::Im | C::Sign | C::Abs | C::Arg | C::Conjugate => {
            return Singularities::Known(Some(true));
        }
        C::Log => vec![s::zero(), zoo()],
        // (an unevaluated `Pow`, which does not cancel against `exp(-1)`)
        C::LambertW => vec![-power::from_args(&s::exp1(), &s::negative_one()), zoo()],
        C::Atan | C::Acot => vec![i(), -i()],
        C::Gamma | C::Sinc => vec![zoo()],
        _ if is_a(Tag::ExpBase) || is_a(Tag::TrigonometricFunction) => vec![zoo()],
        _ if is_a(Tag::InverseTrigonometricFunction) => {
            vec![s::one(), s::negative_one(), s::zero(), zoo()]
        }
        _ => return Singularities::Known(None),
    })
}

/// `cls.is_singular(a)`: whether `a` is an essential singularity or a
/// branch point, or the function is not holomorphic.
pub fn is_singular(c: C, a: &Expr) -> Option<bool> {
    match singularities(c) {
        Singularities::Known(v) => v,
        Singularities::At(points) => fuzzy_or(points.iter().map(|p| {
            if p.is_cls(C::ComplexInfinity) {
                a.is_infinite()
            } else {
                (a - p).is_zero()
            }
        })),
    }
}

/// `Piecewise._eval_is_meromorphic(x, a)`.
fn piecewise_is_meromorphic(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    // Conditions often implicitly assume that the argument is real.
    // Hence, there needs to be some check for as_set.
    if !yes(a.is_real()) {
        return None;
    }

    // Then, scan ExprCondPairs in the given order to find a piece that would contain a,
    // possibly as a boundary point.
    for ec in e.args() {
        let (e, c) = (ec.arg(0), ec.arg(1));
        let cond = c.subs(x, a);
        if cond.is_Relational() {
            return None;
        }
        let boundary = sets::boundary(&sets::as_set::as_set(c));
        if sets::is_in(a, &boundary) {
            return None;
        }
        // Apply expression if a is an interior point of the domain of e.
        if cond.truthy() {
            return eval_is_meromorphic(e, x, a);
        }
    }
    None
}

/// `lowergamma._eval_is_meromorphic(x, a)`, which `uppergamma` uses too.
fn incomplete_gamma_is_meromorphic(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    // The singularities of lowergamma are z = 0 (branch point) and
    // nonpositive integer values of s (poles of gamma(s)).
    let (s, z) = (e.arg(0), e.arg(1));
    let args_merom = fuzzy_and([eval_is_meromorphic(z, x, a), eval_is_meromorphic(s, x, a)]);
    if !yes(args_merom) {
        return args_merom;
    }
    let z0 = z.subs(x, a);
    if yes(s.is_integer()) {
        return fuzzy_and([s.is_positive(), z0.is_finite()]);
    }
    let s0 = s.subs(x, a);
    fuzzy_and([s0.is_finite(), z0.is_finite(), fuzzy_not(z0.is_zero())])
}

/// `BesselBase._eval_is_meromorphic(x, a)`.
fn bessel_is_meromorphic(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    let (nu, z) = (e.arg(0), e.arg(1));
    if nu.has(x) {
        return Some(false);
    }
    if !yes(eval_is_meromorphic(z, x, a)) {
        return None;
    }
    let z0 = z.subs(x, a);
    let entire = matches!(
        e.cls(),
        C::Besselj | C::Besseli | C::Hn1 | C::Hn2 | C::Jn | C::Yn
    );
    if yes(nu.is_integer()) && (entire || !yes(nu.is_zero())) {
        return fuzzy_not(z0.is_infinite());
    }
    fuzzy_not(fuzzy_or([z0.is_zero(), z0.is_infinite()]))
}
