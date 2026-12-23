//! `Expr.is_meromorphic(x, a)` and the `_eval_is_meromorphic` methods of
//! the classes that have one.

use crate::assume::{fuzzy_and, fuzzy_group, fuzzy_not, fuzzy_or};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Method, Tag};
use crate::numbers::s;
use crate::ops;

/// `e.is_meromorphic(x, a)`: whether `e` as a function of the symbol `x`
/// is meromorphic at `a`; a quick test that gives `None` when it cannot
/// tell.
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
    match e.method_owner(Method::EvalIsMeromorphic) {
        "Expr" => {
            if e == x || !crate::basic::has_free(e, &[crate::basic::Pattern::Expr(x.clone())]) {
                Some(true)
            } else {
                // subclasses should return True or False
                None
            }
        }
        "AtomicExpr" => {
            if e.is_Number() && e.is_finite() != Some(true) {
                e.is_finite()
            } else {
                Some(true)
            }
        }
        "Add" | "Mul" => fuzzy_group(e.args().iter().map(|arg| is_meromorphic(arg, x, a)), true),
        "Pow" => pow(e, x, a),
        "Function" => function(e, x, a),
        "Piecewise" => piecewise(e, x, a),
        "lowergamma" | "uppergamma" => lowergamma(e, x, a),
        "" => raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute '_eval_is_meromorphic'",
                e.class_name()
            ),
        ),
        o => not_ported(format!("{o}._eval_is_meromorphic")),
    }
}

/// `Pow._eval_is_meromorphic(x, a)`.
fn pow(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    // f**g is meromorphic if g is an integer and f is meromorphic.
    // E**(log(f)*g) is meromorphic if log(f)*g is meromorphic
    // and finite.
    let (base, exp) = (e.arg(0), e.arg(1));
    let base_merom = eval_is_meromorphic(base, x, a);
    if exp.is_Integer() {
        return base_merom;
    }

    let exp_merom = eval_is_meromorphic(exp, x, a);
    match base_merom {
        // f**g = E**(log(f)*g) may be meromorphic if the
        // singularities of log(f) and g cancel each other,
        // for example, if g = 1/log(f).
        Some(false) => {
            return if exp_merom == Some(true) {
                Some(false)
            } else {
                None
            };
        }
        None => return None,
        Some(true) => {}
    }

    let b = base.subs(x, a);
    // b is extended complex as base is meromorphic.
    // log(base) is finite and meromorphic when b != 0, zoo.
    let b_zero = b.is_zero();
    let log_defined = if b_zero == Some(true) {
        Some(false)
    } else {
        fuzzy_and([b.is_finite(), fuzzy_not(b_zero)])
    };
    match log_defined {
        // zero or pole of base
        Some(false) => return Some(false),
        None => return None,
        Some(true) => {}
    }

    if exp_merom != Some(true) {
        return exp_merom;
    }
    exp.subs(x, a).is_finite()
}

/// `Function._eval_is_meromorphic(x, a)`.
fn function(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    let Some((arg, rest)) = e.args().split_first() else {
        return Some(true);
    };
    if rest.iter().any(|arg| arg.has(x)) {
        return Some(false);
    }
    if eval_is_meromorphic(arg, x, a) != Some(true) {
        return None;
    }
    fuzzy_not(is_singular(e, &arg.subs(x, a)))
}

/// The `_singularities` of a function class.
enum Singularities {
    /// `True`: not holomorphic anywhere.
    Everywhere,
    /// `None`.
    Unknown,
    At(Vec<Expr>),
}

/// `type(e)._singularities`.
fn singularities(e: &Expr) -> Singularities {
    use Singularities::{At, Everywhere, Unknown};
    let zoo = s::complex_infinity;
    match e.cls() {
        C::Re | C::Im | C::Sign | C::Abs | C::Arg | C::Conjugate => Everywhere,
        C::Exp | C::ExpPolar | C::Gamma => At(vec![zoo()]),
        C::Log => At(vec![s::zero(), zoo()]),
        C::LambertW => {
            let minus_1_e = ops::neg(&crate::power::pow_with(
                &s::exp1(),
                &s::negative_one(),
                false,
            ));
            At(vec![minus_1_e, zoo()])
        }
        C::Atan | C::Acot => {
            let i = s::imaginary_unit();
            At(vec![i.clone(), ops::neg(&i)])
        }
        _ if e.is_a(Tag::TrigonometricFunction) || e.is_cls(C::Sinc) => At(vec![zoo()]),
        _ if e.is_a(Tag::InverseTrigonometricFunction) => {
            At(vec![s::one(), s::negative_one(), s::zero(), zoo()])
        }
        _ => Unknown,
    }
}

/// `type(e).is_singular(a)`: whether the argument is an essential
/// singularity or a branch point.
fn is_singular(e: &Expr, a: &Expr) -> Option<bool> {
    match singularities(e) {
        Singularities::Everywhere => Some(true),
        Singularities::Unknown => None,
        Singularities::At(points) => fuzzy_or(points.iter().map(|p| {
            if p.is_cls(C::ComplexInfinity) {
                a.is_infinite()
            } else {
                ops::sub(a, p).is_zero()
            }
        })),
    }
}

/// `Piecewise._eval_is_meromorphic(x, a)`.
fn piecewise(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    // Conditions often implicitly assume that the argument is real.
    // Hence, there needs to be some check for as_set.
    if a.is_real() != Some(true) {
        return None;
    }
    // Then, scan ExprCondPairs in the given order to find a piece that
    // would contain a, possibly as a boundary point.
    for ec in e.args() {
        let (e, c) = (ec.arg(0), ec.arg(1));
        let cond = c.subs(x, a);
        if cond.is_Relational() {
            return None;
        }
        let boundary = crate::sets::boundary(&crate::sets::as_set::as_set(c));
        if crate::sets::is_in(a, &boundary) {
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
fn lowergamma(e: &Expr, x: &Expr, a: &Expr) -> Option<bool> {
    let (s, z) = (e.arg(0), e.arg(1));
    let args_merom = fuzzy_and([eval_is_meromorphic(z, x, a), eval_is_meromorphic(s, x, a)]);
    if args_merom != Some(true) {
        return args_merom;
    }
    let z0 = z.subs(x, a);
    if s.is_integer() == Some(true) {
        return fuzzy_and([s.is_positive(), z0.is_finite()]);
    }
    let s0 = s.subs(x, a);
    fuzzy_and([s0.is_finite(), z0.is_finite(), fuzzy_not(z0.is_zero())])
}
