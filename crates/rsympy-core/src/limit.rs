//! `sympy.series.limits`: the class `Limit` and `limit`, which computes
//! one ([`compute_limit`]).

use crate::basic::{Pattern, has};
use crate::derivative::is_deep;
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::exprtools::{factor_terms, py_gt};
use crate::facts::Fact;
use crate::functions::{Hints, abs, exp, log, re, sign};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::polyhooks;
use crate::series::gruntz::{gruntz, series_error};
use crate::series::meromorphic::is_meromorphic;
use crate::series::protocol::{as_leading_term, leadterm};
use crate::symbol::{dummy, symbol};

/// `Limit(e, z, z0, dir)` with `dir` one of `"+"`, `"-"`, `"+-"`.
pub fn limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    new(e, z, z0, &symbol(dir))
}

/// `Limit(e, z, z0, dir)` with `dir` a Symbol, as the args hold it.
pub fn new(e: &Expr, z: &Expr, z0: &Expr, dir: &Expr) -> Expr {
    let times_i = |x: &Expr| ops::mul(&s::imaginary_unit(), x);
    let mut dir = dir.clone();
    if *z0 == s::infinity() || *z0 == times_i(&s::infinity()) {
        dir = symbol("-");
    } else if *z0 == s::negative_infinity() || *z0 == times_i(&s::negative_infinity()) {
        dir = symbol("+");
    }

    if has(z0, &[Pattern::Expr(z.clone())]) {
        raise(
            ErrorKind::NotImplementedError,
            format!("Limits approaching a variable point are not supported ({z} -> {z0})"),
        );
    }
    if !dir.is_Symbol() {
        raise(
            ErrorKind::TypeError,
            format!(
                "direction must be of type basestring or Symbol, not {}",
                dir.class_name()
            ),
        );
    }
    if !matches!(dir.to_string().as_str(), "+" | "-" | "+-") {
        raise(
            ErrorKind::ValueError,
            format!("direction must be one of '+', '-' or '+-', not {dir}"),
        );
    }
    crate::construct::raw(C::Limit, vec![e.clone(), z.clone(), z0.clone(), dir])
}

/// `limit(e, z, z0, dir)`: the limit of `e` for `z -> z0`, or a `Limit`
/// when it is not found.
pub fn compute_limit(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    compute(&limit(e, z, z0, dir))
}

/// `Limit.doit(deep=False)`, which is how `limit` works one out.
pub fn compute(l: &Expr) -> Expr {
    doit(l, &Hints::flags(&[("deep", false)]))
}

fn is_limit(e: &Expr) -> bool {
    e.is_cls(C::Limit)
}

/// `isinstance(e, Function)` but for an undefined one.
fn is_known_function(e: &Expr) -> bool {
    e.is_Function() && !e.is_a(Tag::AppliedUndef)
}

/// `heuristics(e, z, z0, dir)`: the limit term by term, for simple cases;
/// `None` when that does not decide it.
pub fn heuristics(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Option<Expr> {
    if *z0 == s::infinity() {
        let inverse = ops::div(&s::one(), z);
        let rv = compute_limit(&e.subs(z, &inverse), z, &s::zero(), "+");
        return (!is_limit(&rv)).then_some(rv);
    }
    if !(e.is_Mul() || e.is_Add() || e.is_Pow() || is_known_function(e)) {
        return None;
    }
    let mut r: Vec<Expr> = Vec::new();
    for a in e.args() {
        let l = compute_limit(a, z, z0, dir);
        if l.has(&s::infinity()) && l.is_finite().is_none() {
            if !e.is_Add() {
                return None;
            }
            let mut m = factor_terms(e, false, false, false, true);
            if !m.is_Mul() {
                m = polyhooks::together(&m); // try together
            }
            if !m.is_Mul() {
                m = polyhooks::factor(e); // try factor if the previous methods failed
            }
            return if m.is_Mul() {
                heuristics(&m, z, z0, dir)
            } else {
                None
            };
        } else if is_limit(&l) || l.is_cls(C::NaN) {
            return None;
        }
        r.push(l);
    }
    if r.is_empty() {
        return None;
    }
    let mut rv = e.func(r.clone());
    let is_bounds = crate::accumbounds::is_bounds;
    if rv.is_cls(C::NaN) && e.is_Mul() && r.iter().any(is_bounds) {
        let (bounds, others): (Vec<_>, Vec<_>) =
            r.iter().zip(e.args()).partition(|(l, _)| is_bounds(l));
        if !others.is_empty() {
            let e2 = others.into_iter().map(|(_, a)| a.clone()).collect();
            let r2 = bounds.into_iter().map(|(l, _)| l.clone()).collect();
            let e3 = polyhooks::simplify(&crate::mul::mul(e2));
            let l = compute_limit(&e3, z, z0, dir);
            rv = ops::mul(&l, &crate::mul::mul(r2));
        }
    }
    if rv.is_cls(C::NaN) {
        let rat_e = catch_kind(ErrorKind::PolynomialError, || polyhooks::ratsimp(e))?;
        if rat_e.is_cls(C::NaN) || rat_e == *e {
            return None;
        }
        return Some(compute_limit(&rat_e, z, z0, dir));
    }
    Some(rv)
}

/// `Limit.pow_heuristics(e)`: the limit of a power, for the limit `slf`
/// (whose own point is what the limits here go to, from the right).
pub(crate) fn pow_heuristics(slf: &Expr, e: &Expr) -> Option<Expr> {
    let (z, z0) = (slf.arg(1), slf.arg(2));
    let (b1, e1) = (e.arg(0), e.arg(1));
    if !b1.has(z) {
        let res = compute_limit(&ops::mul(e1, &log(b1)), z, z0, "+");
        return Some(exp(&res));
    }
    let ex_lim = compute_limit(e1, z, z0, "+");
    let base_lim = compute_limit(b1, z, z0, "+");
    if base_lim == s::one() && (ex_lim == s::infinity() || ex_lim == s::negative_infinity()) {
        let res = compute_limit(&ops::mul(e1, &(b1 - 1)), z, z0, "+");
        return Some(exp(&res));
    }
    if base_lim == s::negative_infinity() && ex_lim == s::infinity() {
        return Some(s::complex_infinity());
    }
    None
}

/// The local function `set_signs(expr)` of `Limit.doit`: replaces `Abs`,
/// `sign` and `arg` where the sign of the argument near `z0` is known.
fn set_signs(expr: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    if expr.args().is_empty() {
        return expr.clone();
    }
    let newargs: Vec<Expr> = expr
        .args()
        .iter()
        .map(|a| set_signs(a, z, z0, dir))
        .collect();
    let expr = if newargs != expr.args() {
        expr.func(newargs)
    } else {
        expr.clone()
    };
    // the values for a negative and for a positive argument
    let values: fn(&Expr) -> (Expr, Expr) = match expr.cls() {
        C::Abs => |a| (ops::neg(a), a.clone()),
        C::Sign => |_| (s::negative_one(), s::one()),
        C::Arg => |_| (s::pi(), s::zero()),
        _ => return expr,
    };
    let a = expr.arg(0);
    let sig = catch_kind(ErrorKind::NotImplementedError, || {
        let sig = compute_limit(a, z, z0, dir);
        if sig.is_zero() == Some(true) {
            compute_limit(&ops::div(&s::one(), a), z, z0, dir)
        } else {
            sig
        }
    });
    if let Some(sig) = sig
        && sig.is_extended_real() == Some(true)
    {
        let zero = s::zero();
        if ops::lt(&sig, &zero).is_cls(C::BooleanTrue) {
            return values(a).0;
        } else if ops::gt(&sig, &zero).is_cls(C::BooleanTrue) {
            return values(a).1;
        }
    }
    expr
}

/// `bool(int(ex) & 1)` for an exponent.
fn is_odd(ex: &Expr) -> bool {
    let i = crate::rounding::expr_int(ex);
    i.is_odd()
}

/// `Limit.doit(**hints)`.
pub(crate) fn doit(slf: &Expr, hints: &Hints) -> Expr {
    let [e, z, z0, dir] = slf.args() else {
        raise(ErrorKind::ValueError, "not enough values to unpack")
    };
    let mut dir = dir.to_string();
    if dir == "+-" {
        return both_sides(slf, e, z, z0);
    }
    let (mut e, mut z, mut z0) = (e.clone(), z.clone(), z0.clone());

    if z0.is_cls(C::ComplexInfinity) {
        raise(
            ErrorKind::NotImplementedError,
            "Limits at complex infinity are not implemented",
        );
    }

    if let Some(l) = crate::series::taylor::limit(&e, &z, &z0, &dir) {
        return l;
    }

    if z0.is_infinite() == Some(true) {
        let cdir = sign(&z0);
        let cdir = ops::div(&cdir, &abs(&cdir));
        e = e.subs(&z, &ops::mul(&cdir, &z));
        dir = "-".to_string();
        z0 = s::infinity();
    }

    if is_deep(hints) {
        e = e.doit(hints);
        z = z.doit(hints);
        z0 = z0.doit(hints);
    }

    if e == z {
        return z0;
    }
    if !e.has(&z) {
        return e;
    }
    if z0.is_cls(C::NaN) {
        return z0;
    }
    if [C::NaN, C::Infinity, C::NegativeInfinity, C::ComplexInfinity]
        .iter()
        .any(|c| e.has_cls(*c))
    {
        return slf.clone();
    }
    if e.is_Order() {
        let l = compute_limit(e.arg(0), &z, &z0, "+");
        return crate::order::order(&l, &e.args()[1..]);
    }

    let mut cdir = if dir == "+" {
        s::one()
    } else {
        s::negative_one()
    };

    if e.has_cls(C::Float) {
        // Convert floats like 0.5 to exact SymPy numbers like S.Half, to
        // prevent rounding errors which can lead to unexpected execution
        // of conditional blocks that work on comparisons
        // Also see comments in https://github.com/sympy/sympy/issues/19453
        e = polyhooks::nsimplify(&e);
    }
    e = set_signs(&e, &z, &z0, &dir);

    // the limit when the leading term has a nonzero power, for `cdir`
    // = 1 or -1
    let oo_times_sign = |cdir: &Expr, coeff: &Expr| {
        let oo = if *cdir == s::one() {
            s::infinity()
        } else {
            s::negative_infinity()
        };
        ops::mul(&oo, &sign(coeff))
    };
    let zero = s::zero();
    let at_infinity = z0 == s::infinity();

    if is_meromorphic(&e, &z, &z0) == Some(true) {
        let newe = if at_infinity {
            // cdir changes sign as oo- should become 0+
            cdir = ops::neg(&cdir);
            e.subs(&z, &ops::div(&s::one(), &z))
        } else {
            e.subs(&z, &ops::add(&z, &z0))
        };
        let lead = catch_kind(ErrorKind::ValueError, || leadterm(&newe, &z, None, &cdir));
        if let Some((coeff, ex)) = lead {
            if py_gt(&ex, &zero) {
                return zero;
            } else if ex == zero {
                return coeff;
            }
            if cdir == s::one() || !is_odd(&ex) {
                return ops::mul(&s::infinity(), &sign(&coeff));
            }
            return ops::mul(&s::negative_infinity(), &sign(&coeff));
        }
    }

    let (newe, newz);
    if at_infinity {
        if e.is_Mul() {
            e = factor_terms(&e, false, false, false, true);
        }
        let facts: Vec<(Fact, bool)> = [
            (Fact::Positive, z.is_positive()),
            (Fact::Negative, z.is_negative()),
            (Fact::Real, z.is_real()),
        ]
        .into_iter()
        .filter_map(|(f, v)| Some((f, v?)))
        .collect();
        newz = dummy(Some("z"), &facts);
        newe = e.subs(&z, &ops::div(&s::one(), &newz));
        // cdir changes sign as oo- should become 0+
        cdir = ops::neg(&cdir);
    } else {
        newe = e.subs(&z, &ops::add(&z, &z0));
        newz = z.clone();
    }
    match series_error(|| leadterm(&newe, &newz, None, &cdir)) {
        // The NotImplementedError catching is for custom functions
        None => {
            e = crate::powsimp::powsimp(&e, crate::powsimp::Combine::All);
            if e.is_Pow()
                && let Some(r) = pow_heuristics(slf, &e)
            {
                return r;
            }
            let r = series_error(|| {
                let coeff = as_leading_term(&newe, &newz, None, &cdir);
                if coeff != newe && (coeff.has_cls(C::Exp) || coeff.has(&s::exp1())) {
                    let left = re(&cdir).is_negative() == Some(true);
                    return Some(gruntz(&coeff, &newz, &zero, if left { "-" } else { "+" }));
                }
                None
            });
            if let Some(Some(r)) = r {
                return r;
            }
        }
        Some((coeff, ex)) => {
            if crate::accumbounds::is_bounds(&coeff) && ex == zero {
                return coeff;
            }
            if [C::Infinity, C::NegativeInfinity, C::ComplexInfinity, C::NaN]
                .iter()
                .any(|c| coeff.has_cls(*c))
            {
                return slf.clone();
            }
            if !coeff.has(&newz) {
                if ex.is_positive() == Some(true) {
                    return zero;
                } else if ex == zero {
                    return coeff;
                } else if ex.is_negative() == Some(true) {
                    let r = oo_times_sign(&cdir, &coeff);
                    if cdir == s::one() {
                        return r;
                    }
                    let turn = ops::pow(&s::negative_one(), &ops::add(&s::one(), &ex));
                    return ops::mul(&r, &turn);
                }
                raise(
                    ErrorKind::NotImplementedError,
                    format!("Not sure of sign of {ex}"),
                );
            }
        }
    }

    // gruntz fails on factorials but works with the gamma function
    // If no factorial term is present, e should remain unchanged.
    // factorial is defined to be zero for negative inputs (which
    // differs from gamma) so only rewrite for non-negative z0.
    if z0.is_extended_nonnegative() == Some(true) {
        let factorial = [Pattern::Class(C::Factorial)];
        e = crate::rewrite::rewrite(&e, &factorial, "gamma", true, &Hints::default());
    }

    let r = match crate::error::catch(|| gruntz(&e, &z, &z0, &dir)) {
        Ok(r) if !r.is_cls(C::NaN) => return r,
        Err(err)
            if err.kind != ErrorKind::PoleError
                && !err.kind.is_subclass_of(ErrorKind::ValueError) =>
        {
            crate::error::reraise(err)
        }
        _ => heuristics(&e, &z, &z0, &dir),
    };
    r.unwrap_or_else(|| slf.clone())
}

/// `Limit.doit` for `dir="+-"`: the limits from both sides, if they agree.
fn both_sides(slf: &Expr, e: &Expr, z: &Expr, z0: &Expr) -> Expr {
    let r = compute_limit(e, z, z0, "+");
    let l = compute_limit(e, z, z0, "-");
    if is_limit(&r) && is_limit(&l) && r.arg(0) == l.arg(0) {
        return slf.clone();
    }
    if r == l {
        return l;
    }
    if r.is_infinite() == Some(true) && l.is_infinite() == Some(true) {
        return s::complex_infinity();
    }
    raise(
        ErrorKind::ValueError,
        format!("The limit does not exist since left hand limit = {l} and right hand limit = {r}"),
    )
}
