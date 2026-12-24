//! `frac`, the fractional part of a number.

use crate::accumbounds;
use crate::assume::fuzzy_or;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Head, Hints, call, call_with, ceiling, default_eval_is, floor, im};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::relational::{CmpOp, Fuzzy, boolean, is_eq_exact, raw_rel};
use crate::series::hooks::{at_zero, big_o, is_any};
use crate::series::protocol::{as_leading_term, dir, eval_nseries};

/// The head of `frac`.
pub struct FracHead;

impl Head for FracHead {
    fn class_id(&self) -> C {
        C::Frac
    }

    /// `frac.eval(arg)`.
    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let i = s::imaginary_unit();
        let (mut real, mut imag) = (s::zero(), s::zero());
        for t in args[0].add_args() {
            // Two checks are needed for complex arguments
            // see issue-7649 for details
            if super::imaginary(&t) {
                let m = im(&t);
                if !m.has(&i) {
                    imag = ops::add(&imag, &m);
                    continue;
                }
            }
            real = ops::add(&real, &t);
        }
        let (real, imag) = (part(&real), part(&imag));
        Some(ops::add(&real, &ops::mul(&i, &imag)))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let a = e.arg(0);
        match e.handler_owner(fact) {
            Some("frac._eval_is_finite") => Some(true),
            Some("frac._eval_is_real") => a.is_extended_real(),
            Some("frac._eval_is_imaginary") => a.is_imaginary(),
            Some("frac._eval_is_integer") => a.is_integer(),
            Some("frac._eval_is_zero") => fuzzy_or([a.is_zero(), a.is_integer()]),
            Some("frac._eval_is_negative") => Some(false),
            _ => default_eval_is(e, fact),
        }
    }

    crate::series::hooks::series_hooks! {
        nseries = nseries;
        leading_term = leading_term;
    }
}

/// `_eval(arg)` in `frac.eval`: the fractional part of a real sum.
fn part(arg: &Expr) -> Expr {
    if arg.is_cls(C::Infinity) || arg.is_cls(C::NegativeInfinity) {
        return bounds();
    }
    if arg.is_integer() == Some(true) {
        return s::zero();
    }
    if arg.is_number() {
        return if arg.is_cls(C::NaN) || arg.is_cls(C::ComplexInfinity) {
            s::nan()
        } else {
            ops::sub(arg, &floor(arg))
        };
    }
    call_with(C::Frac, vec![arg.clone()], Some(false))
}

/// `AccumBounds(0, 1)`.
fn bounds() -> Expr {
    accumbounds::new(&s::zero(), &s::one())
}

/// `frac._eval_rewrite_as_floor(arg)`: `arg - floor(arg)`.
pub(crate) fn rewrite_as_floor(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(ops::sub(&args[0], &floor(&args[0])))
}

/// `frac._eval_rewrite_as_ceiling(arg)`: `arg + ceiling(-arg)`.
pub(crate) fn rewrite_as_ceiling(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(ops::add(&args[0], &ceiling(&ops::neg(&args[0]))))
}

/// `floor._eval_rewrite_as_frac(arg)`: `arg - frac(arg)`.
pub(crate) fn floor_as_frac(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(ops::sub(&args[0], &call(C::Frac, vec![args[0].clone()])))
}

/// `ceiling._eval_rewrite_as_frac(arg)`: `arg + frac(-arg)`.
pub(crate) fn ceiling_as_frac(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(ops::add(&args[0], &call(C::Frac, vec![ops::neg(&args[0])])))
}

/// `frac._value_one_or_more(other)` (`S.true` or None).
fn value_one_or_more(other: &Expr) -> bool {
    other.is_extended_real() == Some(true)
        && (other.is_number() && {
            let res = ops::ge(other, &s::one());
            res.truthy() && !res.is_a(Tag::Relational)
        } || other.is_integer() == Some(true) && other.is_positive() == Some(true))
}

/// `frac.__ge__`, `__gt__`, `__le__` and `__lt__`.
pub(crate) fn rich(e: &Expr, other: &Expr, op: CmpOp) -> Expr {
    if e.is_extended_real() == Some(true) {
        // whether the value is below every value of frac
        let below = || match op {
            CmpOp::Ge | CmpOp::Lt => other.is_extended_nonpositive() == Some(true),
            CmpOp::Gt | CmpOp::Le => other.is_extended_negative() == Some(true),
        };
        let greater = matches!(op, CmpOp::Ge | CmpOp::Gt);
        // (no value is both, so that __gt__ asks in the other order does
        // not matter)
        if below() {
            return boolean(greater);
        }
        if value_one_or_more(other) {
            return boolean(!greater);
        }
    }
    raw_rel(op.class(), e, other)
}

/// `_eval_is_eq(lhs, rhs)` for `(floor, Expr)`, `(ceiling, Basic)` and
/// `(frac, Basic)`.
pub(crate) fn eval_is_eq(lhs: &Expr, rhs: &Expr) -> Fuzzy {
    let rewritten = |rule: &str| crate::functions::rewrite(lhs, rule, true, &Hints::default());
    if !lhs.is_cls(C::Frac) {
        // is_eq(...) or is_eq(...)
        let other = if lhs.is_cls(C::Floor) {
            "ceiling"
        } else {
            "floor"
        };
        let first = is_eq_exact(&rewritten(other), rhs);
        let truthy = match &first {
            Fuzzy::Py(v) => *v == Some(true),
            Fuzzy::Sym(e) => e.truthy(),
        };
        return if truthy {
            first
        } else {
            is_eq_exact(&rewritten("frac"), rhs)
        };
    }
    Fuzzy::Py(
        if rewritten("floor") == *rhs || rewritten("ceiling") == *rhs {
            Some(true)
        } else if rhs.is_extended_negative() == Some(true) || value_one_or_more(rhs) {
            // other < 0, or other >= 1
            Some(false)
        } else {
            None
        },
    )
}

/// `frac._eval_as_leading_term(x, logx, cdir)`.
fn leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let arg = e.arg(0);
    let arg0 = at_zero(arg, x);
    let r = at_zero(e, x);
    if arg0.is_finite() == Some(true) {
        return if r.is_zero() == Some(true) {
            if dir(arg, x, cdir).is_negative() == Some(true) {
                return s::one();
            }
            as_leading_term(&ops::sub(arg, &arg0), x, logx, cdir)
        } else {
            r
        };
    }
    if is_any(
        &arg0,
        &[C::ComplexInfinity, C::Infinity, C::NegativeInfinity],
    ) {
        return bounds();
    }
    as_leading_term(arg, x, logx, cdir)
}

/// `frac._eval_nseries(x, n, logx, cdir)`.
fn nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let arg = e.arg(0);
    let arg0 = at_zero(arg, x);
    let r = at_zero(e, x);
    if arg0.is_infinite() == Some(true) {
        return if ops::le(n, &s::zero()).truthy() {
            big_o(&s::one(), x)
        } else {
            let power = ops::pow(x, n);
            ops::add(&bounds(), &big_o(&power, x))
        };
    }
    let res = eval_nseries(&ops::sub(arg, &arg0), x, n, logx, cdir);
    let shift = if r.is_zero() != Some(true) {
        r
    } else if dir(arg, x, cdir).is_negative() == Some(true) {
        s::one()
    } else {
        s::zero()
    };
    ops::add(&res, &shift)
}
