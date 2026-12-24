//! What the series hooks of the function classes (`functions/*/series.rs`)
//! have in common: Python's calls with their default arguments, `Expr.dir`,
//! and the shape that the inverse functions' methods share.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{Hints, call, im, re};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::order::order;
use crate::polyhooks::cancel;
use crate::powsimp::{Combine, powsimp};
use crate::series::outside::limit;
use crate::series::protocol::{
    as_leading_term, dir, eval_as_leading_term, eval_nseries, function_eval_nseries, nseries,
    remove_o, series_terms,
};
use crate::symbol::dummy;

/// The names the hook modules use.
pub(crate) mod prelude {
    pub(crate) use super::{
        at_zero, big_o, cannot_expand, default_expand, dir_or_right, func, int, is, is_any,
        leading, limit_from, own_leading_term, plain_nseries, sqrt, yes,
    };
    pub(crate) use crate::expr::Expr;
    pub(crate) use crate::generated::ClassId as C;
    pub(crate) use crate::numbers::s;
    pub(crate) use crate::ops;
    pub(crate) use crate::polyhooks::cancel;
    pub(crate) use crate::series::outside::limit_at_zero;
    pub(crate) use crate::series::protocol::{
        as_leading_term, dir, eval_nseries, function_eval_nseries, leadterm, remove_o,
    };
}

pub(crate) fn int(n: i64) -> Expr {
    Expr::integer(n)
}

pub(crate) fn yes(v: Option<bool>) -> bool {
    v == Some(true)
}

pub(crate) fn sqrt(x: &Expr) -> Expr {
    ops::pow(x, &s::half())
}

/// `e is S.<singleton>`.
pub(crate) fn is(e: &Expr, singleton: C) -> bool {
    e.is_cls(singleton)
}

/// `e in (S.a, S.b, ...)`; `-I` has no class of its own, so it is the
/// caller's business.
pub(crate) fn is_any(e: &Expr, singletons: &[C]) -> bool {
    singletons.iter().any(|c| *e == s_of(*c))
}

/// The singleton of a class (those the hooks compare with).
fn s_of(c: C) -> Expr {
    match c {
        C::Zero => s::zero(),
        C::One => s::one(),
        C::NegativeOne => s::negative_one(),
        C::ImaginaryUnit => s::imaginary_unit(),
        C::Infinity => s::infinity(),
        C::NegativeInfinity => s::negative_infinity(),
        C::ComplexInfinity => s::complex_infinity(),
        _ => unreachable!("not compared with"),
    }
}

/// `raise PoleError("Cannot expand %s around 0" % (self))`.
pub(crate) fn cannot_expand(e: &Expr) -> ! {
    raise(ErrorKind::PoleError, format!("Cannot expand {e} around 0"))
}

/// `self.func(x)`.
pub(crate) fn func(e: &Expr, x: &Expr) -> Expr {
    call(e.cls(), vec![x.clone()])
}

/// `e.expand()`.
pub(crate) fn default_expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

/// `e.subs(x, 0)`.
pub(crate) fn at_zero(e: &Expr, x: &Expr) -> Expr {
    e.subs(x, &s::zero())
}

/// `O(e, x)`.
pub(crate) fn big_o(e: &Expr, x: &Expr) -> Expr {
    order(e, std::slice::from_ref(x))
}

/// `e.as_leading_term(x)`.
pub(crate) fn leading(e: &Expr, x: &Expr) -> Expr {
    as_leading_term(e, x, None, &s::zero())
}

/// `e._eval_nseries(x, n, logx)`.
pub(crate) fn plain_nseries(e: &Expr, x: &Expr, n: i64, logx: Option<&Expr>) -> Expr {
    super::protocol::eval_nseries_without_cdir(e, x, &Expr::integer(n), logx)
}

/// `e._eval_as_leading_term(x, logx=logx, cdir=cdir)` where the result is
/// used as an expression.
pub(crate) fn own_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    eval_as_leading_term(e, x, logx, cdir).unwrap_or_else(|| {
        raise(
            ErrorKind::NotImplementedError,
            format!("as_leading_term({e}, {x})"),
        )
    })
}

/// `e.limit(x, 0, dir='-' if re(cdir).is_negative else '+')`.
pub(crate) fn limit_from(e: &Expr, x: &Expr, cdir: &Expr) -> Expr {
    let dir = if yes(re(cdir).is_negative()) {
        "-"
    } else {
        "+"
    };
    limit(e, x, &s::zero(), dir)
}

/// `e.dir(x, cdir if cdir else 1)`.
pub(crate) fn dir_or_right(e: &Expr, x: &Expr, cdir: &Expr) -> Expr {
    let right = s::one();
    dir(e, x, if cdir.truthy() { cdir } else { &right })
}

// ---------------------------------------------------------------------------
// inverse functions

/// What an inverse function does at a point of its branch cut, given the
/// direction in which the argument leaves it.
pub(crate) enum Cut {
    /// Not on the cut, or on the side that the value belongs to.
    Same,
    /// The value on the other side, from the one on the cut.
    Other(fn(&Expr) -> Expr),
    /// Along the cut: go through the logarithms.
    Along,
}

/// The sign of the part of `dir` across the cut: `Some(true)` if positive,
/// `Some(false)` if negative, `None` if neither is known.
pub(crate) fn side(part: &Expr) -> Option<bool> {
    if yes(part.is_negative()) {
        Some(false)
    } else if yes(part.is_positive()) {
        Some(true)
    } else {
        None
    }
}

/// [`side`] of the imaginary part.
pub(crate) fn im_side(dir: &Expr) -> Option<bool> {
    side(&im(dir))
}

/// [`side`] of the real part.
pub(crate) fn re_side(dir: &Expr) -> Option<bool> {
    side(&re(dir))
}

/// The two results most classes have: `below` when the side is negative and
/// `if_below` holds, `above` when it is positive and `if_above` holds.
pub(crate) fn two_sided(
    side: Option<bool>,
    (if_below, below): (bool, fn(&Expr) -> Expr),
    (if_above, above): (bool, fn(&Expr) -> Expr),
) -> Cut {
    match side {
        None => Cut::Along,
        Some(false) if if_below => Cut::Other(below),
        Some(true) if if_above => Cut::Other(above),
        Some(_) => Cut::Same,
    }
}

/// `self.rewrite(log)._eval_as_leading_term(x, logx=logx, cdir=cdir)`.
pub(crate) fn leading_by_log(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    own_leading_term(&e.rewrite("log"), x, logx, cdir)
}

/// `self.rewrite(log)._eval_nseries(x, n, logx=logx, cdir=cdir)`.
pub(crate) fn nseries_by_log(e: &Expr, x: &Expr, n: i64, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    eval_nseries(&e.rewrite("log"), x, n, logx, cdir)
}

/// The expansion of an inverse function at a branch point with a square
/// root.
pub(crate) struct RootPoint {
    /// The function's argument near the point, in terms of `t`.
    pub near: fn(&Expr) -> Expr,
    /// The distance of the function's argument from the point.
    pub distance: Expr,
    /// The value at the point, for an argument that is not meromorphic
    /// there; `None` in the classes that do not test that.
    pub value: Option<Expr>,
}

/// The branch of `_eval_nseries` for `point`: the series in `t`, with
/// `sqrt(point.distance)` for `t`.
pub(crate) fn nseries_at_root_point(
    e: &Expr,
    x: &Expr,
    n: i64,
    logx: Option<&Expr>,
    point: RootPoint,
) -> Expr {
    let t = dummy(Some("t"), &[(Fact::Positive, true)]);
    let ser = func(e, &(point.near)(&t)).rewrite("log");
    let ser = nseries(&ser, &t, 2 * n, None, &s::zero());
    let arg1 = point.distance;
    let f = leading(&arg1, x);
    let g = (&arg1 - &f) / &f;
    if let Some(value) = point.value
        && !yes(super::meromorphic::is_meromorphic(&g, x, &s::zero()))
    {
        // cannot be expanded
        return if n == 0 {
            order(&s::one(), &[])
        } else {
            value + big_o(&sqrt(x), x)
        };
    }
    let res1 = plain_nseries(&sqrt(&(s::one() + g)), x, n, logx);
    let res = default_expand(&(remove_o(&res1) * sqrt(&f)));
    let ser = default_expand(&remove_o(&ser).subs(&t, &res));
    powsimp(&ser, Combine::All) + big_o(&ops::pow(x, &int(n)), x)
}

/// `cut(e, x0, dir)`: what `e`'s class does at the point `x0`; `dir` gives
/// the direction in which the argument leaves it, when it is asked for.
pub(crate) type CutAt = fn(&Expr, &Expr, &dyn Fn() -> Expr) -> Cut;

/// `e._eval_as_leading_term` of an inverse function away from its branch
/// points, with `x0` the value of its argument and `expand` what is done
/// to a result that comes from the logarithms.
pub(crate) fn leading_on_branch(
    e: &Expr,
    (x, logx, cdir): (&Expr, Option<&Expr>, &Expr),
    x0: &Expr,
    cut: CutAt,
    expand: fn(&Expr) -> Expr,
) -> Expr {
    match cut(e, x0, &|| dir_or_right(e.arg(0), x, cdir)) {
        Cut::Same => func(e, x0),
        Cut::Other(f) => f(&func(e, x0)),
        Cut::Along => expand(&leading_by_log(e, x, logx, cdir)),
    }
}

/// `e._eval_nseries` of an inverse function away from its branch points:
/// `Function._eval_nseries`, moved to the right branch by `cut(arg0, dir)`.
pub(crate) fn nseries_on_branch(
    e: &Expr,
    (x, n, logx, cdir): (&Expr, i64, Option<&Expr>, &Expr),
    arg0: &Expr,
    cut: CutAt,
) -> Expr {
    let res = function_eval_nseries(e, x, n, logx, &s::zero());
    if is(arg0, C::ComplexInfinity) {
        return res;
    }
    match cut(e, arg0, &|| dir_or_right(e.arg(0), x, cdir)) {
        Cut::Same => res,
        Cut::Other(f) => f(&res),
        Cut::Along => nseries_by_log(e, x, n, logx, cdir),
    }
}

/// `x0 = arg.subs(x, 0).cancel()`.
pub(crate) fn value_at_zero(arg: &Expr, x: &Expr) -> Expr {
    cancel(&at_zero(arg, x))
}

/// `enumerate(z.lseries(t))` in `log`'s methods: whether, before the sixth
/// term, one is not real, or the series ends (`i < 5` after the loop), with
/// the term reached.
pub(crate) fn first_unreal_term(z: &Expr, t: &Expr) -> Option<Expr> {
    let mut last = None;
    for (i, term) in series_terms(z, t).enumerate() {
        if i == 5 {
            return None;
        }
        let real = yes(term.is_real());
        last = Some(term);
        if !real {
            break;
        }
    }
    last
}

/// Gives a [`Head`](crate::functions::Head) impl its series hooks from the
/// functions of its module's `series` submodule.
macro_rules! series_hooks {
    ($($hook:ident = $f:expr;)*) => {
        $($crate::series::hooks::series_hooks!(@$hook $f);)*
    };
    (@nseries $f:expr) => {
        fn eval_nseries(
            &self,
            e: &Expr,
            x: &Expr,
            n: i64,
            logx: Option<&Expr>,
            cdir: &Expr,
        ) -> Expr {
            let f: fn(&Expr, &Expr, i64, Option<&Expr>, &Expr) -> Expr = $f;
            f(e, x, n, logx, cdir)
        }
    };
    // (for a method that also takes an `n` that is no int)
    (@nseries_to $f:expr) => {
        fn eval_nseries(
            &self,
            e: &Expr,
            x: &Expr,
            n: i64,
            logx: Option<&Expr>,
            cdir: &Expr,
        ) -> Expr {
            self.eval_nseries_to(e, x, &Expr::integer(n), logx, cdir)
        }

        fn eval_nseries_to(
            &self,
            e: &Expr,
            x: &Expr,
            n: &Expr,
            logx: Option<&Expr>,
            cdir: &Expr,
        ) -> Expr {
            let f: fn(&Expr, &Expr, &Expr, Option<&Expr>, &Expr) -> Expr = $f;
            f(e, x, n, logx, cdir)
        }
    };
    (@leading_term $f:expr) => {
        fn eval_as_leading_term(
            &self,
            e: &Expr,
            x: &Expr,
            logx: Option<&Expr>,
            cdir: &Expr,
        ) -> Expr {
            let f: fn(&Expr, &Expr, Option<&Expr>, &Expr) -> Expr = $f;
            f(e, x, logx, cdir)
        }
    };
    (@aseries $f:expr) => {
        fn eval_aseries(
            &self,
            e: &Expr,
            n: i64,
            args0: &[Expr],
            x: &Expr,
            logx: Option<&Expr>,
        ) -> Expr {
            let f: fn(&Expr, i64, &[Expr], &Expr, Option<&Expr>) -> Expr = $f;
            f(e, n, args0, x, logx)
        }
    };
    (@taylor_term $f:expr) => {
        fn taylor_term(&self, n: i64, x: &Expr, previous_terms: &[Expr]) -> Expr {
            let f: fn($crate::generated::ClassId, i64, &Expr, &[Expr]) -> Expr = $f;
            f(self.class_id(), n, x, previous_terms)
        }
    };
}
pub(crate) use series_hooks;
