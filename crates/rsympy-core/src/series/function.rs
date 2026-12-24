//! The series methods of `core.function.Function`, which the classes that
//! have none of their own use.

use crate::add::add;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{Hints, Nargs, ceiling, head_of};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::order::{contains, order};
use crate::polyhooks::cancel;
use crate::symbol::dummy;

use super::expr::{as_leading_term, get_o, getn, order_term, remove_o};
use super::outside::limit_at_zero;
use super::protocol::{eval_nseries_to, nseries_to, taylor_term};

/// The end of `range(.., n)`, which takes an int or an Integer.
pub(crate) fn range_stop(n: &Expr) -> i64 {
    let Some(n) = n.as_int() else {
        raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                n.class_name()
            ),
        )
    };
    n.as_i64()
        .unwrap_or_else(|| not_ported("a series with a huge number of terms"))
}

/// `Function._eval_aseries(n, args0, x, logx)`.
pub(super) fn eval_aseries(e: &Expr, args0: &[Expr]) -> ! {
    raise(
        ErrorKind::PoleError,
        format!(
            "Asymptotic expansion of {} around {args0:?} is not implemented.",
            e.class_name()
        ),
    )
}

fn cannot_expand(e: &Expr) -> ! {
    raise(ErrorKind::PoleError, format!("Cannot expand {e} around 0"))
}

/// `Function._eval_nseries(x, n, logx, cdir)`: also for functions of several
/// arguments, but the expansion is always in one variable. It gives
/// asymptotic expansions where the class has them.
pub(crate) fn eval_nseries(
    slf: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    _cdir: &Expr,
) -> Expr {
    let zero = s::zero();
    let args = slf.args();
    // (TupleArg.limit and TupleArg.as_leading_term, of hyper's parameters)
    let each = |t: &Expr, f: &dyn Fn(&Expr) -> Expr| match t.cls() {
        C::TupleArg => crate::construct::raw(C::TupleArg, t.args().iter().map(f).collect()),
        _ => f(t),
    };
    let limit = |t: &Expr| each(t, &|t| limit_at_zero(t, x));
    let args0: Vec<Expr> = args.iter().map(limit).collect();
    if args0.iter().any(|t| t.is_finite() == Some(false)) {
        let leading = args
            .iter()
            .map(|t| each(t, &|t| as_leading_term(t, x, logx, &zero)));
        let leading: Vec<Expr> = leading.collect();
        let a0: Vec<Expr> = leading.iter().map(limit).collect();
        let infinite = |t: &Expr| {
            [C::Infinity, C::NegativeInfinity, C::ComplexInfinity, C::NaN]
                .iter()
                .any(|c| t.has_cls(*c))
        };
        if a0.iter().any(infinite) {
            let Some(n) = n.as_int().and_then(|n| n.as_i64()) else {
                not_ported("_eval_aseries with an n that is no int")
            };
            return head_of(slf).eval_aseries(slf, n, &args0, x, logx);
        }
        return expand_around_logarithm(slf, x, n, logx, &a0);
    }

    let nargs = head_of(slf).nargs();
    let nargs: Option<&[i64]> = match &nargs {
        Nargs::Naturals0 => None,
        Nargs::Finite(counts) => Some(counts),
    };
    let general = match nargs {
        None => true,
        Some(counts) => counts == [1] && args0[0].truthy() || counts.iter().any(|c| *c > 1),
    };
    if general {
        let e1 = slf.expand(true, &Hints::default());
        if *slf == e1 {
            // for example when e = sin(x+1) or e = sin(cos(x))
            // let's try the general algorithm
            return taylor(slf, x, n);
        }
        return nseries_to(&e1, x, n, logx, &zero);
    }

    let arg = &args[0];
    let mut l: Vec<Expr> = Vec::new();
    let mut previous: Option<Expr> = None;
    // try to predict a number of terms needed
    let mut nterms = ops::add(n, &Expr::integer(2));
    let lead = as_leading_term(arg, x, None, &zero);
    let cf = getn(&order(&lead, std::slice::from_ref(x))).expect("an Order");
    if cf != zero {
        let terms = ops::div(n, &cf);
        if !terms.is_Number() {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'ceiling'", terms.class_name()),
            );
        }
        nterms = ceiling(&terms);
    }
    for i in 0..range_stop(&nterms) {
        let g = taylor_term(slf, i, arg, previous.as_slice());
        let g = nseries_to(&g, x, n, logx, &zero);
        l.push(g.clone());
        previous = Some(g);
    }
    ops::add(&add(l), &order_term(x, n))
}

/// The part of `Function._eval_nseries` for an argument that goes to
/// infinity, but only logarithmically so. We are supposed to do a power
/// series expansion "around the logarithmic term", e.g.
/// `f(1+x+log(x)) -> f(1+logx) + x*f'(1+logx) + O(x**2)`, where `logx` is
/// given in the argument.
fn expand_around_logarithm(
    slf: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    a0: &[Expr],
) -> Expr {
    let zero = s::zero();
    let mut q: Vec<Expr> = Vec::new();
    let mut v: Option<(Expr, Expr)> = None;
    let z: Vec<Expr> = slf
        .args()
        .iter()
        .zip(a0)
        .map(|(t, r0)| ops::sub(&eval_nseries_to(t, x, n, logx, &zero), r0))
        .collect();
    let p: Vec<Expr> = z.iter().map(|_| dummy(None, &[])).collect();
    let mut last = None;
    for ((ai, zi), pi) in a0.iter().zip(&z).zip(&p) {
        if zi.has(x) {
            if v.is_some() {
                raise(ErrorKind::NotImplementedError, "");
            }
            q.push(ops::add(ai, pi));
            v = Some((pi.clone(), zi.clone()));
        } else {
            q.push(ai.clone());
        }
        last = Some(zi);
    }
    let e1 = slf.func(q);
    let Some((v, _)) = v else {
        return e1;
    };
    // (`zi` is the loop variable: the last argument's, as in SymPy)
    let zi = last.expect("an argument");
    let series = eval_nseries_to(&e1, &v, n, logx, &zero);
    let Some(o) = get_o(&series) else {
        raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'expr'",
        )
    };
    let series = remove_o(&series)
        .subs(&v, zi)
        .expand(true, &Hints::default());
    let o = order(&o.arg(0).subs(&v, zi), std::slice::from_ref(x));
    ops::add(&series, &o)
}

/// The Taylor series of `slf` at 0, by differentiating.
fn taylor(slf: &Expr, x: &Expr, n: &Expr) -> Expr {
    let zero = s::zero();
    let mut e = slf.clone();
    if let [arg] = e.args() {
        // issue 14411
        e = e.func(vec![cancel(arg)]);
    }
    let term = e.subs(x, &zero);
    if term.is_finite() == Some(false) || term.is_cls(C::NaN) {
        cannot_expand(slf);
    }
    let mut series = term;
    let mut fact = s::one();

    let xi = crate::symbol::uniquely_named_symbol("xi", slf);
    e = e.subs(x, &xi);
    for i in 1..range_stop(n) {
        let i = Expr::integer(i);
        fact = ops::mul(&fact, &i);
        e = e.diff(&xi);
        let mut value = e.subs(&xi, &zero);
        if value.is_cls(C::NaN) {
            // try to evaluate a limit if we have to
            value = limit_at_zero(&e, &xi);
        }
        if value.is_finite() == Some(false) {
            cannot_expand(slf);
        }
        let term = ops::div(&ops::mul(&value, &ops::pow(x, &i)), &fact);
        series = ops::add(&series, &term.expand(true, &Hints::default()));
    }
    ops::add(&series, &order_term(x, n))
}

/// `Function._eval_as_leading_term(x, logx, cdir)`: the function itself,
/// unless an argument vanishes; then the class should have its own method.
pub(super) fn eval_as_leading_term(slf: &Expr, x: &Expr, logx: Option<&Expr>) -> Expr {
    let o = order(&s::one(), std::slice::from_ref(x));
    let args: Vec<Expr> = slf
        .args()
        .iter()
        .map(|a| as_leading_term(a, x, logx, &s::zero()))
        .collect();
    if args
        .iter()
        .any(|a| a.free_symbols().contains(x) && contains(&o, a) == Some(true))
    {
        // Whereas x and any finite number are contained in O(1, x),
        // expressions like 1/x are not. If any arg simplified to a
        // vanishing expression as x -> 0 (like x or x**2, but not
        // 3, 1/x, etc...) then the _eval_as_leading_term is needed
        // to supply the first non-zero term of the series.
        raise(
            ErrorKind::NotImplementedError,
            format!("{} has no _eval_as_leading_term routine", slf.class_name()),
        );
    }
    slf.clone()
}
