//! The series methods as `core.expr.Expr` defines them, and `Add`'s
//! `removeO` and `getO`.

use std::cell::RefCell;
use std::collections::HashMap;

use crate::basic::{Pattern, atoms, has};
use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{abs, ceiling, log, sign};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::order::order;
use crate::symbol::dummy;

use super::outside::{limit_at_zero, simplify};
use super::protocol::{eval_as_leading_term, eval_nseries};
use super::sequences::cacheit;

/// `O(x**n, x)`.
pub(crate) fn order_term(x: &Expr, n: &Expr) -> Expr {
    order(&ops::pow(x, n), std::slice::from_ref(x))
}

/// `e.removeO()`.
pub fn remove_o(e: &Expr) -> Expr {
    if e.is_Order() {
        return s::zero();
    }
    if e.is_Add() {
        let args = e.args().iter().filter(|a| !a.is_Order()).cloned();
        return crate::add::new_rawargs(e, args.collect());
    }
    e.clone()
}

/// `e.getO()`.
pub fn get_o(e: &Expr) -> Option<Expr> {
    if e.is_Order() {
        return Some(e.clone());
    }
    if e.is_Add() {
        let args: Vec<Expr> = e.args().iter().filter(|a| a.is_Order()).cloned().collect();
        return (!args.is_empty()).then(|| crate::add::new_rawargs(e, args));
    }
    None
}

/// `e.getn()`: the order of the Order term.
pub fn getn(e: &Expr) -> Option<Expr> {
    let o = get_o(e)?;
    let mut shown = o.clone();
    if o.is_Order() {
        let o = o.arg(0);
        shown = o.clone();
        if o.is_cls(C::One) {
            return Some(s::zero());
        }
        if o.is_Symbol() {
            return Some(s::one());
        }
        if o.is_Pow() {
            return Some(o.arg(1).clone());
        }
        if o.is_Mul() {
            // x**n*log(x)**n or x**n/log(x)**n
            for oi in o.args() {
                if oi.is_Symbol() {
                    return Some(s::one());
                }
                if oi.is_Pow()
                    && let [x] = atoms(oi, &[Pattern::Tag(Tag::Symbol)]).as_slice()
                {
                    let oi = oi.subs(x, &dummy(Some("x"), &[(Fact::Positive, true)]));
                    // (an AttributeError in SymPy when it is no power now)
                    if oi.is_Pow() && oi.arg(0).is_Symbol() && oi.arg(1).is_Rational() {
                        return Some(ops::abs(oi.arg(1)));
                    }
                }
            }
        }
    }
    raise(
        ErrorKind::NotImplementedError,
        format!("not sure of order of {shown}"),
    )
}

/// The arguments `(e, x, logx, cdir)` of [`as_leading_term`].
type LeadingTermKey = (Expr, Expr, Option<Expr>, Expr);

/// How many results are kept (SymPy's `SYMPY_CACHE_SIZE`).
const CACHE_SIZE: usize = 1000;

thread_local! {
    /// The results of `as_leading_term`, which SymPy decorates with
    /// `@cacheit`.
    static LEADING_TERMS: RefCell<HashMap<LeadingTermKey, Expr>> = RefCell::default();
}

/// Forgets the cached results (`clear_cache()`).
pub(crate) fn clear_cache() {
    LEADING_TERMS.with(|c| c.borrow_mut().clear());
}

/// `e.as_leading_term(x, logx=logx, cdir=cdir)`.
pub fn as_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    if e.is_cls(C::TupleArg) {
        // `TupleArg.as_leading_term(*x, logx=logx, cdir=cdir)`
        let args = e.args().iter();
        return e.func(args.map(|f| as_leading_term(f, x, logx, cdir)).collect());
    }
    // (the results depend on the global parameters)
    if !crate::ctx::evaluate() || !crate::ctx::distribute() || crate::ctx::exp_is_pow() {
        return cacheit(|| compute_leading_term(e, x, logx, cdir));
    }
    let key = (e.clone(), x.clone(), logx.cloned(), cdir.clone());
    if let Some(v) = LEADING_TERMS.with(|c| c.borrow().get(&key).cloned()) {
        return v;
    }
    let v = cacheit(|| compute_leading_term(e, x, logx, cdir));
    LEADING_TERMS.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() >= CACHE_SIZE {
            c.clear();
        }
        c.insert(key, v.clone());
    });
    v
}

fn compute_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    if e.is_cls(C::TupleArg) {
        // TupleArg.as_leading_term
        let terms = e.args().iter().map(|f| as_leading_term(f, x, logx, cdir));
        return crate::construct::raw(C::TupleArg, terms.collect());
    }
    if !e.is_a(Tag::Expr) {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'as_leading_term'",
                e.class_name()
            ),
        );
    }
    if !x.is_symbol() {
        raise(
            ErrorKind::ValueError,
            format!("expecting a Symbol but got {x}"),
        );
    }
    if !e.free_symbols().contains(x) {
        return e.clone();
    }
    match eval_as_leading_term(e, x, logx, cdir) {
        Some(obj) => crate::powsimp::powsimp_deep_exp(&obj),
        None => raise(
            ErrorKind::NotImplementedError,
            format!("as_leading_term({e}, {x})"),
        ),
    }
}

/// `e.leadterm(x, logx=logx, cdir=cdir)`: `(c, ex)` with leading term
/// `c*x**ex`.
pub fn leadterm(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> (Expr, Expr) {
    let mut l = as_leading_term(e, x, logx, cdir);
    let d = dummy(Some("logx"), &[]);
    let log_x = log(x);
    if l.has(&log_x) {
        l = l.subs(&log_x, &d);
    }
    let (c, ex) = l.as_coeff_exponent(x);
    if c.free_symbols().contains(x) {
        raise(
            ErrorKind::ValueError,
            format!(
                "cannot compute leadterm({e}, {x}). The coefficient should have \
                 been free of {x} but got {c}"
            ),
        );
    }
    (c.subs(&d, &log_x), ex)
}

/// `Expr.taylor_term(e, n, x)`: the general method, by differentiating `n`
/// times.
pub fn taylor_term(e: &Expr, n: i64, x: &Expr) -> Expr {
    if n < 0 {
        crate::error::not_ported("Expr.taylor_term with a negative n");
    }
    let xd = dummy(Some("x"), &[]);
    let n = Expr::integer(n);
    let d = crate::derivative::diff(&e.subs(x, &xd), &[xd.clone(), n.clone()]);
    let value = d.subs(&xd, x).subs(x, &s::zero());
    let factorial = crate::functions::call(C::Factorial, vec![n.clone()]);
    ops::div(&ops::mul(&value, &ops::pow(x, &n)), &factorial)
}

/// `e.dir(x, cdir)`: the direction in which `e` leaves its value at 0 when
/// `x` leaves 0 in the direction `cdir`.
pub fn dir(e: &Expr, x: &Expr, cdir: &Expr) -> Expr {
    if e.is_zero() == Some(true) {
        return s::zero();
    }
    let zero = s::zero();
    let mut minexp = 0;
    let mut arg = e.clone();
    let mut coeff = None;
    while arg.truthy() {
        minexp += 1;
        arg = arg.diff(x);
        let mut c = arg.subs(x, &zero);
        if c.is_cls(C::NaN) {
            c = limit_at_zero(&arg, x);
        }
        if c.is_cls(C::ComplexInfinity) {
            let lead = catch(|| {
                let (c, _) = leadterm(&arg, x, None, &zero);
                if c.has(&log(x)) {
                    raise(ErrorKind::ValueError, "");
                }
                c
            });
            c = match lead {
                Ok(c) => c,
                Err(e) if e.kind.is_subclass_of(ErrorKind::ValueError) => limit_at_zero(&arg, x),
                Err(e) => reraise(e),
            };
        }
        let done = c != zero;
        coeff = Some(c);
        if done {
            break;
        }
    }
    let coeff = coeff.unwrap_or_else(|| {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'coeff'",
        )
    });
    ops::mul(&coeff, &ops::pow(cdir, &Expr::integer(minexp)))
}

/// How `Expr.series` changes the variable before it expands, shared with
/// `lseries` (`n=None`).
pub(crate) enum Start {
    /// `e` itself: it does not depend on the variable.
    Constant,
    /// Expand at 0+ with `cdir/x` for `x`.
    Infinite { cdir: Expr },
    /// Shift the origin: substitute `.0` for `x`, and later `.1`.
    Shift { there: Expr, back: Expr },
    /// Replace `x` with a positive Dummy.
    Positive(Expr),
    /// `x` is positive, `x0` is 0 and the direction is +.
    Here,
}

/// The direction `cdir/abs(cdir)` that `Expr.series` works out, and what to
/// do first. `x` is the variable found by [`variable`].
pub(crate) fn start(e: &Expr, x: &Expr, x0: &Expr, dir: &str, cdir: &Expr) -> (Expr, Start) {
    let dep = if x.is_a(Tag::Symbol) {
        e.free_symbols().contains(x)
    } else {
        let d = dummy(None, &[]);
        let rule = [(x.clone(), d.clone())].into_iter().collect();
        e.xreplace(&rule).free_symbols().contains(&d)
    };
    if !dep {
        return (cdir.clone(), Start::Constant);
    }
    if dir != "+" && dir != "-" {
        raise(ErrorKind::ValueError, "Dir must be '+' or '-'");
    }
    let shifted = x0.truthy();
    let infinite = shifted && x0.is_infinite() == Some(true);
    let cdir = if cdir.is_zero() == Some(true) {
        if infinite {
            simplify(&sign(x0))
        } else if dir == "+" {
            s::one()
        } else {
            s::negative_one()
        }
    } else {
        cdir.clone()
    };
    let cdir = ops::div(&cdir, &abs(&cdir));
    let what = if infinite {
        Start::Infinite { cdir: cdir.clone() }
    } else if shifted || cdir != s::one() {
        Start::Shift {
            there: ops::add(x0, &ops::mul(&cdir, x)),
            back: ops::sub(&ops::div(x, &cdir), &ops::div(x0, &cdir)),
        }
    } else if x.is_positive().is_none() && x.is_negative().is_none() || !x.is_Symbol() {
        // replace x with an x that has a positive assumption
        Start::Positive(dummy(Some("x"), &[(Fact::Positive, true)]))
    } else {
        Start::Here
    };
    (cdir, what)
}

/// The variable `x` of `series` when it is not given: `e`'s only free
/// symbol, `None` when it has none.
pub(crate) fn only_variable(e: &Expr, too_many: &str) -> Option<Expr> {
    match e.free_symbols().as_slice() {
        [] => None,
        [x] => Some(x.clone()),
        _ => raise(ErrorKind::ValueError, too_many),
    }
}

/// `e.series(x, x0, n, dir, logx, cdir)` for an int `n`. (With `n=None` it is
/// [`super::lseries::lseries`].)
pub fn series(
    e: &Expr,
    x: Option<&Expr>,
    x0: &Expr,
    n: i64,
    dir: &str,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    let x = match x {
        Some(x) => x.clone(),
        None => match only_variable(e, "x must be given for multivariate functions.") {
            Some(x) => x,
            None => return e.clone(),
        },
    };
    let x = &x;
    let (zero, one) = (s::zero(), s::one());
    let (cdir, first) = start(e, x, x0, dir, cdir);
    if !matches!(first, Start::Constant) && n < 0 {
        raise(
            ErrorKind::ValueError,
            "Number of terms should be nonnegative",
        );
    }
    match first {
        Start::Constant => return e.clone(),
        Start::Infinite { cdir } => {
            let inverse = ops::div(&cdir, x);
            let at_zero = catch(|| {
                let e = e.subs(x, &inverse);
                series(&e, Some(x), &zero, n, "+", None, &one).subs(x, &inverse)
            });
            return match at_zero {
                Ok(s) => s,
                Err(err) if err.kind == ErrorKind::PoleError => {
                    let turned = ops::mul(&cdir, x);
                    super::aseries::aseries(&e.subs(x, &turned), Some(x), n, 0, false)
                        .subs(x, &turned)
                }
                Err(err) => reraise(err),
            };
        }
        Start::Shift { there, back } => {
            return series(&e.subs(x, &there), Some(x), &zero, n, "+", logx, &one).subs(x, &back);
        }
        Start::Positive(xpos) => {
            let e = e.subs(x, &xpos);
            return series(&e, Some(&xpos), x0, n, dir, logx, &cdir).subs(&xpos, x);
        }
        Start::Here => {}
    }

    if logx.is_none()
        && let Some(s) = super::taylor::series(e, x, n)
    {
        return s;
    }

    // nseries handling
    let n = &Expr::integer(n);
    let nseries = |n: &Expr| eval_nseries(e, x, n, logx, &cdir);
    let number = |e: &Expr| {
        getn(e).unwrap_or_else(|| raise(ErrorKind::TypeError, "unsupported operand: 'NoneType'"))
    };
    let mut s1 = nseries(n);
    let o = match get_o(&s1) {
        Some(o) => {
            // make sure the requested order is returned
            let ngot = number(&o);
            if crate::exprtools::py_gt(&ngot, n) {
                // leave o in its current form (e.g. with x*log(x)) so
                // it eats terms properly, then replace it below
                if n.truthy() {
                    // Rational(n, ngot)
                    if !ngot.is_Rational() {
                        crate::error::not_ported("Expr.series: Rational(n, ngot) for this order");
                    }
                    let power = ops::pow(x, &ops::div(n, &ngot));
                    s1 = ops::add(&s1, &o.subs(x, &power));
                } else {
                    s1 = ops::add(&s1, &order(&one, std::slice::from_ref(x)));
                }
            } else if crate::exprtools::py_lt(&ngot, n) {
                // increase the requested number of terms to get the desired
                // number keep increasing (up to 9) until the received order
                // is different than the original order and then predict how
                // many additional terms are needed
                let mut found = false;
                for more in 1..9 {
                    let more = Expr::integer(more);
                    s1 = nseries(&ops::add(n, &more));
                    let newn = getn(&s1);
                    if newn.as_ref() != Some(&ngot) {
                        let newn = number(&s1);
                        let missing = ops::mul(&ops::sub(n, &ngot), &more);
                        let mut ndo =
                            ops::add(n, &ceiling(&ops::div(&missing, &ops::sub(&newn, &ngot))));
                        s1 = nseries(&ndo);
                        while crate::exprtools::py_lt(&number(&s1), n) {
                            s1 = nseries(&ndo);
                            ndo = ops::add(&ndo, &one);
                        }
                        found = true;
                        break;
                    }
                }
                if !found {
                    raise(
                        ErrorKind::ValueError,
                        format!("Could not calculate {n} terms for {e}"),
                    );
                }
                s1 = ops::add(&s1, &order_term(x, n));
            }
            let o = get_o(&s1);
            s1 = remove_o(&s1);
            o
        }
        None if has(&s1, &[Pattern::Class(C::Order)]) => {
            // asymptotic expansion
            return s1;
        }
        None => {
            let o = order_term(x, n);
            let done = s1.doit(&crate::functions::Hints::default());
            match except_not_implemented(|| remove_o(&ops::add(&done, &o)) == done) {
                None => return s1,
                Some(true) => Some(zero),
                Some(false) => Some(o),
            }
        }
    };
    let o = o.unwrap_or_else(|| raise(ErrorKind::TypeError, "unsupported operand: 'NoneType'"));
    let collected = except_not_implemented(|| {
        let c = crate::simptools::collect(&s1, std::slice::from_ref(x), None, false);
        ops::add(&c, &o)
    });
    collected.unwrap_or_else(|| ops::add(&s1, &o))
}

/// `try: f() except NotImplementedError`: `None` when it raised that.
pub(crate) fn except_not_implemented<T>(f: impl FnOnce() -> T) -> Option<T> {
    crate::error::catch_kind(ErrorKind::NotImplementedError, f)
}
