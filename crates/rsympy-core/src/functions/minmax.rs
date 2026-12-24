//! `sympy.functions.elementary.miscellaneous`: `Min` and `Max`
//! (`MinMaxBase`).
//!
//! SymPy filters the arguments through frozensets; here they are vectors in
//! insertion order without repeats. The result is sorted by `ordered`, so
//! the order in between only shows where SymPy's own answer depends on the
//! hash seed.
//!
//! `_eval_derivative` waits for `Expr.diff`.

use crate::assume::{fuzzy_and, fuzzy_or};
use crate::compare::ordered;
use crate::ctx;
use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::facts::Fact;
use crate::functions::{Head, Hints, call, default_eval_is};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::{and, eq_py_bool};
use crate::numbers::s;
use crate::ops;
use crate::traversal::walk;

/// The head of `Min`.
pub struct MinHead;

/// The head of `Max`.
pub struct MaxHead;

impl Head for MinHead {
    fn class_id(&self) -> C {
        C::Min
    }

    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        min_max_new(C::Min, args, evaluate)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let facts = || e.args().iter().map(|a| a.is(fact));
        match e.handler_owner(fact) {
            Some("Min._eval_is_positive" | "Min._eval_is_nonnegative") => fuzzy_and(facts()),
            Some("Min._eval_is_negative") => fuzzy_or(facts()),
            _ => default_eval_is(e, fact),
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        min_max_fdiff(e, argindex)
    }

    fn eval_derivative(&self, e: &Expr, sym: &Expr) -> Option<Expr> {
        Some(min_max_derivative(e, sym))
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        // AssocOp._eval_evalf
        crate::evalf::eval_evalf(e, prec)
    }
}

impl Head for MaxHead {
    fn class_id(&self) -> C {
        C::Max
    }

    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        min_max_new(C::Max, args, evaluate)
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let facts = || e.args().iter().map(|a| a.is(fact));
        match e.handler_owner(fact) {
            Some("Max._eval_is_positive" | "Max._eval_is_nonnegative") => fuzzy_or(facts()),
            Some("Max._eval_is_negative") => fuzzy_and(facts()),
            _ => default_eval_is(e, fact),
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        min_max_fdiff(e, argindex)
    }

    fn eval_derivative(&self, e: &Expr, sym: &Expr) -> Option<Expr> {
        Some(min_max_derivative(e, sym))
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        crate::evalf::eval_evalf(e, prec)
    }
}

/// `Min(*args)`.
pub fn min(args: Vec<Expr>) -> Expr {
    min_max_new(C::Min, args, None)
}

/// `Max(*args)`.
pub fn max(args: Vec<Expr>) -> Expr {
    min_max_new(C::Max, args, None)
}

/// `(cls.zero, cls.identity)`.
fn zero_identity(cls: C) -> (Expr, Expr) {
    if cls == C::Max {
        (s::infinity(), s::negative_infinity())
    } else {
        (s::negative_infinity(), s::infinity())
    }
}

fn is_min_max(e: &Expr) -> bool {
    matches!(e.cls(), C::Min | C::Max)
}

/// `x == True`.
fn is_true(x: &Expr) -> bool {
    eq_py_bool(x, true)
}

/// `frozenset(args)`.
fn unique(args: Vec<Expr>) -> Vec<Expr> {
    let mut out: Vec<Expr> = Vec::with_capacity(args.len());
    for a in args {
        if !out.contains(&a) {
            out.push(a);
        }
    }
    out
}

/// `MinMaxBase.__new__(cls, *args, evaluate=evaluate)`.
fn min_max_new(cls: C, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
    let (zero, identity) = zero_identity(cls);
    let mut args = args;
    // first standard filter, for cls.zero and cls.identity
    // also reshape Max(a, Max(b, c)) to Max(a, b, c)
    if evaluate.unwrap_or_else(ctx::evaluate) {
        let Some(filtered) = new_args_filter(cls, args) else {
            return zero; // ShortCircuit
        };
        // remove redundant args that are easily identified
        args = collapse_arguments(cls, unique(filtered));
        // find local zeros
        args = find_localzeros(cls, args);
    }
    let mut args = unique(args);
    match args.len() {
        0 => identity,
        1 => args.pop().expect("one arg"),
        _ => crate::construct::raw(cls, ordered(args)),
    }
}

/// `cls(*args, evaluate=False)`.
pub(crate) fn unevaluated(cls: C, args: Vec<Expr>) -> Expr {
    min_max_new(cls, args, Some(false))
}

/// `MinMaxBase._new_args_filter(arg_sequence)`; `None` for ShortCircuit.
fn new_args_filter(cls: C, args: Vec<Expr>) -> Option<Vec<Expr>> {
    let (zero, identity) = zero_identity(cls);
    let mut out = Vec::new();
    for arg in args {
        // pre-filter, checking comparability of arguments
        if !arg.is_a(Tag::Expr)
            || arg.is_extended_real() == Some(false)
            || (arg.is_number() && !arg.is_comparable())
        {
            raise(ErrorKind::ValueError, "The argument is not comparable.");
        }
        if arg == zero {
            return None;
        } else if arg == identity {
            continue;
        } else if arg.cls() == cls {
            out.extend(arg.args().iter().cloned());
        } else {
            out.push(arg);
        }
    }
    Some(out)
}

/// `MinMaxBase._collapse_arguments(args)`: removes redundant arguments.
fn collapse_arguments(cls: C, args: Vec<Expr>) -> Vec<Expr> {
    if args.is_empty() {
        return args;
    }
    let mut args = ordered(args);
    let other = if cls == C::Min { C::Max } else { C::Min };

    // find global comparable max of Max and min of Min if a new
    // value is being introduced in these args at position 0 of
    // the ordered args
    if args[0].is_number() {
        let (mut mins, mut maxs) = (Vec::new(), Vec::new());
        for i in &args {
            for v in walk(i, &is_min_max) {
                if v.arg(0).is_comparable() {
                    if v.is_cls(C::Max) {
                        maxs.push(v);
                    } else {
                        mins.push(v);
                    }
                }
            }
        }
        let min_identity = s::infinity();
        let max_identity = s::negative_infinity();
        let mut small = min_identity.clone();
        for i in &mins {
            let v = i.arg(0);
            if v.is_number() && is_true(&ops::lt(v, &small)) {
                small = v.clone();
            }
        }
        let mut big = max_identity.clone();
        for i in &maxs {
            let v = i.arg(0);
            if v.is_number() && is_true(&ops::gt(v, &big)) {
                big = v.clone();
            }
        }
        // at the point when this function is called from __new__,
        // there may be more than one numeric arg present since
        // local zeros have not been handled yet, so look through
        // more than the first arg
        for arg in args.iter().take_while(|a| a.is_number()) {
            if cls == C::Min {
                if is_true(&ops::lt(arg, &small)) {
                    small = arg.clone();
                }
            } else if is_true(&ops::gt(arg, &big)) {
                big = arg.clone();
            }
        }
        let t = if cls == C::Min {
            (small != min_identity).then_some(small)
        } else {
            (big != max_identity).then_some(big)
        };
        if let Some(t) = t {
            // remove numerical redundancy
            for a in args.iter_mut() {
                if a.is_cls(other) {
                    let a0 = a.arg(0);
                    let redundant = if other == C::Max {
                        ops::gt(a0, &t)
                    } else {
                        ops::lt(a0, &t)
                    };
                    if is_true(&redundant) {
                        *a = zero_identity(cls).1;
                    }
                }
            }
        }
    }

    // remove redundant symbolic args
    fn remove(cls: C, ai: &Expr, a: &Expr) -> Expr {
        if !is_min_max(ai) {
            return ai.clone();
        }
        if !ai.args().contains(a) {
            let args = ai.args().iter().map(|i| remove(cls, i, a)).collect();
            return unevaluated(ai.cls(), args);
        }
        if ai.is_cls(cls) {
            let args = ai
                .args()
                .iter()
                .filter(|i| *i != a)
                .map(|i| remove(cls, i, a))
                .collect();
            return unevaluated(ai.cls(), args);
        }
        a.clone()
    }
    for i in 0..args.len() {
        let a = args[i].clone();
        for ai in &mut args[i + 1..] {
            *ai = remove(cls, ai, &a);
        }
    }

    if args.len() > 1 {
        args = factor_minmax(cls, other, args);
    }
    args
}

/// `factor_minmax(args)` in `_collapse_arguments`: factors out common
/// elements as for `Min(Max(x, y), Max(x, z)) -> Max(x, Min(y, z))`, when
/// all functions contain something in common.
fn factor_minmax(cls: C, other: C, args: Vec<Expr>) -> Vec<Expr> {
    let (other_args, mut remaining): (Vec<&Expr>, Vec<&Expr>) =
        args.iter().partition(|a| a.is_cls(other));
    let Some(first) = other_args.first() else {
        return args;
    };
    // Min(Max(x, y, z), Max(x, y, u, v)) -> {x,y}, ({z}, {u,v})
    let common: Vec<Expr> = first
        .args()
        .iter()
        .filter(|x| other_args.iter().all(|a| a.args().contains(x)))
        .cloned()
        .collect();
    if common.is_empty() {
        return args;
    }
    let diffs: Vec<Vec<Expr>> = other_args
        .iter()
        .map(|a| {
            let rest = a.args().iter().filter(|x| !common.contains(x));
            rest.cloned().collect()
        })
        .collect();
    let mut new_other_args = common;
    // If any set is empty after removing common then all can be
    // discarded e.g. Min(Max(a, b, c), Max(a, b)) -> Max(a, b)
    if diffs.iter().all(|d| !d.is_empty()) {
        let other_args_diff = diffs.into_iter().map(|d| unevaluated(other, d)).collect();
        new_other_args.push(unevaluated(cls, other_args_diff));
    }
    let factored = unevaluated(other, new_other_args);
    remaining.push(&factored);
    remaining.into_iter().cloned().collect()
}

/// `MinMaxBase._find_localzeros(values)`: when a value is identified as
/// being more extreme than another member it replaces that member; if this
/// is never true, then the value is simply appended to the localzeros.
fn find_localzeros(cls: C, values: Vec<Expr>) -> Vec<Expr> {
    let mut localzeros: Vec<Expr> = Vec::new();
    for v in values {
        let mut is_newzero = true;
        for z in localzeros.clone() {
            if v.ptr_eq(&z) {
                is_newzero = false;
                continue;
            }
            let con = is_connected(&v, &z);
            if con == Connected::No {
                continue;
            }
            is_newzero = false;
            if con == Connected::Equal || con == Connected::By(cls) {
                localzeros.retain(|x| *x != z);
                if !localzeros.contains(&v) {
                    localzeros.push(v.clone());
                }
            }
        }
        if is_newzero && !localzeros.contains(&v) {
            localzeros.push(v);
        }
    }
    localzeros
}

/// What `_is_connected` returns: `False`, `True`, or the class (`Max` when
/// `x >= y`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Connected {
    No,
    Equal,
    By(C),
}

/// `MinMaxBase._is_connected(x, y)`.
fn is_connected(x: &Expr, y: &Expr) -> Connected {
    let (mut x, mut y) = (x.clone(), y.clone());
    for _ in 0..2 {
        if x == y {
            return Connected::Equal;
        }
        let (mut t, mut f) = (C::Max, C::Min);
        for greater in [true, false] {
            for _ in 0..2 {
                let v = match catch(|| {
                    if greater {
                        ops::ge(&x, &y)
                    } else {
                        ops::le(&x, &y)
                    }
                }) {
                    Ok(v) => v,
                    Err(e) if e.kind.is_subclass_of(ErrorKind::TypeError) => {
                        return Connected::No; // non-real arg
                    }
                    Err(e) => reraise(e),
                };
                if !v.is_Relational() {
                    return Connected::By(if v.truthy() { t } else { f });
                }
                std::mem::swap(&mut t, &mut f);
                std::mem::swap(&mut x, &mut y);
            }
            // run next pass with reversed order relative to start
            std::mem::swap(&mut x, &mut y);
        }
        // simplification can be expensive, so be conservative
        // in what is attempted
        x = factor_terms(&ops::sub(&x, &y), false, false, false, true);
        y = s::zero();
    }
    Connected::No
}

/// `Max.fdiff(argindex)` and `Min.fdiff(argindex)`.
fn min_max_fdiff(e: &Expr, argindex: usize) -> Expr {
    let args = e.args();
    if !(1..=args.len()).contains(&argindex) {
        raise(
            ErrorKind::ArgumentIndexError,
            format!("Invalid operation with argument number {argindex} for Function {e}"),
        );
    }
    let i = argindex - 1;
    let rest = if args.len() == 2 {
        args[1 - i].clone()
    } else {
        let newargs = args.iter().enumerate().filter(|&(j, _)| j != i);
        min_max_new(e.cls(), newargs.map(|(_, a)| a.clone()).collect(), None)
    };
    let diff = if e.is_cls(C::Max) {
        ops::sub(&args[i], &rest)
    } else {
        ops::sub(&rest, &args[i])
    };
    call(C::Heaviside, vec![diff])
}

/// `MinMaxBase._eval_derivative(s)`.
fn min_max_derivative(e: &Expr, sym: &Expr) -> Expr {
    // f(x).diff(s) -> x.diff(s) * f.fdiff(1)(s)
    let mut terms = Vec::new();
    for (i, a) in e.args().iter().enumerate() {
        let da = a.diff(sym);
        if da.is_zero() != Some(true) {
            terms.push(ops::mul(&min_max_fdiff(e, i + 1), &da));
        }
    }
    crate::add::add(terms)
}

/// `MinMaxBase._eval_rewrite_as_Abs(*args)`.
pub(crate) fn rewrite_abs(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let Some((first, rest)) = args.split_first() else {
        raise(ErrorKind::IndexError, "tuple index out of range")
    };
    let rest = || min_max_new(e.cls(), rest.to_vec(), None);
    let two = Expr::integer(2);
    let half_sum = ops::div(&ops::add(first, &rest()), &two);
    let half_diff = ops::div(&ops::abs(&ops::sub(first, &rest())), &two);
    let r = if e.is_cls(C::Max) {
        ops::add(&half_sum, &half_diff)
    } else {
        ops::sub(&half_sum, &half_diff)
    };
    Some(r.rewrite("Abs"))
}

/// `Max._eval_rewrite_as_Heaviside(*args)` and `Min`'s.
pub(crate) fn rewrite_heaviside(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let terms = args
        .iter()
        .map(|j| {
            let steps = args
                .iter()
                .filter(|i| *i != j)
                .map(|i| {
                    let d = if e.is_cls(C::Max) {
                        ops::sub(j, i)
                    } else {
                        ops::sub(i, j)
                    };
                    call(C::Heaviside, vec![d])
                })
                .collect();
            ops::mul(j, &crate::mul::mul(steps))
        })
        .collect();
    Some(crate::add::add(terms))
}

/// `Max._eval_rewrite_as_Piecewise(*args)` and `Min`'s:
/// `_minmax_as_Piecewise(op, *args)`.
pub(crate) fn rewrite_piecewise(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let cls = if e.is_cls(C::Max) {
        C::GreaterThan
    } else {
        C::LessThan
    };
    let ec = args
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let c = args[i + 1..]
                .iter()
                .map(|b| crate::relational::new_rel(cls, a, b))
                .collect();
            (a.clone(), and(c))
        })
        .collect();
    Some(crate::functions::piecewise::piecewise(ec))
}
