//! `Expr._eval_interval`, and the integration methods of `Piecewise`
//! (`piecewise_integrate`, `_handle_irel`, `_eval_integral`,
//! `_eval_interval`), which SymPy has in `functions.elementary.piecewise`.

use crate::basic::{Pattern, has, is_illegal};
use crate::concrete::Limit;
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::functions::call;
use crate::functions::piecewise::{clip, intervals, piecewise, piecewise_fold};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::{and, or};
use crate::matching::replace_where;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::symbol::dummy;

use super::engine::{IntegrateHints, integrate_1};
use super::needs;

fn is_true(e: &Expr) -> bool {
    e.is_cls(C::BooleanTrue)
}

fn is_false(e: &Expr) -> bool {
    e.is_cls(C::BooleanFalse)
}

/// `e._eval_interval(x, a, b)`: `None` is Python's.
pub fn eval_interval(e: &Expr, x: &Expr, a: Option<&Expr>, b: Option<&Expr>) -> Expr {
    match (e.cls(), a, b) {
        // (with a missing bound it is just simple substitution)
        (C::Piecewise, Some(a), Some(b)) => piecewise_eval_interval(e, x, a, b, true),
        _ if e.is_a(Tag::ExprWithLimits) => {
            // ExprWithLimits._eval_interval
            let bounds = || Limit::Seq(vec![Some(x.clone()), a.cloned(), b.cloned()]);
            let limits: Vec<Limit> = crate::concrete::limits(e)
                .iter()
                .map(|i| {
                    if i.arg(0) == x {
                        bounds()
                    } else {
                        Limit::Expr(i.clone())
                    }
                })
                .collect();
            crate::concrete::new(e.cls(), e.arg(0), &limits)
        }
        _ => expr_eval_interval(e, x, a, b),
    }
}

/// `ExprWithLimits._eval_interval(self, x, a, b)`: the bounds become the
/// limits of `x`. (A bound that is None is dropped.)
fn limits_eval_interval(e: &Expr, x: &Expr, a: Option<&Expr>, b: Option<&Expr>) -> Expr {
    let limits = crate::concrete::limits(e).iter().map(|i| {
        if i.arg(0) == x {
            let bounds = [Some(x), a, b].into_iter().flatten().cloned();
            crate::containers::tuple(bounds.collect())
        } else {
            i.clone()
        }
    });
    let args = std::iter::once(e.arg(0).clone()).chain(limits);
    e.func(args.collect())
}

/// How many singularities to add up before giving up on a set of them that
/// may not end.
const MOST_POINTS: usize = 1_000;

/// `Expr._eval_interval(self, x, a, b)`.
fn expr_eval_interval(e: &Expr, x: &Expr, a: Option<&Expr>, b: Option<&Expr>) -> Expr {
    if a.is_none() && b.is_none() {
        raise(ErrorKind::ValueError, "Both interval ends cannot be None.");
    }
    let special = [
        Pattern::Class(C::NaN),
        Pattern::Class(C::Infinity),
        Pattern::Class(C::NegativeInfinity),
        Pattern::Class(C::ComplexInfinity),
        Pattern::Class(C::AccumulationBounds),
    ];
    let endpoint = |left: bool| -> Expr {
        let Some(c) = (if left { a } else { b }) else {
            return s::zero();
        };
        let at = e.subs(x, c);
        if !has(&at, &special) {
            return at;
        }
        let (Some(a), Some(b)) = (a, b) else {
            raise(
                ErrorKind::TypeError,
                "'<' not supported between instances with None",
            )
        };
        let dir = if is_false(&ops::lt(a, b)) != left {
            "+"
        } else {
            "-"
        };
        let at = needs::limit(e, x, c, dir);
        if at.is_cls(C::Limit) {
            raise(ErrorKind::NotImplementedError, "Could not compute limit");
        }
        at
    };

    if a == b {
        return s::zero();
    }
    let at_a = endpoint(true);
    if at_a.is_cls(C::NaN) {
        return at_a;
    }
    let at_b = endpoint(false);
    let mut value = ops::sub(&at_b, &at_a);
    let (Some(a), Some(b)) = (a, b) else {
        return value;
    };
    if a.is_comparable() && b.is_comparable() {
        let (lo, hi) = if ops::lt(a, b).truthy() {
            (a, b)
        } else {
            (b, a)
        };
        // check the singularities of self within the interval
        let points = needs::singularities_between(e, x, lo, hi);
        // if singularities is a ConditionSet (not iterable), catch the
        // exception and pass
        let mut counted = Vec::new();
        let jumps = || {
            for (i, s) in crate::sets::iter::iter(&points).enumerate() {
                if value.is_cls(C::NaN) {
                    // no need to keep adding, it will stay NaN
                    break;
                }
                if i == MOST_POINTS {
                    not_ported("an integral over an interval with endless singularities");
                }
                if !s.is_comparable() {
                    continue;
                }
                // (a < s) == (s < b) == True
                let inside =
                    |p: &Expr, q: &Expr| is_true(&ops::lt(p, &s)) && is_true(&ops::lt(&s, q));
                if inside(a, b) || inside(b, a) {
                    counted.push(s.clone());
                }
                if inside(a, b) {
                    let right = ops::neg(&needs::limit(e, x, &s, "+"));
                    let jump = ops::add(&right, &needs::limit(e, x, &s, "-"));
                    value = ops::add(&value, &jump);
                } else if inside(b, a) {
                    let right = needs::limit(e, x, &s, "+");
                    let jump = ops::sub(&right, &needs::limit(e, x, &s, "-"));
                    value = ops::add(&value, &jump);
                }
            }
        };
        let _ = catch_any(&[ErrorKind::TypeError], jumps);
        if rsympy_num::fixes::on() && !has(&value, &special) {
            let hidden = super::checked::hidden_jumps(e, x, lo, hi);
            for s in hidden.into_iter().filter(|s| !counted.contains(s)) {
                let side = |dir| {
                    let at = needs::limit(e, x, &s, dir);
                    if at.has_cls(C::Limit) || at.has_cls(C::AccumulationBounds) {
                        raise(ErrorKind::NotImplementedError, "Could not compute limit");
                    }
                    at
                };
                let jump = ops::sub(&side("-"), &side("+"));
                let jump = if lo == a { jump } else { ops::neg(&jump) };
                value = ops::add(&value, &jump);
            }
        }
    }
    value
}

/// `Piecewise.piecewise_integrate(x, **kwargs)`.
pub fn piecewise_integrate(p: &Expr, x: &Expr, kwargs: &IntegrateHints) -> Expr {
    piecewise(
        p.args()
            .iter()
            .map(|ec| (integrate_1(ec.arg(0), x, kwargs), ec.arg(1).clone()))
            .collect(),
    )
}

/// `Piecewise._handle_irel(x, handler)`: `None` when the conditions depend
/// on `x` only.
fn handle_irel(p: &Expr, x: &Expr, handler: &dyn Fn(&Expr) -> Expr) -> Option<Expr> {
    // identify governing relationals
    let irel: Vec<Expr> = crate::compare::ordered(
        p.atoms_where(|e| e.is_a(Tag::Relational))
            .into_iter()
            .filter(|r| !r.free_symbols().contains(x))
            .collect::<Vec<_>>(),
    );
    if irel.is_empty() {
        return None;
    }
    if irel.len() > 16 {
        not_ported("Piecewise._handle_irel with this many relationals");
    }
    let n = irel.len();
    let mut args: PyDict<Expr, Vec<Expr>> = PyDict::new();
    let mut last = None;
    // product((1, 0), repeat=n)
    for bits in (0..1u32 << n).rev() {
        let truth = |i: usize| bits >> (n - 1 - i) & 1 == 1;
        let mut reps: PyDict<Expr, Expr> = PyDict::new();
        for (i, r) in irel.iter().enumerate() {
            // (the ints 1 and 0 become true and false in a condition)
            reps.insert(r.clone(), if truth(i) { s::true_() } else { s::false_() });
        }
        // only store the true conditions since the false are implied
        // when they appear lower in the Piecewise args
        let mut cond = None; // flag the last one so it doesn't get combined
        if bits != 0 {
            let andargs: Vec<Expr> = (0..n)
                .filter(|&i| truth(i))
                .map(|i| irel[i].clone())
                .collect();
            let mut free: Vec<Expr> = Vec::new();
            for v in andargs.iter().flat_map(Expr::free_symbols) {
                if !free.contains(&v) {
                    free.push(v);
                }
            }
            let t = if let [v] = free.as_slice() {
                needs::reduce_inequalities(&andargs, v)
            } else {
                and(andargs)
            };
            if is_false(&t) {
                continue; // an impossible combination
            }
            cond = Some(t);
        }
        let mut expr = handler(&p.xreplace(&reps));
        if expr.is_cls(C::Piecewise) && expr.args().len() == 1 {
            let ec = expr.arg(0).clone();
            expr = ec.arg(0).clone();
            let c = cond.unwrap_or_else(s::true_);
            cond = Some(and(vec![ec.arg(1).clone(), c]));
        }
        // the ec pairs are being collected since all possibilities
        // are being enumerated, but don't put the last one in since
        // its expr might match a previous expression and it
        // must appear last in the args
        if let Some(c) = cond {
            // the order is that of the first appearance, so that the
            // expression with the most true values comes first
            args.setdefault_with(expr.clone(), Vec::new).push(c);
        }
        last = Some(expr);
    }
    // convert collected conditions as args of Or
    let mut pairs: Vec<(Expr, Expr)> = args
        .iter()
        .map(|(e, c)| (e.clone(), or(c.clone())))
        .collect();
    // add in the last arg
    pairs.push((last.expect("the case without any"), s::true_()));
    Some(piecewise(pairs))
}

/// The parts of `[lo, hi]` with the index of the interval that covers each,
/// -1 where none does; empty parts too.
fn cover(lo: &Expr, hi: &Expr, pieces: &[(Expr, Expr)]) -> Vec<(Expr, Expr, i64)> {
    let mut done = vec![(lo.clone(), hi.clone(), -1)];
    for (k, p) in pieces.iter().enumerate() {
        let k = k as i64;
        if p.0.is_cls(C::NegativeInfinity) && p.1.is_cls(C::Infinity) {
            // all undone intervals will get this key
            for d in &mut done {
                if d.2 == -1 {
                    d.2 = k;
                }
            }
            break; // nothing else to consider
        }
        // (enumerate(reversed(done)) walks the list while it is spliced,
        // from the back, so the positions still to come do not move)
        for j in (0..done.len()).rev() {
            let (a, b, i) = done[j].clone();
            if i == -1 {
                done.splice(j..=j, clip((&p.0, &p.1), (&a, &b), k));
            }
        }
    }
    done
}

fn unevaluated(f: &Expr, limit: Vec<Expr>) -> Expr {
    crate::concrete::with_limits(C::Integral, f, &[crate::construct::raw(C::Tuple, limit)])
}

/// `Piecewise._eval_integral(x, _first=first, **kwargs)`: the
/// antiderivative that is continuous where the Piecewise is defined.
pub fn piecewise_eval_integral(p: &Expr, x: &Expr, first: bool, kwargs: &IntegrateHints) -> Expr {
    if first {
        let handler = |ipw: &Expr| {
            if ipw.is_cls(C::Piecewise) {
                piecewise_eval_integral(ipw, x, false, kwargs)
            } else {
                integrate_1(ipw, x, kwargs)
            }
        };
        if let Some(irv) = handle_irel(p, x, &handler) {
            return irv;
        }
    }

    // handle a Piecewise from -oo to oo with and no x-independent relationals
    let Some(mut abei) = intervals(p, x, false) else {
        return unevaluated(p, vec![x.clone()]);
    };
    let (oo, noo) = (s::infinity(), s::negative_infinity());
    let pieces: Vec<(Expr, Expr)> = abei
        .iter()
        .map(|(a, b, _, _)| (a.clone(), b.clone()))
        .collect();
    let mut done = cover(&noo, &oo, &pieces);
    done.retain(|(a, b, _)| a != b);

    // append an arg if there is a hole so a reference to
    // argument -1 will give Undefined
    let hole = done.iter().any(|d| d.2 == -1);
    if hole {
        // (its condition is that of the last argument, `args[-1]`)
        abei.push((noo, oo, s::nan(), p.args().len() - 1));
    }

    // return the sum of the intervals
    let mut args = Vec::new();
    let mut sum: Option<Expr> = None;
    for (a, b, i) in done {
        let (_, _, f, iarg) = &abei[if i == -1 { abei.len() - 1 } else { i as usize }];
        let anti = integrate_1(f, x, kwargs);
        let new = match sum {
            None => anti,
            Some(sum) => {
                let sum = sum.subs(x, &a);
                let e = eval_interval(&anti, x, Some(&a), Some(x));
                if has_illegal(&sum) || has_illegal(&e) {
                    anti
                } else {
                    ops::add(&sum, &e)
                }
            }
        };
        // see if we know whether b is contained in original
        // condition
        let cond = if b.is_cls(C::Infinity) {
            s::true_()
        } else if is_false(&p.arg(*iarg).arg(1).subs(x, &b)) {
            ops::lt(x, &b)
        } else {
            ops::le(x, &b)
        };
        args.push((new.clone(), cond));
        sum = Some(new);
    }
    piecewise(args)
}

/// `e.has(*_illegal)`.
fn has_illegal(e: &Expr) -> bool {
    e.preorder().iter().any(is_illegal)
}

/// `Piecewise._eval_interval(sym, a, b, _first=first)` with both bounds.
fn piecewise_eval_interval(p: &Expr, x: &Expr, lo: &Expr, hi: &Expr, first: bool) -> Expr {
    if first {
        // get only x-dependent relationals
        let handler = |ipw: &Expr| {
            if ipw.is_cls(C::Piecewise) {
                piecewise_eval_interval(ipw, x, lo, hi, false)
            } else {
                eval_interval(ipw, x, Some(lo), Some(hi))
            }
        };
        if let Some(irv) = handle_irel(p, x, &handler) {
            return irv;
        }

        let order = ops::lt(lo, hi);
        if is_false(&order) || lo.is_cls(C::Infinity) || hi.is_cls(C::NegativeInfinity) {
            let rv = piecewise_eval_interval(p, x, hi, lo, false);
            if rv.is_cls(C::Piecewise) {
                return piecewise(
                    rv.args()
                        .iter()
                        .map(|ec| (ops::neg(ec.arg(0)), ec.arg(1).clone()))
                        .collect(),
                );
            }
            return ops::neg(&rv);
        }
        if !(is_true(&order) || hi.is_cls(C::Infinity) || lo.is_cls(C::NegativeInfinity)) {
            return symbolic_interval(p, x, lo, hi);
        }
    }

    // handle a Piecewise with lo <= hi and no x-independent relationals
    let Some(abei) = intervals(p, x, false) else {
        // not being able to do the interval of f(x) can
        // be stated as not being able to do the integral
        // of f'(x) over the same range
        return unevaluated(&p.diff(x), vec![x.clone(), lo.clone(), hi.clone()]);
    };
    let pieces: Vec<(Expr, Expr)> = abei
        .iter()
        .map(|(a, b, _, _)| (a.clone(), b.clone()))
        .collect();
    let mut done = cover(lo, hi, &pieces);
    done.retain(|(a, b, _)| a != b);

    // return the sum of the intervals
    let mut sum = s::zero();
    let mut upto: Option<Expr> = None;
    for (a, b, i) in done {
        if i == -1 {
            let Some(upto) = upto else {
                return s::nan();
            };
            return piecewise(vec![(sum, ops::le(hi, &upto)), (s::nan(), s::true_())]);
        }
        let part = eval_interval(&abei[i as usize].2, x, Some(&a), Some(&b));
        sum = ops::add(&sum, &part);
        upto = Some(b);
    }
    sum
}

/// The part of `Piecewise._eval_interval` for bounds of unknown order.
fn symbolic_interval(p: &Expr, x: &Expr, lo: &Expr, hi: &Expr) -> Expr {
    let rule = |pairs: &[(&Expr, Expr)]| -> PyDict<Expr, Expr> {
        pairs
            .iter()
            .map(|(k, v)| ((*k).clone(), v.clone()))
            .collect()
    };
    let a_ = dummy(Some("lo"), &[]);
    let b_ = dummy(Some("hi"), &[]);
    let a = if lo.is_comparable() { lo } else { &a_ };
    let b = if hi.is_comparable() { hi } else { &b_ };
    let pos = piecewise_eval_interval(p, x, a, b, false);
    let (mut neg, mut pos) = if *a == a_ && *b == b_ {
        // it's purely symbolic so just swap lo and hi and
        // change the sign to get the value for when lo > hi
        (
            ops::neg(&pos.xreplace(&rule(&[(&a_, hi.clone()), (&b_, lo.clone())]))),
            pos.xreplace(&rule(&[(&a_, lo.clone()), (&b_, hi.clone())])),
        )
    } else {
        // at least one of the bounds was comparable, so allow
        // _eval_interval to use that information when computing
        // the interval with lo and hi reversed
        (
            ops::neg(&piecewise_eval_interval(p, x, hi, lo, false)),
            pos.xreplace(&rule(&[(&a_, lo.clone()), (&b_, hi.clone())])),
        )
    };

    // allow simplification based on ordering of lo and hi
    let d = dummy(Some(""), &[(crate::Fact::Positive, true)]);
    let two = |e: &Expr, k1: &Expr, v1: Expr, v2: Expr| {
        e.xreplace(&rule(&[(k1, v1)])).xreplace(&rule(&[(&d, v2)]))
    };
    if lo.is_Symbol() {
        pos = two(&pos, lo, ops::sub(hi, &d), ops::sub(hi, lo));
        neg = two(&neg, lo, ops::add(hi, &d), ops::sub(lo, hi));
    } else if hi.is_Symbol() {
        pos = two(&pos, hi, ops::add(lo, &d), ops::sub(hi, lo));
        neg = two(&neg, hi, ops::sub(lo, &d), ops::sub(lo, hi));
    }
    // evaluate limits that may have unevaluate Min/Max
    let touch = |e: &Expr| {
        replace_where(e, &|x| matches!(x.cls(), C::Min | C::Max), &|x| {
            call(x.cls(), x.args().to_vec())
        })
    };
    let neg = touch(&neg);
    let pos = touch(&pos);
    // assemble return expression; make the first condition be Lt
    // b/c then the first expression will look the same whether
    // the lo or hi limit is symbolic
    let nested = pos.is_cls(C::Piecewise) || neg.is_cls(C::Piecewise);
    let rv = if *a == a_ {
        // the lower limit was symbolic
        piecewise(vec![(pos, ops::lt(lo, hi)), (neg, s::true_())])
    } else {
        piecewise(vec![(neg, ops::lt(hi, lo)), (pos, s::true_())])
    };
    if rv.is_cls(C::NaN) {
        raise(
            ErrorKind::ValueError,
            "Can't integrate across undefined region.",
        );
    }
    if nested {
        piecewise_fold(&rv, Some(true))
    } else {
        rv
    }
}
