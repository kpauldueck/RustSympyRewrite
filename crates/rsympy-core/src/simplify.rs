//! The parts of `sympy.simplify` that evaluation itself calls:
//! `signsimp` (`Abs.eval`), `logcombine` (`exp.eval`), with
//! `simplify.cse_opts.sub_pre`/`sub_post`, `Expr.count_ops` for an `Expr`,
//! and `Basic.replace` with a callable or a class as the query.

use crate::add::add;
use crate::basic::{Pattern, atoms};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::exprtools::fraction;
use crate::functions::{call_with, log};
use crate::generated::{ClassId as C, Tag};
use crate::mul::{mul, mul_with};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::traversal::{Keys, bottom_up, preorder_traversal};

/// `expr.replace(query, value)` for callables `query` and `value`
/// (`map=False`, `simultaneous=True`): `value(e)` for every node `e` that
/// `query` accepts, args first.
pub fn replace(expr: &Expr, query: &dyn Fn(&Expr) -> bool, value: &dyn Fn(&Expr) -> Expr) -> Expr {
    let mut rv = expr.clone();
    if !expr.args().is_empty() {
        let args = expr.args();
        let newargs: Vec<Expr> = args.iter().map(|a| replace(a, query, value)).collect();
        if args != newargs {
            rv = expr.func(newargs.clone());
            // if rv is something that was already matched (that was
            // changed) then skip applying F again
            for (e, new) in args.iter().zip(&newargs) {
                if rv == *e && e != new {
                    return rv;
                }
            }
        }
    }
    // rec_replace
    if query(&rv) {
        let v = value(&rv);
        if v != rv {
            return v;
        }
    }
    rv
}

/// `expr.replace(cls, value)`: `value(*e.args)` for every instance `e` of
/// `cls`.
pub fn replace_cls(expr: &Expr, cls: C, value: &dyn Fn(&[Expr]) -> Expr) -> Expr {
    replace(expr, &|e| e.is_cls(cls), &|e| value(e.args()))
}

/// `x.is_Mul and -(-x) != x`: an unevaluated sign.
fn hollow_sign(x: &Expr) -> bool {
    x.is_Mul() && ops::neg(&ops::neg(x)) != *x
}

/// `signsimp(expr, evaluate)`: makes all Add subexpressions canonical with
/// respect to sign.
pub fn signsimp(expr: &Expr, evaluate: Option<bool>) -> Expr {
    let evaluate = evaluate.unwrap_or_else(crate::ctx::evaluate);
    let simple = |e: &Expr| !(e.is_a(Tag::Expr) || e.is_a(Tag::Relational)) || e.is_Atom();
    if simple(expr) {
        return expr.clone();
    }
    // get rid of an pre-existing unevaluation regarding sign
    let twice = |x: &Expr| ops::neg(&ops::neg(x));
    let e = replace(expr, &hollow_sign, &twice);
    let e = sub_post(&sub_pre(&e));
    if simple(&e) {
        return e;
    }
    if e.is_Add() {
        let rv = e.func(e.args().iter().map(|a| signsimp(a, None)).collect());
        if !evaluate && rv.is_Add() && rv.could_extract_minus_sign() {
            return mul_with(vec![s::negative_one(), ops::neg(&rv)], false);
        }
        return rv;
    }
    if evaluate {
        return replace(&e, &hollow_sign, &twice);
    }
    e
}

/// `sub_pre(e)`: replaces `y - x` with `-(x - y)` if -1 can be extracted
/// from `y - x`.
fn sub_pre(e: &Expr) -> Expr {
    // replacing Add, A, from which -1 can be extracted with -1*-A
    let adds = |e: &Expr| atoms(e, &[Pattern::Class(C::Add)]);
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    let mut ignore = Vec::new();
    for a in adds(e) {
        if !a.could_extract_minus_sign() {
            continue;
        }
        let na = ops::neg(&a);
        if na.is_Mul() {
            // e.g. MatExpr
            ignore.push(a);
            continue;
        }
        reps.insert(a, crate::mul::from_args(vec![s::negative_one(), na], None));
    }

    let e = e.xreplace(&reps);

    // repeat again for persisting Adds but mark these with a leading 1, -1
    // e.g. y - x -> 1*-1*(x - y)
    let mut negs: PyDict<Expr, Expr> = PyDict::new();
    let mut again = adds(&e);
    crate::compare::sorted_default(&mut again);
    for a in again {
        if ignore.contains(&a) {
            continue;
        }
        if let Some(r) = reps.get(&a) {
            negs.insert(a, r.clone());
        } else if a.could_extract_minus_sign() {
            let v = vec![s::one(), s::negative_one(), ops::neg(&a)];
            negs.insert(a, crate::mul::from_args(v, None));
        }
    }
    e.xreplace(&negs)
}

/// `sub_post(e)`: replaces `1*-1*x` with `-x`.
fn sub_post(e: &Expr) -> Expr {
    let mut replacements = Vec::new();
    for node in preorder_traversal(e, Keys::None) {
        if node.is_Mul() && node.arg(0).is_cls(C::One) && node.arg(1).is_cls(C::NegativeOne) {
            let r = ops::neg(&crate::mul::from_args(node.args()[2..].to_vec(), None));
            replacements.push((node, r));
        }
    }
    let mut e = e.clone();
    for (node, r) in replacements {
        let mut rule = PyDict::new();
        rule.insert(node, r);
        e = e.xreplace(&rule);
    }
    e
}

/// `clear_coefficients(expr, rhs)`: `expr` without its Rational additive
/// and multiplicative coefficients, and `rhs` after the same operations.
pub fn clear_coefficients(expr: &Expr, rhs: &Expr) -> (Expr, Expr) {
    let mut was: Option<Expr> = None;
    let free = !expr.free_symbols().is_empty();
    if expr.is_Rational() {
        return (s::zero(), ops::sub(rhs, expr));
    }
    let (mut expr, mut rhs) = (expr.clone(), rhs.clone());
    while expr.truthy() && was.as_ref() != Some(&expr) {
        was = Some(expr.clone());
        let (m, e) = if free {
            expr.as_content_primitive(false, true)
        } else {
            crate::exprtools::factor_terms(&expr, false, false, false, true).as_coeff_Mul(true)
        };
        rhs = ops::div(&rhs, &m);
        let (c, e) = e.as_coeff_Add(true);
        rhs = ops::sub(&rhs, &c);
        expr = e;
    }
    expr = signsimp(&expr, Some(false));
    if expr.could_extract_minus_sign() {
        expr = ops::neg(&expr);
        rhs = ops::neg(&rhs);
    }
    (expr, rhs)
}

/// `logcombine(expr, force)`: `log(x) + log(y) -> log(x*y)` for positive
/// arguments and `a*log(x) -> log(x**a)` for real `a`.
pub fn logcombine(expr: &Expr, force: bool) -> Expr {
    bottom_up(expr, &|rv| logcombine_node(rv, force), false)
}

/// `f(rv)` in `logcombine`.
fn logcombine_node(rv: &Expr, force: bool) -> Expr {
    if !(rv.is_Add() || rv.is_Mul()) {
        return rv.clone();
    }

    // whether the leading ``a`` in ``a*log(x)`` could appear as log(x**a)
    let gooda = |a: &Expr| {
        !a.is_cls(C::NegativeOne) // -1 *could* go, but we disallow
            && (a.is_extended_real() == Some(true)
                || force && a.is_extended_real() != Some(false))
    };
    // whether log ``l``'s argument can combine with others
    let goodlog = |l: &Expr| {
        let a = l.arg(0);
        a.is_positive() == Some(true) || force && a.is_nonpositive() != Some(false)
    };
    let is_log = |e: &Expr| e.is_cls(C::Log);

    let mut other: Vec<Expr> = Vec::new();
    let mut logs: Vec<(Vec<Expr>, Vec<Expr>, Vec<Expr>)> = Vec::new();
    type Terms = Vec<(Vec<Expr>, Expr)>;
    let mut log1: PyDict<Vec<Expr>, Terms> = PyDict::new();
    for a in rv.add_args() {
        if is_log(&a) && goodlog(&a) {
            log1.setdefault_with(vec![], Vec::new).push((vec![], a));
        } else if !a.is_Mul() {
            other.push(a);
        } else {
            let (mut ot, mut co, mut lo) = (Vec::new(), Vec::new(), Vec::new());
            for ai in a.args() {
                if ai.is_Rational() && ai.p().is_negative() {
                    ot.push(s::negative_one());
                    co.push(ops::neg(ai));
                } else if is_log(ai) && goodlog(ai) {
                    lo.push(ai.clone());
                } else if gooda(ai) {
                    co.push(ai.clone());
                } else {
                    ot.push(ai.clone());
                }
            }
            if lo.len() > 1 {
                logs.push((ot, co, lo));
            } else if let Some(l) = lo.pop() {
                log1.setdefault_with(ot, Vec::new).push((co, l));
            } else {
                other.push(a);
            }
        }
    }

    // if there is only one log in other, put it with the good logs
    if other.len() == 1 && is_log(&other[0]) {
        let l = other.pop().expect("one");
        log1.setdefault_with(vec![], Vec::new).push((vec![], l));
    }
    // if there is only one log at each coefficient and none have
    // an exponent to place inside the log then there is nothing to do
    // (`log1[k][0] == []` compares a tuple with a list: never true)
    if logs.is_empty() && log1.is_empty() {
        return rv.clone();
    }

    // collapse multi-logs as far as possible in a canonical way
    for (o, e, l) in logs {
        let mut l = crate::compare::ordered(l).into_iter();
        let first = l.next().expect("two or more logs");
        let mut e = log(&ops::pow(first.arg(0), &mul(e)));
        for li in l {
            e = log(&ops::pow(li.arg(0), &e));
        }
        let c = mul(o);
        if is_log(&e) {
            // it should be, but check to be sure
            log1.setdefault_with(vec![c], Vec::new).push((vec![], e));
        } else {
            other.push(ops::mul(&c, &e));
        }
    }

    // logs that have the same coefficient can multiply
    let unevaluated_log = |x: Expr| call_with(C::Log, vec![x], Some(false));
    let mut combined: PyDict<Expr, Expr> = PyDict::new();
    for (k, terms) in log1 {
        let product = mul(terms
            .iter()
            .map(|(c, l)| ops::pow(l.arg(0), &mul(c.clone())))
            .collect());
        combined.insert(mul(k), unevaluated_log(logcombine(&product, force)));
    }

    // logs that have oppositely signed coefficients can divide
    for k in crate::compare::ordered(combined.keys().cloned().collect()) {
        if !combined.contains_key(&k) {
            // already popped as -k
            continue;
        }
        let nk = ops::neg(&k);
        if combined.contains_key(&nk) {
            // figure out which has the minus sign; the one with
            // more op counts should be the one
            let (mut num, mut den) = (k, nk);
            if count_ops(&num) > count_ops(&den) {
                std::mem::swap(&mut num, &mut den);
            }
            let ln = combined.remove(&num).expect("a key");
            let ld = combined.remove(&den).expect("a key");
            other.push(ops::mul(
                &num,
                &unevaluated_log(ops::div(ln.arg(0), ld.arg(0))),
            ));
        } else {
            let l = combined.remove(&k).expect("a key");
            other.push(ops::mul(&k, &l));
        }
    }

    add(other)
}

/// `_coeff_isneg(a)`.
fn coeff_isneg(a: &Expr) -> bool {
    let a = if a.is_Mul() { a.arg(0) } else { a };
    a.is_Number() && a.is_extended_negative() == Some(true)
}

/// `count_ops(expr)` (`visual=False`) for an `Expr`: the number of
/// operations.
pub fn count_ops(expr: &Expr) -> i64 {
    if !expr.is_a(Tag::Expr) {
        not_ported(format!("count_ops of a {}", expr.class_name()));
    }
    let mut n = 0;
    let mut args = vec![expr.clone()];
    while let Some(mut a) = args.pop() {
        if a.is_Rational() {
            // -1/3 = NEG + DIV
            if !a.is_cls(C::One) {
                n += i64::from(a.p().is_negative()) + i64::from(!a.q().is_one());
                continue;
            }
        } else if a.is_Mul() {
            if coeff_isneg(&a) {
                n += 1;
                a = if a.arg(0).is_cls(C::NegativeOne) {
                    crate::mul::as_two_terms(&a).1
                } else {
                    ops::neg(&a)
                };
            }
            let (num, d) = fraction(&a, false);
            if num.is_Integer() {
                n += 1;
                n += i64::from(num.p().is_negative());
                args.push(d);
                continue; // won't be -Mul but could be Add
            } else if !d.is_cls(C::One) {
                if !d.is_Integer() {
                    args.push(d);
                }
                n += 1;
                args.push(num);
                continue; // could be -Mul
            }
        } else if a.is_Add() {
            let mut negs = 0;
            for (i, ai) in a.args().iter().enumerate() {
                if coeff_isneg(ai) {
                    negs += 1;
                    args.push(ops::neg(ai));
                } else {
                    args.push(ai.clone());
                }
                n += i64::from(i > 0);
            }
            if negs == a.args().len() {
                // -x - y = NEG + SUB
                n += 1;
            }
            // (-x + y = SUB, but already recorded ADD: SUB - ADD adds 0)
            continue;
        }
        if a.is_Pow() && a.arg(1).is_cls(C::NegativeOne) {
            n += 1;
            args.push(a.arg(0).clone()); // won't be -Mul but could be Add
            continue;
        }
        if a.is_cls(C::Exp1) {
            n += 1;
            continue;
        }
        if a.is_Pow() && a.arg(0).is_cls(C::Exp1) {
            n += 1;
            args.push(a.arg(1).clone());
            continue;
        }
        if a.is_Mul() || a.is_a(Tag::LatticeOp) {
            // count the args
            n += a.args().len() as i64 - 1;
        } else if !a.args().is_empty()
            && (a.is_Pow()
                || a.is_Function()
                || matches!(a.cls(), C::Derivative | C::Integral | C::Sum))
        {
            n += 1;
        }
        if !a.is_Symbol() {
            args.extend(a.args().iter().cloned());
        }
    }
    n
}
