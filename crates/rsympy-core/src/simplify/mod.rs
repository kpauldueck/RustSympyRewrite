//! `sympy.simplify.simplify`, with `combsimp`, `ratsimp`, and the methods of
//! `Expr` that are built on `simplify`.
//!
//! | Rust | Python |
//! |---|---|
//! | [`simplify`], [`simplify_with`] | `simplify(expr, **kwargs)`, the pipeline |
//! | `eval` | the `_eval_simplify` methods |
//! | `stages` | the pipeline's calls into the rest of SymPy |
//! | [`separate`] | `separatevars`, `posify` |
//! | [`sums`] | `sum_simplify`, `sum_combine`, `product_simplify`, ... |
//! | [`special`] | `hypersimp`, `inversecombine`, `kroneckersimp`, `nthroot`, ... |
//! | [`combsimp`], [`ratsimp`] | the modules of these names |
//! | [`constant`] | `Expr.equals`, `Expr.is_constant`, `Expr._random` |
//!
//! This file has the parts that evaluation itself calls: `signsimp`
//! (`Abs.eval`) and `logcombine` (`exp.eval`), with
//! `simplify.cse_opts.sub_pre`/`sub_post`.

pub mod combsimp;
pub mod constant;
mod eval;
mod pipeline;
pub mod ratsimp;
pub mod separate;
pub mod special;
pub mod stages;
pub mod sums;

pub use pipeline::{Measure, SimplifyOptions, simplify, simplify_with};

use crate::add::add;
use crate::basic::{Pattern, SubsArgs, atoms};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{call_with, log};
use crate::generated::{ClassId as C, Tag};
use crate::matching::replace_where;
use crate::mul::{mul, mul_with};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::simptools::count_ops;
use crate::traversal::{Keys, bottom_up, preorder_traversal};

/// `expr.replace(cls, value)`: `value(*e.args)` for every instance `e` of
/// `cls`.
pub fn replace_cls(expr: &Expr, cls: C, value: &dyn Fn(&[Expr]) -> Expr) -> Expr {
    replace_where(expr, &|e| e.is_cls(cls), &|e| value(e.args()))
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
    let e = replace_where(expr, &hollow_sign, &twice);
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
        return replace_where(&e, &hollow_sign, &twice);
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
            // (`zoo` is its own negative, so SymPy pops it twice)
            let ld = combined.remove(&den).unwrap_or_else(|| {
                crate::error::raise(crate::error::ErrorKind::KeyError, "a key popped twice")
            });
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

/// `posify(eq)`: `eq` with every symbol whose sign is unknown replaced by a
/// positive Dummy of the same name, and `{dummy: symbol}`.
pub fn posify(eq: &Expr) -> (Expr, PyDict<Expr, Expr>) {
    let mut reps = Vec::new();
    for symbol in eq.free_symbols() {
        if symbol.is_positive().is_some() {
            continue;
        }
        let Some(data) = symbol.symbol_data() else {
            crate::error::not_ported(format!("posify with a {}", symbol.class_name()));
        };
        let known = data.assumptions0.items(false).into_iter();
        let mut facts = vec![(Fact::Positive, true)];
        facts.extend(known.filter_map(|(fact, v)| Some((fact, v?))));
        let positive = crate::symbol::dummy(Some(&data.name), &facts);
        reps.push((symbol, positive));
    }
    let eq = crate::basic::subs(eq, SubsArgs::Unordered(reps.clone()), false);
    (eq, reps.into_iter().map(|(s, r)| (r, s)).collect())
}
