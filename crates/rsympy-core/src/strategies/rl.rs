//! `sympy.strategies.rl`: rules for SymPy objects.

use std::collections::HashSet;
use std::rc::Rc;

use crate::compare::py_sort_by;
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

use super::util::{self, New};
use super::{PyLt, Rule, rule};

/// The default `new=Basic.__new__` of the rules here.
pub fn basic_new() -> New<Expr> {
    Rc::new(|e, args| util::basic_new(e, args))
}

/// `rm_id(isid, new)`: removes the args that are identities, but keeps one
/// if there is nothing else.
pub fn rm_id(isid: impl Fn(&Expr) -> bool + 'static, new: New<Expr>) -> Rule<Expr> {
    rule(move |expr: &Expr| {
        let ids: Vec<bool> = expr.args().iter().map(&isid).collect();
        let n = ids.iter().filter(|x| **x).count();
        if n == 0 {
            expr.clone()
        } else if n != ids.len() {
            let args = expr.args().iter().zip(&ids);
            new(
                expr,
                args.filter(|(_, x)| !**x).map(|(a, _)| a.clone()).collect(),
            )
        } else {
            new(expr, vec![expr.arg(0).clone()])
        }
    })
}

/// `glom(key, count, combine)`: joins the args that have the same key into
/// `combine(sum of counts, key)`.
pub fn glom(
    key: impl Fn(&Expr) -> Expr + 'static,
    count: impl Fn(&Expr) -> Expr + 'static,
    combine: impl Fn(&Expr, &Expr) -> Expr + 'static,
) -> Rule<Expr> {
    rule(move |expr: &Expr| {
        // counts = {k: sum(map(count, args)) for k, args in groups.items()}
        let mut groups: PyDict<Expr, Vec<Expr>> = PyDict::new();
        for a in expr.args() {
            groups.setdefault_with(key(a), Vec::new).push(a.clone());
        }
        let counts: Vec<(Expr, Expr)> = groups
            .into_iter()
            .map(|(k, args)| {
                let n = args
                    .iter()
                    .map(&count)
                    .fold(s::zero(), |a, b| ops::add(&a, &b));
                (k, n)
            })
            .collect();
        let newargs: Vec<Expr> = counts.iter().map(|(mat, cnt)| combine(cnt, mat)).collect();
        let set = |v: &[Expr]| v.iter().cloned().collect::<HashSet<Expr>>();
        if set(&newargs) == set(expr.args()) {
            expr.clone()
        } else {
            util::basic_new(expr, newargs)
        }
    })
}

/// `sort(key, new)`: sorts the args by a key.
pub fn sort<K: PyLt + 'static>(
    key: impl Fn(&Expr) -> K + 'static,
    new: New<Expr>,
) -> Rule<Expr> {
    rule(move |expr: &Expr| {
        let mut args: Vec<(K, Expr)> = expr.args().iter().map(|a| (key(a), a.clone())).collect();
        py_sort_by(&mut args, |a, b| a.0.py_lt(&b.0));
        new(expr, args.into_iter().map(|(_, a)| a).collect())
    })
}

/// `distribute(A, B)`: turns an `A` that contains a `B` into a `B` of
/// `A`s. `a` and `b` call the classes, `is_b` is `isinstance(arg, B)`.
pub fn distribute(
    a: impl Fn(Vec<Expr>) -> Expr + 'static,
    is_b: impl Fn(&Expr) -> bool + 'static,
    b: impl Fn(Vec<Expr>) -> Expr + 'static,
) -> Rule<Expr> {
    rule(move |expr: &Expr| {
        let Some(i) = expr.args().iter().position(&is_b) else {
            return expr.clone();
        };
        let terms = expr.arg(i).args().iter().map(|arg| {
            let mut args = expr.args().to_vec();
            args[i] = arg.clone();
            a(args)
        });
        b(terms.collect())
    })
}

/// `subs(a, b)`: replaces exactly the object `a`.
pub fn subs(a: Expr, b: Expr) -> Rule<Expr> {
    rule(move |expr: &Expr| if *expr == a { b.clone() } else { expr.clone() })
}

/// `unpack(expr)`: the arg of an object that has just one.
pub fn unpack(expr: &Expr) -> Expr {
    match expr.args() {
        [a] => a.clone(),
        _ => expr.clone(),
    }
}

/// `type(a) == type(b)`.
pub fn same_class(a: &Expr, b: &Expr) -> bool {
    a.cls() == b.cls() && a.undef_data() == b.undef_data()
}

/// `flatten(expr, new)`: `T(a, T(b, c), T2(d))` to `T(a, b, c, T2(d))`.
pub fn flatten_with(expr: &Expr, new: &New<Expr>) -> Expr {
    let mut args = Vec::new();
    for arg in expr.args() {
        if same_class(arg, expr) {
            args.extend(arg.args().iter().cloned());
        } else {
            args.push(arg.clone());
        }
    }
    new(expr, args)
}

/// `flatten(expr)`.
pub fn flatten(expr: &Expr) -> Expr {
    flatten_with(expr, &basic_new())
}

/// `rebuild(expr)`: calls all constructors in the tree again.
pub fn rebuild(expr: &Expr) -> Expr {
    if expr.is_Atom() {
        expr.clone()
    } else {
        expr.func(expr.args().iter().map(rebuild).collect())
    }
}
