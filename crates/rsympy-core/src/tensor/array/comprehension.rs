//! `sympy.tensor.array.array_comprehension`:
//! `ArrayComprehension(function, (i, a, b), ...)`, an array given by a rule
//! for its items. The node has these args.

use rsympy_num::Int;

use crate::construct::raw;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::pyobj::Obj;

use super::{Class, NDimArray, choices};

/// `ArrayComprehension(function, *limits)`, each limit `(var, inf, sup)`.
pub fn comprehension(function: &Expr, limits: &[[Expr; 3]]) -> Expr {
    let mut args = vec![function.clone()];
    args.extend(limits.iter().map(check_limit));
    raw(C::ArrayComprehension, args)
}

/// `_check_limits_validity` of one limit.
fn check_limit([var, inf, sup]: &[Expr; 3]) -> Expr {
    for i in [inf, sup] {
        let plain = |a: &Expr| a.is_a(Tag::Symbol) || a.is_Integer();
        if !i.is_a(Tag::Expr) || !crate::basic::atoms(i, &[]).iter().all(plain) {
            raise(
                ErrorKind::TypeError,
                "Bounds should be an Expression(combination of Integer and Symbol)",
            );
        }
    }
    if ops::gt(inf, sup) == s::true_() {
        raise(
            ErrorKind::ValueError,
            "Lower bound should be inferior to upper bound",
        );
    }
    if [inf, sup].iter().any(|e| e.free_symbols().contains(var)) {
        raise(
            ErrorKind::ValueError,
            "Variable should not be part of its bounds",
        );
    }
    raw(C::Tuple, vec![var.clone(), inf.clone(), sup.clone()])
}

/// `e._limits`.
pub fn limits(e: &Expr) -> &[Expr] {
    &e.args()[1..]
}

/// `e.shape`.
pub fn shape(e: &Expr) -> Vec<Expr> {
    limits(e)
        .iter()
        .map(|l| ops::add(&ops::sub(l.arg(2), l.arg(1)), &s::one()))
        .collect()
}

/// `e.is_shape_numeric`.
pub fn is_shape_numeric(e: &Expr) -> bool {
    limits(e)
        .iter()
        .flat_map(|l| &l.args()[1..])
        .all(|b| b.free_symbols().is_empty())
}

/// `e._loop_size`.
pub fn loop_size(e: &Expr) -> Expr {
    let shape = shape(e);
    if shape.is_empty() {
        return s::zero();
    }
    shape.iter().fold(s::one(), |a, b| ops::mul(&a, b))
}

/// `e.free_symbols`: those of the bounds, and of the function but the
/// variables.
pub fn free_symbols(e: &Expr) -> Vec<Expr> {
    let mut out = e.arg(0).free_symbols().to_vec();
    for l in limits(e) {
        out.retain(|x| x != l.arg(0));
        for b in &l.args()[1..] {
            for x in b.free_symbols().iter() {
                if !out.contains(x) {
                    out.push(x.clone());
                }
            }
        }
    }
    out
}

/// `e._expand_array()`: the array, of numeric bounds.
pub fn expand(e: &Expr) -> NDimArray {
    let ranges: Vec<Vec<i64>> = limits(e)
        .iter()
        .map(|l| {
            let bound = |i: usize| {
                l.arg(i)
                    .as_int()
                    .and_then(|i| i.as_i64())
                    .unwrap_or_else(|| crate::error::not_ported("an array of these bounds"))
            };
            (bound(1)..bound(2) + 1).collect()
        })
        .collect();
    let items = choices(&ranges)
        .iter()
        .map(|values| {
            let item = values
                .iter()
                .zip(limits(e))
                .fold(e.arg(0).clone(), |f, (v, l)| {
                    f.subs(l.arg(0), &Expr::integer(*v))
                });
            Obj::Expr(item)
        })
        .collect();
    let shape = shape(e).into_iter().map(Obj::Expr).collect();
    NDimArray::from_list(Class::DENSE, items, shape)
}

/// `e.doit()`.
pub fn doit(e: &Expr) -> Expr {
    if is_shape_numeric(e) {
        expand(e).to_expr()
    } else {
        e.clone()
    }
}

/// `len(e)`.
pub fn len(e: &Expr) -> Int {
    let n = loop_size(e);
    if !n.free_symbols().is_empty() {
        raise(ErrorKind::ValueError, "Symbolic length is not supported");
    }
    match n.as_int() {
        Some(n) => n.clone(),
        None => raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                n.class_name()
            ),
        ),
    }
}

/// `ArrayComprehension(*args)`.
pub(crate) fn rebuild(args: &[Expr]) -> Expr {
    let Some((function, limits)) = args.split_first() else {
        raise(
            ErrorKind::TypeError,
            "ArrayComprehension.__new__() missing 1 required positional argument: 'function'",
        );
    };
    let limits: Vec<[Expr; 3]> = limits.iter().map(|l| limit(l.args())).collect();
    comprehension(function, &limits)
}

/// A limit's three parts.
pub(crate) fn limit(parts: &[Expr]) -> [Expr; 3] {
    parts.to_vec().try_into().unwrap_or_else(|_| {
        raise(
            ErrorKind::ValueError,
            "ArrayComprehension requires values lower and upper bound for the expression",
        )
    })
}
