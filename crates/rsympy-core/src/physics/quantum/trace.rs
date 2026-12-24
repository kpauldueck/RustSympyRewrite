//! `sympy.physics.quantum.trace`: `Tr`, a symbolic trace.

use std::sync::Arc;

use super::{Module, args_cnc, call, objs};
use crate::add::add;
use crate::error::{ErrorKind, catch, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, sympify_expr, type_error};
use crate::parsing::matobj::matrix;

pub(super) static MODULE: Module = Module {
    name: "trace",
    method,
    class_method,
    function: |name, a| match name {
        "_is_scalar" => Some(Obj::Bool(is_scalar(&sympify_expr(&a.pos[0])))),
        "_cycle_permute" => {
            let v: Vec<Expr> = super::items(&a.pos[0]).iter().map(sympify_expr).collect();
            Some(Obj::list(objs(&cycle_permute(&v))))
        }
        "_rearrange_args" => {
            let v: Vec<Expr> = super::items(&a.pos[0]).iter().map(sympify_expr).collect();
            let v = rearrange_args(&v);
            Some(if v.len() == 1 {
                return None;
            } else {
                Obj::tuple(objs(&v))
            })
        }
        _ => None,
    },
    ..Module::NONE
};

/// `_is_scalar(e)`.
fn is_scalar(e: &Expr) -> bool {
    e.is_a(Tag::Expr) && (e.is_Number() || e.is_Symbol() && e.is_commutative() == Some(true))
}

/// `a < b` as `min` of a list of lists of expressions uses it.
fn list_less(a: &[Expr], b: &[Expr]) -> bool {
    match a.iter().zip(b).find(|(x, y)| x != y) {
        None => a.len() < b.len(),
        Some((x, y)) => match ops::lt(x, y).cls() {
            C::BooleanTrue => true,
            C::BooleanFalse => false,
            _ => type_error("cannot determine truth value of Relational"),
        },
    }
}

/// `_cycle_permute(l)`: the cyclic permutation that starts with the
/// smallest item.
fn cycle_permute(l: &[Expr]) -> Vec<Expr> {
    if l.len() == 1 {
        return l.to_vec();
    }
    let mut min = &l[0];
    let mut key = crate::compare::default_sort_key(min, None);
    for x in &l[1..] {
        let k = crate::compare::default_sort_key(x, None);
        if crate::compare::key_lt(&k, &key) {
            (min, key) = (x, k);
        }
    }
    let mut at: Vec<usize> = (0..l.len()).filter(|&i| l[i] == *min).collect();
    let le: Vec<Expr> = l.iter().chain(l).cloned().collect();
    // adding the first min_item index back for easier looping
    at.push(l.len() + at[0]);
    // the sublists between the min items, and the smallest of them
    let mut best = 0;
    for i in 1..at.len() - 1 {
        if list_less(&le[at[i]..at[i + 1]], &le[at[best]..at[best + 1]]) {
            best = i;
        }
    }
    le[at[best]..at[best] + l.len()].to_vec()
}

/// `_rearrange_args(l)`: moves the last arg to first position.
fn rearrange_args(l: &[Expr]) -> Vec<Expr> {
    if l.len() == 1 {
        return l.to_vec();
    }
    let (last, rest) = l.split_last().expect("not empty");
    let mut x = vec![last.clone()];
    x.extend_from_slice(rest);
    mul(x).args().to_vec()
}

/// `Tr._hashable_content(e)`, from its args.
pub(crate) fn hashable_content(args: &[Expr]) -> Vec<Expr> {
    let mut v = if args[0].is_Mul() {
        cycle_permute(&rearrange_args(args[0].args()))
    } else {
        vec![args[0].clone()]
    };
    v.push(args[1].clone());
    v
}

/// `Expr.__new__(Tr, *args)`, with its `_hashable_content`.
pub(crate) fn raw(args: Vec<Expr>) -> Expr {
    let data = match catch(|| hashable_content(&args)) {
        Ok(v) => Data::Subs(Arc::new(v)),
        Err(_) => Data::SubsUnknown,
    };
    Expr::make(C::Tr, data, args)
}

/// `Tr(expr, indices)`.
pub(crate) fn trace(e: &Expr, indices: &Expr) -> Expr {
    let node = |e: &Expr| crate::construct::raw(C::Tr, vec![e.clone(), indices.clone()]);
    if e.is_Add() {
        add(e.args().iter().map(|x| trace(x, indices)).collect())
    } else if e.is_Mul() {
        let (c, nc) = args_cnc(e);
        if nc.is_empty() {
            mul(c)
        } else if c.is_empty() {
            node(&mul(nc))
        } else {
            ops::mul(&mul(c), &node(&mul(nc)))
        }
    } else if e.is_Pow() {
        if is_scalar(e.arg(0)) && is_scalar(e.arg(1)) {
            e.clone()
        } else {
            node(e)
        }
    } else if is_scalar(e) {
        e.clone()
    } else {
        node(e)
    }
}

/// `Tr(e).doit()`.
pub(crate) fn traced(e: &Expr) -> Expr {
    super::doit(&trace(e, &crate::construct::raw(C::Tuple, vec![])), &vec![])
}

fn class_method(class: &str, name: &str, _: C, a: &Args) -> Option<Obj> {
    if (class, name) != ("Tr", "__new__") {
        return None;
    }
    let tuple = |v: Vec<Obj>| crate::construct::raw(C::Tuple, v.iter().map(sympify_expr).collect());
    let indices = match a.pos.as_slice() {
        [_] => tuple(vec![]),
        [_, Obj::Tuple(v)] => tuple(v.to_vec()),
        [_, Obj::List(v)] => tuple(v.borrow().clone()),
        [_, Obj::Expr(t)] if t.is_cls(C::Tuple) => t.clone(),
        [_, i] => tuple(vec![i.clone()]),
        _ => raise(
            ErrorKind::ValueError,
            "Arguments to Tr should be of form (expr[, [indices]])",
        ),
    };
    if let Some(m) = matrix(&a.pos[0]) {
        return Some(Obj::Expr(m.trace()));
    }
    match &a.pos[0] {
        Obj::Expr(e) if e.is_a(Tag::Expr) => {
            if e.info()
                .mro
                .iter()
                .any(|p| p.starts_with("sympy.matrices."))
            {
                not_ported("Tr of a matrix expression");
            }
            Some(Obj::Expr(trace(e, &indices)))
        }
        Obj::Int(_) | Obj::Float(_) => Some(a.pos[0].clone()),
        // hasattr(expr, 'trace') and callable(expr.trace)
        o @ Obj::Inst(_) => {
            use crate::parsing::eval;
            let f = crate::error::catch_kind(ErrorKind::AttributeError, || {
                eval::getattr(o, "trace")
            });
            let f = f.filter(Obj::callable)?;
            Some(eval::call(&f, vec![], vec![]))
        }
        _ => None,
    }
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    if class != "Tr" {
        return None;
    }
    let (of, indices) = (e.arg(0), e.arg(1));
    Some(match name {
        // expr_kind.element_kind: only the kinds of matrices have one
        "kind" => raise(
            ErrorKind::AttributeError,
            format!(
                "'{:?}' object has no attribute 'element_kind'",
                crate::kind::kind(of)
            ),
        ),
        "is_number" => Obj::Bool(true),
        "doit" => {
            if of.info().area && super::has(of, "_eval_trace") {
                let options = vec![("indices".to_string(), Obj::Expr(indices.clone()))];
                call(of, "_eval_trace", vec![], &options)
            } else {
                Obj::Expr(e.clone())
            }
        }
        "permute" => {
            let n = of.args().len() as i64;
            let pos = match crate::parsing::eval::index(&a.pos[0]).and_then(|i| i.as_i64()) {
                Some(p) if n > 0 => p,
                _ => return None,
            };
            // Python's slices of [-pos:] and [:-pos]
            let pos = if pos > 0 { pos % n } else { -(pos.abs() % n) };
            let cut = |i: i64| (if i < 0 { (n + i).max(0) } else { i.min(n) }) as usize;
            let mut v = of.args()[cut(-pos)..].to_vec();
            v.extend_from_slice(&of.args()[..cut(-pos)]);
            Obj::Expr(trace(&mul(v), &crate::construct::raw(C::Tuple, vec![])))
        }
        _ => return None,
    })
}
