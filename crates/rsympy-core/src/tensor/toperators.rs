//! `sympy.tensor.toperators`: `PartialDerivative`, and the
//! `_eval_partial_derivative` and `_expand_partial_derivative` of the tensor
//! classes.

use super::tensor::*;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

/// `expr.xreplace({k: -k for k in expr.get_free_indices()})`.
fn flip(t: &Expr) -> Expr {
    let mut repl: Repl = PyDict::new();
    for i in get_free_indices(t) {
        let minus = neg_index(&i);
        repl.insert(i, minus);
    }
    replace_indices(t, &repl)
}

/// `PartialDerivative._contract_indices_for_derivative(expr, variables)`.
fn contract(expr: &Expr, variables: &[Expr]) -> Contracted {
    let mut args = vec![expr.clone()];
    for i in variables {
        if is_tensor(i) {
            args.push(flip(i));
        } else if i.is_Symbol() {
            args.push(i.clone());
        }
        // (anything else is dropped)
    }
    let mut c = contract_indices(args, true);
    for a in &mut c.args[1..] {
        if is_tensor(a) {
            *a = flip(a);
        }
    }
    c
}

/// `PartialDerivative(expr, *variables)`.
pub fn partial_derivative(expr: &Expr, variables: &[Expr]) -> Expr {
    let c = if expr.is_cls(C::PartialDerivative) {
        // flatten
        let mut v = expr.args()[1..].to_vec();
        v.extend_from_slice(variables);
        contract(expr.arg(0), &v)
    } else {
        contract(expr, variables)
    };
    partial_derivative_node(c.args.clone(), c)
}

fn partial_derivative_node(args: Vec<Expr>, c: Contracted) -> Expr {
    node(
        C::PartialDerivative,
        args,
        TensState::PartialDerivative {
            indices: c.indices,
            free: c.free,
            dum: c.dum,
        },
    )
}

/// `PartialDerivative(*args)`.
pub(crate) fn from_args(args: &[Expr]) -> Expr {
    match args.split_first() {
        Some((e, v)) => partial_derivative(e, v),
        None => raise(
            ErrorKind::TypeError,
            "PartialDerivative.__new__() missing 1 required positional argument: 'expr'",
        ),
    }
}

/// `pd.doit()`.
pub(crate) fn doit(pd: &Expr) -> Expr {
    let c = contract(pd.arg(0), &pd.args()[1..]);
    let obj = from_args(&c.args);
    partial_derivative_node(obj.args().to_vec(), c)
}

/// `pd._replace_indices(repl)`.
pub(crate) fn replace_indices_of(pd: &Expr, repl: &Repl) -> Expr {
    let expr = pd.arg(0).xreplace(repl);
    let mut mirrored: Repl = PyDict::new();
    for (k, v) in repl.iter() {
        mirrored.insert(ops::neg(k), ops::neg(v));
    }
    let variables: Vec<Expr> = pd.args()[1..]
        .iter()
        .map(|i| i.xreplace(&mirrored))
        .collect();
    partial_derivative(&expr, &variables)
}

/// `t._expand_partial_derivative()`.
pub fn expand_partial_derivative(t: &Expr) -> Expr {
    if !t.is_cls(C::PartialDerivative) {
        // TensExpr: hand it on to the args
        let args = t
            .args()
            .iter()
            .map(|a| {
                if is_tens_expr(a) {
                    expand_partial_derivative(a)
                } else {
                    a.clone()
                }
            })
            .collect();
        return t.func(args);
    }
    let obj = doit(t);
    let c = contract(t.arg(0), &t.args()[1..]);
    if c.args[0].free_symbols().is_empty() {
        return s::zero();
    }
    let (expr, variables) = (obj.arg(0).clone(), &obj.args()[1..]);
    if expr.is_cls(C::TensAdd) {
        // take care of sums of multi PDs
        return tens_add(
            expr.args()
                .iter()
                .map(|a| expand_partial_derivative(&partial_derivative(a, variables)))
                .collect(),
        );
    }
    if !expr.is_cls(C::TensMul) {
        return obj;
    }
    // take care of products of multi PDs
    if variables.len() == 1 {
        let mulargs = expr.args();
        let mut terms = vec![];
        for (ind, a) in mulargs.iter().enumerate() {
            if a.is_Number() {
                continue;
            }
            let mut v = mulargs.to_vec();
            v[ind] = expand_partial_derivative(&partial_derivative(a, variables));
            terms.push(tens_mul(v, false));
        }
        tens_add(terms)
    } else {
        // partial(expr, (u, v)) = partial(partial(expr, u).doit(), v).doit()
        let mut result = expr;
        for v in variables {
            let pd = partial_derivative(&result, std::slice::from_ref(v));
            result = expand_partial_derivative(&pd);
        }
        result
    }
}

/// `pd._perform_derivative()`.
pub fn perform_derivative(pd: &Expr) -> Expr {
    if !pd.is_cls(C::PartialDerivative) {
        no_attribute(pd, "_perform_derivative");
    }
    let mut result = pd.arg(0).clone();
    for v in &pd.args()[1..] {
        result = if is_tens_expr(&result) {
            eval_partial_derivative(&result, v)
        } else {
            scalar_derivative(&result, v)
        };
    }
    result
}

/// `e._eval_derivative(s)`, or zero if one cannot differentiate by `s`.
fn scalar_derivative(e: &Expr, s: &Expr) -> Expr {
    if !crate::derivative::diff_wrt(s) {
        return s::zero();
    }
    crate::derivative::eval_derivative(e, s)
        .unwrap_or_else(|| crate::error::not_ported("_eval_derivative that gives None"))
}

/// `t._eval_partial_derivative(s)`.
pub fn eval_partial_derivative(t: &Expr, s: &Expr) -> Expr {
    match t.cls() {
        C::Tensor | C::WildTensor => tensor_partial_derivative(t, s),
        // evaluation like Mul
        C::TensMul => {
            let mut terms = vec![];
            for (i, arg) in t.args().iter().enumerate() {
                let d = if is_tens_expr(arg) {
                    eval_partial_derivative(arg, s)
                } else {
                    scalar_derivative(arg, s)
                };
                if d.truthy() {
                    let mut v = t.args().to_vec();
                    v[i] = d;
                    terms.push(mul_of(v));
                }
            }
            add_of(terms)
        }
        // evaluation like Add
        C::TensAdd => {
            let mut v = vec![];
            for a in t.args() {
                if is_tens_expr(a) {
                    v.push(eval_partial_derivative(a, s));
                } else if crate::derivative::diff_wrt(s) {
                    v.push(scalar_derivative(a, s));
                }
            }
            add_of(v)
        }
        _ => no_attribute(t, "_eval_partial_derivative"),
    }
}

fn tensor_partial_derivative(t: &Expr, s: &Expr) -> Expr {
    if !is_tensor(s) || t.arg(0) != s.arg(0) {
        return s::zero();
    }
    // Delta and/or metric products for every pair of free indices. An index
    // that is contravariant in the derivative becomes covariant after it.
    let mut v = vec![s::one()];
    for (count, (iself, iother)) in get_free_indices(t)
        .iter()
        .zip(&get_free_indices(s))
        .enumerate()
    {
        let typ = index_type(iself);
        if typ != index_type(iother) {
            raise(ErrorKind::ValueError, "index types not compatible");
        }
        let minus = neg_index(iother);
        v.push(if iself.arg(2) == iother.arg(2) {
            call_head(&delta(typ), &[iself.clone(), minus])
        } else {
            let dummy = tensor_index(&format!("d_{count}"), typ, is_up(iself));
            tens_mul(
                vec![
                    call_head(&metric(typ), &[iself.clone(), dummy.clone()]),
                    call_head(&delta(typ), &[neg_index(&dummy), minus]),
                ],
                false,
            )
        });
    }
    // (doit renames dummy indices accordingly)
    mul_of(v)
}
