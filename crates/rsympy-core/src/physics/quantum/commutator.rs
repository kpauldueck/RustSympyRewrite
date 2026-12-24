//! `sympy.physics.quantum.commutator`: `Commutator`.

use std::cmp::Ordering;

use super::operator::expand_with;
use super::{
    Module, Options, Printer, args_cnc, call, construct, doit, expr, is_operator, optional,
    or_not_implemented,
};
use crate::add::add;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::kind::{Kind, combine, kind};
use crate::mul::{from_args, mul};
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::Args;
use crate::physics::quantum::dagger::dagger;

pub(super) static MODULE: Module = Module {
    name: "commutator",
    method,
    class_method,
    print: printing,
    ..Module::NONE
};

/// `Commutator(a, b)`.
pub(crate) fn commutator(a: &Expr, b: &Expr) -> Expr {
    construct(C::Commutator, &[a.clone(), b.clone()])
}

/// The two args of `Commutator(A, B)` or `AntiCommutator(A, B)`, or `None`
/// if one is falsy.
fn two_args(class: &str, name: &str, names: [&str; 2], a: &Args) -> Option<(Expr, Expr)> {
    let mut a = a.clone();
    a.name = format!("{class}.{name}");
    let [Some(x), Some(y)] = a.bind(names, 2) else {
        unreachable!("required")
    };
    if !(x.truthy() && y.truthy()) {
        return None;
    }
    match (x, y) {
        (Obj::Expr(x), Obj::Expr(y)) => Some((x, y)),
        // (an int has no `is_commutative`, which is asked of the first only
        // if that one is commutative)
        (Obj::Expr(x), y @ Obj::Int(_)) if x.is_commutative() == Some(true) => {
            Some((x, crate::parsing::eval::sympify_expr(&y)))
        }
        // (equal ones answer at once)
        (Obj::Int(x), Obj::Int(y)) if name == "eval" && x == y => {
            let x = crate::parsing::eval::sympify_expr(&Obj::Int(x));
            Some((x.clone(), x))
        }
        _ => not_ported(format!("{class} of a Python object")),
    }
}

/// `Mul(Mul(*c_part), cls(Mul(*nca), Mul(*ncb)))` if `a` or `b` has a
/// commutative factor.
pub(super) fn pull_out(cls: C, a: &Expr, b: &Expr) -> Option<Expr> {
    let (mut c, nca) = args_cnc(a);
    let (cb, ncb) = args_cnc(b);
    c.extend(cb);
    (!c.is_empty()).then(|| {
        let rest = construct(cls, &[from_args(nca, None), from_args(ncb, None)]);
        mul(vec![mul(c), rest])
    })
}

pub(super) fn commutes(a: &Expr, b: &Expr) -> bool {
    a.is_commutative() == Some(true) || b.is_commutative() == Some(true)
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    if class != "Commutator" {
        return None;
    }
    new_or_eval(class, name, cls, a, |x, y| {
        if x == y || commutes(x, y) {
            return Some(s::zero());
        }
        // [xA,yB]  ->  xy*[A,B]
        pull_out(cls, x, y).or_else(|| {
            // Canonical ordering of arguments: [A, B] -> -[B, A] if A > B
            (crate::compare::compare_method(x, y) == Ordering::Greater).then(|| {
                let swapped = construct(cls, &[y.clone(), x.clone()]);
                ops::mul(&s::negative_one(), &swapped)
            })
        })
    })
}

/// `cls(A, B)` or `cls.eval(a, b)`, where `eval` answers for two args that
/// are not falsy.
pub(super) fn new_or_eval(
    class: &str,
    name: &str,
    cls: C,
    a: &Args,
    eval: impl Fn(&Expr, &Expr) -> Option<Expr>,
) -> Option<Obj> {
    let names = match name {
        "__new__" => ["A", "B"],
        "eval" => ["a", "b"],
        _ => return None,
    };
    let Some((x, y)) = two_args(class, name, names, a) else {
        return Some(Obj::Expr(s::zero()));
    };
    Some(match eval(&x, &y) {
        Some(v) => Obj::Expr(v),
        None if name == "eval" => Obj::None,
        None => Obj::Expr(crate::construct::raw(cls, vec![x, y])),
    })
}

/// `[op, op]` and the like: the kind of the args if it is the same operator
/// kind.
pub(super) fn pair_kind(e: &Expr) -> Kind {
    combine(e.args().iter().map(kind), |_, _| Kind::Undefined)
}

/// The `try`/`except` of `doit`: `A.<name>(B)`, else `sign * B.<name>(A)`.
pub(super) fn evaluate(name: &str, a: &Expr, b: &Expr, sign: i64, hints: &Options) -> Option<Expr> {
    if !(is_operator(a) && is_operator(b)) {
        return None;
    }
    let ask = |x: &Expr, y: &Expr| {
        or_not_implemented(|| optional(call(x, name, vec![Obj::Expr(y.clone())], hints)))
    };
    ask(a, b)
        .unwrap_or_else(|| {
            let v = ask(b, a)?;
            if sign == 1 {
                return v;
            }
            let v = v.unwrap_or_else(|| crate::parsing::eval::type_error("-1 * None"));
            Some(ops::mul(&Expr::integer(sign), &v))
        })
        .map(|v| doit(&v, hints))
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    if class != "Commutator" {
        return None;
    }
    let (x, y) = (e.arg(0), e.arg(1));
    Some(match name {
        "kind" => pair_kind(e).to_obj(),
        "_eval_expand_commutator" => Obj::Expr(expand(e)),
        "_expand_pow" => {
            let v: Vec<Expr> = a.pos.iter().cloned().map(expr).collect();
            Obj::Expr(expand_pow(e, &v[0], &v[1], &v[2]))
        }
        "doit" => Obj::Expr(
            evaluate("_eval_commutator", x, y, -1, &a.kw)
                .unwrap_or_else(|| doit(&ops::sub(&ops::mul(x, y), &ops::mul(y, x)), &a.kw)),
        ),
        "_eval_adjoint" => Obj::Expr(commutator(&dagger(y), &dagger(x))),
        _ => return None,
    })
}

/// `Commutator._expand_pow(e, A, B, sign)`.
fn expand_pow(e: &Expr, a: &Expr, b: &Expr, sign: &Expr) -> Expr {
    let mut exp = a.arg(1).clone();
    if exp.is_integer() != Some(true) {
        return e.clone();
    }
    let Some(n) = exp.as_int().cloned() else {
        if exp.is_Symbol() {
            return e.clone(); // not constant
        }
        not_ported(format!("is_constant of the exponent {exp}"))
    };
    if n.abs() <= rsympy_num::Int::ONE {
        return e.clone();
    }
    let mut base = a.arg(0).clone();
    if n.is_negative() {
        base = ops::pow(&base, &s::negative_one());
        exp = ops::neg(&exp);
    }
    let n = n
        .abs()
        .as_i64()
        .unwrap_or_else(|| not_ported("a huge exponent"));
    let one = s::one();
    let comm = expand_with(&commutator(&base, b), "commutator");
    let less = ops::sub(&exp, &one);
    let mut result = ops::mul(&ops::pow(&base, &less), &comm);
    for i in 1..n {
        let i = Expr::integer(i);
        let left = ops::mul(&ops::pow(&base, &ops::sub(&less, &i)), &comm);
        result = ops::add(&result, &ops::mul(&left, &ops::pow(&base, &i)));
    }
    ops::mul(sign, &result.expand(true, &Hints::default()))
}

/// `Commutator._eval_expand_commutator(e)`.
fn expand(e: &Expr) -> Expr {
    let (x, y) = (e.arg(0), e.arg(1));
    let part = |a: &Expr, b: &Expr| {
        let comm = commutator(a, b);
        if comm.is_cls(C::Commutator) {
            expand(&comm)
        } else {
            comm
        }
    };
    if x.is_Add() {
        // [A + B, C]  ->  [A, C] + [B, C]
        add(x.args().iter().map(|t| part(t, y)).collect())
    } else if y.is_Add() {
        // [A, B + C]  ->  [A, B] + [A, C]
        add(y.args().iter().map(|t| part(x, t)).collect())
    } else if x.is_Mul() {
        // [A*B, C] -> A*[B, C] + [A, C]*B
        let (a, b) = (x.arg(0), mul(x.args()[1..].to_vec()));
        let comm1 = part(&b, y);
        let comm2 = part(a, y);
        add(vec![mul(vec![a.clone(), comm1]), mul(vec![comm2, b])])
    } else if y.is_Mul() {
        // [A, B*C] -> [A, B]*C + B*[A, C]
        let (b, c) = (y.arg(0), mul(y.args()[1..].to_vec()));
        let comm1 = part(x, b);
        let comm2 = part(x, &c);
        add(vec![mul(vec![comm1, c]), mul(vec![b.clone(), comm2])])
    } else if x.is_Pow() {
        // [A**n, C] -> A**(n - 1)*[A, C] + A**(n - 2)*[A, C]*A + ...
        expand_pow(e, x, y, &s::one())
    } else if y.is_Pow() {
        // [A, C**n] -> C**(n - 1)*[C, A] + C**(n - 2)*[C, A]*C + ...
        expand_pow(e, y, x, &s::negative_one())
    } else {
        e.clone()
    }
}

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    if class != "Commutator" {
        return None;
    }
    let (x, y) = (p.print(e.arg(0)), p.print(e.arg(1)));
    Some(match name {
        "_sympyrepr" => format!("{}({x},{y})", e.class_name()),
        "_sympystr" => format!("[{x},{y}]"),
        "_latex" => format!(r"\left[{x},{y}\right]"),
        _ => return None,
    })
}
