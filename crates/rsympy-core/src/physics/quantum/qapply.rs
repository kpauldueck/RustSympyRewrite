//! `sympy.physics.quantum.qapply`: applies the operators of an expression
//! to its states.

use super::innerproduct::inner;
use super::tensorproduct::tensor;
use super::{
    Module, Options, args_cnc, call, construct, doit, expr, is, is_bra, is_ket, is_operator,
    lookup, option, or_not_implemented,
};
use crate::basic::Pattern;
use crate::concrete::{limits, variables, with_limits};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::ClassId as C;
use crate::kind::{Kind, kind};
use crate::matching::{ReplaceQuery, ReplaceValue};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, sympify_strict};
use crate::physics::quantum::dagger::dagger;

pub(super) static MODULE: Module = Module {
    name: "qapply",
    function,
    ..Module::NONE
};

fn function(name: &str, a: &Args) -> Option<Obj> {
    let first = || sympify_strict(&a.pos[0]);
    Some(match name {
        "qapply" => Obj::Expr(qapply(&first(), &a.kw)),
        "qapply_Mul" => Obj::Expr(apply_mul(&first(), &a.kw)),
        "ip_doit_func" => Obj::Expr(ip_doit(&first())),
        "sum_doit_func" => Obj::Expr(sum_doit(&first())),
        _ => return None,
    })
}

/// `e.replace(cls, value)` for a class.
fn replace(e: &Expr, cls: C, value: impl Fn(&[Expr]) -> Expr) -> Expr {
    e.replace(
        &ReplaceQuery::Type(Pattern::Class(cls)),
        &ReplaceValue::Args(&|args| Some(value(args))),
    )
}

/// `ip_doit_func(e)`.
fn ip_doit(e: &Expr) -> Expr {
    replace(e, C::InnerProduct, |v| doit(&inner(&v[0], &v[1]), &vec![]))
}

/// `sum_doit_func(e)`.
fn sum_doit(e: &Expr) -> Expr {
    replace(e, C::Sum, |v| {
        doit(&with_limits(C::Sum, &v[0], &v[1..]), &vec![])
    })
}

/// `qapply(e, **options)`.
pub(crate) fn qapply(e: &Expr, options: &Options) -> Expr {
    let flag = |name: &str, default: bool| option(options, name).map_or(default, Obj::truthy);
    let finish_ip = |r: Expr| {
        if flag("ip_doit", true) {
            ip_doit(&r)
        } else {
            r
        }
    };
    let finish_sum = |r: Expr| {
        if flag("sum_doit", false) {
            sum_doit(&r)
        } else {
            r
        }
    };
    if kind(e) == Kind::Number {
        return finish_ip(e.clone());
    }
    // This may be a bit aggressive but ensures that everything gets expanded
    // to its simplest form before trying to apply operators.
    let on = |name: &str| (name.to_string(), HintValue::Bool(true));
    let e = e.expand(true, &Hints(vec![on("commutator"), on("tensorproduct")]));
    if is_ket(&e) {
        // If we just have a raw ket, return it.
        e
    } else if e.is_Add() {
        // We have an Add(a, b, c, ...) and compute
        // Add(qapply(a), qapply(b), ...)
        let sum = e.args().iter().fold(s::zero(), |result, arg| {
            ops::add(&result, &qapply(arg, options))
        });
        sum.expand(true, &Hints::default())
    } else if is(&e, "density.Density") {
        let pair = |arg: &Expr| {
            let state = qapply(arg.arg(0), options);
            crate::construct::raw(C::Tuple, vec![state, arg.arg(1).clone()])
        };
        let v: Vec<Expr> = e.args().iter().map(pair).collect();
        construct(C::QuantumDensity, &v)
    } else if is(&e, "tensorproduct.TensorProduct") {
        let v: Vec<Expr> = e.args().iter().map(|t| qapply(t, options)).collect();
        tensor(&v)
    } else if e.is_cls(C::Sum) {
        finish_sum(with_limits(C::Sum, &qapply(e.arg(0), options), limits(&e)))
    } else if e.is_Pow() {
        ops::pow(&qapply(e.arg(0), options), e.arg(1))
    } else if e.is_Mul() {
        let (c_part, nc_part) = args_cnc(&e);
        let c_mul = mul(c_part);
        let mut result = if nc_part.is_empty() {
            c_mul
        } else {
            let nc_mul = mul(nc_part);
            if nc_mul.is_Mul() {
                ops::mul(&c_mul, &apply_mul(&nc_mul, options))
            } else {
                ops::mul(&c_mul, &qapply(&nc_mul, options))
            }
        };
        if result == e && flag("dagger", false) {
            result = dagger(&apply_mul(&dagger(&e), options));
        }
        finish_sum(finish_ip(result))
    } else {
        // In all other cases (State, Operator, Pow, Commutator, InnerProduct,
        // OuterProduct) we won't ever have operators to apply to kets.
        e
    }
}

/// `qapply_Mul(e, **options)`.
fn apply_mul(e: &Expr, options: &Options) -> Expr {
    let mut args_: Vec<Expr> = e.args().to_vec();
    let mut extra = s::one();
    // If we only have 0 or 1 args, we have nothing to do and return.
    if args_.len() <= 1 || !e.is_Mul() {
        return e.clone();
    }
    let mut rhs = args_.pop().expect("two args");
    let mut lhs = args_.pop().expect("two args");
    // Make sure we have two non-commutative objects before proceeding.
    let commutes = |x: &Expr| !x.is_cls(C::Wavefunction) && x.is_commutative() == Some(true);
    if commutes(&rhs) || commutes(&lhs) {
        return e.clone();
    }
    // For a Pow with an integer exponent, apply one of them and reduce the
    // exponent by one.
    if lhs.is_Pow() && lhs.arg(1).is_Integer() {
        let less = ops::sub(lhs.arg(1), &s::one());
        args_.push(ops::pow(lhs.arg(0), &less));
        lhs = lhs.arg(0).clone();
    }
    // Pull OuterProduct apart
    if is(&lhs, "operator.OuterProduct") {
        args_.push(lhs.arg(0).clone());
        lhs = lhs.arg(1).clone();
    }
    if is(&rhs, "operator.OuterProduct") {
        extra = rhs.arg(1).clone();
        rhs = rhs.arg(0).clone();
    }
    let with = |more: &[&Expr]| {
        let mut v = args_.clone();
        v.extend(more.iter().map(|&x| x.clone()));
        mul(v)
    };
    // Call .doit() on Commutator/AntiCommutator.
    if matches!(lhs.cls(), C::Commutator | C::AntiCommutator) {
        let comm = doit(&lhs, &vec![]);
        let of = if comm.is_Add() {
            ops::add(&with(&[comm.arg(0), &rhs]), &with(&[comm.arg(1), &rhs]))
        } else {
            ops::mul(&ops::mul(&with(&[]), &comm), &rhs)
        };
        return ops::mul(&qapply(&of, options), &extra);
    }
    // Apply tensor products of operators to states
    let applicable = |x: &Expr| {
        is(x, "tensorproduct.TensorProduct")
            && x.args().iter().all(|a| {
                is_operator(a)
                    || is(a, "state.State")
                    || a.is_Mul()
                    || a.is_Pow()
                    || a.is_cls(C::One)
            })
    };
    if applicable(&lhs) && applicable(&rhs) && lhs.args().len() == rhs.args().len() {
        let v: Vec<Expr> = lhs
            .args()
            .iter()
            .zip(rhs.args())
            .map(|(l, r)| qapply(&ops::mul(l, r), options))
            .collect();
        let result = super::operator::expand_with(&tensor(&v), "tensorproduct");
        let before = apply_mul(&with(&[]), options);
        return ops::mul(&ops::mul(&before, &result), &extra);
    }
    // For Sums, move the Sum to the right.
    let sum = |f: &Expr, l: &[Expr]| {
        let result = with_limits(C::Sum, &qapply(f, options), l);
        apply_mul(&ops::mul(&with(&[]), &result), options)
    };
    if rhs.is_cls(C::Sum) {
        if lhs.is_cls(C::Sum) {
            let of_rhs = variables(&rhs);
            if variables(&lhs).iter().any(|v| of_rhs.contains(v)) {
                raise(
                    ErrorKind::ValueError,
                    "Duplicated dummy indices in separate sums in qapply.",
                );
            }
            let l = [limits(&lhs), limits(&rhs)].concat();
            return sum(&ops::mul(lhs.arg(0), rhs.arg(0)), &l);
        }
        return sum(&ops::mul(&lhs, rhs.arg(0)), limits(&rhs));
    }
    if lhs.is_cls(C::Sum) {
        return sum(&ops::mul(lhs.arg(0), &rhs), limits(&lhs));
    }

    // Now try to actually apply the operator and build an inner product.
    let ask = |x: &Expr, name: &str, y: &Expr| {
        if !super::is_quantum(x) || lookup(x.cls(), name).is_none() {
            return None;
        }
        or_not_implemented(|| call(x, name, vec![Obj::Expr(y.clone())], options))
            .filter(|v| !matches!(v, Obj::None))
    };
    let result = ask(&lhs, "_apply_operator", &rhs)
        .or_else(|| ask(&rhs, "_apply_from_right_to", &lhs))
        .or_else(|| (is_bra(&lhs) && is_ket(&rhs)).then(|| Obj::Expr(inner(&lhs, &rhs))));
    match result {
        // (whatever stood before it is lost)
        Some(o @ (Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Complex(..))) => {
            sympify_strict(&o)
        }
        None if args_.is_empty() => e.clone(),
        None => {
            let before = apply_mul(&with(&[&lhs]), options);
            ops::mul(&ops::mul(&before, &rhs), &extra)
        }
        Some(result) => {
            let result = expr(result);
            if result.is_cls(C::InnerProduct) {
                let before = apply_mul(&with(&[]), options);
                ops::mul(&ops::mul(&result, &before), &extra)
            } else {
                let of = ops::mul(&with(&[]), &result);
                ops::mul(&qapply(&of, options), &extra)
            }
        }
    }
}
