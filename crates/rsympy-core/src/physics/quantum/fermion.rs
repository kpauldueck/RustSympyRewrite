//! `sympy.physics.quantum.fermion`: fermionic operators and their states.

use super::boson::{adjoint, is_annihilation, kronecker, new_op, one, print_op, twice};
use super::operator::flag;
use super::{Module, class_obj, construct, expr, qexpr};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, py_eq};

pub(super) static MODULE: Module = Module {
    name: "fermion",
    method,
    class_method,
    print: |class, name, e, _| (class == "FermionOp").then(|| print_op(name, e)).flatten(),
    ..Module::NONE
};

/// The argument of a state's `__new__` that must be 0 or 1.
pub(super) fn zero_or_one(class: &str, a: &Args) -> Obj {
    let n = one(class, a);
    if ![0, 1].iter().any(|i| py_eq(&n, &Obj::Int((*i).into()))) {
        raise(ErrorKind::ValueError, "n must be 0 or 1");
    }
    n
}

fn power(e: &Expr, exp: &Expr) -> Option<Expr> {
    let (zero, one) = (s::zero(), s::one());
    let holds = |rel: Expr| rel.is_cls(C::BooleanTrue);
    if *exp == zero {
        Some(one)
    } else if *exp == one {
        Some(e.clone())
    } else if holds(ops::gt(exp, &one)) && exp.is_integer() == Some(true) {
        Some(zero)
    } else if holds(ops::lt(exp, &zero)) || exp.is_integer() == Some(false) {
        raise(
            ErrorKind::ValueError,
            "Fermionic operators can only be raised to a positive integer power",
        )
    } else {
        None
    }
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let arg = || expr(a.pos[0].clone());
    let first = e.args().first()?;
    let ket = |n: i64| construct(C::FermionFockKet, &[Expr::integer(n)]);
    Some(Obj::Expr(match (class, name) {
        ("FermionOp", "name") => first.clone(),
        ("FermionOp", "is_annihilation") => return Some(Obj::Bool(is_annihilation(e))),
        ("FermionOp", "_eval_commutator_FermionOp") => {
            if !flag(&a.kw, "independent") {
                return Some(Obj::None);
            }
            // [c, d] = 0
            s::zero()
        }
        ("FermionOp", "_eval_anticommutator_FermionOp") => {
            let other = arg();
            if first == other.arg(0) {
                // {a^\dagger, a} = 1
                if !is_annihilation(e) && is_annihilation(&other) {
                    s::one()
                } else {
                    return Some(Obj::None);
                }
            } else if flag(&a.kw, "independent") {
                // {c, d} = 2 * c * d, because [c, d] = 0
                twice(e, &other)
            } else {
                return Some(Obj::None);
            }
        }
        // because fermions and bosons commute
        ("FermionOp", "_eval_anticommutator_BosonOp") => twice(e, &arg()),
        ("FermionOp", "_eval_commutator_BosonOp") => s::zero(),
        ("FermionOp", "_eval_adjoint") => adjoint(e),
        ("FermionOp", "_eval_power") => return Some(power(e, &arg()).map_or(Obj::None, Obj::Expr)),
        ("FermionFockKet" | "FermionFockBra", "n") => first.clone(),
        ("FermionFockKet", "_eval_innerproduct_FermionFockBra") => kronecker(first, arg().arg(0)),
        ("FermionFockKet", "_apply_from_right_to_FermionOp") => {
            match (is_annihilation(&arg()), first.cls()) {
                (true, C::One) => ket(0),
                (false, C::Zero) => ket(1),
                _ => s::zero(),
            }
        }
        _ => return None,
    }))
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    Some(match (class, name) {
        ("FermionOp", "default_args") => Obj::tuple(vec![Obj::str("c"), Obj::Bool(true)]),
        ("FermionOp", "__new__") => Obj::Expr(new_op(cls, a)),
        ("FermionFockKet" | "FermionFockBra", "__new__") => {
            Obj::Expr(qexpr::new(cls, vec![zero_or_one(class, a)]))
        }
        ("FermionFockKet", "dual_class") => class_obj(C::FermionFockBra),
        ("FermionFockBra", "dual_class") => class_obj(C::FermionFockKet),
        ("FermionFockKet", "_eval_hilbert_space") => Obj::Expr(super::hilbert::space()),
        _ => return None,
    })
}
