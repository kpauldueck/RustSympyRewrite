//! `sympy.physics.quantum.boson`: bosonic operators and their states.

use super::operator::flag;
use super::{Module, class_obj, construct, construct_with, expr, plain_args, qexpr};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::misc::sqrt;
use crate::functions::{call as apply, conjugate, exp};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, type_error};
use crate::printing::str::sstr;

pub(super) static MODULE: Module = Module {
    name: "boson",
    method,
    class_method,
    print: |class, name, e, _| (class == "BosonOp").then(|| print_op(name, e)).flatten(),
    ..Module::NONE
};

/// `op.is_annihilation` for a `BosonOp` or `FermionOp`.
pub(crate) fn is_annihilation(e: &Expr) -> bool {
    !e.arg(1).is_cls(C::Zero)
}

/// `BosonOp(*args)` and `FermionOp(*args)`.
pub(super) fn new_op(cls: C, a: &Args) -> Expr {
    let second = match a.pos.as_slice() {
        [_] => s::one(),
        // Integer(args[1])
        [_, Obj::Bool(b)] => Expr::integer(*b as i64),
        [_, i] => {
            let i = crate::parsing::eval::index(i)
                .unwrap_or_else(|| crate::error::not_ported("Integer of this argument"));
            Expr::integer(i)
        }
        _ => raise(
            ErrorKind::ValueError,
            format!("1 or 2 parameters expected, got {:?}", a.pos),
        ),
    };
    qexpr::new(cls, vec![a.pos[0].clone(), Obj::Expr(second)])
}

/// `BosonOp(str(self.name), not self.is_annihilation)`: the name loses its
/// assumptions.
pub(super) fn adjoint(e: &Expr) -> Expr {
    let v = vec![Obj::str(&sstr(e.arg(0))), Obj::Bool(!is_annihilation(e))];
    expr(construct_with(e.cls(), &plain_args(v)))
}

/// The printing methods of `BosonOp` and `FermionOp`.
pub(super) fn print_op(name: &str, e: &Expr) -> Option<String> {
    let text = sstr(e.arg(0));
    Some(match (name, is_annihilation(e)) {
        ("_print_contents", true) => text,
        ("_print_contents", false) => format!("Dagger({text})"),
        ("_print_contents_latex", true) => format!("{{{text}}}"),
        ("_print_contents_latex", false) => format!(r"{{{{{text}}}^\dagger}}"),
        _ => return None,
    })
}

/// `2*a*b`
pub(super) fn twice(a: &Expr, b: &Expr) -> Expr {
    ops::mul(&ops::mul(&Expr::integer(2), a), b)
}

/// The one argument of a state's `__new__`.
pub(super) fn one(class: &str, a: &Args) -> Obj {
    a.no_more_keywords();
    match a.pos.as_slice() {
        [n] => n.clone(),
        v => type_error(format!(
            "{class}.__new__() takes 2 positional arguments but {} were given",
            v.len() + 1
        )),
    }
}

/// `KroneckerDelta(a, b)`.
pub(super) fn kronecker(a: &Expr, b: &Expr) -> Expr {
    apply(C::KroneckerDelta, vec![a.clone(), b.clone()])
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let arg = || expr(a.pos[0].clone());
    let zero = e.args().first()?;
    Some(Obj::Expr(match (class, name) {
        ("BosonOp", "name") => zero.clone(),
        ("BosonOp", "is_annihilation") => return Some(Obj::Bool(is_annihilation(e))),
        ("BosonOp", "_eval_commutator_BosonOp") => {
            let other = arg();
            if zero == other.arg(0) {
                // [a^\dagger, a] = -1
                if !is_annihilation(e) && is_annihilation(&other) {
                    s::negative_one()
                } else {
                    return Some(Obj::None);
                }
            } else if flag(&a.kw, "independent") {
                // [a, b] = 0
                s::zero()
            } else {
                return Some(Obj::None);
            }
        }
        ("BosonOp", "_eval_commutator_FermionOp") => s::zero(),
        ("BosonOp", "_eval_anticommutator_BosonOp") => {
            if !flag(&a.kw, "independent") {
                return Some(Obj::None);
            }
            // {a, b} = 2 * a * b, because [a, b] = 0
            twice(e, &arg())
        }
        ("BosonOp", "_eval_adjoint") => adjoint(e),

        ("BosonFockKet" | "BosonFockBra", "n") => zero.clone(),
        ("BosonFockKet", "_eval_innerproduct_BosonFockBra") => kronecker(zero, arg().arg(0)),
        ("BosonFockKet", "_apply_from_right_to_BosonOp") => {
            let up = ops::add(zero, &s::one());
            if is_annihilation(&arg()) {
                let down = ops::sub(zero, &s::one());
                ops::mul(&sqrt(zero, None), &construct(C::BosonFockKet, &[down]))
            } else {
                ops::mul(
                    &sqrt(&up, None),
                    &construct(C::BosonFockKet, std::slice::from_ref(&up)),
                )
            }
        }
        ("BosonCoherentKet" | "BosonCoherentBra", "alpha") => zero.clone(),
        ("BosonCoherentKet", "_eval_innerproduct_BosonCoherentBra") => {
            let bra = arg();
            let (x, y) = (zero, bra.arg(0));
            if x == y {
                s::one()
            } else {
                let two = Expr::integer(2);
                let square = |x: &Expr| ops::pow(&ops::abs(x), &two);
                let cross = ops::mul(&ops::mul(&two, &conjugate(y)), x);
                let sum = ops::sub(&ops::add(&square(x), &square(y)), &cross);
                exp(&ops::div(&ops::neg(&sum), &two))
            }
        }
        ("BosonCoherentKet", "_apply_from_right_to_BosonOp") => {
            if !is_annihilation(&arg()) {
                return Some(Obj::None);
            }
            ops::mul(zero, e)
        }
        ("BosonCoherentBra", "_apply_operator_BosonOp") => {
            if is_annihilation(&arg()) {
                return Some(Obj::None);
            }
            ops::mul(zero, e)
        }
        _ => return None,
    }))
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    Some(match (class, name) {
        ("BosonOp", "default_args") => Obj::tuple(vec![Obj::str("a"), Obj::Bool(true)]),
        ("BosonOp", "__new__") => Obj::Expr(new_op(cls, a)),
        (_, "__new__") => Obj::Expr(qexpr::new(cls, vec![one(class, a)])),
        ("BosonFockKet", "dual_class") => class_obj(C::BosonFockBra),
        ("BosonFockBra", "dual_class") => class_obj(C::BosonFockKet),
        ("BosonCoherentKet", "dual_class") => class_obj(C::BosonCoherentBra),
        ("BosonCoherentBra", "dual_class") => class_obj(C::BosonCoherentKet),
        ("BosonFockKet" | "BosonFockBra", "_eval_hilbert_space") => {
            Obj::Expr(crate::construct::raw(C::FockSpace, vec![]))
        }
        ("BosonCoherentKet", "_eval_hilbert_space") => Obj::Expr(super::hilbert::space()),
        _ => return None,
    })
}
