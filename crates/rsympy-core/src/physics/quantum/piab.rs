//! `sympy.physics.quantum.piab`: a particle in a box.

use super::boson::kronecker;
use super::cartesian::whole_line;
use super::constants::hbar;
use super::{Module, call, class_obj, expr, option, qexpr};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::misc::sqrt;
use crate::functions::sin;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::Args;
use crate::symbol::symbol;

pub(super) static MODULE: Module = Module {
    name: "piab",
    method,
    class_method: |class, name, _, _| match (class, name) {
        (_, "_eval_hilbert_space") => Some(Obj::Expr(whole_line())),
        ("PIABKet", "dual_class") => Some(class_obj(C::PIABBra)),
        ("PIABBra", "dual_class") => Some(class_obj(C::PIABKet)),
        _ => None,
    },
    ..Module::NONE
};

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let arg = || expr(a.pos[0].clone());
    let two = Expr::integer(2);
    let square = |x: &Expr| ops::pow(x, &two);
    let length = symbol("L");
    Some(Obj::Expr(match (class, name) {
        ("PIABHamiltonian", "_apply_operator_PIABKet") => {
            let ket = arg();
            let n = qexpr::label(&ket)[0].clone();
            // (n**2*pi**2*hbar**2)/(2*m*L**2)*ket
            let top = ops::mul(&ops::mul(&square(&n), &square(&s::pi())), &square(&hbar()));
            let bottom = ops::mul(&ops::mul(&two, &symbol("m")), &square(&length));
            ops::mul(&ops::div(&top, &bottom), &ket)
        }
        ("PIABKet", "_represent_default_basis") => {
            return Some(call(e, "_represent_XOp", vec![Obj::None], &a.kw));
        }
        ("PIABKet", "_represent_XOp") => {
            if option(&a.kw, "subs").is_some() {
                not_ported("PIABKet._represent_XOp with subs");
            }
            let (x, n) = (symbol("x"), symbol("n"));
            let angle = ops::div(&ops::mul(&ops::mul(&n, &s::pi()), &x), &length);
            ops::mul(&sqrt(&ops::div(&two, &length), None), &sin(&angle))
        }
        ("PIABKet", "_eval_innerproduct_PIABBra") => {
            a.no_more_keywords();
            kronecker(&qexpr::label(&arg())[0], &qexpr::label(e)[0])
        }
        _ => return None,
    }))
}
