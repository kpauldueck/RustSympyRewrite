//! `sympy.physics.quantum.innerproduct`: `InnerProduct`.

use super::{
    Module, Printer, call, construct, is_bra, is_ket, optional, or_not_implemented, print,
};
use crate::expr::Expr;
use crate::functions::conjugate;
use crate::generated::ClassId as C;
use crate::kind::Kind;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, type_error};
use crate::physics::quantum::dagger::dagger;
use crate::physics::quantum::state::dual;

pub(super) static MODULE: Module = Module {
    name: "innerproduct",
    method,
    class_method,
    print: printing,
    ..Module::NONE
};

/// `InnerProduct(bra, ket)`.
pub(crate) fn inner(bra: &Expr, ket: &Expr) -> Expr {
    construct(C::InnerProduct, &[bra.clone(), ket.clone()])
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    if (class, name) != ("InnerProduct", "__new__") {
        return None;
    }
    let mut a = a.clone();
    a.name = "InnerProduct.__new__".into();
    let [Some(bra), Some(ket)] = a.bind(["bra", "ket"], 2) else {
        unreachable!("required")
    };
    match (bra, ket) {
        (Obj::Expr(bra), Obj::Expr(ket)) if is_ket(&ket) && is_bra(&bra) => {
            Some(Obj::Expr(crate::construct::raw(cls, vec![bra, ket])))
        }
        (_, Obj::Expr(ket)) if is_ket(&ket) => {
            type_error(format!("BraBase subclass expected, got: {ket}"))
        }
        (_, ket) => type_error(format!("KetBase subclass expected, got: {ket:?}")),
    }
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    if class != "InnerProduct" {
        return None;
    }
    let (bra, ket) = (e.arg(0), e.arg(1));
    Some(match name {
        "kind" => Kind::Number.to_obj(),
        "bra" => Obj::Expr(bra.clone()),
        "ket" => Obj::Expr(ket.clone()),
        "_eval_conjugate" => Obj::Expr(inner(&dagger(ket), &dagger(bra))),
        "doit" => {
            let value = |ket: &Expr, bra: Expr| {
                or_not_implemented(|| {
                    optional(call(ket, "_eval_innerproduct", vec![Obj::Expr(bra)], &a.kw))
                })
            };
            let r = value(ket, bra.clone()).unwrap_or_else(|| {
                let r = value(&dual(bra), dual(ket))?;
                Some(conjugate(&r.unwrap_or_else(|| {
                    crate::error::not_ported("conjugate(None)")
                })))
            });
            Obj::Expr(r.unwrap_or_else(|| e.clone()))
        }
        _ => return None,
    })
}

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    if class != "InnerProduct" {
        return None;
    }
    let (bra, ket) = (e.arg(0), e.arg(1));
    Some(match name {
        "_sympyrepr" => format!("{}({},{})", e.class_name(), p.print(bra), p.print(ket)),
        "_sympystr" => {
            let (b, k) = (p.print(bra), p.print(ket));
            let b: Vec<char> = b.chars().collect();
            let b: String = b[..b.len().saturating_sub(1)].iter().collect();
            format!("{b}|{}", k.chars().skip(1).collect::<String>())
        }
        "_latex" => {
            let label = print(bra, "_print_contents_latex", p);
            format!(r"\left\langle {label} \right. {}", p.print(ket))
        }
        _ => return None,
    })
}
