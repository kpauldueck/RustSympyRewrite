//! `sympy.physics.quantum.dagger`: `Dagger`, an `adjoint` that asks its
//! argument first.
//!
//! Importing the module also renames `adjoint`: see
//! [`crate::ctx::adjoint_is_dagger`].

use super::{Module, expr};
use crate::expr::Expr;
use crate::functions::Head;
use crate::functions::complexes::AdjointHead;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::Obj;
use crate::parsing::eval::{Args, sympify_expr};

pub(super) static MODULE: Module = Module {
    name: "dagger",
    method: |class, name, e, _| match (class, name) {
        ("Dagger", "kind") => Some(crate::kind::kind(e.arg(0)).to_obj()),
        _ => None,
    },
    class_method: |class, name, _, a| match (class, name) {
        ("Dagger", "__new__") => Some(new(a)),
        _ => None,
    },
    ..Module::NONE
};

/// `Dagger(arg)`.
pub(crate) fn dagger(arg: &Expr) -> Expr {
    if arg.is_a(Tag::Expr) {
        arg.adjoint()
    } else {
        unevaluated(arg)
    }
}

/// [`dagger`] for what may be no expression.
pub(crate) fn dagger_obj(arg: &Obj) -> Obj {
    match arg {
        Obj::Expr(e) => Obj::Expr(dagger(e)),
        Obj::Inst(_) | Obj::Matrix(_) if !crate::parsing::numpy::is_foreign(arg) => {
            let adjoint = crate::parsing::eval::getattr(arg, "adjoint");
            crate::parsing::eval::call(&adjoint, vec![], vec![])
        }
        o if crate::parsing::numpy::is_foreign(o) => {
            let c = crate::parsing::dispatch::method(arg, "conjugate", vec![], vec![]);
            crate::parsing::dispatch::method(&c, "transpose", vec![], vec![])
        }
        o => Obj::Expr(unevaluated(&sympify_expr(o))),
    }
}

/// `Expr.__new__(Dagger, arg)`.
pub(crate) fn unevaluated(arg: &Expr) -> Expr {
    crate::construct::raw(C::Dagger, vec![arg.clone()])
}

fn new(a: &Args) -> Obj {
    let mut a = a.clone();
    a.name = "Dagger.__new__".to_string();
    let [arg, evaluate] = a.bind(["arg", "evaluate"], 1);
    let arg = arg.expect("required");
    if evaluate.is_none_or(|v| v.truthy()) {
        dagger_obj(&arg)
    } else {
        Obj::Expr(unevaluated(&expr(arg)))
    }
}

/// The function class `Dagger`: `adjoint` but for `__new__`.
pub(crate) struct DaggerHead;

impl Head for DaggerHead {
    fn class_id(&self) -> C {
        C::Dagger
    }

    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        let [arg] = <[Expr; 1]>::try_from(args).unwrap_or_else(|_| {
            crate::error::raise(
                crate::error::ErrorKind::TypeError,
                "Dagger.__new__() takes 2 positional arguments",
            )
        });
        if evaluate == Some(false) {
            unevaluated(&arg)
        } else {
            dagger(&arg)
        }
    }

    fn eval_adjoint(&self, e: &Expr) -> Option<Expr> {
        AdjointHead.eval_adjoint(e)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        AdjointHead.eval_conjugate(e)
    }

    fn eval_transpose(&self, e: &Expr) -> Option<Expr> {
        AdjointHead.eval_transpose(e)
    }
}
