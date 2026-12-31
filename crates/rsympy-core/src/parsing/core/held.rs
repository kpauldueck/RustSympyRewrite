//! Objects of SymPy's classes that hold what no expression can: a Python
//! number (`Basic(1.0)`), or a function class (`Subs(e, f, cos)`).

use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::FunctionClass;
use crate::generated::ClassId as C;
use crate::subs_class::{self, SubsItem};

use super::super::eval::{Args, sympify_expr, type_name};
use super::super::instance::Instance;
use super::super::pyobj::Obj;
use super::super::routes_core::function_class;
use super::{dispatch, expr};

const BASIC: &str = "sympy.core.basic.Basic";
const SUBS: &str = "sympy.core.function.Subs";

pub(in super::super) const CLASSES: &[&str] = &[BASIC, SUBS];

/// The object `class(*args)` for a class of `from sympy import *`, given as
/// it is written.
pub(crate) fn decoded(name: &str, args: Vec<Obj>) -> Obj {
    let path = if name == "Subs" { SUBS } else { BASIC };
    Obj::Inst(Instance::plain(path, args))
}

/// The items of `Subs`' `variables` or `point`: a sequence, or one.
fn sequence(o: &Obj) -> Vec<Obj> {
    let is_sequence = match o {
        Obj::Tuple(_) | Obj::List(_) => true,
        Obj::Expr(e) => e.is_cls(C::Tuple),
        Obj::Inst(i) => i.is(super::super::objects::TUPLE),
        _ => false,
    };
    match (is_sequence, o) {
        (true, Obj::Inst(i)) => i.args(),
        (true, Obj::Expr(e)) => e.args().iter().cloned().map(expr).collect(),
        (true, o) => dispatch::iterate(o),
        (false, o) => vec![o.clone()],
    }
}

/// A function class as it is, anything else sympified.
fn item(o: &Obj) -> Obj {
    match function_class(o) {
        Some(_) => o.clone(),
        None => expr(sympify_expr(o)),
    }
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    match target {
        BASIC
            if args.kw.is_empty()
                && args.pos.iter().any(|o| matches!(o, Obj::Float(_)))
                && (args.pos.iter()).all(|o| matches!(o, Obj::Float(_) | Obj::Expr(_))) =>
        {
            Ok(Obj::Inst(Instance::plain(BASIC, args.pos)))
        }
        SUBS if args.pos.len() == 3 && args.kw.is_empty() => {
            let [_, variables, point] = &args.pos[..] else {
                unreachable!("three arguments")
            };
            let (v, p) = (sequence(variables), sequence(point));
            if !v.iter().chain(&p).any(|o| function_class(o).is_some()) {
                return Err(args);
            }
            if v.len() != p.len() || v.len() > 1 {
                not_ported("Subs of several variables, with a function class among them");
            }
            let e = sympify_expr(&args.pos[0]);
            args.pos.clear();
            let tuple = |v: Vec<Obj>| super::super::objects::tuple_of(v.iter().map(item).collect());
            Ok(Obj::Inst(Instance::plain(
                SUBS,
                vec![expr(e), tuple(v), tuple(p)],
            )))
        }
        _ => Err(args),
    }
}

fn subs_item(o: &Obj) -> SubsItem {
    match (function_class(o), o) {
        (Some(c), _) => SubsItem::Class(c),
        (None, o) => sympify_expr(o).into(),
    }
}

/// `Subs(e, old, new).doit()` where one of `old` and `new` is a class.
fn doit(i: &Instance) -> Obj {
    let args = i.args();
    let e = sympify_expr(&args[0]);
    let ([old], [new]) = (&sequence(&args[1])[..], &sequence(&args[2])[..]) else {
        not_ported("doit of a Subs of several variables, with a function class among them")
    };
    let (old, new) = (subs_item(old), subs_item(new));
    if old == new {
        return expr(e); // (a self mapping)
    }
    let subs = |e: &Expr| match subs_class::subs(e, vec![(old.clone(), new.clone())], false, false)
    {
        SubsItem::Expr(e) => e,
        SubsItem::Class(_) => not_ported("a Subs that becomes a function class"),
    };
    let doit = |e: Expr| e.doit(&crate::functions::Hints::default());
    let rv = match (e.is_cls(C::Derivative), &old) {
        // apply functions first, e.g. f -> cos
        (true, SubsItem::Class(FunctionClass::Defined(_) | FunctionClass::Undefined(_))) => {
            let e = subs(&e);
            if e.is_cls(C::Derivative) {
                crate::subs_node::derivative_doit(e, vec![])
            } else {
                doit(e)
            }
        }
        (true, _) => not_ported("a Derivative where a class takes the place of a variable"),
        (false, _) => subs(&doit(e)),
    };
    expr(doit(rv))
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match (o, name) {
        (Obj::Inst(i), "doit") if i.is(SUBS) => {
            args.bind::<0>([], 0);
            Ok(doit(i))
        }
        (Obj::Inst(i), _) if CLASSES.iter().any(|c| i.is(c)) => {
            not_ported(format!("{}.{name} of what it holds", type_name(o)))
        }
        _ => Err(args),
    }
}

/// What a traversal goes on with.
pub(in super::super) fn parts(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::Inst(i) if CLASSES.iter().any(|c| i.is(c)) => Some(i.args()),
        _ => None,
    }
}

/// `==` with an object that holds none of this is false.
pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (parts(a), parts(b)) {
        (None, None) => None,
        (Some(_), None) | (None, Some(_)) => Some(false),
        (Some(_), Some(_)) => not_ported("comparing two SymPy objects that hold Python objects"),
    }
}
