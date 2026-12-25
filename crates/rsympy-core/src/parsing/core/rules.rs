//! `sympy.core.rules.Transform`: a mapping made of two functions.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};

use super::super::eval::{self, Args};
use super::super::instance::Instance;
use super::super::pyobj::Obj;
use super::required;

const TRANSFORM: &str = "sympy.core.rules.Transform";

pub(super) const CLASSES: &[&str] = &[TRANSFORM];

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target != TRANSFORM {
        return Err(args);
    }
    let [transform, filter] = args.bind(["transform", "filter"], 1);
    let attributes = vec![
        ("_transform", required(transform)),
        ("_filter", filter.unwrap_or(Obj::None)),
    ];
    Ok(Obj::Inst(Instance::new(TRANSFORM, Obj::None, attributes)))
}

fn of(o: &Obj) -> Option<&Rc<Instance>> {
    match o {
        Obj::Inst(i) if i.is(TRANSFORM) => Some(i),
        _ => None,
    }
}

fn apply(t: &Instance, name: &str, x: &Obj) -> Obj {
    // the filter that is not given: lambda x: True
    if matches!(t.get(name), Obj::None) {
        return Obj::Bool(true);
    }
    eval::call(&t.get(name), vec![x.clone()], vec![])
}

pub(super) fn is_transform(o: &Obj) -> bool {
    of(o).is_some()
}

pub(super) fn contains(o: &Obj, x: &Obj) -> Option<bool> {
    of(o).map(|t| apply(t, "_filter", x).truthy())
}

pub(super) fn subscript(o: &Obj, x: &Obj) -> Option<Obj> {
    let t = of(o)?;
    if !apply(t, "_filter", x).truthy() {
        raise(ErrorKind::KeyError, format!("{x:?}"));
    }
    Some(apply(t, "_transform", x))
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if name != "get" || of(o).is_none() {
        return Err(args);
    }
    let [item, default] = args.bind(["item", "default"], 1);
    let item = required(item);
    Ok(if contains(o, &item) == Some(true) {
        subscript(o, &item).expect("a Transform")
    } else {
        default.unwrap_or(Obj::None)
    })
}
