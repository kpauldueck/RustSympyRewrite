//! Python's own functions, for ports of classes that work on any object. (The
//! values with Python's operators are in [`super::pyval`].)

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::dispatch;
use crate::parsing::instance::Inst;
use crate::parsing::pyobj::Obj;

pub(crate) use super::pyval::V;

/// `repr(o)`.
pub(crate) fn repr(o: &Obj) -> String {
    match o {
        Obj::Str(s) => crate::parsing::pyrepr::str_repr(s),
        o => text("builtins.repr", false, o),
    }
}

/// `str(o)`.
pub(crate) fn str(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        o => text("builtins.str", true, o),
    }
}

fn text(function: &str, is_class: bool, o: &Obj) -> String {
    let function = dispatch::object(function, is_class);
    match dispatch::call(&function, vec![o.clone()], vec![]) {
        Obj::Str(s) => s.to_string(),
        _ => unreachable!("str() and repr() give strings"),
    }
}

/// `name(*args)` for a name of `from sympy import *`.
pub(crate) fn call_global(name: &str, args: Vec<Obj>) -> Obj {
    crate::parsing::eval::call_global(name, args, vec![])
}

/// `o.name(*args)`.
pub(crate) fn method<const N: usize>(o: &Obj, name: &str, args: [&Obj; N]) -> Obj {
    dispatch::method(o, name, args.map(Obj::clone).to_vec(), vec![])
}

/// `cls(*args)` for a class by its dotted path.
pub(crate) fn new<const N: usize>(path: &str, args: [&Obj; N]) -> Obj {
    dispatch::call(
        &dispatch::object(path, true),
        args.map(Obj::clone).to_vec(),
        vec![],
    )
}

/// `obj.slot = value` in the setter of the property `name`, which works only
/// once.
pub(crate) fn set_once(obj: &Rc<Inst>, name: &str, slot: &str, value: Obj) {
    check_unset(obj, name, slot);
    obj.set(slot, value);
}

/// The `AttributeError` of a setter that works only once, if `slot` is set.
pub(crate) fn check_unset(obj: &Rc<Inst>, name: &str, slot: &str) {
    if obj.find(slot).is_some() {
        raise(
            ErrorKind::AttributeError,
            format!("Can't set attribute `{name}` as it is immutable."),
        );
    }
}
