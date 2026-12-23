//! Python's own functions, for ports of classes that work on any object.

use crate::parsing::dispatch;
use crate::parsing::pyobj::Obj;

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
