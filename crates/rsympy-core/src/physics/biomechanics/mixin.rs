//! `sympy.physics.biomechanics._mixin`: `_NamedMixin`, a `name` that is set
//! once.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::type_error;
use crate::parsing::instance::Inst;
use crate::parsing::pyobj::Obj;

pub(crate) const CLASS: &str = "sympy.physics.biomechanics._mixin._NamedMixin";

/// The `AttributeError` of the second assignment to `name`.
pub(crate) fn immutable(name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("Can't set attribute `{name}` as it is immutable."),
    )
}

/// `obj.name`, a property of the class.
pub(crate) fn property(name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    (name == "name").then(|| obj.attr("_name"))
}

/// `obj.name = value`.
pub(crate) fn set_property(name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    if name != "name" {
        return None;
    }
    if obj.find("_name").is_some() {
        immutable("name");
    }
    match value {
        Obj::Str(s) if s.is_empty() => raise(
            ErrorKind::ValueError,
            "Name '' is invalid, must be a nonzero length string.",
        ),
        Obj::Str(_) => obj.set("_name", value.clone()),
        _ => type_error("the name passed to `name` must be a string"),
    }
    Some(())
}
