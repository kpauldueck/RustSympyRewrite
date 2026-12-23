//! `sympy.physics`.
//!
//! One submodule for each of SymPy's packages. The classes that are not
//! `Basic` (`ReferenceFrame`, `Point`, `RigidBody`, `UnitSystem`, ...) are
//! [`crate::parsing::instance::Inst`]s; [`AREA`] connects their members.

pub(crate) mod routes;

use std::rc::Rc;

use crate::parsing::Obj;
use crate::parsing::eval::Args;
use crate::parsing::instance::Inst;
use crate::parsing::objects::ObjectArea;

/// The first submodule that knows the member answers.
macro_rules! first {
    ($($call:expr),* $(,)?) => {{
        $(if let Some(v) = $call { return Some(v); })*
        None
    }};
}

pub(crate) static AREA: ObjectArea = ObjectArea {
    prefix: "sympy.physics.",
    method,
    property,
    set_property,
    class_method,
    class_value,
    function,
};

fn method(_owner: &str, _name: &str, _obj: &Rc<Inst>, _args: &mut Args) -> Option<Obj> {
    first!()
}

fn property(_owner: &str, _name: &str, _obj: &Rc<Inst>) -> Option<Obj> {
    first!()
}

fn set_property(_owner: &str, _name: &str, _obj: &Rc<Inst>, _value: &Obj) -> Option<()> {
    first!()
}

fn class_method(_owner: &str, _name: &str, _cls: &str, _args: &mut Args) -> Option<Obj> {
    first!()
}

fn class_value(_owner: &str, _name: &str) -> Option<Obj> {
    first!()
}

fn function(_path: &str, _args: &mut Args) -> Option<Obj> {
    first!()
}
