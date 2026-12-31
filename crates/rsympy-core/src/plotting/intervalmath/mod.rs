//! `sympy.plotting.intervalmath`: intervals of Python floats, for plotting
//! implicit equations. Nothing is rounded outwards, as in SymPy.

mod interval;
mod lib_interval;
use rsympy_numpy::libm;
mod membership;

use crate::parsing::protocol::ObjectArea;

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.intervalmath.",
    method: |owner, name, obj, args| match owner {
        interval::PATH => interval::method(name, obj, args),
        membership::PATH => membership::method(name, obj, args),
        _ => None,
    },
    property: |owner, name, obj| match owner {
        interval::PATH => interval::property(name, obj),
        _ => None,
    },
    function: |path, args| {
        lib_interval::call(
            path.strip_prefix("sympy.plotting.intervalmath.lib_interval.")?,
            args,
        )
    },
    ..ObjectArea::NONE
};
