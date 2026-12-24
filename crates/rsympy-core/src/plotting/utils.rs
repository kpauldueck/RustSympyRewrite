//! `sympy.plotting.utils`: the arguments of the plot functions.

use crate::parsing::protocol::ObjectArea;

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.utils.",
    ..ObjectArea::NONE
};
