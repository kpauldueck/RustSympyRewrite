//! `sympy.holonomic`: functions and sequences that satisfy linear equations
//! with polynomial coefficients.
//!
//! The objects are Python objects with state that the methods share and
//! change (`composition` rewrites the operator it is called on, `to_sequence`
//! appends to the lists of initial values it was given), so the port keeps
//! them as [`Instance`](crate::parsing::instance::Instance)s with real Python
//! lists, and works on typed values only inside a function.

mod closed;
mod convert;
pub(crate) mod function;
pub(crate) mod numerical;
pub(crate) mod operators;
pub(crate) mod py;
pub mod recurrence;
pub(crate) mod ring;
mod sequence;

use std::rc::Rc;

use crate::parsing::Obj;
use crate::parsing::instance::Instance;

pub(crate) use convert::{Request, expr_to_holonomic, from_hyper, from_meijerg};
pub(crate) use py::Shown;

/// The classes of the objects of this package.
pub(crate) const CLASSES: &[&str] = &[
    ring::RING,
    operators::ALGEBRA,
    operators::OPERATOR,
    function::FUNCTION,
    recurrence::ALGEBRA,
    recurrence::OPERATOR,
    recurrence::SEQUENCE,
];

/// `str(self)`, which is also the `repr`, of an object of this package.
pub(crate) fn text(i: &Rc<Instance>) -> Option<Shown> {
    let o = Obj::Inst(i.clone());
    Some(match i.path().as_str() {
        ring::RING => ring::Ring::of(&o)?.str(),
        operators::ALGEBRA => operators::Algebra::of(&o)?.str(),
        operators::OPERATOR => operators::Operator::of(&o)?.str(),
        function::FUNCTION => function::Function::of(&o)?.str(),
        recurrence::ALGEBRA => recurrence::RecurrenceAlgebra::of(&o)?.str(),
        recurrence::OPERATOR => recurrence::RecurrenceOperator::of(&o)?.str(),
        recurrence::SEQUENCE => recurrence::Sequence::of(&o)?.str(),
        _ => return None,
    })
}
