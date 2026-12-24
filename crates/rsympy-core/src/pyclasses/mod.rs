//! Python classes outside `Basic` of the packages that are not physics,
//! ported member by member ([`crate::parsing::protocol`]).

mod elliptic_curve;
mod intervalmath;

pub(crate) use elliptic_curve::OBJECTS as ELLIPTIC_CURVE;
pub(crate) use intervalmath::OBJECTS as INTERVALMATH;
