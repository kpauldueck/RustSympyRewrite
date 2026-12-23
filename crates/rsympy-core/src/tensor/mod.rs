//! `sympy.tensor`: the abstract tensors of `sympy.tensor.tensor` and
//! `sympy.tensor.toperators`, with `sympy.tensor.indexed`, `index_methods`
//! and the rest in [`indexed`].

mod indexed;
pub mod printing;
pub(crate) mod routes;
#[allow(clippy::module_inception)]
pub mod tensor;
pub mod toperators;
pub mod wild;

pub use indexed::*;
pub(crate) use indexed::{eval_is_ge, sorted_assumptions};
