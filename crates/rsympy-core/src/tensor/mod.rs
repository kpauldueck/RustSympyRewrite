//! `sympy.tensor`: the abstract tensors of `sympy.tensor.tensor` and
//! `sympy.tensor.toperators`.

pub mod printing;
pub(crate) mod routes;
#[allow(clippy::module_inception)]
pub mod tensor;
pub mod toperators;
pub mod wild;
