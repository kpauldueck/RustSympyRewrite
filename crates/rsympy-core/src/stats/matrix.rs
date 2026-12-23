//! `sympy.stats.matrix_distributions`, `random_matrix` and
//! `random_matrix_models`.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;

use super::rv::{DistributionOps, DomainOps, PSpaceOps};

/// The probability spaces of this module.
pub(crate) struct PSpaces;
impl PSpaceOps for PSpaces {}

/// The domains of this module.
pub(crate) struct Domains;
impl DomainOps for Domains {}

/// The distributions of this module.
pub(crate) struct Distributions;
impl DistributionOps for Distributions {}

/// `RandomMatrixPSpace.model`.
pub(crate) fn model(_ps: &Expr) -> Expr {
    not_ported("RandomMatrixPSpace.model")
}

/// `cls(*args)` for the classes of this module whose `__new__` does more
/// than `Basic.__new__`; `None` for others.
pub(crate) fn new(_cls: C, _args: &[Expr]) -> Option<Expr> {
    None
}
