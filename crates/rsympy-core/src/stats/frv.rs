//! `sympy.stats.frv`: finite random variables.

use crate::expr::Expr;
use crate::generated::ClassId as C;

use crate::error::not_ported;

use super::rv::{Answer, DistributionOps, DomainOps, PSpaceOps};

/// The probability spaces of this module.
pub(crate) struct PSpaces;
impl PSpaceOps for PSpaces {}

/// The domains of this module.
pub(crate) struct Domains;
impl DomainOps for Domains {}

/// The distributions of this module.
pub(crate) struct Distributions;
impl DistributionOps for Distributions {}

/// `cls(*args)` for the classes of this module whose `__new__` does more
/// than `Basic.__new__`; `None` for others.
pub(crate) fn new(_cls: C, _args: &[Expr]) -> Option<Expr> {
    None
}

/// `dist.dict` of a SingleFiniteDistribution.
pub(crate) fn distribution_dict(_d: &Expr) -> Answer {
    not_ported("SingleFiniteDistribution.dict")
}

/// `FinitePSpace.conditional_space(ps, condition)`.
pub(crate) fn conditional_space(_ps: &Expr, _condition: &Expr) -> Expr {
    not_ported("FinitePSpace.conditional_space")
}
