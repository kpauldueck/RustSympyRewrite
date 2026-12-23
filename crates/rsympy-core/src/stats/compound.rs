//! `sympy.stats.compound_rv`: compound distributions.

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

/// `CompoundPSpace(name, CompoundDistribution(dist)).value`: what every
/// `rv(name, cls, *args)` makes when an argument is random.
pub(crate) fn compound_rv(_symbol: &Expr, _dist: &Expr) -> Expr {
    not_ported("CompoundPSpace.__new__")
}

/// `cls(*args)` for the classes of this module whose `__new__` does more
/// than `Basic.__new__`; `None` for others.
pub(crate) fn new(_cls: C, _args: &[Expr]) -> Option<Expr> {
    None
}
