//! `sympy.stats.crv`: continuous random variables.

use crate::construct;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::sets;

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

/// `ContinuousDistributionHandmade(pdf, set=Interval(-oo, oo))`.
pub(crate) fn distribution_handmade(pdf: &Expr) -> Expr {
    construct::raw(
        C::ContinuousDistributionHandmade,
        vec![pdf.clone(), sets::whole_interval()],
    )
}

/// `cls(*args)` for the classes of this module whose `__new__` does more
/// than `Basic.__new__`; `None` for others.
pub(crate) fn new(_cls: C, _args: &[Expr]) -> Option<Expr> {
    None
}
