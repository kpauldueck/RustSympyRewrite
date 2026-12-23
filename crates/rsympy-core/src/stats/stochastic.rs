//! `sympy.stats.stochastic_process` and `stochastic_process_types`.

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

/// `StochasticPSpace.probability(condition, given_condition, evaluate)`.
pub(crate) fn probability(
    _ps: &Expr,
    _condition: &Expr,
    _given_condition: Option<&Expr>,
    _evaluate: bool,
) -> Expr {
    not_ported("StochasticPSpace.probability")
}

/// `StochasticPSpace.compute_expectation(expr, condition)`.
pub(crate) fn compute_expectation(_ps: &Expr, _expr: &Expr, _condition: Option<&Expr>) -> Expr {
    not_ported("StochasticPSpace.compute_expectation")
}

/// `cls(*args)` for the classes of this module whose `__new__` does more
/// than `Basic.__new__`; `None` for others.
pub(crate) fn new(_cls: C, _args: &[Expr]) -> Option<Expr> {
    None
}
