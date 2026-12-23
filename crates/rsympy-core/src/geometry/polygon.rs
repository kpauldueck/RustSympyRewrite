//! `sympy.geometry.polygon`.

use super::entity::Entity;
use crate::error::not_ported;
use crate::expr::Expr;

/// The methods of `Polygon`.
pub(crate) struct PolygonClass;

impl Entity for PolygonClass {}

/// `Polygon(*args)`.
pub fn polygon(_args: &[Expr]) -> Expr {
    not_ported("Polygon")
}
