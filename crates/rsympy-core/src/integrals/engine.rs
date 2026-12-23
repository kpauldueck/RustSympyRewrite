//! `sympy.integrals.integrals`: the `Integral` methods that integrate
//! (`doit`, `_eval_integral`, `transform`, `as_sum`, `principal_value`),
//! `integrate` and `line_integrate`.

use crate::concrete::Limit;
use crate::error::not_ported;
use crate::expr::Expr;

/// The keywords of `integrate` and `Integral.doit` that choose a method.
#[derive(Clone, Debug, Default)]
pub struct IntegrateHints {
    pub meijerg: Option<bool>,
    /// `conds`: "piecewise" (the default), "separate" or "none".
    pub conds: Option<String>,
    pub risch: Option<bool>,
    pub heurisch: Option<bool>,
    pub manual: Option<bool>,
}

/// `integrate(f, *limits, **hints)`.
pub fn integrate(_f: &Expr, _limits: &[Limit], _hints: &IntegrateHints) -> Expr {
    not_ported("integrate")
}
