//! What the evaluator sees of `stats::drv` and `stats::drv_types` (see
//! `parsing::areas`). The methods of the distributions are in `routes_crv`.

use super::routes_crv::{Constructor, construct, handmade_rv, new_object};
use crate::generated::ClassId as C;
use crate::parsing::areas::Area;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::expr;
use crate::sets;

pub(crate) static AREA: Area = Area { call, ..Area::NONE };

/// The constructors of `drv_types`.
#[rustfmt::skip]
const CONSTRUCTORS: &[Constructor] = &[
    ("FlorySchulz", C::FlorySchulzDistribution, &["a"], &[]),
    ("Geometric", C::GeometricDistribution, &["p"], &[]),
    ("Hermite", C::HermiteDistribution, &["a1", "a2"], &[]),
    ("Logarithmic", C::LogarithmicDistribution, &["p"], &[]),
    ("NegativeBinomial", C::NegativeBinomialDistribution, &["r", "p"], &[]),
    ("Poisson", C::PoissonDistribution, &["lamda"], &[]),
    ("Skellam", C::SkellamDistribution, &["mu1", "mu2"], &[]),
    ("YuleSimon", C::YuleSimonDistribution, &["rho"], &[]),
    ("Zeta", C::ZetaDistribution, &["s"], &[]),
];

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.stats.drv_types.") {
        const SPACE: C = C::SingleDiscretePSpace;
        if name == "DiscreteRV" {
            let cls = C::DiscreteDistributionHandmade;
            return Ok(expr(handmade_rv(SPACE, cls, sets::integers(), args)));
        }
        let args = construct(CONSTRUCTORS, SPACE, name, args);
        return args.or_else(|args| new_object("sympy.stats.drv_types", target, args));
    }
    new_object("sympy.stats.drv", target, args)
}
