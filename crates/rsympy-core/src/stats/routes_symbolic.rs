//! What the evaluator sees of the constructors of
//! `stats::symbolic_probability` (see `parsing::areas`).

use super::routes::condition;
use super::symbolic_probability as sp;
use crate::numbers::s;
use crate::parsing::areas::Area;
use crate::parsing::eval::{Args, sympify_strict};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::expr;

pub(crate) static AREA: Area = Area { call, ..Area::NONE };

/// Binds the arguments of a constructor that takes any other keyword too.
fn bind<const K: usize>(args: &mut Args, names: [&str; K], required: usize) -> [Option<Obj>; K] {
    args.kw.retain(|(k, _)| names.contains(&k.as_str()));
    args.bind(names, required)
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.stats.symbolic_probability.") else {
        return Err(args);
    };
    let strict = |o: Option<Obj>| sympify_strict(&o.expect("required"));
    Ok(expr(match name {
        "Probability" => {
            let [p, c] = bind(&mut args, ["prob", "condition"], 1);
            sp::probability(&strict(p), condition(c).as_ref())
        }
        "Expectation" => {
            let [e, c] = bind(&mut args, ["expr", "condition"], 1);
            sp::expectation(&strict(e), condition(c).as_ref())
        }
        "Variance" => {
            let [e, c] = bind(&mut args, ["arg", "condition"], 1);
            sp::variance(&strict(e), condition(c).as_ref())
        }
        "Covariance" => {
            let evaluate = args.take("evaluate").map(|v| v.truthy());
            let [a, b, c] = bind(&mut args, ["arg1", "arg2", "condition"], 2);
            sp::covariance(&strict(a), &strict(b), condition(c).as_ref(), evaluate)
        }
        "Moment" => {
            let [x, n, c, given] = bind(&mut args, ["X", "n", "c", "condition"], 2);
            let c = c.map_or_else(s::zero, |c| sympify_strict(&c));
            sp::moment(&strict(x), &strict(n), &c, condition(given).as_ref())
        }
        "CentralMoment" => {
            let [x, n, c] = bind(&mut args, ["X", "n", "condition"], 2);
            sp::central_moment(&strict(x), &strict(n), condition(c).as_ref())
        }
        _ => return Err(args),
    }))
}
