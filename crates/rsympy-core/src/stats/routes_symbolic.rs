//! What the evaluator sees of `stats::symbolic_probability` and
//! `stats::error_prop` (see `parsing::areas`).

use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::ClassId as C;
use crate::parsing::areas::Area;
use crate::parsing::eval::{Args, sympify_strict};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr, expr_items, flag, given};

use super::error_prop::variance_prop;
use super::symbolic_probability as sp;

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    ..Area::NONE
};

/// `_sympify(o)` of a required argument.
fn strict(o: Option<Obj>) -> Expr {
    sympify_strict(&o.expect("required"))
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let name = match target.strip_prefix("sympy.stats.") {
        Some("error_prop.variance_prop") => {
            let [e, consts, include_covar] = args.bind(["expr", "consts", "include_covar"], 1);
            let consts = consts.map_or(vec![], |c| expr_items(&c, "variance_prop"));
            let e = basic(e, "variance_prop");
            return Ok(expr(variance_prop(&e, &consts, flag(include_covar, false))));
        }
        Some(rest) => match rest.strip_prefix("symbolic_probability.") {
            Some(name) => name,
            None => return Err(args),
        },
        None => return Err(args),
    };
    let condition = |c: Option<Obj>| given(c).map(|c| sympify_strict(&c));
    // (the constructors take and ignore other keywords)
    let known = |k: &str| {
        matches!(
            k,
            "prob" | "expr" | "arg" | "arg1" | "arg2" | "X" | "n" | "c"
        )
    };
    let evaluate = args.take("evaluate");
    args.kw.retain(|(k, _)| k == "condition" || known(k));
    Ok(expr(match name {
        "Probability" => {
            let [p, c] = args.bind(["prob", "condition"], 1);
            sp::probability(&strict(p), condition(c).as_ref())
        }
        "Expectation" => {
            let [e, c] = args.bind(["expr", "condition"], 1);
            sp::expectation(&strict(e), condition(c).as_ref())
        }
        "Variance" => {
            let [a, c] = args.bind(["arg", "condition"], 1);
            sp::variance(&strict(a), condition(c).as_ref())
        }
        "Covariance" => {
            let [a, b, c] = args.bind(["arg1", "arg2", "condition"], 2);
            let evaluate = evaluate.map(|e| e.truthy());
            sp::covariance(&strict(a), &strict(b), condition(c).as_ref(), evaluate)
        }
        "Moment" => {
            let [x, n, c, d] = args.bind(["X", "n", "c", "condition"], 2);
            let c = c.map_or_else(|| Expr::integer(0), |c| sympify_strict(&c));
            sp::moment(&strict(x), &strict(n), &c, condition(d).as_ref())
        }
        "CentralMoment" => {
            let [x, n, c] = args.bind(["X", "n", "condition"], 2);
            sp::central_moment(&strict(x), &strict(n), condition(c).as_ref())
        }
        _ => return Err(args),
    }))
}

fn is_ours(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::Probability
            | C::Expectation
            | C::Variance
            | C::Covariance
            | C::Moment
            | C::CentralMoment
    )
}

fn method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let Obj::Expr(e) = obj else {
        return Err(args);
    };
    if !is_ours(e) {
        return Err(args);
    }
    match (e.cls(), name) {
        // (the hints are not used)
        (_, "expand") if args.pos.is_empty() => sp::expand(e).map(expr).ok_or(args),
        (C::Expectation, "evaluate_sum")
        | (C::Probability | C::Expectation | C::Variance | C::Covariance, "evaluate_integral")
            if args.pos.is_empty() =>
        {
            args.no_more_keywords();
            Ok(expr(sp::evaluate_integral(e)))
        }
        (_, "doit") if args.pos.is_empty() => {
            let mut hints = Hints::default();
            for (k, v) in &args.kw {
                match v {
                    Obj::Bool(b) => hints.set(k, HintValue::Bool(*b)),
                    _ => not_ported(format!("doit with this {k}")),
                }
            }
            Ok(expr(e.doit(&hints)))
        }
        // rewrite(cls)
        (_, "rewrite") if args.kw.is_empty() => match args.pos.as_slice() {
            [Obj::Entry(c)] => Ok(expr(e.rewrite(c.name))),
            _ => Err(args),
        },
        _ => Err(args),
    }
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    match obj {
        Obj::Expr(e) if name == "_condition" && is_ours(e) => Some(match sp::condition_of(e) {
            Some(c) => expr(c.clone()),
            None => Obj::None,
        }),
        _ => None,
    }
}
