//! What the evaluator sees of `stats::joint` and `stats::joint_types` (see
//! `parsing::areas`).

use super::rv;
use super::stochastic::symbol_converter;
use super::{joint, joint_types};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::areas::Area;
use crate::parsing::eval::{Args, sympify_expr, type_error};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr, given};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    subscript,
    call_object,
    ..Area::NONE
};

const TYPES: &str = "sympy.stats.joint_rv_types.";

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.stats.joint_rv.") {
        return Ok(expr(match name {
            "JointPSpace" => {
                let [sym, dist] = args.bind(["sym", "dist"], 2);
                let sym = symbol_converter(&sym.expect("required"));
                joint::joint_pspace(&sym, &basic(dist, "JointPSpace"))
            }
            "JointRandomSymbol" => {
                let [sym, ps] = args.bind(["symbol", "pspace"], 1);
                let sym = symbol_converter(&sym.expect("required"));
                let ps = given(ps).map_or_else(rv::empty_pspace, |p| match p {
                    Obj::Expr(p) if rv::is_pspace(&p) => p,
                    _ => type_error("pspace variable should be of type PSpace"),
                });
                joint::joint_random_symbol(&sym, &ps)
            }
            "JointDistribution" => {
                args.no_more_keywords();
                joint::new_distribution(C::JointDistribution, &args.pos)
            }
            "MarginalDistribution" => {
                args.no_more_keywords();
                let Some((dist, rvs)) = args.pos.split_first() else {
                    type_error("MarginalDistribution misses its argument 'dist'")
                };
                let items = match rvs {
                    [Obj::Tuple(t)] => t.to_vec(),
                    [Obj::List(l)] => l.borrow().clone(),
                    [Obj::Expr(t)] if t.is_cls(C::Tuple) => {
                        t.args().iter().cloned().map(expr).collect()
                    }
                    v => v.to_vec(),
                };
                joint::marginal(
                    &sympify_expr(dist),
                    items.iter().map(sympify_expr).collect(),
                )
            }
            _ => return Err(args),
        }));
    }
    let Some(name) = target.strip_prefix(TYPES) else {
        return Err(args);
    };
    // the classes
    if name.contains("Distribution")
        && let Some(cls) = crate::testing::class_by_path(target)
    {
        args.no_more_keywords();
        return Ok(expr(joint::new_distribution(cls, &args.pos)));
    }
    let named = |cls: C, args: &[Option<Obj>]| {
        let args: Vec<Obj> = args.iter().map(|a| a.clone().expect("required")).collect();
        let sym = symbol_converter(&args[0]);
        joint::multivariate_rv(cls, &sym, &args[1..])
    };
    Ok(expr(match name {
        "MultivariateNormal" => named(
            C::MultivariateNormalDistribution,
            &args.bind(["name", "mu", "sigma"], 3),
        ),
        "MultivariateLaplace" => named(
            C::MultivariateLaplaceDistribution,
            &args.bind(["name", "mu", "sigma"], 3),
        ),
        "MultivariateT" => named(
            C::MultivariateTDistribution,
            &args.bind(["syms", "mu", "sigma", "v"], 4),
        ),
        "NormalGamma" => named(
            C::NormalGammaDistribution,
            &args.bind(["sym", "mu", "lamda", "alpha", "beta"], 5),
        ),
        "MultivariateEwens" => named(
            C::MultivariateEwensDistribution,
            &args.bind(["syms", "n", "theta"], 3),
        ),
        "GeneralizedMultivariateLogGamma" => named(
            C::GeneralizedMultivariateLogGammaDistribution,
            &args.bind(["syms", "delta", "v", "lamda", "mu"], 5),
        ),
        "GeneralizedMultivariateLogGammaOmega" => {
            let [sym, omega, v, lamda, mu] = args
                .bind(["syms", "omega", "v", "lamda", "mu"], 5)
                .map(|a| a.expect("required"));
            joint_types::log_gamma_omega(&symbol_converter(&sym), &omega, &v, &lamda, &mu)
        }
        "MultivariateBeta" | "Multinomial" | "NegativeMultinomial" => {
            let (cls, first) = match name {
                "MultivariateBeta" => (C::MultivariateBetaDistribution, 1),
                "Multinomial" => (C::MultinomialDistribution, 2),
                _ => (C::NegativeMultinomialDistribution, 2),
            };
            if !args.kw.is_empty() || args.pos.len() < first {
                not_ported(format!("{name} with these arguments"));
            }
            let mut params = args.pos[1..first].to_vec();
            params.push(joint_types::vector_parameter(&args.pos[first..]));
            joint::multivariate_rv(cls, &symbol_converter(&args.pos[0]), &params)
        }
        "JointRV" => {
            let [sym, pdf, _set] = args.bind(["symbol", "pdf", "_set"], 2);
            joint_types::joint_rv(&sym.expect("required"), &basic(pdf, "JointRV"))
        }
        "marginal_distribution" => {
            args.no_more_keywords();
            if let Some(Obj::Expr(x)) = args.pos.first()
                && joint_types::is_normal_gamma(x)
            {
                // (it only asks whether the first index is 0)
                for i in &mut args.pos[1..] {
                    if let Obj::List(v) = i {
                        let items = v.borrow().clone();
                        *i = Obj::tuple(items);
                    }
                }
            }
            let v = args.sympify();
            let Some((x, indices)) = v.split_first() else {
                type_error("marginal_distribution() misses its argument 'rv'")
            };
            joint_types::marginal_distribution(x, indices)
        }
        _ => return Err(args),
    }))
}

fn joint_space(obj: &Obj) -> Option<&Expr> {
    obj.as_expr().filter(|e| e.is_cls(C::JointPSpace))
}

fn joint_dist(obj: &Obj) -> Option<&Expr> {
    obj.as_expr()
        .filter(|e| e.is_a(Tag::JointDistribution) || e.is_cls(C::MarginalDistribution))
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if name == "cdf"
        && let Some(d) = joint_dist(obj).filter(|d| d.is_a(Tag::JointDistribution))
    {
        let [other] = args.bind(["other"], 1);
        let other = other.expect("required");
        if !matches!(other, Obj::Dict(_)) {
            raise(ErrorKind::ValueError, "the argument should be of type dict");
        }
        // (`domain` asks for the `symbols` of the distribution)
        let text = format!("'{}' object has no attribute 'domain'", d.class_name());
        raise(ErrorKind::AttributeError, text);
    }
    if let Some(ps) = joint_space(obj) {
        match name {
            "marginal_distribution" => {
                args.no_more_keywords();
                return Ok(expr(joint::marginal_distribution(ps, &args.sympify())));
            }
            "component_domain" => {
                let [i] = args.bind(["index"], 1);
                let set = joint::pspace_set(ps);
                let i = crate::parsing::routes::small(&i.expect("required"), "component_domain");
                return match usize::try_from(i).ok().and_then(|i| set.args().get(i)) {
                    Some(e) => Ok(expr(e.clone())),
                    None => not_ported("component_domain with this index"),
                };
            }
            _ => return Err(args),
        }
    }
    if let Some(d) = joint_dist(obj)
        && d.is_cls(C::MarginalDistribution)
    {
        match name {
            "check" => {
                args.bind::<0>([], 0);
                return Ok(Obj::None);
            }
            "marginalise_out" => {
                let [e, r] = args.bind(["expr", "rv"], 2);
                let [e, r] = [e, r].map(|x| sympify_expr(&x.expect("required")));
                return Ok(expr(joint::marginalise_out(&e, &r)));
            }
            _ => {}
        }
    }
    if let Some(d) = joint_dist(obj)
        && name == "pdf"
    {
        args.no_more_keywords();
        return Ok(expr(rv::distribution_ops(d).pdf(d, &args.sympify())));
    }
    Err(args)
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    if name == "is_commutative"
        && let Some(x) = obj.as_expr().filter(|e| e.is_cls(C::JointRandomSymbol))
    {
        // RandomSymbol.is_commutative
        return Some(crate::parsing::routes::fuzzy(x.arg(0).is_commutative()));
    }
    if let Some(ps) = joint_space(obj) {
        return Some(expr(match name {
            "symbol" => ps.arg(0).clone(),
            "distribution" => ps.arg(1).clone(),
            "value" => rv::value(ps),
            "pdf" => rv::pdf(ps),
            "set" => joint::pspace_set(ps),
            "component_count" => joint::component_count(ps),
            _ => return None,
        }));
    }
    let d = joint_dist(obj)?;
    match name {
        "set" => Some(expr(joint::distribution_set(d))),
        "symbols" if d.is_cls(C::MarginalDistribution) => {
            let symbol = |r: &Expr| expr(rv::pspace_of(r).arg(0).clone());
            let all = d.arg(1).args().iter().map(symbol).collect();
            Some(crate::parsing::eval::new_set(all))
        }
        "pdf" if matches!(d.cls(), C::JointDistribution | C::JointDistributionHandmade) => {
            Some(expr(d.arg(0).clone()))
        }
        _ => rv::named_arg(d, name).filter(|_| name != "pdf").map(expr),
    }
}

fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    let x = obj.as_expr().filter(|e| e.is_cls(C::JointRandomSymbol))?;
    let v = joint::random_symbol_item(x, &sympify_expr(index));
    Some(v.map_or(Obj::None, expr))
}

fn call_object(obj: &Obj, args: Args) -> Result<Obj, Args> {
    let Some(d) = joint_dist(obj) else {
        return Err(args);
    };
    args.no_more_keywords();
    if d.is_cls(C::MultivariateNormalDistribution)
        && let [Obj::Int(_) | Obj::Float(_) | Obj::Str(_)] = &args.pos[..]
    {
        raise(ErrorKind::AttributeError, "no attribute 'is_Matrix'");
    }
    let v: Vec<Expr> = args
        .pos
        .iter()
        .map(|o| super::mx::immutable(o).unwrap_or_else(|| sympify_expr(o)))
        .collect();
    Ok(expr(rv::call_distribution(d, &v)))
}
