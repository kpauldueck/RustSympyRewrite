//! What the evaluator sees of `stats::crv` and `stats::crv_types` (see
//! `parsing::areas`), and what these share with `stats::drv`.

use super::crv::{self, Transform};
use super::distribution::{checked, head_of};
use super::rv::{self, Kwargs};
use super::value::{V, one, piecewise, v};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, lambda};
use crate::generated::{ClassId as C, Tag};
use crate::parsing::areas::Area;
use crate::parsing::eval::{Args, sympify_expr, sympify_strict, type_error, type_name};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr, flag, given};
use crate::symbol::symbol;
use crate::{sets, testing};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    call_object,
    ..Area::NONE
};

/// The default of a constructor's parameter.
pub(crate) enum Default {
    Int(i64),
    False,
}

/// A function `def Name(name, *parameters): return rv(name, cls, parameters)`:
/// its name, `cls`, the parameters, and the defaults of the last ones.
pub(crate) type Constructor = (
    &'static str,
    C,
    &'static [&'static str],
    &'static [Default],
);

/// The constructors of `crv_types` (`Wald` is `GaussianInverse`).
#[rustfmt::skip]
const CONSTRUCTORS: &[Constructor] = &[
    ("Arcsin", C::ArcsinDistribution, &["a", "b"], &[Default::Int(0), Default::Int(1)]),
    ("Benini", C::BeniniDistribution, &["alpha", "beta", "sigma"], &[]),
    ("Beta", C::BetaDistribution, &["alpha", "beta"], &[]),
    ("BetaNoncentral", C::BetaNoncentralDistribution, &["alpha", "beta", "lamda"], &[]),
    ("BetaPrime", C::BetaPrimeDistribution, &["alpha", "beta"], &[]),
    ("BoundedPareto", C::BoundedParetoDistribution, &["alpha", "left", "right"], &[]),
    ("Cauchy", C::CauchyDistribution, &["x0", "gamma"], &[]),
    ("Chi", C::ChiDistribution, &["k"], &[]),
    ("ChiNoncentral", C::ChiNoncentralDistribution, &["k", "l"], &[]),
    ("ChiSquared", C::ChiSquaredDistribution, &["k"], &[]),
    ("Dagum", C::DagumDistribution, &["p", "a", "b"], &[]),
    ("Davis", C::DavisDistribution, &["b", "n", "mu"], &[]),
    ("ExGaussian", C::ExGaussianDistribution, &["mean", "std", "rate"], &[]),
    ("Exponential", C::ExponentialDistribution, &["rate"], &[]),
    ("ExponentialPower", C::ExponentialPowerDistribution, &["mu", "alpha", "beta"], &[]),
    ("FDistribution", C::FDistributionDistribution, &["d1", "d2"], &[]),
    ("FisherZ", C::FisherZDistribution, &["d1", "d2"], &[]),
    ("Frechet", C::FrechetDistribution, &["a", "s", "m"], &[Default::Int(1), Default::Int(0)]),
    ("Gamma", C::GammaDistribution, &["k", "theta"], &[]),
    ("GammaInverse", C::GammaInverseDistribution, &["a", "b"], &[]),
    ("Gumbel", C::GumbelDistribution, &["beta", "mu", "minimum"], &[Default::False]),
    ("Gompertz", C::GompertzDistribution, &["b", "eta"], &[]),
    ("Kumaraswamy", C::KumaraswamyDistribution, &["a", "b"], &[]),
    ("Laplace", C::LaplaceDistribution, &["mu", "b"], &[]),
    ("Levy", C::LevyDistribution, &["mu", "c"], &[]),
    ("LogCauchy", C::LogCauchyDistribution, &["mu", "sigma"], &[]),
    ("Logistic", C::LogisticDistribution, &["mu", "s"], &[]),
    ("LogLogistic", C::LogLogisticDistribution, &["alpha", "beta"], &[]),
    ("LogitNormal", C::LogitNormalDistribution, &["mu", "s"], &[]),
    ("LogNormal", C::LogNormalDistribution, &["mean", "std"], &[]),
    ("Lomax", C::LomaxDistribution, &["alpha", "lamda"], &[]),
    ("Maxwell", C::MaxwellDistribution, &["a"], &[]),
    ("Moyal", C::MoyalDistribution, &["mu", "sigma"], &[]),
    ("Nakagami", C::NakagamiDistribution, &["mu", "omega"], &[]),
    ("Normal", C::NormalDistribution, &["mean", "std"], &[]),
    ("GaussianInverse", C::GaussianInverseDistribution, &["mean", "shape"], &[]),
    ("Wald", C::GaussianInverseDistribution, &["mean", "shape"], &[]),
    ("Pareto", C::ParetoDistribution, &["xm", "alpha"], &[]),
    ("PowerFunction", C::PowerFunctionDistribution, &["alpha", "a", "b"], &[]),
    ("QuadraticU", C::QuadraticUDistribution, &["a", "b"], &[]),
    ("RaisedCosine", C::RaisedCosineDistribution, &["mu", "s"], &[]),
    ("Rayleigh", C::RayleighDistribution, &["sigma"], &[]),
    ("Reciprocal", C::ReciprocalDistribution, &["a", "b"], &[]),
    ("ShiftedGompertz", C::ShiftedGompertzDistribution, &["b", "eta"], &[]),
    ("StudentT", C::StudentTDistribution, &["nu"], &[]),
    ("Trapezoidal", C::TrapezoidalDistribution, &["a", "b", "c", "d"], &[]),
    ("Triangular", C::TriangularDistribution, &["a", "b", "c"], &[]),
    ("Uniform", C::UniformDistribution, &["left", "right"], &[]),
    ("UniformSum", C::UniformSumDistribution, &["n"], &[]),
    ("VonMises", C::VonMisesDistribution, &["mu", "k"], &[]),
    ("Weibull", C::WeibullDistribution, &["alpha", "beta"], &[]),
    ("WignerSemicircle", C::WignerSemicircleDistribution, &["R"], &[]),
];

/// The Symbol `rv` makes of the name: `_symbol_converter(name)`.
fn name_symbol(name: &Obj) -> Expr {
    match name {
        Obj::Str(s) => symbol(s),
        Obj::Expr(e) => rv::symbol_converter(e),
        o => type_error(format!("{o:?} is neither a Symbol nor a string")),
    }
}

/// `rv(name, cls, args)`.
pub(crate) fn make(space: C, name: &Obj, cls: C, args: &[Obj]) -> Expr {
    let args = args.iter().map(sympify_expr).collect();
    let dist = checked(cls, args);
    rv::single_rv(space, &name_symbol(name), &dist)
}

/// The arguments of `Name(name, *parameters)` bound to these names.
fn bind(mut args: Args, names: &[&str], defaults: &[Default]) -> (Obj, Vec<Obj>) {
    let count = args.pos.len();
    if count > names.len() + 1 {
        type_error(format!("{}() takes fewer arguments", args.name));
    }
    let mut given = std::mem::take(&mut args.pos).into_iter();
    let required = names.len() - defaults.len();
    let mut take = |n: &str, default: Option<&Default>| {
        let by_name = args.take(n);
        match (given.next(), by_name) {
            (Some(_), Some(_)) => type_error(format!("multiple values for argument '{n}'")),
            (Some(o), None) | (None, Some(o)) => o,
            (None, None) => match default {
                Some(Default::Int(i)) => Obj::Int((*i).into()),
                Some(Default::False) => Obj::Bool(false),
                None => type_error(format!("missing required argument: '{n}'")),
            },
        }
    };
    let name = take("name", None);
    let values = names
        .iter()
        .enumerate()
        .map(|(i, n)| take(n, i.checked_sub(required).map(|i| &defaults[i])))
        .collect();
    args.no_more_keywords();
    (name, values)
}

/// Calls the constructor `name` of a table.
pub(crate) fn construct(
    table: &[Constructor],
    space: C,
    name: &str,
    args: Args,
) -> Result<Obj, Args> {
    let Some((_, cls, names, defaults)) = table.iter().find(|c| c.0 == name) else {
        return Err(args);
    };
    let (name, values) = bind(args, names, defaults);
    if let [a, b] = values.as_slice() {
        let list = |o: &Obj| matches!(o, Obj::List(_));
        let matrix = |o: &Obj| match o {
            Obj::Expr(e) => e.is_Matrix(),
            Obj::Entry(_) => not_ported("a distribution of an object without a model"),
            _ => false,
        };
        let any = |o: &Obj| list(o) || matrix(o);
        match cls {
            C::NormalDistribution if list(a) || matrix(a) && list(b) || matrix(b) => {
                not_ported("joint_rv_types: MultivariateNormal")
            }
            C::LaplaceDistribution if any(a) && any(b) => {
                not_ported("joint_rv_types: MultivariateLaplace")
            }
            _ => {}
        }
    }
    Ok(expr(make(space, &name, *cls, &values)))
}

/// `ContinuousRV(symbol, density, set, **kwargs)` and `DiscreteRV`.
pub(crate) fn handmade_rv(space: C, cls: C, default_set: Expr, mut args: Args) -> Expr {
    let check = args.take("check").is_some_and(|c| c.truthy());
    // (rv takes any other keyword and ignores it)
    args.kw
        .retain(|(k, _)| matches!(k.as_str(), "symbol" | "density" | "set"));
    let [symbol_, density, set] = args.bind(["symbol", "density", "set"], 2);
    let symbol_ = basic(symbol_, "a random variable");
    let set = set.map_or(default_set, |s| basic(Some(s), "the set"));
    if !set.is_a(Tag::Set) {
        raise(ErrorKind::AttributeError, "no attribute 'as_relational'");
    }
    let inside = sets::as_relational(&set, std::slice::from_ref(&symbol_));
    let pdf = piecewise(vec![
        (V(density.expect("required")), v(inside)),
        (v(0), v(true)),
    ]);
    let pdf = lambda::lambda(&symbol_, &pdf.expr());
    let Some(name) = symbol_.name() else {
        raise(ErrorKind::AttributeError, "no attribute 'name'")
    };
    let args = vec![pdf, set];
    let dist = if check {
        checked(cls, args)
    } else {
        crate::construct::raw(cls, args)
    };
    rv::single_rv(space, &symbol(name), &dist)
}

/// The class called, and its object of these arguments, for a class of
/// `module`.
pub(crate) fn new_object(module: &str, target: &str, mut args: Args) -> Result<Obj, Args> {
    if target.rsplit_once('.').map(|t| t.0) != Some(module) {
        return Err(args);
    }
    let Some(cls) = testing::class_by_path(target) else {
        return Err(args);
    };
    let names: &[&str] = match cls {
        C::ContinuousDistributionHandmade | C::DiscreteDistributionHandmade => &["pdf", "set"],
        C::FrechetDistribution => &["a", "s", "m"],
        C::SingleContinuousDomain | C::SingleDiscreteDomain => &["symbol", "set"],
        C::ConditionalContinuousDomain | C::ConditionalDiscreteDomain => {
            &["fulldomain", "condition"]
        }
        C::SingleContinuousPSpace | C::SingleDiscretePSpace | C::CompoundPSpace => {
            &["s", "distribution"]
        }
        C::CompoundDistribution => &["dist"],
        _ => &[],
    };
    // keywords that follow the positional arguments
    while !args.kw.is_empty() {
        match names.get(args.pos.len()).and_then(|n| args.take(n)) {
            Some(o) => args.pos.push(o),
            None => {
                args.no_more_keywords();
            }
        }
    }
    let space = matches!(
        cls,
        C::SingleContinuousPSpace | C::SingleDiscretePSpace | C::CompoundPSpace
    );
    let mut items: Vec<Expr> = Vec::with_capacity(args.pos.len());
    for (i, o) in args.pos.iter().enumerate() {
        items.push(match o {
            Obj::Str(_) if space && i == 0 => name_symbol(o),
            o => sympify_expr(o),
        });
    }
    match rv::new(cls, &items) {
        Some(e) => Ok(expr(e)),
        None => not_ported(format!("{}(*args)", type_name(&Obj::str(target)))),
    }
}

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.stats.crv_types.") {
        const SPACE: C = C::SingleContinuousPSpace;
        match name {
            "ContinuousRV" => {
                let cls = C::ContinuousDistributionHandmade;
                return Ok(expr(handmade_rv(SPACE, cls, sets::whole_interval(), args)));
            }
            "Erlang" => {
                let (name, values) = bind(args, &["k", "l"], &[]);
                let [k, l] = values.try_into().expect("two parameters");
                let args = [k, (one() / V(l)).0];
                return Ok(expr(make(SPACE, &name, C::GammaDistribution, &args)));
            }
            _ => {}
        }
        let args = construct(CONSTRUCTORS, SPACE, name, args);
        return args.or_else(|args| new_object("sympy.stats.crv_types", target, args));
    }
    new_object("sympy.stats.crv", target, args)
}

/// The keyword arguments a method passes on.
pub(crate) fn kwargs(args: &mut Args) -> Kwargs {
    let mut kw = Kwargs::default();
    for (k, o) in std::mem::take(&mut args.kw) {
        let value = match o {
            Obj::Bool(b) => HintValue::Bool(b),
            Obj::Int(i) => HintValue::Int(i),
            Obj::Expr(e) => HintValue::Expr(e),
            Obj::None => HintValue::None,
            o => not_ported(format!("the keyword {k}={o:?}")),
        };
        kw.set(&k, value);
    }
    kw
}

/// `isinstance(e, (SingleContinuousDistribution,
/// SingleDiscreteDistribution))`.
fn single_distribution(obj: &Obj) -> Option<&Expr> {
    let e = obj.as_expr()?;
    super::distribution::head(e.cls()).is_some().then_some(e)
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(d) = single_distribution(obj) else {
        return Err(args);
    };
    let transform = match name.trim_start_matches("compute_") {
        "cdf" => Some(Transform::Cdf),
        "characteristic_function" => Some(Transform::CharacteristicFunction),
        "moment_generating_function" => Some(Transform::MomentGeneratingFunction),
        "quantile" => Some(Transform::Quantile),
        _ => None,
    };
    if let Some(which) = transform {
        if name.starts_with("compute_") {
            let [] = args.pos.as_slice() else {
                type_error(format!("{name}() takes 1 positional argument"))
            };
            return Ok(expr(crv::compute_transform_of(d, which, &kwargs(&mut args))));
        }
        let parameter = match which {
            Transform::Cdf | Transform::Quantile => "x",
            _ => "t",
        };
        let x = args.pos.pop().or_else(|| args.take(parameter));
        let (Some(x), []) = (x, args.pos.as_slice()) else {
            type_error(format!("{name}() takes 2 positional arguments"))
        };
        return Ok(crv::dist_transform(d, which, &V(x), &kwargs(&mut args)).0);
    }
    let closed = match name {
        "_cdf" => Some(Transform::Cdf),
        "_characteristic_function" => Some(Transform::CharacteristicFunction),
        "_moment_generating_function" => Some(Transform::MomentGeneratingFunction),
        "_quantile" => Some(Transform::Quantile),
        _ => None,
    };
    if let Some(which) = closed {
        args.no_more_keywords();
        let [x] = args.pos.as_slice() else {
            type_error(format!("{name}() takes 2 positional arguments"))
        };
        return Ok(crv::closed_transform(d, which, &V(x.clone())).map_or(Obj::None, |r| r.0));
    }
    Ok(match name {
        "pdf" => pdf(d, args),
        "expectation" => {
            let evaluate = args.take("evaluate");
            let kw_expr = args.take("expr");
            let kw_var = args.take("var");
            let kw = kwargs(&mut args);
            args.pos.extend(kw_expr);
            args.pos.extend(kw_var);
            let [e, var, by_position] = args.bind(["expr", "var", "evaluate"], 2);
            let e = sympify_strict(&e.expect("required"));
            let var = basic(var, "the variable of an expectation");
            let evaluate = flag(given(evaluate.or(by_position)), true);
            expr(if d.is_instance("sympy.stats.drv.DiscreteDistribution") {
                super::drv::expectation(d, &e, &var, evaluate, &kw)
            } else {
                crv::expectation(d, &e, &var, evaluate, &kw)
            })
        }
        "check" => {
            let args: Vec<V> = args.pos.into_iter().map(V).collect();
            head_of(d).check(&args);
            Obj::None
        }
        _ => return Err(args),
    })
}

/// `d.pdf(x)`, which is also `d(x)`.
fn pdf(d: &Expr, args: Args) -> Obj {
    if matches!(
        d.cls(),
        C::ContinuousDistributionHandmade | C::DiscreteDistributionHandmade
    ) {
        // the first argument, whatever it is
        return crate::parsing::eval::call(&expr(d.arg(0).clone()), args.pos, args.kw);
    }
    args.no_more_keywords();
    let [x] = args.pos.as_slice() else {
        type_error("pdf() takes 2 positional arguments")
    };
    head_of(d).pdf(d, &V(x.clone())).0
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let d = single_distribution(obj)?;
    match name {
        "set" => Some(head_of(d).set(d).0),
        _ => rv::named_arg(d, name).map(expr),
    }
}

fn call_object(obj: &Obj, args: Args) -> Result<Obj, Args> {
    match single_distribution(obj) {
        Some(d) => Ok(pdf(d, args)),
        None => Err(args),
    }
}
