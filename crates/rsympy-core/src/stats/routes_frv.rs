//! What the evaluator sees of `stats::frv` and `stats::frv_types` (see
//! `parsing::areas`).

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::parsing::areas::Area;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, contains, py_eq, sympify_expr, sympify_strict, type_error};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{expr, exprs, flag, sympified};

use super::routes::{FINITE_DENSITY, answer, dict_obj, item, symbol_arg, sympify_dict};
use super::rv::{self, Answer};
use super::{frv, frv_types};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute: |obj, name| match finite_density(obj) {
        Some(Obj::Dict(d)) if name == "dict" => {
            Some(Obj::Dict(Rc::new(RefCell::new(d.borrow().clone()))))
        }
        Some(d) if ["items", "keys", "values", "get"].contains(&name) => {
            Some(Obj::Method(Rc::new((d, name.to_string()))))
        }
        Some(_) => None,
        None => attribute(obj.as_expr()?, name),
    },
    eq: |a, b| {
        let (x, y) = (finite_density(a), finite_density(b));
        if x.is_none() && y.is_none() {
            return None;
        }
        let (x, y) = (
            x.unwrap_or_else(|| a.clone()),
            y.unwrap_or_else(|| b.clone()),
        );
        Some(py_eq(&x, &y))
    },
    call_object: |obj, mut args| {
        let Some(d) = finite_density(obj) else {
            return Err(args);
        };
        let [x] = args.bind(["item"], 1);
        let x = expr(sympified(x));
        Ok(if contains(&d, &x) {
            dispatch::subscript(&d, &x)
        } else {
            Obj::Int(0.into())
        })
    },
    subscript: |obj, index| {
        if let Some(d) = finite_density(obj) {
            return Some(dispatch::subscript(&d, index));
        }
        let d = distribution(obj)?;
        Some(dispatch::subscript(&dict(d), index))
    },
    contains: |obj, x| {
        if let Some(d) = finite_density(obj) {
            return Some(contains(&d, x));
        }
        let e = obj.as_expr()?;
        if e.is_cls(C::FiniteDomain) {
            // other in self.elements
            return Some(crate::sets::is_in(&sympify_strict(x), e.arg(0)));
        }
        if e.is_instance("sympy.stats.frv.FiniteDomain") {
            return Some(rv::domain_contains(e, &item(x)));
        }
        // other in self.set
        Some(match set(distribution(obj)?) {
            Obj::Set(v) => v.iter().any(|i| crate::parsing::eval::py_eq(i, x)),
            s => crate::sets::is_in(&sympify_expr(x), s.as_expr().expect("a Set")),
        })
    },
    iterate: |obj| {
        if let Some(d) = finite_density(obj) {
            return Some(dispatch::iterate(&d));
        }
        let e = obj.as_expr()?;
        if e.is_cls(C::FiniteDomain) {
            return Some(exprs(crate::sets::iter::list(e.arg(0))));
        }
        if e.is_instance("sympy.stats.frv.FiniteDomain") {
            // the frozensets of pairs (symbol, value)
            let pair = |(k, v): &(Expr, Expr)| Obj::tuple(vec![expr(k.clone()), expr(v.clone())]);
            let elem = |e: &frv::Elem| Obj::FrozenSet(Rc::new(e.iter().map(pair).collect()));
            return Some(frv::iter_domain(e).iter().map(elem).collect());
        }
        distribution(obj).map(|d| dispatch::iterate(&dict(d)))
    },
    ..Area::NONE
};

/// The dict that a `FiniteDensity` is.
fn finite_density(obj: &Obj) -> Option<Obj> {
    match obj {
        Obj::Inst(i) if i.is(FINITE_DENSITY) => Some(i.base()),
        _ => None,
    }
}

/// A SingleFiniteDistribution.
fn distribution(obj: &Obj) -> Option<&Expr> {
    obj.as_expr()
        .filter(|e| e.is_instance("sympy.stats.frv.SingleFiniteDistribution"))
}

/// `dist.dict`.
fn dict(d: &Expr) -> Obj {
    match frv_types::dict(d) {
        Answer::Dict(v) => dict_obj(&v, int_keys(d)),
        a => answer(a),
    }
}

/// `dist.set`: a Python set, or a Set of a symbolic distribution.
fn set(e: &Expr) -> Obj {
    if frv_types::is_symbolic(e) && !e.is_cls(C::RobustSolitonDistribution) {
        expr(frv_types::set(e))
    } else {
        let v = frv_types::set_items(e);
        Obj::Set(std::rc::Rc::new(if frv_types::python_int_keys(e) {
            v.iter()
                .map(|k| Obj::Int(k.as_int().expect("an int").clone()))
                .collect()
        } else {
            exprs(v)
        }))
    }
}

pub(super) fn int_keys(d: &Expr) -> bool {
    // (IdealSolitonDistribution.dict has int keys, but its set has Integers)
    frv_types::python_int_keys(d) || d.is_cls(C::IdealSolitonDistribution)
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.stats.frv_types.") else {
        return Err(args);
    };
    let half = || expr(s::half());
    let int = |i: i64| Obj::Int(i.into());
    let make = |name: Option<Obj>, cls: C, v: Vec<Option<Obj>>| {
        let v = v.into_iter().map(sympified).collect();
        let name = name.expect("required");
        expr(frv_types::rv(|| symbol_arg(&name), cls, v, true))
    };
    Ok(match name {
        "FiniteRV" => {
            let check = flag(args.take("check"), false);
            let [name, density] = args.bind(["name", "density"], 2);
            let name = name.expect("required");
            let density = sympify_dict(&density.expect("required"));
            expr(frv_types::rv(
                || symbol_arg(&name),
                C::FiniteDistributionHandmade,
                vec![density],
                check,
            ))
        }
        "DiscreteUniform" => {
            let [name, items] = args.bind(["name", "items"], 2);
            let items = dispatch::iterate(&items.expect("required"));
            make(
                name,
                C::DiscreteUniformDistribution,
                items.into_iter().map(Some).collect(),
            )
        }
        "Die" => {
            let [name, sides] = args.bind(["name", "sides"], 1);
            let sides = sides.or_else(|| Some(int(6)));
            make(name, C::DieDistribution, vec![sides])
        }
        "Bernoulli" => {
            let [name, p, succ, fail] = args.bind(["name", "p", "succ", "fail"], 2);
            let (succ, fail) = (succ.or(Some(int(1))), fail.or(Some(int(0))));
            make(name, C::BernoulliDistribution, vec![p, succ, fail])
        }
        "Coin" => {
            let [name, p] = args.bind(["name", "p"], 1);
            let side = |s: &str| Some(Obj::str(s));
            make(
                name,
                C::BernoulliDistribution,
                vec![p.or_else(|| Some(half())), side("H"), side("T")],
            )
        }
        "Binomial" => {
            let [name, n, p, succ, fail] = args.bind(["name", "n", "p", "succ", "fail"], 3);
            let (succ, fail) = (succ.or(Some(int(1))), fail.or(Some(int(0))));
            make(name, C::BinomialDistribution, vec![n, p, succ, fail])
        }
        "BetaBinomial" => {
            let [name, n, alpha, beta] = args.bind(["name", "n", "alpha", "beta"], 4);
            make(name, C::BetaBinomialDistribution, vec![n, alpha, beta])
        }
        "Hypergeometric" => {
            let [name, big_n, m, n] = args.bind(["name", "N", "m", "n"], 4);
            make(name, C::HypergeometricDistribution, vec![big_n, m, n])
        }
        "Rademacher" => {
            let [name] = args.bind(["name"], 1);
            make(name, C::RademacherDistribution, vec![])
        }
        "IdealSoliton" => {
            let [name, k] = args.bind(["name", "k"], 2);
            make(name, C::IdealSolitonDistribution, vec![k])
        }
        "RobustSoliton" => {
            let [name, k, delta, c] = args.bind(["name", "k", "delta", "c"], 4);
            make(name, C::RobustSolitonDistribution, vec![k, delta, c])
        }
        _ => return Err(args),
    })
}

/// The argument of `pmf`, which does not sympify it.
fn pmf_arg(d: &Expr, x: &Obj) -> Expr {
    match x {
        Obj::Expr(_) | Obj::Int(_) | Obj::Float(_) => sympify_expr(x),
        Obj::UndefFunction(_) | Obj::Matrix(_)
            if matches!(
                d.cls(),
                C::DieDistribution
                    | C::BinomialDistribution
                    | C::IdealSolitonDistribution
                    | C::RobustSolitonDistribution
            ) =>
        {
            raise(
                ErrorKind::ValueError,
                "'x' expected as an argument of type 'number', 'Symbol', or 'RandomSymbol'",
            )
        }
        _ => not_ported("pmf of another Python object"),
    }
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(d) = finite_density(obj) {
        return Ok(dispatch::method(&d, name, args.pos, args.kw));
    }
    let Some(d) = distribution(obj) else {
        if let Some(e) = obj.as_expr()
            && e.is_cls(C::SingleFinitePSpace)
            && name == "pmf"
        {
            let [x] = args.bind(["expr"], 1);
            let x = pmf_arg(e.arg(1), &x.expect("required"));
            return Ok(expr(frv_types::pmf(e.arg(1), &x)));
        }
        return Err(args);
    };
    Ok(match name {
        "pmf" => {
            let [x] = args.bind(["x"], 1);
            expr(frv_types::pmf(d, &pmf_arg(d, &x.expect("required"))))
        }
        "check" => {
            // a staticmethod, of its arguments
            args.no_more_keywords();
            let v: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            if !v.is_empty() && v.len() != d.args().len() {
                type_error("check() takes another number of arguments");
            }
            frv_types::check(&crate::construct::raw(d.cls(), v));
            Obj::None
        }
        "items" | "values" => {
            let d = crate::parsing::dispatch::attribute(&expr(d.clone()), "dict");
            match &d {
                Obj::Dict(d) => crate::parsing::core::views::of_pairs(name, d.borrow().iter()),
                // (the Dict of a handmade distribution)
                d => dispatch::method(d, name, vec![], vec![]),
            }
        }
        _ => return Err(args),
    })
}

fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if e.is_instance("sympy.stats.frv.FiniteDomain") {
        return Some(match name {
            "elements" => expr(frv::elements(e)),
            "dict" => expr(frv::domain_dict(e)),
            _ => return None,
        });
    }
    if !e.is_instance("sympy.stats.frv.SingleFiniteDistribution") {
        return None;
    }
    Some(match name {
        "dict" => dict(e),
        "set" => set(e),
        "is_symbolic" => Obj::Bool(frv_types::is_symbolic(e)),
        "low" | "high" if e.info().own.binary_search(&name).is_ok() => expr(if name == "low" {
            frv_types::low(e)
        } else {
            frv_types::high(e)
        }),
        "p" if e.is_cls(C::DiscreteUniformDistribution) => expr(frv_types::p(e)),
        "pmf" if e.is_cls(C::RademacherDistribution) => expr(frv_types::rademacher_pmf()),
        "R" if e.is_cls(C::RobustSolitonDistribution) => expr(frv_types::robust_r(e)),
        "Z" if e.is_cls(C::RobustSolitonDistribution) => expr(frv_types::robust_z(e)),
        "low" | "high" => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", e.class_name()),
        ),
        _ => return None,
    })
}
