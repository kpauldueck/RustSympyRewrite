//! The names, methods and operators of `sympy.stats` (see
//! `parsing::areas`): what is common to all kinds of random variables, then
//! the hooks of each `routes_<module>.rs`.

use rsympy_num::Int;

use crate::ctx::with_py_random;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::HintValue;
use crate::generated::ClassId as C;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify, sympify_expr, sympify_strict, type_error, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr, exprs, flag, fuzzy, given};
use crate::symbol::symbol;
use crate::testing::class_by_path;
use crate::{containers, sets};

use super::rv::{self, Answer, Given, Kwargs};
use super::rv_interface as ri;
use super::{
    crv, frv, routes_compound, routes_crv, routes_drv, routes_frv, routes_joint, routes_matrix,
    routes_stochastic, routes_symbolic, symbolic_probability,
};

/// `frv.FiniteDensity`, a dict that can be called.
pub(crate) const FINITE_DENSITY: &str = "sympy.stats.frv.FiniteDensity";

/// The hooks of the modules, asked before the common ones below.
static MODULES: [&Area; 8] = [
    &routes_frv::AREA,
    &routes_crv::AREA,
    &routes_drv::AREA,
    &routes_compound::AREA,
    &routes_joint::AREA,
    &routes_matrix::AREA,
    &routes_stochastic::AREA,
    &routes_symbolic::AREA,
];

pub(crate) static AREA: Area = Area {
    call: |target, args| {
        if !target.starts_with("sympy.stats.") {
            return Err(args);
        }
        chain(
            args,
            |m, args| (m.call)(target, args),
            |args| call(target, args),
        )
    },
    method: |obj, name, args| {
        chain(
            args,
            |m, args| (m.method)(obj, name, args),
            |args| method(obj, name, args),
        )
    },
    attribute: |obj, name| {
        first(|m| (m.attribute)(obj, name)).or_else(|| {
            let e = obj.as_expr()?;
            attribute(e, name).or_else(|| {
                // a bound method of a class of the package
                (e.info().area && METHODS.contains(&name) && e.info().own().has(name))
                    .then(|| Obj::Method(std::rc::Rc::new((obj.clone(), name.to_string()))))
            })
        })
    },
    binop: |op: Kind, a, b| first(|m| (m.binop)(op, a, b)),
    unary: |op: Kind, a| first(|m| (m.unary)(op, a)),
    eq: |a, b| first(|m| (m.eq)(a, b)),
    subscript: |a, b| first(|m| (m.subscript)(a, b)),
    contains: |a, b| first(|m| (m.contains)(a, b)).or_else(|| contains(a.as_expr()?, b)),
    iterate: |a| {
        first(|m| (m.iterate)(a)).or_else(|| {
            // RandomDomain has no __iter__
            let abstract_ = a.as_expr().is_some_and(is_abstract_domain);
            abstract_.then(|| type_error(format!("'{}' object is not iterable", type_name(a))))
        })
    },
    call_object: |obj, args| {
        chain(
            args,
            |m, args| (m.call_object)(obj, args),
            |args| call_object(obj, args),
        )
    },
    ..Area::NONE
};

const PROCESS: &str = "sympy.stats.stochastic_process_types.StochasticProcess";

/// The methods of the classes of `sympy.stats`.
const METHODS: [&str; 41] = [
    "absorbing_probabilities",
    "as_boolean",
    "canonical_form",
    "check",
    "communication_classes",
    "component_domain",
    "compute_cdf",
    "compute_characteristic_function",
    "compute_density",
    "compute_expectation",
    "compute_moment_generating_function",
    "compute_quantile",
    "conditional_space",
    "decompose",
    "density",
    "distribution",
    "doit",
    "evaluate_integral",
    "evaluate_sum",
    "expand",
    "expectation",
    "fixed_row_vector",
    "fundamental_matrix",
    "is_absorbing_chain",
    "is_absorbing_state",
    "is_ergodic",
    "is_regular",
    "joint_distribution",
    "limiting_distribution",
    "marginal_distribution",
    "marginalise_out",
    "pdf",
    "pmf",
    "probability",
    "sample",
    "simple_rv",
    "sorted_cdf",
    "split",
    "stationary_distribution",
    "transition_probabilities",
    "where",
];

fn first<T>(f: impl Fn(&Area) -> Option<T>) -> Option<T> {
    MODULES.iter().find_map(|m| f(m))
}

fn chain(
    args: Args,
    f: impl Fn(&Area, Args) -> Result<Obj, Args>,
    last: impl Fn(Args) -> Result<Obj, Args>,
) -> Result<Obj, Args> {
    let mut args = args;
    for m in MODULES {
        match f(m, args) {
            Ok(v) => return Ok(v),
            Err(a) => args = a,
        }
    }
    last(args)
}

// ---------------------------------------------------------------------------
// arguments and answers

/// `_symbol_converter(sym)`.
pub(crate) fn symbol_arg(o: &Obj) -> Expr {
    match o {
        Obj::Str(s) => symbol(s),
        Obj::Expr(e) => rv::symbol_converter(e),
        _ => raise(
            ErrorKind::TypeError,
            format!("{} is neither a Symbol nor a string", type_name(o)),
        ),
    }
}

/// The keyword arguments left over, as `**kwargs`.
pub(crate) fn kwargs(args: &mut Args) -> Kwargs {
    let mut out = Kwargs::default();
    for (k, v) in std::mem::take(&mut args.kw) {
        let v = match v {
            Obj::Bool(b) => HintValue::Bool(b),
            Obj::Int(i) => HintValue::Int(i),
            Obj::Expr(e) => HintValue::Expr(e),
            Obj::None => HintValue::None,
            _ => not_ported(format!("{} with this {k}", args.name)),
        };
        out.set(&k, v);
    }
    out
}

/// Binds the parameters `names` and leaves the other keywords as `**kwargs`.
pub(crate) fn bind_kwargs<const K: usize>(
    args: &mut Args,
    names: [&str; K],
    required: usize,
) -> ([Option<Obj>; K], Kwargs) {
    let extra: Vec<_> = args
        .kw
        .extract_if(.., |(k, _)| !names.contains(&k.as_str()))
        .collect();
    let bound = args.bind(names, required);
    args.kw = extra;
    let kw = kwargs(args);
    (bound, kw)
}

/// An optional condition.
pub(crate) fn condition(o: Option<Obj>) -> Option<Expr> {
    given(o).map(|o| sympify_strict(&o))
}

/// What `density`, `cdf` and `quantile` answered.
pub(crate) fn answer(a: Answer) -> Obj {
    match a {
        Answer::Expr(e) => expr(e),
        Answer::Dict(d) => dict_obj(&d, false),
        Answer::FiniteDensity(d) => {
            Obj::Inst(Instance::new(FINITE_DENSITY, dict_obj(&d, false), vec![]))
        }
    }
}

/// A Python dict; with ints as its keys if `ints`.
pub(crate) fn dict_obj(d: &crate::py::PyDict<Expr, Expr>, ints: bool) -> Obj {
    let key = |k: &Expr| match k.as_int() {
        Some(i) if ints => Obj::Int(i.clone()),
        _ => expr(k.clone()),
    };
    Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(
        d.iter().map(|(k, v)| (key(k), expr(v.clone()))).collect(),
    )))
}

/// A moment of `x` given `cond`: Python's `sum` of nothing is the int 0.
fn moment_answer(e: Expr, x: &Expr, cond: Option<&Expr>, kw: &Kwargs) -> Obj {
    if e.is_cls(C::Zero)
        && cond.is_some()
        && !x.has_cls(C::RandomIndexedSymbol)
        && let Given::Expr(x) = rv::given(x, cond, kw)
        && rv::is_random(&x)
        && rv::is_finite(&rv::pspace(&x)) == Some(true)
        && frv::is_empty(&rv::pspace(&x))
    {
        return Obj::Int(0.into());
    }
    expr(e)
}

/// `sample(...)` and its like without the package that they ask for, which
/// is the first thing that they see to.
fn sampled(args: Args, name: &str) -> Obj {
    if crate::parsing::numpy::on() {
        let f = crate::parsing::pyrun::library::python_object(&format!("sympy.stats.rv.{name}"));
        return dispatch::call(&f.expect("it is copied"), args.pos, args.kw);
    }
    match args.kw.iter().find(|(k, _)| k == "library") {
        None if args.pos.len() <= 2 => {
            raise(ErrorKind::ValueError, "Failed to import scipy");
        }
        Some((_, Obj::Str(s))) if &**s == "scipy" => {
            raise(ErrorKind::ValueError, "Failed to import scipy");
        }
        _ => not_ported(format!("sampling: {name}")),
    }
}

/// A method that is copied from SymPy's source.
fn embedded_method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let Some((f, _)) = crate::parsing::members::embedded(obj, name) else {
        return Err(args);
    };
    let pos = [vec![obj.clone()], args.pos].concat();
    Ok(dispatch::call(&f, pos, args.kw))
}

/// `sampling_E`, `sampling_P` or `sampling_density` of `pos`, with these
/// keywords.
pub(super) fn sampling(
    name: &str,
    pos: Vec<Obj>,
    numsamples: Obj,
    kw: &[(String, HintValue)],
) -> Obj {
    let kw = kw.iter().map(|(k, v)| (k.clone(), v.to_obj()));
    let kw = [("numsamples".to_string(), numsamples)]
        .into_iter()
        .chain(kw);
    sampled(Args::new(pos, kw.collect()), name)
}

// ---------------------------------------------------------------------------
// functions

/// The class of `sympy.stats` whose `module.qualname` is `target`.
fn stats_class(target: &str) -> Option<C> {
    class_by_path(target).filter(|_| target.starts_with("sympy.stats."))
}

/// `cls.check(*args)` and the functions `rv` and `multivariate_rv`, for any
/// class of a distribution.
fn general(target: &str, mut args: Args) -> Result<Obj, Args> {
    use crate::parsing::routes::sympified;
    if target == "sympy.stats.rv.Distribution" && args.pos.is_empty() && args.kw.is_empty() {
        return Ok(expr(crate::construct::raw(C::Distribution, vec![])));
    }
    // (these do not look at their arguments)
    if matches!(
        target,
        "sympy.stats.crv.SingleContinuousDistribution.check"
            | "sympy.stats.drv.SingleDiscreteDistribution.check"
            | "sympy.stats.frv.SingleFiniteDistribution.check"
    ) {
        args.no_more_keywords();
        return Ok(Obj::None);
    }
    if let Some(cls) = target.strip_suffix(".check").and_then(stats_class) {
        args.no_more_keywords();
        if cls != C::MatrixDistribution {
            let given = args.pos.into_iter().map(|a| sympified(Some(a)));
            let d = crate::construct::raw(cls, given.collect());
            rv::distribution_ops(&d).check(&d);
        }
        return Ok(Obj::None);
    }
    let class = |o: &Obj| match o {
        Obj::Entry(e) => crate::parsing::eval::basic_class(e),
        _ => None,
    };
    let finite = target == "sympy.stats.frv_types.rv";
    let space = match target {
        "sympy.stats.crv_types.rv" => C::SingleContinuousPSpace,
        "sympy.stats.drv_types.rv" => C::SingleDiscretePSpace,
        "sympy.stats.frv_types.rv" => C::SingleFinitePSpace,
        "sympy.stats.matrix_distributions.rv" => {
            let [sym, cls, given] = args.bind(["symbol", "cls", "args"], 3);
            let sym = super::stochastic::symbol_converter(&sym.expect("required"));
            let Some(cls) = class(&cls.expect("required")) else {
                not_ported("rv() of this class");
            };
            let given = dispatch::iterate(&given.expect("required"));
            return Ok(expr(super::matrix::matrix_rv(cls, &sym, &given)));
        }
        "sympy.stats.joint_rv_types.multivariate_rv" => {
            args.no_more_keywords();
            let [cls, sym, given @ ..] = args.pos.as_slice() else {
                return Err(args);
            };
            let Some(cls) = class(cls) else {
                return Err(args);
            };
            let sym = super::stochastic::symbol_converter(sym);
            return Ok(expr(super::joint::multivariate_rv(cls, &sym, given)));
        }
        _ => return Err(args),
    };
    let check = args.take("check").is_none_or(|c| c.truthy());
    if args.pos.len() < 2 || !args.kw.is_empty() {
        return Err(args);
    }
    let Some(cls) = class(&args.pos[1]) else {
        return Err(args);
    };
    // (that of crv_types takes the arguments as one)
    let given = match target {
        "sympy.stats.crv_types.rv" => dispatch::iterate(&args.pos[2]),
        _ => args.pos[2..].to_vec(),
    };
    let given: Vec<Expr> = given.into_iter().map(|a| sympified(Some(a))).collect();
    let symbol = super::stochastic::symbol_converter(&args.pos[0]);
    Ok(expr(if finite {
        super::frv_types::rv(|| symbol, cls, given, check)
    } else {
        let dist = match check {
            true => super::distribution::checked(cls, given),
            false => crate::construct::raw(cls, given),
        };
        rv::single_rv(space, &symbol, &dist)
    }))
}

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let mut args = match general(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    use crate::parsing::routes::sympified;
    let module = |m: &str| target.strip_prefix(m);
    let inequalities =
        module("sympy.stats.crv.").filter(|n| *n == "reduce_rational_inequalities_wrap");
    if let Some(name) = module("sympy.stats.rv.").or(inequalities) {
        return Ok(match name {
            "is_random" => {
                let [x] = args.bind(["x"], 1);
                Obj::Bool(match x.expect("required") {
                    Obj::Expr(e) => rv::is_random(&e),
                    Obj::Matrix(m) => m.borrow().flat().iter().any(rv::is_random),
                    _ => false,
                })
            }
            "random_symbols" => {
                let [e] = args.bind(["expr"], 1);
                Obj::list(match e.expect("required") {
                    Obj::Expr(e) => {
                        let rvs = rv::random_symbols(&e);
                        rv::check_order(&rvs);
                        exprs(rvs)
                    }
                    Obj::Int(_) | Obj::Bool(_) | Obj::Str(_) | Obj::None | Obj::Float(_) => vec![],
                    o => not_ported(format!("random_symbols of a {}", type_name(&o))),
                })
            }
            "pspace" => {
                let [e] = args.bind(["expr"], 1);
                let e = sympified(e);
                rv::check_order(&rv::random_symbols(&e));
                expr(rv::pspace(&e))
            }
            "reduce_rational_inequalities_wrap" => {
                let [c, x] = args.bind(["condition", "var"], 2).map(sympified);
                let c_or_and = c.is_Relational() || c.is_cls(C::Or) || c.is_cls(C::And);
                match c_or_and {
                    true => expr(super::crv::reduce_rational_inequalities_wrap(&c, &x)),
                    false if c.is_a(crate::generated::Tag::Basic) => Obj::None,
                    false => not_ported("a condition that is no SymPy object"),
                }
            }
            "sumsets" => {
                let [v] = args.bind(["sets"], 1);
                let sets = dispatch::iterate(&v.expect("required"));
                let items = sets.iter().flat_map(dispatch::iterate).collect();
                match crate::parsing::eval::new_set(items) {
                    Obj::Set(v) => Obj::FrozenSet(v.copy()),
                    o => o,
                }
            }
            "rv_subs" => {
                let [e, symbols] = args.bind(["expr", "symbols"], 1);
                if let (Some(e @ (Obj::Str(_) | Obj::Int(_) | Obj::Float(_))), None) =
                    (&e, &symbols)
                {
                    return Ok(e.clone());
                }
                if given(symbols).is_some() {
                    not_ported("rv_subs with symbols");
                }
                expr(rv::rv_subs(&sympified(e), None))
            }
            "_value_check" => {
                let [c, message] = args.bind(["condition", "message"], 2);
                let _ = message;
                let one = |o: &Obj| match o {
                    Obj::Bool(b) => Some(*b),
                    Obj::Expr(e) => rv::fuzzy(e),
                    Obj::None => None,
                    o => not_ported(format!("_value_check of a {}", type_name(o))),
                };
                let items: Vec<Option<bool>> = match c.expect("required") {
                    Obj::Tuple(v) => v.iter().map(one).collect(),
                    Obj::List(v) => v.borrow().iter().map(one).collect(),
                    o @ Obj::Iter(_) => {
                        let items = crate::parsing::dispatch::iterate(&o);
                        items.iter().map(one).collect()
                    }
                    o => vec![one(&o)],
                };
                Obj::Bool(rv::value_check(&items, "a condition is False"))
            }
            "_symbol_converter" => {
                let [sym] = args.bind(["sym"], 1);
                expr(symbol_arg(&sym.expect("required")))
            }
            "rs_swap" => {
                let [a, b] = args.bind(["a", "b"], 2).map(|o| {
                    crate::parsing::dispatch::iterate(&o.expect("required"))
                        .iter()
                        .map(sympify_expr)
                        .collect::<Vec<_>>()
                });
                dict_obj(&rv::rs_swap(&a, &b), false)
            }
            "given" => {
                let ([e, c], kw) = bind_kwargs(&mut args, ["expr", "condition"], 1);
                let e = e.expect("required");
                let Some(c) = condition(c) else {
                    return Ok(e);
                };
                if !rv::is_random(&c) {
                    return Ok(e);
                }
                match rv::given(&sympify_expr(&e), Some(&c), &kw) {
                    Given::Bool(b) => Obj::Bool(b),
                    Given::Expr(e) => expr(e),
                }
            }
            "expectation" => {
                let ([e, c, numsamples, evaluate], mut kw) = bind_kwargs(
                    &mut args,
                    ["expr", "condition", "numsamples", "evaluate"],
                    1,
                );
                let e = e.expect("required");
                let Obj::Expr(x) = &e else {
                    if matches!(e, Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::Str(_)) {
                        return Ok(e);
                    }
                    not_ported(format!("expectation of a {}", type_name(&e)));
                };
                if !rv::is_random(x) {
                    return Ok(e);
                }
                let c = condition(c);
                if let Some(n) = numsamples.filter(Obj::truthy) {
                    let n = HintValue::from_obj(&n);
                    kw.set("numsamples", n.unwrap_or_else(|| not_ported("numsamples")));
                }
                let v = rv::expectation(x, c.as_ref(), flag(evaluate, true), &kw);
                moment_answer(v, x, c.as_ref(), &kw)
            }
            "probability" => {
                let ([cond, c, numsamples, evaluate], mut kw) = bind_kwargs(
                    &mut args,
                    ["condition", "given_condition", "numsamples", "evaluate"],
                    1,
                );
                if let Some(n) = numsamples.filter(Obj::truthy) {
                    let n = HintValue::from_obj(&n);
                    kw.set("numsamples", n.unwrap_or_else(|| not_ported("numsamples")));
                }
                let cond = sympify_strict(&cond.expect("required"));
                let c = condition(c);
                expr(rv::probability(
                    &cond,
                    c.as_ref(),
                    flag(evaluate, true),
                    &kw,
                ))
            }
            "density" => {
                let ([e, c, evaluate, numsamples], kw) = bind_kwargs(
                    &mut args,
                    ["expr", "condition", "evaluate", "numsamples"],
                    1,
                );
                if let Some(n) = numsamples.filter(Obj::truthy) {
                    let pos = vec![e.expect("required"), c.unwrap_or(Obj::None)];
                    return Ok(sampling("sampling_density", pos, n, &kw.0));
                }
                let e = sympify_strict(&e.expect("required"));
                let c = condition(c);
                density_answer(&e, rv::density(&e, c.as_ref(), flag(evaluate, true), &kw))
            }
            "cdf" => {
                let ([e, c, evaluate], kw) =
                    bind_kwargs(&mut args, ["expr", "condition", "evaluate"], 1);
                let c = condition(c);
                answer(rv::cdf(
                    &sympified(e),
                    c.as_ref(),
                    flag(evaluate, true),
                    &kw,
                ))
            }
            "characteristic_function" | "moment_generating_function" => {
                let ([e, c, evaluate], kw) =
                    bind_kwargs(&mut args, ["expr", "condition", "evaluate"], 1);
                let c = condition(c);
                let f = if name == "characteristic_function" {
                    rv::characteristic_function
                } else {
                    rv::moment_generating_function
                };
                expr(f(&sympified(e), c.as_ref(), flag(evaluate, true), &kw))
            }
            "where" => {
                let ([cond, c], kw) = bind_kwargs(&mut args, ["condition", "given_condition"], 1);
                let c = condition(c);
                expr(rv::where_(&sympified(cond), c.as_ref(), &kw))
            }
            "quantile" => {
                let ([e, evaluate], kw) = bind_kwargs(&mut args, ["expr", "evaluate"], 1);
                answer(rv::quantile(&sympified(e), flag(evaluate, true), &kw))
            }
            "dependent" | "independent" | "pspace_independent" => {
                let [a, b] = args.bind(["a", "b"], 2).map(sympified);
                match name {
                    "dependent" => Obj::Bool(rv::dependent(&a, &b)),
                    "independent" => Obj::Bool(rv::independent(&a, &b)),
                    _ => fuzzy(rv::pspace_independent(&a, &b)),
                }
            }
            "sample_stochastic_process"
                if matches!(args.pos.as_slice(), [Obj::Expr(e)] if args.kw.is_empty()
                    && !e.is_instance(PROCESS)) =>
            {
                raise(
                    ErrorKind::ValueError,
                    "Process must be an instance of Stochastic Process",
                )
            }
            "sample_stochastic_process" if args.pos.len() == 1 && args.kw.is_empty() => {
                process_sample(&sympify_expr(&args.pos[0]))
            }
            "sample"
            | "sample_iter"
            | "sampling_P"
            | "sampling_E"
            | "sampling_density"
            | "sample_iter_lambdify"
            | "sample_iter_subs" => sampled(args, name),
            "sample_stochastic_process" => not_ported(format!("sampling: {name}")),
            _ => return construct(target, args),
        });
    }
    if let Some(name) = module("sympy.stats.rv_interface.") {
        return interface(name, args);
    }
    construct(target, args)
}

/// What `density(expr)` or `Density(expr).doit()` answered.
fn density_answer(e: &Expr, a: Answer) -> Obj {
    match a {
        Answer::Dict(d) => dict_obj(&d, super::routes_frv::int_keys(e)),
        a => answer(a),
    }
}

/// The classes of `sympy.stats` called by the test itself.
fn construct(target: &str, mut args: Args) -> Result<Obj, Args> {
    use crate::parsing::routes::sympified;
    let Some(cls) = stats_class(target) else {
        return Err(args);
    };
    Ok(match cls {
        C::RandomSymbol | C::JointRandomSymbol => {
            let [sym, ps] = args.bind(["symbol", "pspace"], 1);
            let ps = match given(ps) {
                None => rv::empty_pspace(),
                Some(Obj::Expr(ps)) if rv::is_pspace(&ps) => ps,
                Some(_) => raise(
                    ErrorKind::TypeError,
                    "pspace variable should be of type PSpace",
                ),
            };
            let sym = symbol_arg(&sym.expect("required"));
            expr(rv::new(cls, &[sym, ps]).expect("a class with a port"))
        }
        C::SingleFinitePSpace | C::SingleContinuousPSpace | C::SingleDiscretePSpace => {
            let [s, d] = args.bind(["s", "distribution"], 2);
            let s = symbol_arg(&s.expect("required"));
            expr(rv::single_pspace(cls, &s, &sympified(d)))
        }
        C::Density => {
            let [e, c] = args.bind(["expr", "condition"], 1);
            let e = sympify_strict(&e.expect("required"));
            expr(rv::density_node(&e, condition(c).as_ref()))
        }
        // symbols = FiniteSet(*symbols), of any iterable
        C::RandomDomain | C::ContinuousDomain | C::DiscreteDomain | C::FiniteDomain => {
            args.no_more_keywords();
            let mut pos = std::mem::take(&mut args.pos).into_iter();
            let Some(symbols) = pos.next() else {
                type_error("__new__() missing 1 required positional argument: 'symbols'")
            };
            let symbols = dispatch::iterate(&symbols);
            let symbols = sets::finite_set(symbols.iter().map(sympify_expr).collect());
            let rest = pos.map(|o| basic(Some(o), target));
            expr(crate::construct::raw(
                cls,
                std::iter::once(symbols).chain(rest).collect(),
            ))
        }
        C::SingleDomain => {
            let [symbol, set] = args.bind(["symbol", "set"], 2);
            if !matches!(symbol, Some(Obj::Expr(_))) {
                raise(ErrorKind::AttributeError, "no attribute 'is_Symbol'");
            }
            let v = [symbol, set].map(|o| basic(o, target));
            expr(rv::new(cls, &v).expect("a class with a port"))
        }
        C::MatrixDomain => {
            let [symbol, set] = args.bind(["symbol", "set"], 2);
            let symbol = symbol_arg(&symbol.expect("required"));
            let set = sympify_strict(&set.expect("required"));
            expr(crate::construct::raw(cls, vec![symbol, set]))
        }
        C::ConditionalDomain => {
            let [domain, condition] = args.bind(["fulldomain", "condition"], 2);
            if !matches!(condition, Some(Obj::Expr(_))) {
                raise(ErrorKind::AttributeError, "no attribute 'xreplace'");
            }
            let v = [domain, condition].map(|o| basic(o, target));
            expr(rv::conditional_domain(cls, &v[0], &v[1]))
        }
        C::PSpace
        | C::SingleFiniteDomain
        | C::ConditionalFiniteDomain
        | C::FinitePSpace
        | C::ProductPSpace
        | C::IndependentProductPSpace
        | C::ProductFinitePSpace
        | C::ProductDomain
        | C::ProductFiniteDomain
        | C::ProductContinuousDomain
        | C::ProductDiscreteDomain => {
            args.no_more_keywords();
            let v: Vec<Expr> = args
                .pos
                .iter()
                .map(|o| match o {
                    Obj::Expr(e) => e.clone(),
                    // (a set that is no FiniteSet yet is made one)
                    o @ Obj::Set(_) if cls == C::SingleFiniteDomain => sympify_strict(o),
                    o @ Obj::Dict(_) if cls == C::FinitePSpace => sympify_dict(o),
                    _ if cls == C::FinitePSpace => {
                        raise(ErrorKind::AttributeError, "no attribute 'items'")
                    }
                    o => not_ported(format!("{target} of a {}", type_name(o))),
                })
                .collect();
            expr(rv::new(cls, &v).expect("a class with a port"))
        }
        _ => {
            let info = rv::stats_class_of(cls);
            // args = list(map(sympify, args)): Basic.__new__(cls, *args)
            if matches!(
                info.new,
                "SingleFiniteDistribution"
                    | "SingleContinuousDistribution"
                    | "SingleDiscreteDistribution"
            ) {
                args.no_more_keywords();
                return Ok(expr(crate::construct::raw(cls, args.sympify())));
            }
            return Err(args);
        }
    })
}

fn interface(name: &str, mut args: Args) -> Result<Obj, Args> {
    use crate::parsing::routes::sympified;
    type F = fn(&Expr, Option<&Expr>, &Kwargs) -> Expr;
    type G = fn(&Expr, &Expr, Option<&Expr>, &Kwargs) -> Expr;
    let one = |f: F, x: &str, mut args: Args| {
        let ([e, c], kw) = bind_kwargs(&mut args, [x, "condition"], 1);
        expr(f(&sympified(e), condition(c).as_ref(), &kw))
    };
    let two = |f: G, names: [&str; 3], mut args: Args| {
        let ([a, b, c], kw) = bind_kwargs(&mut args, names, 2);
        expr(f(&sympified(a), &sympified(b), condition(c).as_ref(), &kw))
    };
    Ok(match name {
        "variance" => {
            let ([x, c], kw) = bind_kwargs(&mut args, ["X", "condition"], 1);
            let (x, c) = (sympified(x), condition(c));
            moment_answer(ri::variance(&x, c.as_ref(), &kw), &x, c.as_ref(), &kw)
        }
        "standard_deviation" | "std" => one(ri::std, "X", args),
        "entropy" => one(ri::entropy, "expr", args),
        "skewness" => one(ri::skewness, "X", args),
        "kurtosis" => one(ri::kurtosis, "X", args),
        "covariance" => two(ri::covariance, ["X", "Y", "condition"], args),
        "correlation" => two(ri::correlation, ["X", "Y", "condition"], args),
        "cmoment" => {
            let ([x, n, c], kw) = bind_kwargs(&mut args, ["X", "n", "condition"], 2);
            let (x, n, c) = (sympified(x), sympified(n), condition(c));
            moment_answer(ri::cmoment(&x, &n, c.as_ref(), &kw), &x, c.as_ref(), &kw)
        }
        "smoment" => two(ri::smoment, ["X", "n", "condition"], args),
        "factorial_moment" => two(ri::factorial_moment, ["X", "n", "condition"], args),
        "moment" => {
            let evaluate = flag(args.take("evaluate"), true);
            // (moment ignores its **kwargs)
            let ([x, n, c, cond], _) = bind_kwargs(&mut args, ["X", "n", "c", "condition"], 2);
            let c = c.map_or_else(|| Expr::integer(0), |c| sympify_strict(&c));
            let (x, cond) = (sympified(x), condition(cond));
            let v = ri::moment(&x, &sympified(n), &c, cond.as_ref(), evaluate);
            moment_answer(v, &x, cond.as_ref(), &Kwargs::default())
        }
        "median" => {
            let ([x, _evaluate], _) = bind_kwargs(&mut args, ["X", "evaluate"], 1);
            let x = x.expect("required");
            match &x {
                Obj::Expr(e) if rv::is_random(e) => expr(ri::median(e)),
                _ => x,
            }
        }
        "coskewness" => {
            let ([x, y, z, c], kw) = bind_kwargs(&mut args, ["X", "Y", "Z", "condition"], 3);
            expr(ri::coskewness(
                &sympified(x),
                &sympified(y),
                &sympified(z),
                condition(c).as_ref(),
                &kw,
            ))
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// methods

/// The (symbol, value) pairs of an item of a domain.
pub(crate) fn item(o: &Obj) -> Vec<(Expr, Expr)> {
    let items: Vec<Obj> = match o {
        Obj::Set(v) | Obj::FrozenSet(v) => v.to_vec(),
        Obj::Tuple(v) => v.to_vec(),
        Obj::List(v) => v.borrow().clone(),
        Obj::Expr(e) if e.is_cls(C::FiniteSet) || e.is_cls(C::Tuple) => {
            e.args().iter().cloned().map(Obj::Expr).collect()
        }
        o => not_ported(format!("a {} in a domain", type_name(o))),
    };
    items
        .iter()
        .map(|p| match p {
            Obj::Tuple(t) if t.len() == 2 => (sympify_expr(&t[0]), sympify_expr(&t[1])),
            Obj::Expr(e) if e.is_cls(C::Tuple) && e.args().len() == 2 => {
                (e.arg(0).clone(), e.arg(1).clone())
            }
            _ => not_ported("this item in a domain"),
        })
        .collect()
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Entry(class) = obj
        && name == "check"
        && class.target.starts_with("sympy.stats.")
    {
        return general(&format!("{}.check", class.target), args);
    }
    let Some(e) = obj.as_expr().filter(|e| e.info().area) else {
        return Err(args);
    };
    if rv::stats_class(e).is_none() {
        return Err(args);
    }
    let continuous = [
        C::SingleContinuousDomain,
        C::ProductContinuousDomain,
        C::ConditionalContinuousDomain,
    ];
    if continuous.contains(&e.cls()) && name == "compute_expectation" {
        let ([x, variables], kw) = bind_kwargs(&mut args, ["expr", "variables"], 1);
        let variables = given(variables).map(|v| {
            (dispatch::iterate(&v).iter())
                .map(sympify_expr)
                .collect::<Vec<_>>()
        });
        let x = crate::parsing::routes::sympified(x).into();
        return Ok(expr(
            crv::domain_expectation(e, &x, variables.as_deref(), &kw).expr(),
        ));
    }
    if rv::is_domain(e)
        && name == "compute_expectation"
        && !e.is_instance("sympy.stats.crv.ContinuousDomain")
        && !e.is_instance("sympy.stats.rv.ProductDomain")
        || e.is_cls(C::ContinuousDomain) && name == "compute_expectation"
    {
        args.bind(["expr"], 1);
        raise(ErrorKind::NotImplementedError, "");
    }
    if e.is_instance("sympy.stats.random_matrix_models.RandomMatrixEnsembleModel") {
        let f = match name {
            "joint_eigen_distribution" => super::ensembles::model_joint_eigen,
            "level_spacing_distribution" => super::ensembles::model_level_spacing,
            _ => return Err(args),
        };
        args.bind::<0>([], 0);
        return Ok(expr(f(e)));
    }
    if rv::is_domain(e) && name == "as_boolean" {
        args.bind::<0>([], 0);
        return Ok(expr(rv::as_boolean(e)));
    }
    if rv::is_pspace(e) {
        use crate::parsing::routes::sympified;
        let ops = rv::pspace_ops(e);
        return Ok(match name {
            "where" => {
                let [c] = args.bind(["condition"], 1);
                if e.is_instance("sympy.stats.frv.FinitePSpace")
                    && matches!(c, Some(Obj::Bool(true)))
                {
                    // ConditionalFiniteDomain(domain, True)
                    return Ok(expr(ops.domain(e)));
                }
                expr(ops.where_(e, &sympified(c)))
            }
            "probability" => {
                if e.is_instance("sympy.stats.stochastic_process.StochasticPSpace") {
                    for name in ["evaluate", "given_condition"] {
                        let at = if name == "evaluate" { 3 } else { 2 };
                        if args.pos.len() == at {
                            let v = args.pos.pop().expect("just counted");
                            args.kw.push((name.into(), v));
                        }
                    }
                }
                let ([c], kw) = bind_kwargs(&mut args, ["condition"], 1);
                expr(ops.probability(e, &sympified(c), &kw))
            }
            "conditional_space" => {
                // (`normalize`, which the finite and discrete ones lack)
                let lacks = e.is_instance("sympy.stats.frv.FinitePSpace")
                    && !e.is_instance("sympy.stats.rv.IndependentProductPSpace");
                if args.pos.len() == 2 && !lacks {
                    let normalize = args.pos.pop().expect("two of them");
                    args.kw.push(("normalize".into(), normalize));
                }
                let ([c], kw) = bind_kwargs(&mut args, ["condition"], 1);
                expr(ops.conditional_space(e, &sympified(c), &kw))
            }
            "compute_density" => {
                let ([x], kw) = bind_kwargs(&mut args, ["expr"], 1);
                answer(ops.compute_density(e, &sympified(x), &kw))
            }
            "compute_cdf" => {
                let ([x], kw) = bind_kwargs(&mut args, ["expr"], 1);
                answer(ops.compute_cdf(e, &sympified(x), &kw))
            }
            "sorted_cdf" if e.is_instance("sympy.stats.frv.FinitePSpace") => {
                let [x, float] = args.bind(["expr", "python_float"], 1);
                let cdf = answer(ops.compute_cdf(e, &sympified(x), &Kwargs::default()));
                let mut items: Vec<Vec<Obj>> =
                    (dispatch::iterate(&dispatch::method(&cdf, "items", vec![], vec![])).iter())
                        .map(dispatch::iterate)
                        .collect();
                // (sums of probabilities are in order already)
                let value = |v: &[Obj]| sympify_expr(&v[1]);
                let sorted =
                    |w: &[Vec<Obj>]| !crate::ops::lt(&value(&w[1]), &value(&w[0])).truthy();
                if !items.windows(2).all(sorted) {
                    not_ported("sorted_cdf of probabilities that go down");
                }
                if flag(float, false) {
                    let to_float = dispatch::object("builtins.float", true);
                    for v in &mut items {
                        v[1] = dispatch::call(&to_float, vec![v[1].clone()], vec![]);
                    }
                }
                Obj::list(items.into_iter().map(Obj::tuple).collect())
            }
            "compute_quantile" => {
                let ([x], kw) = bind_kwargs(&mut args, ["expr"], 1);
                answer(ops.compute_quantile(e, &sympified(x), &kw))
            }
            "compute_expectation" => {
                let ([x, rvs, evaluate], kw) =
                    bind_kwargs(&mut args, ["expr", "rvs", "evaluate"], 1);
                if given(rvs).is_some() {
                    not_ported("compute_expectation with rvs");
                }
                let evaluate = evaluate.map(|v| v.truthy());
                expr(ops.compute_expectation(e, &sympified(x), None, evaluate, &kw))
            }
            "compute_characteristic_function" | "compute_moment_generating_function" => {
                let ([x], kw) = bind_kwargs(&mut args, ["expr"], 1);
                let x = sympified(x);
                expr(if name == "compute_characteristic_function" {
                    ops.compute_characteristic_function(e, &x, &kw)
                } else {
                    ops.compute_moment_generating_function(e, &x, &kw)
                })
            }
            "sample" if e.is_instance(PROCESS) && args.pos.is_empty() => process_sample(e),
            // (of no spaces)
            "sample" if e.class_name() == "ProductFinitePSpace" && e.args().is_empty() => {
                Obj::dict(vec![])
            }
            "sample" => sampled(args, name),
            _ => return Err(args),
        });
    }
    if e.is_cls(C::Density) && name == "doit" {
        let ([evaluate], kw) = bind_kwargs(&mut args, ["evaluate"], 0);
        let a = rv::density_doit(e, flag(evaluate, true), &kw);
        return Ok(density_answer(e.arg(0), a));
    }
    if name == "sample" && e.is_instance(PROCESS) && args.pos.is_empty() {
        return Ok(process_sample(e));
    }
    if rv::is_distribution(e) && name == "sample" {
        if crate::parsing::numpy::on() {
            return embedded_method(obj, name, args);
        }
        return Ok(sampled(args, name));
    }
    match e.cls() {
        C::Expectation | C::Variance | C::Covariance if name == "expand" => {
            // (the hints are ignored)
            args.kw.clear();
            args.bind::<0>([], 0);
            Ok(expr(symbolic_probability::expand(e).expect("they have it")))
        }
        C::Probability
        | C::Expectation
        | C::Variance
        | C::Covariance
        | C::Moment
        | C::CentralMoment
            if matches!(name, "evaluate_integral" | "evaluate_sum") && e.info().own().has(name) =>
        {
            args.bind::<0>([], 0);
            Ok(expr(symbolic_probability::evaluate_integral(e)))
        }
        // these override nothing the core gets wrong
        _ => Err(args),
    }
}

/// `other in domain`, for the domains that `routes_frv` leaves.
fn contains(d: &Expr, other: &Obj) -> Option<bool> {
    if d.is_instance("sympy.stats.rv.SingleDomain") {
        // SingleDomain.__contains__: len(other) != 1
        if dispatch::iterate(other).len() != 1 {
            return Some(false);
        }
        return Some(crv::single_domain_contains(d, &item(other)));
    }
    is_abstract_domain(d).then(|| raise(ErrorKind::NotImplementedError, ""))
}

/// The domains without `__iter__`, and but for `SingleDomain` without
/// `__contains__`.
fn is_abstract_domain(d: &Expr) -> bool {
    matches!(
        d.cls(),
        C::RandomDomain
            | C::SingleDomain
            | C::MatrixDomain
            | C::ConditionalDomain
            | C::ContinuousDomain
            | C::DiscreteDomain
    )
}

fn call_object(obj: &Obj, args: Args) -> Result<Obj, Args> {
    let Some(e) = obj.as_expr().filter(|e| e.info().area) else {
        return Err(args);
    };
    if rv::is_distribution(e) && rv::stats_class(e).is_some() {
        args.no_more_keywords();
        let v: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
        return Ok(expr(rv::call_distribution(e, &v)));
    }
    Err(args)
}

// ---------------------------------------------------------------------------
// attributes

fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if !e.info().area || rv::stats_class(e).is_none() {
        return None;
    }
    if rv::is_random_symbol(e) {
        return Some(match name {
            "symbol" => expr(e.arg(0).clone()),
            "pspace" => expr(rv::pspace_of(e).clone()),
            "name" => match e.arg(0).name() {
                Some(n) if !e.is_cls(C::RandomIndexedSymbol) => Obj::str(n),
                _ => Obj::str(&crate::printing::str::sstr(e.arg(0))),
            },
            "key" if e.is_cls(C::RandomIndexedSymbol) => {
                let s = e.arg(0);
                expr(s.arg(usize::from(s.is_cls(C::Indexed))).clone())
            }
            "_diff_wrt" => Obj::Bool(true),
            // {self}
            "free_symbols" if !e.is_cls(C::RandomMatrixSymbol) => {
                Obj::set(e.free_symbols().into_iter().map(Obj::Expr).collect())
            }
            _ => return None,
        });
    }
    if rv::is_pspace(e) {
        return pspace_attribute(e, name);
    }
    if rv::is_domain(e) {
        let single = e.is_instance("sympy.stats.rv.SingleDomain");
        return Some(match name {
            "symbols" => expr(rv::symbols(e)),
            "set" => expr(rv::domain_set(e)),
            "symbol" if single || matches!(e.cls(), C::MatrixDomain | C::SingleFiniteDomain) => {
                expr(e.arg(0).clone())
            }
            "fulldomain" if rv::is_conditional_domain(e) => expr(e.arg(0).clone()),
            "condition" if rv::is_conditional_domain(e) => expr(e.arg(1).clone()),
            "is_Finite" => fuzzy(rv::stats_class(e)?.is_finite),
            "is_Continuous" => fuzzy(rv::stats_class(e)?.is_continuous),
            "is_Discrete" => fuzzy(rv::stats_class(e)?.is_discrete),
            "is_ProductDomain" => fuzzy(rv::stats_class(e)?.is_product_domain),
            "sym_domain_dict" if e.is_instance("sympy.stats.rv.ProductDomain") => {
                let of = |d: &Expr| {
                    let symbols = sets::iter::list(&rv::symbols(d));
                    let pair = |s| (Obj::Expr(s), Obj::Expr(d.clone()));
                    symbols.into_iter().map(pair).collect::<Vec<_>>()
                };
                Obj::dict(e.args().iter().flat_map(of).collect())
            }
            "domains" if e.is_instance("sympy.stats.rv.ProductDomain") => {
                Obj::tuple(exprs(e.args().to_vec()))
            }
            _ => return None,
        });
    }
    if e.is_cls(C::Density) {
        return Some(match name {
            "expr" => expr(e.arg(0).clone()),
            "condition" => e.args().get(1).cloned().map_or(Obj::None, expr),
            _ => return None,
        });
    }
    rv::named_arg(e, name).map(expr)
}

fn pspace_attribute(e: &Expr, name: &str) -> Option<Obj> {
    let ops = rv::pspace_ops(e);
    let single = e.is_instance("sympy.stats.rv.SinglePSpace");
    Some(match name {
        "domain" => expr(ops.domain(e)),
        "symbols" => expr(ops.symbols(e)),
        "symbol" if single => expr(e.arg(0).clone()),
        // self.distribution.set
        "set" if [C::SingleContinuousPSpace, C::SingleDiscretePSpace].contains(&e.cls()) => {
            let d = ops.distribution(e)?;
            expr(rv::distribution_ops(&d).set(&d))
        }
        "value" => expr(ops.value(e)),
        "values" if e.is_cls(C::MatrixPSpace) => Obj::set(exprs(ops.values(e))),
        "values" => Obj::frozenset(exprs(ops.values(e))),
        "rs_space_dict" if e.is_instance("sympy.stats.rv.IndependentProductPSpace") => {
            let of = |space: &Expr| {
                let values = rv::values(space);
                let pair = |v| (Obj::Expr(v), Obj::Expr(space.clone()));
                values.into_iter().map(pair).collect::<Vec<_>>()
            };
            Obj::dict(e.args().iter().flat_map(of).collect())
        }
        "distribution" => expr(ops.distribution(e)?),
        "pdf" => expr(ops.pdf(e)),
        "is_Finite" => fuzzy(ops.is_finite(e)),
        "is_Continuous" => fuzzy(ops.is_continuous(e)),
        "is_Discrete" => fuzzy(ops.is_discrete(e)),
        "spaces" if e.is_instance("sympy.stats.rv.IndependentProductPSpace") => {
            expr(sets::finite_set(e.args().to_vec()))
        }
        "density" => match e.cls() {
            C::ProductFinitePSpace => expr(frv::density(e)),
            C::IndependentProductPSpace => raise(
                ErrorKind::NotImplementedError,
                "Density not available for ProductSpaces",
            ),
            // PSpace.density
            _ => expr(e.args().get(1)?.clone()),
        },
        _ => return None,
    })
}

/// `Dict` of a Python dict (`sympify(d)`).
pub(crate) fn sympify_dict(o: &Obj) -> Expr {
    match o {
        Obj::Dict(d) => containers::dict(
            d.borrow()
                .iter()
                .map(|(k, v)| containers::tuple(vec![sympify_expr(k), sympify_expr(v)]))
                .collect(),
        ),
        o => match sympify(o) {
            Obj::Expr(e) => e,
            o => not_ported(format!("a {} as a density", type_name(&o))),
        },
    }
}

/// `process.sample()`: a generator.
fn process_sample(process: &Expr) -> Obj {
    if !process.is_cls(C::DiscreteMarkovChain) {
        raise(
            ErrorKind::NotImplementedError,
            "Abstract method for sampling queries.",
        );
    }
    let (process, mut first) = (process.clone(), true);
    Obj::iter(std::iter::from_fn(move || {
        if !std::mem::replace(&mut first, false) {
            not_ported("sampling: sample_iter");
        }
        if !super::mx::is_explicit(process.arg(2)) {
            raise(
                ErrorKind::ValueError,
                "Transition Matrix must be provided for sampling",
            );
        }
        // random.choice(list(self.state_space))
        let mut states = sets::iter::list(&super::stochastic::state_space(&process));
        let n = Int::from(states.len());
        if n.is_zero() {
            raise(
                ErrorKind::IndexError,
                "Cannot choose from an empty sequence",
            );
        }
        let i = with_py_random(|r| r.randbelow(&n)).as_i64().expect("small");
        Some(expr(states.swap_remove(i as usize)))
    }))
}
