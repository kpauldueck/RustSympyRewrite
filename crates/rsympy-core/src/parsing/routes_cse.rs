//! Routes of `simplify.cse_main`, `cse_opts`, `epathtools` and `traversaltools`: see [`super::routes`].

use std::rc::Rc;

use crate::cse::{self, CseNode, CseOptions, Optimization, Order, Replacement, Transformation};
use crate::cse_diff::{self, ReducedJacobian};
use crate::epathtools::{EPath, PathValue, Span, ordered_args};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::{Mat, MatClass};
use crate::nc_simplify::nc_simplify;
use crate::nsimplify::{
    NsimplifyOptions, RationalConversion, Tolerance, nsimplify, real_to_rational,
};
use crate::random::{Region, random_value};

use super::dispatch;
use super::eval::{self, Args, sympify, sympify_expr, type_error, type_name};
use super::instance::Instance;
use super::matobj;
use super::pyobj::Obj;
use super::routes::{basic, expr, exprs, flag, given, pair, small, string, sympified};

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.simplify.cse_main.cse" => call_cse(args),
        "sympy.simplify.cse_main.opt_cse" => {
            let [e, _order] = args.bind(["exprs", "order"], 1);
            let found = cse::opt_cse(&expressions(&e.expect("required")));
            Obj::dict(
                found
                    .iter()
                    .map(|(e, by)| (expr(e.clone()), cse_node(by)))
                    .collect(),
            )
        }
        "sympy.simplify.cse_main.tree_cse" => {
            let names = ["exprs", "symbols", "opt_subs", "order", "ignore"];
            let [e, symbols, opt_subs, order, ignore] = args.bind(names, 2);
            if given(opt_subs).is_some_and(|o| o.truthy()) {
                not_ported("tree_cse with opt_subs");
            }
            let (r, e) = cse::tree_cse(
                &expressions(&e.expect("required")),
                read_symbols(symbols.expect("required")),
                &cse::OptSubs::default(),
                read_order(&order),
                &ignore.as_ref().map_or_else(Vec::new, expressions),
            );
            Obj::tuple(vec![pairs(r), Obj::list(exprs(e))])
        }
        "sympy.simplify.cse_main.match_common_args" => {
            let [class, funcs, opt_subs] =
                (args.bind(["func_class", "funcs", "opt_subs"], 3)).map(|o| o.expect("required"));
            let class = match &class {
                Obj::Entry(e) if e.target == "sympy.core.add.Add" => C::Add,
                Obj::Entry(e) if e.target == "sympy.core.mul.Mul" => C::Mul,
                _ => not_ported("match_common_args of another class"),
            };
            let Obj::Dict(d) = &opt_subs else {
                not_ported("match_common_args with no dict");
            };
            let mut found = cse::OptSubs::default();
            cse::match_common_args(class, &expressions(&funcs), &mut found);
            for (e, by) in found.iter() {
                let mut d = d.borrow_mut();
                d.retain(|(k, _)| k.as_expr() != Some(e));
                d.push((expr(e.clone()), cse_node(by)));
            }
            Obj::None
        }
        UNEVALUATED => {
            let [func, a] = args.bind(["func", "args"], 2).map(|o| o.expect("required"));
            let attributes = vec![("func", func), ("args", a)];
            Obj::Inst(Instance::new(UNEVALUATED, Obj::None, attributes))
        }
        "sympy.simplify.cse_main.reps_toposort" => {
            let [r] = args.bind(["r"], 1);
            tuples(&cse::reps_toposort(&replacements(&r.expect("required"))))
        }
        "sympy.simplify.cse_main.cse_separate" => {
            let [r, e] = args.bind(["r", "e"], 2);
            let (r, e) = (r.expect("required"), e.expect("required"));
            let (r, e) = cse::cse_separate(&replacements(&r), &expressions(&e));
            Obj::list(vec![tuples(&r), Obj::list(exprs(e))])
        }
        "sympy.simplify.cse_main.cse_release_variables" => {
            let [r, e] = args.bind(["r", "e"], 2);
            let (r, e) = (r.expect("required"), e.expect("required"));
            if !r.truthy() {
                return Ok(Obj::tuple(vec![r, e]));
            }
            // (a matrix that can change comes back as it is)
            let given = dispatch::iterate(&e);
            let frozen: Vec<Expr> = given.iter().map(eval::sympify_strict).collect();
            let (rv, esyms) = cse::cse_release_variables(&replacements(&r), &frozen);
            let back = |x: Expr| match frozen.iter().position(|f| *f == x) {
                Some(i) => given[i].clone(),
                None => expr(x),
            };
            let rv = rv
                .into_iter()
                .map(|(s, x)| Obj::tuple(vec![expr(s), x.map_or(Obj::None, back)]))
                .collect();
            Obj::tuple(vec![Obj::list(rv), Obj::tuple(exprs(esyms))])
        }
        "sympy.simplify.cse_main.preprocess_for_cse"
        | "sympy.simplify.cse_main.postprocess_for_cse" => {
            let [e, optimizations] = args.bind(["expr", "optimizations"], 2);
            let e = basic(e, "cse processing");
            let optimizations = read_optimizations(&optimizations.expect("required"));
            expr(if target.ends_with("preprocess_for_cse") {
                cse::preprocess_for_cse(&e, &optimizations)
            } else {
                cse::postprocess_for_cse(&e, &optimizations)
            })
        }
        "sympy.simplify._cse_diff._remove_cse_from_derivative" => {
            let [r, e] = args.bind(["replacements", "reduced_expressions"], 2);
            let reduced: Vec<Mat> = dispatch::iterate(&e.expect("required"))
                .iter()
                .map(|m| {
                    matobj::matrix(m)
                        .unwrap_or_else(|| not_ported("_remove_cse_from_derivative of no matrix"))
                })
                .collect();
            let r = replacements(&r.expect("required"));
            let (r, e) = cse_diff::remove_cse_from_derivative(&r, &reduced);
            let e = e.into_iter().map(matobj::wrap).collect();
            Obj::tuple(vec![pairs(r), Obj::list(e)])
        }
        "sympy.simplify._cse_diff._forward_jacobian_cse" => {
            let [r, e, wrt] = args.bind(["replacements", "reduced_expr", "wrt"], 3);
            let e = dispatch::iterate(&e.expect("required"));
            let e = vector(e.first());
            let wrt = variables(&wrt.expect("required"));
            let r = replacements(&r.expect("required"));
            reduced_jacobian(cse_diff::forward_jacobian_cse(&r, &e, &wrt))
        }
        "sympy.simplify._cse_diff._forward_jacobian_norm_in_cse_out" => {
            let [e, wrt] = args.bind(["expr", "wrt"], 2);
            let (e, wrt) = (vector(e.as_ref()), variables(&wrt.expect("required")));
            reduced_jacobian(cse_diff::forward_jacobian_norm_in_cse_out(&e, &wrt))
        }
        "sympy.simplify._cse_diff._forward_jacobian" => {
            let [e, wrt] = args.bind(["expr", "wrt"], 2);
            let (e, wrt) = (vector(e.as_ref()), variables(&wrt.expect("required")));
            matobj::wrap(cse_diff::forward_jacobian(&e, &wrt))
        }
        "sympy.simplify.simplify.nsimplify" => call_nsimplify(args),
        "sympy.simplify.simplify._real_to_rational" => {
            let [e, tolerance, conversion] =
                args.bind(["expr", "tolerance", "rational_conversion"], 1);
            let e = sympify_expr(&e.expect("required"));
            let tolerance = given(tolerance).map(|t| read_tolerance(&t));
            let (conversion, known) = read_conversion(conversion);
            if !known && tolerance.is_none() && e.has_cls(C::Float) {
                bad_conversion();
            }
            expr(real_to_rational(&e, tolerance.as_ref(), conversion))
        }
        "sympy.simplify.simplify.nc_simplify" => {
            let [e, deep] = args.bind(["expr", "deep"], 1);
            let e = basic(e, "nc_simplify");
            expr(nc_simplify(&e, flag(deep, true)))
        }
        "sympy.simplify.cse_opts.sub_pre" => {
            let [e] = args.bind(["e"], 1);
            expr(cse::sub_pre(&basic(e, "sub_pre")))
        }
        "sympy.simplify.cse_opts.sub_post" => {
            let [e] = args.bind(["e"], 1);
            expr(cse::sub_post(&basic(e, "sub_post")))
        }
        "sympy.simplify.epathtools.EPath" => {
            let [path] = args.bind(["path"], 1);
            match path {
                Some(Obj::Inst(i)) if i.is(EPATH) => Obj::Inst(i),
                path => epath_object(&compile_path(path)),
            }
        }
        "sympy.simplify.epathtools.epath" => {
            let [path, value, func, more, kwargs] =
                args.bind(["path", "expr", "func", "args", "kwargs"], 1);
            let path = compile_path(path);
            let Some(value) = given(value) else {
                return Ok(epath_object(&path));
            };
            match given(func) {
                None => Obj::list(path.select(&value)),
                Some(func) => path.apply(&value, &|v| {
                    let (more, kwargs) = extra_arguments(more.clone(), kwargs.clone());
                    eval::call(&func, [vec![v.clone()], more].concat(), kwargs)
                }),
            }
        }
        "sympy.core.traversal.use" => {
            let [e, func, level, more, kwargs] =
                args.bind(["expr", "func", "level", "args", "kwargs"], 2);
            let func = func.expect("required");
            let level = level.map_or(0, |l| small(&l, "a level"));
            // (from a negative level the count never gets to 0)
            let level = usize::try_from(level).unwrap_or(usize::MAX);
            let f = |x: &Expr| {
                let (more, kwargs) = extra_arguments(more.clone(), kwargs.clone());
                eval::sympify_expr(&eval::call(
                    &func,
                    [vec![expr(x.clone())], more].concat(),
                    kwargs,
                ))
            };
            expr(crate::traversal::use_at_level(&sympified(e), &f, level))
        }
        _ => return Err(args),
    })
}

/// The matrix to differentiate.
fn vector(o: Option<&Obj>) -> Mat {
    o.and_then(matobj::matrix)
        .unwrap_or_else(|| type_error("``expr`` must be of matrix type"))
}

/// `wrt`: a matrix, or `Matrix(wrt)` of an iterable of variables.
fn variables(o: &Obj) -> Mat {
    if let Some(m) = matobj::matrix(o) {
        return m;
    }
    if !matches!(o, Obj::List(_) | Obj::Tuple(_) | Obj::Set(_)) {
        type_error("``wrt`` must be an iterable of variables");
    }
    let m = matobj::new(MatClass::Dense, Args::new(vec![o.clone()], vec![]));
    matobj::matrix(&m).expect("a matrix")
}

fn pairs(r: Vec<Replacement>) -> Obj {
    Obj::list(r.into_iter().map(|(k, v)| pair(k, v)).collect())
}

/// `replacements, [jacobian], precomputed_fs`.
fn reduced_jacobian(r: ReducedJacobian) -> Obj {
    let fs = r.precomputed_fs.into_iter();
    Obj::tuple(vec![
        pairs(r.replacements),
        Obj::list(vec![matobj::wrap(r.jacobian)]),
        Obj::list(fs.map(|s| super::eval::new_set(exprs(s))).collect()),
    ])
}

fn bad_conversion() -> ! {
    raise(
        ErrorKind::ValueError,
        "rational_conversion must be 'base10' or 'exact'",
    )
}

/// `rational_conversion`, and if it is one of the two known ones.
fn read_conversion(o: Option<Obj>) -> (RationalConversion, bool) {
    match o {
        None => (RationalConversion::Base10, true),
        Some(Obj::Str(t)) if &*t == "base10" => (RationalConversion::Base10, true),
        Some(Obj::Str(t)) if &*t == "exact" => (RationalConversion::Exact, true),
        Some(_) => (RationalConversion::Base10, false),
    }
}

pub(super) fn read_tolerance(o: &Obj) -> Tolerance {
    match o {
        Obj::Float(x) => Tolerance::Float(*x),
        o => Tolerance::Number(sympify_expr(o)),
    }
}

/// `nsimplify(expr, constants, tolerance, full, rational,
/// rational_conversion)`.
fn call_nsimplify(mut args: Args) -> Obj {
    let [e, constants, tolerance, full, rational, conversion] = args.bind(
        [
            "expr",
            "constants",
            "tolerance",
            "full",
            "rational",
            "rational_conversion",
        ],
        1,
    );
    let (rational_conversion, known) = read_conversion(conversion);
    if !known {
        not_ported("nsimplify with an unknown rational_conversion");
    }
    let e = sympified(e);
    let rational = given(rational).map(|r| r.truthy());
    // (it returns before it looks at them)
    let early = rational == Some(true) || e.is_Integer() || !e.free_symbols().is_empty();
    let constants = constants.filter(|_| !early);
    let options = NsimplifyOptions {
        constants: constants.map_or_else(Vec::new, |c| expressions(&c)),
        tolerance: given(tolerance).map(|t| read_tolerance(&t)),
        full: flag(full, false),
        rational,
        rational_conversion,
    };
    expr(nsimplify(&e, &options))
}

/// A list of `(symbol, expression)` pairs.
fn replacements(o: &Obj) -> Vec<Replacement> {
    dispatch::iterate(o)
        .iter()
        .map(|p| match dispatch::iterate(p).as_slice() {
            [k, v] => (sympify_expr(k), sympify_expr(v)),
            _ => raise(ErrorKind::ValueError, "not a pair"),
        })
        .collect()
}

/// `[Tuple(k, v), ...]`: `reps_toposort` sympifies the pairs.
fn tuples(r: &[Replacement]) -> Obj {
    let tuple =
        |(k, v): &Replacement| expr(crate::construct::raw(C::Tuple, vec![k.clone(), v.clone()]));
    Obj::list(r.iter().map(tuple).collect())
}

/// SymPy objects that are used as they are.
fn expressions(o: &Obj) -> Vec<Expr> {
    let items = dispatch::iterate(o);
    items
        .into_iter()
        .map(|e| basic(Some(e), "cse postprocessing"))
        .collect()
}

/// A list of `(callable or None, callable or None)`.
fn read_optimizations(o: &Obj) -> Vec<Optimization<'static>> {
    let transformation = |f: &Obj| -> Option<Transformation<'static>> {
        let f = given(Some(f.clone()))?;
        Some(Rc::new(move |e: &Expr| {
            basic(
                Some(dispatch::call(&f, vec![expr(e.clone())], vec![])),
                "cse",
            )
        }))
    };
    dispatch::iterate(o)
        .iter()
        .map(|p| match dispatch::iterate(p).as_slice() {
            [pre, post] => (transformation(pre), transformation(post)),
            _ => raise(ErrorKind::ValueError, "not a pair"),
        })
        .collect()
}

/// The iterator that new symbols come from.
fn read_symbols(o: Obj) -> cse::Symbols<'static> {
    let name = |o| basic(Some(o), "cse symbols");
    match o {
        // (which may be endless)
        Obj::Iter(it) => Box::new(std::iter::from_fn(move || it.next()).map(name)),
        o => Box::new(dispatch::iterate(&o).into_iter().map(name)),
    }
}

fn read_order(order: &Option<Obj>) -> Order {
    match order {
        Some(Obj::Str(t)) if &**t == "none" => Order::None,
        _ => Order::Canonical,
    }
}

/// `cse(exprs, symbols, optimizations, postprocess, order, ignore, list)`.
fn call_cse(mut args: Args) -> Obj {
    let list = args.take("list").is_none_or(|v| v.truthy());
    let [e, symbols, optimizations, postprocess, order, ignore] = args.bind(
        [
            "exprs",
            "symbols",
            "optimizations",
            "postprocess",
            "order",
            "ignore",
        ],
        1,
    );
    let e = e.expect("required");
    let call = |e: &Obj| {
        let options = CseOptions {
            symbols: given(symbols.clone()).map(read_symbols),
            optimizations: match given(optimizations.clone()) {
                None => vec![],
                Some(Obj::Str(t)) if &*t == "basic" => cse::basic_optimizations(),
                Some(o) => read_optimizations(&o),
            },
            order: read_order(&order),
            ignore: ignore.as_ref().map_or_else(Vec::new, expressions),
        };
        let (r, e) = cse_list(e, options, matches!(&optimizations, Some(Obj::Str(_))));
        match given(postprocess.clone()) {
            None => Obj::tuple(vec![r, e]),
            Some(f) => dispatch::call(&f, vec![r, e], vec![]),
        }
    };
    if list {
        call(&e)
    } else {
        homogeneous(&e, &call)
    }
}

/// `cse(exprs, ...)` before `postprocess`, for a Python object: the members
/// of a list that are no SymPy objects stay as they are.
fn cse_list(e: &Obj, options: CseOptions, basic_optimizations: bool) -> (Obj, Obj) {
    let items = match e {
        Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) => vec![sympify(e)],
        Obj::Expr(_) | Obj::Matrix(_) => vec![e.clone()],
        Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Iter(_) | Obj::PyRange(..) => {
            dispatch::iterate(e)
        }
        Obj::Set(v) => v.to_vec(),
        Obj::None => type_error("'NoneType' object is not iterable"),
        o if super::core::views::is_view(o) => dispatch::iterate(o),
        o => not_ported(format!("cse of a {}", type_name(o))),
    };
    let own: Vec<Expr> = items
        .iter()
        .filter_map(|o| match o {
            Obj::Matrix(m) => Some(m.borrow().to_expr()),
            o => o.as_expr().cloned(),
        })
        .collect();
    let is_number = |o: &Obj| matches!(o, Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::Str(_));
    if own.len() < items.len() && !options.optimizations.is_empty() {
        if basic_optimizations && items.iter().any(is_number) {
            // (the first thing that sub_pre asks)
            raise(ErrorKind::AttributeError, "object has no attribute 'atoms'");
        }
        not_ported("cse of a Python object with optimizations");
    }
    let (r, reduced) = cse::cse(&own, options);
    if matches!(e, Obj::Set(v) if v.len() > 1) && !r.is_empty() {
        not_ported("cse of a set: the symbols follow its order, which is Python's");
    }
    let mut reduced = reduced.into_iter();
    let items = items
        .into_iter()
        .map(|o| match o {
            Obj::Expr(_) => expr(reduced.next().expect("one for each")),
            Obj::Matrix(m) => {
                let back = reduced.next().expect("one for each");
                let back = back.as_mat().expect("a matrix");
                matobj::wrap(back.convert(m.borrow().cls))
            }
            Obj::Entry(_) | Obj::Method(_) => not_ported("cse of this object"),
            o => o,
        })
        .collect();
    (pairs(r), Obj::list(items))
}

/// `_cse_homogeneous(exprs, **kwargs)`: the reduced expressions in the type
/// of `exprs`.
fn homogeneous(e: &Obj, cse: &dyn Fn(&Obj) -> Obj) -> Obj {
    let two = |o: &Obj| match dispatch::iterate(o).as_slice() {
        [r, e] => (r.clone(), e.clone()),
        _ => raise(ErrorKind::ValueError, "too many values to unpack"),
    };
    let (r, reduced) = match e {
        Obj::Str(_) => {
            let (r, reduced) = two(&homogeneous(&sympify(e), cse));
            let repr = dispatch::object("builtins.repr", false);
            (r, dispatch::call(&repr, vec![reduced], vec![]))
        }
        Obj::List(_) => two(&cse(e)),
        Obj::Tuple(_) => {
            let (r, reduced) = two(&cse(e));
            (r, Obj::tuple(dispatch::iterate(&reduced)))
        }
        Obj::Set(_) => {
            let (r, reduced) = two(&cse(e));
            (r, super::eval::new_set(dispatch::iterate(&reduced)))
        }
        Obj::Dict(d) => {
            let (keys, values): (Vec<Obj>, Vec<Obj>) = d.borrow().iter().cloned().unzip();
            let (r, reduced) = two(&cse(&Obj::list(values)));
            let items = keys.into_iter().zip(dispatch::iterate(&reduced)).collect();
            (r, Obj::Dict(Rc::new(std::cell::RefCell::new(items))))
        }
        e => {
            let answer = catch_kind(ErrorKind::TypeError, || {
                let (r, reduced) = two(&cse(e));
                match dispatch::iterate(&reduced).as_slice() {
                    [one] => (r, one.clone()),
                    _ => raise(ErrorKind::ValueError, "too many values to unpack"),
                }
            });
            // For example 'mpf' objects
            answer.unwrap_or_else(|| (Obj::list(vec![]), e.clone()))
        }
    };
    Obj::tuple(vec![r, reduced])
}

pub(super) const UNEVALUATED: &str = "sympy.simplify.cse_main.Unevaluated";

/// A value of the dict that `opt_cse` gives.
fn cse_node(node: &CseNode) -> Obj {
    let node = match node {
        CseNode::Basic(e) => return expr(e.clone()),
        CseNode::Unevaluated(node) => node,
    };
    let func = match node.func {
        C::Add => "sympy.core.add.Add",
        C::Mul => "sympy.core.mul.Mul",
        _ => "sympy.core.power.Pow",
    };
    let args = Obj::tuple(node.args.iter().map(cse_node).collect());
    let attributes = vec![("func", dispatch::object(func, true)), ("args", args)];
    Obj::Inst(Instance::new(UNEVALUATED, Obj::None, attributes))
}

/// `unevaluated.as_unevaluated_basic()`.
pub(super) fn unevaluated_method(i: &Instance, name: &str, args: &Args) -> Option<Obj> {
    if name != "as_unevaluated_basic" || !args.pos.is_empty() || !args.kw.is_empty() {
        return None;
    }
    let kw = vec![("evaluate".to_string(), Obj::Bool(false))];
    Some(eval::call(
        &i.get("func"),
        dispatch::iterate(&i.get("args")),
        kw,
    ))
}

/// `unevaluated.free_symbols`.
pub(super) fn unevaluated_free_symbols(i: &Instance) -> Obj {
    let args = dispatch::iterate(&i.get("args"));
    let all = (args.iter()).flat_map(|a| dispatch::iterate(&eval::getattr(a, "free_symbols")));
    eval::new_set(all.collect())
}

/// `str(unevaluated)`.
pub(super) fn unevaluated_text(i: &Instance) -> String {
    let args: Vec<String> = dispatch::iterate(&i.get("args"))
        .iter()
        .map(crate::physics::py::str)
        .collect();
    let func = crate::physics::py::str(&i.get("func"));
    format!("Uneval<{func}>({})", args.join(", "))
}

/// The object `EPath(path)`.
fn epath_object(path: &EPath) -> Obj {
    let int = |n: i64| Obj::Int(n.into());
    let bound = |n: Option<i64>| n.map_or(Obj::None, int);
    let names = |v: &[String]| Obj::list(v.iter().map(|s| Obj::str(s)).collect());
    let steps = path.steps().map(|(attributes, types, span)| {
        let span = match span {
            Span::All => Obj::None,
            Span::Index(i) => int(i),
            Span::Slice(a, b, c) => Obj::Slice(Rc::new((bound(a), bound(b), bound(c)))),
        };
        Obj::tuple(vec![names(attributes), names(types), span])
    });
    let steps = Obj::list(steps.collect());
    let attributes = vec![("_path", Obj::str(path.path())), ("_epath", steps)];
    Obj::Inst(Instance::new(EPATH, Obj::None, attributes))
}

pub(super) const EPATH: &str = "sympy.simplify.epathtools.EPath";

fn compile_path(path: Option<Obj>) -> EPath {
    let path = match path.expect("required") {
        Obj::Inst(i) if i.path() == EPATH => i.get("_path"),
        path => path,
    };
    EPath::new(&string(&path, "a path"))
}

/// The `args` and `kwargs` that `epath` and `use` hand on to a function.
fn extra_arguments(args: Option<Obj>, kwargs: Option<Obj>) -> (Vec<Obj>, Vec<(String, Obj)>) {
    let args = match given(args) {
        None => vec![],
        Some(Obj::Tuple(t)) => t.to_vec(),
        Some(Obj::List(l)) => l.borrow().clone(),
        Some(_) => not_ported("extra arguments that are not a tuple"),
    };
    let kwargs = match given(kwargs) {
        None => vec![],
        Some(Obj::Dict(d)) => d
            .borrow()
            .iter()
            .map(|(k, v)| (string(k, "a keyword"), v.clone()))
            .collect(),
        Some(_) => not_ported("keyword arguments that are not a dict"),
    };
    (args, kwargs)
}

/// A path goes through Python's containers as well as expressions.
impl PathValue for Obj {
    fn items(&self) -> Option<Vec<Obj>> {
        match self {
            Obj::Expr(e) => Some(exprs(ordered_args(e))),
            Obj::Tuple(t) => Some(t.to_vec()),
            Obj::List(l) => Some(l.borrow().clone()),
            Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) => None,
            o => not_ported(format!("an epath through a {}", type_name(o))),
        }
    }

    fn is_leaf(&self) -> bool {
        matches!(self, Obj::Expr(e) if e.is_Atom())
    }

    fn rebuild(&self, items: Vec<Obj>) -> Obj {
        match self {
            Obj::Expr(e) => expr(e.func(items.iter().map(eval::sympify_expr).collect())),
            Obj::List(_) => Obj::list(items),
            _ => Obj::tuple(items),
        }
    }

    fn has_attribute(&self, name: &str) -> bool {
        match self {
            Obj::Expr(e) => e.has_attribute(name),
            o if name == "__iter__" => match o {
                Obj::Tuple(_)
                | Obj::List(_)
                | Obj::Dict(_)
                | Obj::Set(_)
                | Obj::Str(_)
                | Obj::Bytes(_) => true,
                Obj::None
                | Obj::Bool(_)
                | Obj::Int(_)
                | Obj::Float(_)
                | Obj::Complex(..)
                | Obj::Ellipsis
                | Obj::Slice(_) => false,
                o => not_ported(format!("hasattr of a {}", type_name(o))),
            },
            o => not_ported(format!("hasattr of a {}", type_name(o))),
        }
    }

    fn has_type(&self, name: &str) -> bool {
        match self {
            Obj::Expr(e) => e.has_type(name),
            Obj::Bool(_) if name == "int" => true,
            Obj::UndefFunction(_) | Obj::Entry(_) => {
                not_ported(format!("the class of a {}", type_name(self)))
            }
            o => name == "object" || type_name(o) == name,
        }
    }
}

/// `epath_object.name(...)`.
pub(super) fn epath_method(i: &Instance, name: &str, args: &mut Args) -> Option<Obj> {
    if !i.is(EPATH) || !matches!(name, "select" | "apply") {
        return None;
    }
    let path = compile_path(Some(i.get("_path")));
    if name == "apply" {
        let [e, func, more, kwargs] = args.bind(["expr", "func", "args", "kwargs"], 2);
        let func = func.expect("required");
        return Some(path.apply(&e.expect("required"), &|v| {
            let (more, kwargs) = extra_arguments(more.clone(), kwargs.clone());
            eval::call(&func, [vec![v.clone()], more].concat(), kwargs)
        }));
    }
    let [e] = args.bind(["expr"], 1);
    Some(Obj::list(path.select(&e.expect("required"))))
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &["_random", "nsimplify"];

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        "_random" => {
            let [n, re_min, im_min, re_max, im_max] =
                args.bind(["n", "re_min", "im_min", "re_max", "im_max"], 0);
            let mut region = Region::from([-1.0, -1.0, 1.0, 1.0]);
            for (side, given) in region.0.iter_mut().zip([re_min, im_min, re_max, im_max]) {
                if let Some(given) = given {
                    *side = sympify_expr(&given);
                }
            }
            let n = given(n).map(|n| small(&n, "a number of digits"));
            random_value(e, n, &region).map_or(Obj::None, expr)
        }
        "nsimplify" => {
            args.pos.insert(0, expr(e.clone()));
            call_nsimplify(args)
        }
        _ => not_ported(format!("the method {name}")),
    }
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
