//! Routes of `simplify.cse_main`, `cse_opts`, `epathtools` and `traversaltools`: see [`super::routes`].

use std::rc::Rc;

use crate::cse::{self, CseOptions, Optimization, Order, Replacement, Transformation};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;

use super::dispatch;
use super::eval::{Args, sympify, sympify_expr, type_error, type_name};
use super::pyobj::Obj;
use super::routes::{basic, expr, exprs, given, pair, small, string};

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.simplify.cse_main.cse" => call_cse(args),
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
            let (rv, esyms) = cse::cse_release_variables(&replacements(&r), &expressions(&e));
            let rv = rv
                .into_iter()
                .map(|(s, x)| Obj::tuple(vec![expr(s), x.map_or(Obj::None, expr)]))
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
        "sympy.utilities.iterables.numbered_symbols" => numbered_symbols(args),
        "sympy.simplify.cse_opts.sub_pre" => {
            let [e] = args.bind(["e"], 1);
            expr(cse::sub_pre(&basic(e, "sub_pre")))
        }
        "sympy.simplify.cse_opts.sub_post" => {
            let [e] = args.bind(["e"], 1);
            expr(cse::sub_post(&basic(e, "sub_post")))
        }
        _ => return Err(args),
    })
}

/// How many symbols of the endless generator `numbered_symbols()` a list
/// has.
const NUMBERED: i64 = 100;

/// `numbered_symbols(prefix, cls, start, exclude, *args, **assumptions)`:
/// the first ones.
fn numbered_symbols(mut args: Args) -> Obj {
    let [prefix, cls, start, exclude] = {
        let known = |k: &str| matches!(k, "prefix" | "cls" | "start" | "exclude");
        let assumptions: Vec<_> = args.kw.extract_if(.., |(k, _)| !known(k)).collect();
        let bound = args.bind(["prefix", "cls", "start", "exclude"], 0);
        args.kw = assumptions;
        bound
    };
    let prefix = prefix.map_or_else(|| "x".to_string(), |p| string(&p, "a prefix"));
    let cls = given(cls).unwrap_or_else(|| dispatch::object("sympy.core.symbol.Symbol", true));
    let start = start.map_or(0, |s| small(&s, "start"));
    let exclude = given(exclude).map_or_else(Vec::new, |e| expressions(&e));
    let symbols = (start..start + NUMBERED)
        .map(|i| {
            dispatch::call(
                &cls,
                vec![Obj::str(&format!("{prefix}{i}"))],
                args.kw.clone(),
            )
        })
        .filter(|o| !o.as_expr().is_some_and(|e| exclude.contains(e)));
    Obj::list(symbols.collect())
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
            symbols: given(symbols.clone()).map(|v| {
                let names = dispatch::iterate(&v).into_iter();
                Box::new(names.map(|o| basic(Some(o), "cse symbols"))) as cse::Symbols
            }),
            optimizations: match given(optimizations.clone()) {
                None => vec![],
                Some(Obj::Str(t)) if &*t == "basic" => cse::basic_optimizations(),
                Some(o) => read_optimizations(&o),
            },
            order: match &order {
                Some(Obj::Str(t)) if &**t == "none" => Order::None,
                _ => Order::Canonical,
            },
            ignore: ignore.as_ref().map_or_else(Vec::new, expressions),
        };
        let (r, e) = cse_list(e, options);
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
fn cse_list(e: &Obj, options: CseOptions) -> (Obj, Obj) {
    let items = match e {
        Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) => vec![sympify(e)],
        Obj::Expr(_) => vec![e.clone()],
        Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) => dispatch::iterate(e),
        Obj::Set(v) if v.len() < 2 => v.to_vec(),
        Obj::None => type_error("'NoneType' object is not iterable"),
        // (a set's order is Python's)
        o => not_ported(format!("cse of a {}", type_name(o))),
    };
    let own: Vec<Expr> = items.iter().filter_map(|o| o.as_expr().cloned()).collect();
    if own.len() < items.len() && !options.optimizations.is_empty() {
        not_ported("cse of a Python object with optimizations");
    }
    let (r, reduced) = cse::cse(&own, options);
    let mut reduced = reduced.into_iter();
    let items = items
        .into_iter()
        .map(|o| match o {
            Obj::Expr(_) => expr(reduced.next().expect("one for each")),
            // (matrices have elements that cse would look at)
            Obj::Entry(_) | Obj::Method(_) => not_ported("cse of this object"),
            o => o,
        })
        .collect();
    let r = r.into_iter().map(|(k, v)| pair(k, v)).collect();
    (Obj::list(r), Obj::list(items))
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

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[];

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
