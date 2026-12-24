//! `sympy.plotting.utils`: the arguments of the plot functions.

use crate::compare::sorted_default;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::objects::tuple_of;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, class, f, sympify, tup, v};

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.utils.",
    function: |path, args| call(path.strip_prefix("sympy.plotting.utils.")?, args),
    ..ObjectArea::NONE
};

fn call(name: &str, args: &mut Args) -> Option<Obj> {
    let count = |n: Option<Obj>, default: usize| match n {
        None => default,
        Some(Obj::Int(n)) if n.as_usize().is_some() => n.as_usize().expect("just tested"),
        Some(_) => not_ported(format!("{name} with this number")),
    };
    Some(match name {
        "_get_free_symbols" => {
            let [exprs] = args.bind(["exprs"], 1);
            set(free_symbols(&v(exprs.expect("required"))))
        }
        "extract_solution" => {
            let [set_sol, n] = args.bind(["set_sol", "n"], 1);
            extract_solution(v(set_sol.expect("required")), count(n, 10)).0
        }
        "_plot_sympify" => {
            let [a] = args.bind(["args"], 1);
            plot_sympify(&v(a.expect("required"))).0
        }
        "_create_ranges" => {
            let [exprs, ranges, npar, _label, params] =
                args.bind(["exprs", "ranges", "npar", "label", "params"], 3);
            let (exprs, ranges) = (v(exprs.expect("required")), v(ranges.expect("required")));
            let params = v(params.unwrap_or(Obj::None));
            create_ranges(&exprs, &ranges, count(npar, 0), &params);
            ranges.0
        }
        "_is_range" => {
            let [r] = args.bind(["r"], 1);
            Obj::Bool(is_range(&v(r.expect("required"))))
        }
        "_unpack_args" => {
            args.no_more_keywords();
            let args: Vec<V> = args.pos.iter().map(v).collect();
            let (exprs, ranges, label, rendering_kw) = unpack_args(&args);
            tup(args![exprs, ranges, label, rendering_kw]).0
        }
        "_check_arguments" => {
            let params = v(args.take("params").unwrap_or(Obj::None));
            // (any other keyword is taken too: **kwargs)
            args.kw
                .retain(|(k, _)| matches!(&**k, "args" | "nexpr" | "npar"));
            let [a, nexpr, npar] = args.bind(["args", "nexpr", "npar"], 3);
            let a = v(a.expect("required"));
            check_arguments(&a, count(nexpr, 0), count(npar, 0), &params)
        }
        _ => return None,
    })
}

const TUPLE: &str = "sympy.core.containers.Tuple";

/// `isinstance(x, Tuple)`. (One that holds Python objects is an `Inst`.)
pub(super) fn is_tuple(x: &V) -> bool {
    match &x.0 {
        Obj::Inst(i) => i.is(TUPLE),
        _ => x.is_a(TUPLE),
    }
}

/// `callable(x)`
pub(super) fn callable(x: &V) -> bool {
    match &x.0 {
        Obj::Inst(i) => i.class.lookup("__call__").is_some(),
        x => x.callable(),
    }
}

/// `isinstance(x, (Expr, Relational, BooleanFunction))`
fn is_expression(x: &V) -> bool {
    x.is_a("sympy.core.expr.Expr")
        || x.is_a("sympy.core.relational.Relational")
        || x.is_a("sympy.logic.boolalg.BooleanFunction")
}

// Sets are lists without repeated items here, in no particular order.

fn set(items: Vec<V>) -> Obj {
    Obj::Set(std::rc::Rc::new(items.into_iter().map(|x| x.0).collect()))
}

/// `set().union(*sets)`
fn union(sets: impl IntoIterator<Item = V>) -> Vec<V> {
    distinct(sets.into_iter().flat_map(|s| s.items()))
}

fn distinct(items: impl IntoIterator<Item = V>) -> Vec<V> {
    let mut out: Vec<V> = vec![];
    for x in items {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

fn difference(a: &[V], b: &[V]) -> Vec<V> {
    a.iter().filter(|x| !b.contains(x)).cloned().collect()
}

/// `_get_free_symbols(exprs)`
fn free_symbols(exprs: &V) -> Vec<V> {
    let exprs = match exprs.0 {
        Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) => exprs.items(),
        _ => vec![exprs.clone()],
    };
    if exprs.iter().all(callable) {
        return vec![];
    }
    let atoms = |path: &str| {
        let sets: Vec<V> = exprs
            .iter()
            .map(|e| e.m("atoms", args![class(path)]))
            .collect();
        union(sets)
    };
    let mut free = atoms("sympy.tensor.indexed.Indexed");
    free.extend(atoms("sympy.core.function.AppliedUndef"));
    if free.is_empty() {
        union(exprs.iter().map(|e| e.attr("free_symbols")))
    } else {
        distinct(free)
    }
}

/// `extract_solution(set_sol, n)`
fn extract_solution(mut set_sol: V, n: usize) -> V {
    let images = set_sol.m("find", args![class("sympy.sets.fancysets.ImageSet")]);
    for im in images.members() {
        let (items, _) = dispatch::iterate_some(&im.0, n);
        if items.len() < n {
            not_ported("extract_solution: the StopIteration of a finite ImageSet");
        }
        set_sol = set_sol.m("subs", args![im, f("FiniteSet", items)]);
    }
    set_sol
}

/// `_plot_sympify(args)`
pub(super) fn plot_sympify(a: &V) -> V {
    if a.is_a("sympy.core.expr.Expr") {
        return a.clone();
    }
    let one = |a: V| match &a.0 {
        // Tuple(*_plot_sympify(a), sympify=False)
        Obj::List(_) | Obj::Tuple(_) => {
            let items = plot_sympify(&a).items();
            tuple_of(items.into_iter().map(|x| x.0).collect())
        }
        Obj::Str(_) | Obj::Dict(_) => a.0,
        // a vector of sympy.physics.vector
        Obj::Inst(i) if i.class_name() == "Vector" => a.0,
        _ if callable(&a) => a.0,
        a => sympify(a).0,
    };
    v(a.items().into_iter().map(one).collect::<Vec<Obj>>())
}

/// `Tuple(symbol, -10, 10)`
fn default_range(symbol: &V) -> V {
    f("Tuple", args![symbol, -10, 10])
}

/// `_create_ranges(exprs, ranges, npar, label, params)`, which adds to the
/// list `ranges`.
fn create_ranges(exprs: &V, ranges: &V, npar: usize, params: &V) {
    let error = |what: &str| -> ! { raise(ErrorKind::ValueError, what) };
    let mut free = free_symbols(exprs);
    if !params.is_none() {
        free = difference(&free, &params.items());
    }
    if free.len() > npar {
        error("Too many free symbols.");
    }
    let given = ranges.items();
    if given.len() > npar {
        error("Too many ranges.");
    }
    let symbols_of = |ranges: &[V]| distinct(ranges.iter().map(|r| r.at(0)));
    let rfs = symbols_of(&given);
    if rfs.len() != given.len() {
        error("Multiple ranges with the same symbol");
    }
    if given.len() < npar {
        let mut symbols = difference(&free, &rfs);
        if symbols.len() > 1 {
            // SymPy goes through a set here, so the order changes from run
            // to run; this is one of them.
            let mut sorted: Vec<Expr> = symbols.iter().map(V::expr).collect();
            sorted_default(&mut sorted);
            symbols = sorted.iter().map(v).collect();
        }
        for s in &symbols {
            ranges.push(default_range(s));
        }
        for _ in given.len() + symbols.len()..npar {
            ranges.push(default_range(&f("Dummy", vec![])));
        }
    }
    if free.len() == npar && !difference(&free, &symbols_of(&ranges.items())).is_empty() {
        error("Incompatible free symbols of the expressions with the ranges.");
    }
}

/// `_is_range(r)`
fn is_range(r: &V) -> bool {
    if !is_tuple(r) {
        return false;
    }
    let items = r.items();
    let number = |x: &V| !matches!(x.0, Obj::Str(_)) && x.attr("is_number").truthy();
    items.len() == 3 && number(&items[1]) && number(&items[2])
}

fn is_str(x: &V) -> bool {
    matches!(x.0, Obj::Str(_))
}

fn is_dict(x: &V) -> bool {
    matches!(x.0, Obj::Dict(_))
}

/// The first item that passes `test`, or `None`.
fn first(items: &[V], test: fn(&V) -> bool) -> V {
    let found = items.iter().find(|x| test(x)).cloned();
    found.unwrap_or(V(Obj::None))
}

/// `_unpack_args(*args)`: expressions, ranges, label and rendering keywords.
fn unpack_args(args: &[V]) -> (Vec<V>, Vec<V>, V, V) {
    let (ranges, others): (Vec<V>, Vec<V>) = args.iter().cloned().partition(is_range);
    let exprs = others
        .into_iter()
        .filter(|a| !(is_str(a) || is_dict(a) || a.is_none()))
        .collect();
    (exprs, ranges, first(args, is_str), first(args, is_dict))
}

/// `_check_arguments(args, nexpr, npar, params=params)`
pub(super) fn check_arguments(all: &V, nexpr: usize, npar: usize, params: &V) -> Obj {
    if !all.truthy() {
        return Obj::list(vec![]);
    }
    let args = all.items();
    let mut output: Vec<Obj> = vec![];
    let mut put = |exprs: &[V], ranges: Vec<V>, label: &V, rendering_kw: &V| {
        let mut row = exprs.to_vec();
        row.extend(ranges);
        row.extend([label.clone(), rendering_kw.clone()]);
        output.push(tup(row.into_iter().map(|x| x.0).collect()).0);
    };
    if args.iter().take(nexpr).all(is_expression) {
        // one or more expressions over the same ranges
        let (exprs, ranges, label, rendering_kw) = unpack_args(&args);
        // (SymPy works out the free symbols of all of them here)
        exprs.iter().for_each(|e| {
            e.attr("free_symbols");
        });
        let ranges = v(ranges);
        create_ranges(&v(exprs.clone()), &ranges, npar, params);
        let mut row = |exprs: &[V]| put(exprs, ranges.items(), &label, &rendering_kw);
        if nexpr > 1 && exprs.len() == nexpr {
            // one curve
            row(&exprs);
        } else {
            for expr in &exprs {
                if is_expression(expr) {
                    row(std::slice::from_ref(expr));
                } else {
                    row(&expr.items());
                }
            }
        }
        return Obj::list(output);
    }
    // several expressions, each with its own ranges and label
    let (_, ranges, label, rendering_kw) = unpack_args(&args);
    let keywords = if rendering_kw.is_none() {
        0
    } else {
        rendering_kw.len()
    };
    let n = ranges.len() + usize::from(!label.is_none() && label.truthy()) + keywords;
    let left = &args[..args.len().saturating_sub(n)];
    let is_sequence = |x: &V| matches!(x.0, Obj::List(_) | Obj::Tuple(_)) || is_tuple(x);
    let new_args: Vec<Vec<V>> = match left.first() {
        None => raise(ErrorKind::IndexError, "list index out of range"),
        Some(x) if !is_sequence(x) => vec![left.to_vec()],
        Some(_) => left.iter().map(V::items).collect(),
    };
    for arg in new_args {
        // (an empty label is no label only when it is the common one)
        let label = match first(&arg, is_str) {
            x if x.is_none() && label.truthy() => label.clone(),
            x => x,
        };
        let mut r: Vec<V> = arg.iter().filter(|a| is_range(a)).cloned().collect();
        if r.is_empty() {
            r = ranges.clone();
        }
        let rend_kw = match first(&arg, is_dict) {
            x if x.is_none() => rendering_kw.clone(),
            x => x,
        };
        if arg.len() < nexpr {
            raise(ErrorKind::IndexError, "tuple index out of range");
        }
        let arg = &arg[..nexpr];
        if !arg.iter().any(callable) {
            arg.iter().for_each(|a| {
                a.attr("free_symbols");
            });
        }
        if r.len() != npar {
            let ranges = v(r);
            create_ranges(&v(arg.to_vec()), &ranges, npar, params);
            r = ranges.items();
        }
        put(arg, r, &label, &rend_kw);
    }
    Obj::list(output)
}
