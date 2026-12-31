//! Routes of `simplify.powsimp`, `radsimp` and `sqrtdenest`: see [`super::routes`].

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::powsimp::{self, Combine, PowsimpOptions};
use crate::radsimp::{self, CollectOptions, Collected, Exact};
use crate::sqrtdenest;

use super::calls::expand_hints;
use super::eval::{self, Args, index, sympify_expr, type_name};
use super::pyobj::Obj;
use super::routes::{basic, dict, expr, expr_items, exprs, flag, given, pair, small, sympified};

/// `f(expr)` for a callable `f` given as an argument.
fn callback(f: &Obj) -> impl Fn(&Expr) -> Expr {
    move |e| match eval::call(f, vec![expr(e.clone())], vec![]) {
        Obj::Expr(e) => e,
        o => not_ported(format!("a func that returns a {}", type_name(&o))),
    }
}

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.simplify.radsimp.") {
        return radsimp_function(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.simplify.sqrtdenest.") {
        return sqrtdenest_function(name, args);
    }
    Ok(match target {
        "sympy.simplify.powsimp.powsimp" => powsimp(args),
        "sympy.simplify.powsimp.powdenest" => {
            let [e, force, polar] = args.bind(["eq", "force", "polar"], 1);
            let (force, polar) = (flag(force, false), flag(polar, false));
            expr(powsimp::powdenest_with(&sympified(e), force, polar))
        }
        _ => return Err(args),
    })
}

fn powsimp(mut args: Args) -> Obj {
    let [e, deep, combine, force, measure] =
        args.bind(["expr", "deep", "combine", "force", "measure"], 1);
    let combine = match &combine {
        None => Combine::All,
        Some(Obj::Str(t)) => match &**t {
            "all" => Combine::All,
            "base" => Combine::Base,
            "exp" => Combine::Exp,
            _ => not_ported("powsimp with this combine"),
        },
        Some(_) => not_ported("powsimp with this combine"),
    };
    let measured = |b: &Expr, q: &Expr| {
        let f = measure.as_ref().expect("called with a measure only");
        let v = eval::call(f, vec![pair(b.clone(), q.clone())], vec![]);
        match index(&v).and_then(|i| i.as_i64()) {
            Some(i) => i,
            None => not_ported("powsimp with a measure that is no small integer"),
        }
    };
    let options = PowsimpOptions {
        deep: flag(deep, false),
        combine,
        force: flag(force, false),
        measure: measure.is_some().then_some(&measured),
    };
    expr(powsimp::powsimp_with(&sympified(e), options))
}

/// `f(list(items))` for a Python set `items`: its order is that of the hash
/// seed, so there is an answer only when `f` gives the same one for all.
fn any_order(items: &[Obj], f: &dyn Fn(Vec<Obj>) -> Obj) -> Obj {
    if items.len() > 4 {
        not_ported("a function of a set in the order of its hash values");
    }
    let mut orders: Vec<Vec<Obj>> = vec![vec![]];
    for item in items {
        orders = orders
            .iter()
            .flat_map(|v| {
                (0..=v.len()).map(|i| {
                    let mut v = v.clone();
                    v.insert(i, item.clone());
                    v
                })
            })
            .collect();
    }
    let mut answers = orders.into_iter().map(f);
    let first = answers.next().expect("one order at least");
    if !answers.all(|a| eval::py_eq(&a, &first)) {
        not_ported("a function of a set in the order of its hash values");
    }
    first
}

fn collect(mut args: Args) -> Obj {
    let [e, syms, func, evaluate, exact, order] = args.bind(
        [
            "expr",
            "syms",
            "func",
            "evaluate",
            "exact",
            "distribute_order_term",
        ],
        2,
    );
    let func = given(func);
    let func = func.as_ref().map(callback);
    let options = CollectOptions {
        func: func.as_ref().map(|f| f as &dyn Fn(&Expr) -> Expr),
        evaluate: given(evaluate).map(|v| v.truthy()),
        exact: match exact {
            None => Exact::No,
            Some(Obj::None) => Exact::Containing,
            Some(v) => v.truthy().into(),
        },
        distribute_order_term: flag(order, true),
    };
    let e = sympified(e);
    let run = |syms: &[Expr]| match radsimp::collect_with(&e, syms, &options) {
        Collected::Expr(e) => expr(e),
        Collected::Dict(d) => dict(
            d.iter().map(|(k, v)| (k.clone(), expr(v.clone()))),
            Obj::Expr,
        ),
    };
    // syms = [sympify(i) for i in (syms if iterable(syms) else [syms])]
    match syms.expect("required") {
        Obj::Set(v) => any_order(&v.to_vec(), &|v| {
            run(&v.iter().map(sympify_expr).collect::<Vec<_>>())
        }),
        Obj::Dict(d) => {
            let keys: Vec<Expr> = d.borrow().iter().map(|(k, _)| sympify_expr(k)).collect();
            run(&keys)
        }
        Obj::Expr(e) if e.is_a(Tag::Set) => not_ported("collect with a SymPy set"),
        Obj::Expr(e) if e.is_cls(C::Tuple) => run(e.args()),
        o @ (Obj::List(_) | Obj::Tuple(_)) => run(&expr_items(&o, "collect")),
        o => run(&[sympify_expr(&o)]),
    }
}

/// `sympy.simplify.radsimp.<name>(*args)`.
fn radsimp_function(name: &str, mut args: Args) -> Result<Obj, Args> {
    // f(expr, **hints)
    let expanded = |f: fn(&Expr, bool, &crate::functions::Hints) -> Expr, args: Args| {
        let [e] = args.pos.as_slice() else {
            raise(ErrorKind::TypeError, "one positional argument expected");
        };
        let e = eval::sympify_expr(e);
        let (deep, hints) = expand_hints(args.kw);
        expr(f(&e, deep, &hints))
    };
    Ok(match name {
        "fraction" => {
            let [e, exact] = args.bind(["expr", "exact"], 1);
            let (n, d) = radsimp::fraction(&sympified(e), flag(exact, false));
            pair(n, d)
        }
        "numer" | "denom" => {
            let [e, exact] = args.bind(["expr", "exact"], 1);
            let (n, d) = radsimp::fraction(&sympified(e), flag(exact, false));
            expr(if name == "numer" { n } else { d })
        }
        "fraction_expand" => expanded(radsimp::fraction_expand, args),
        "numer_expand" => expanded(radsimp::numer_expand, args),
        "denom_expand" => expanded(radsimp::denom_expand, args),
        "collect" => collect(args),
        "rcollect" => {
            if args.pos.is_empty() {
                raise(ErrorKind::TypeError, "missing argument: 'expr'");
            }
            args.no_more_keywords();
            let e = basic(Some(args.pos.remove(0)), name);
            expr(radsimp::rcollect(&e, &args.sympify()))
        }
        "collect_sqrt" => {
            let [e, evaluate] = args.bind(["expr", "evaluate"], 1);
            let e = basic(e, name);
            let evaluate = given(evaluate).map(|v| v.truthy());
            if evaluate.unwrap_or_else(crate::ctx::evaluate) {
                expr(radsimp::collect_sqrt(&e))
            } else {
                let (terms, count) = radsimp::collect_sqrt_terms(&e);
                Obj::tuple(vec![Obj::tuple(exprs(terms)), Obj::Int(count.into())])
            }
        }
        "collect_abs" => {
            let [e] = args.bind(["expr"], 1);
            expr(radsimp::collect_abs(&basic(e, name)))
        }
        "collect_const" => {
            let numbers = flag(args.take("Numbers"), true);
            args.no_more_keywords();
            if args.pos.is_empty() {
                raise(ErrorKind::TypeError, "missing argument: 'expr'");
            }
            let e = basic(Some(args.pos.remove(0)), name);
            expr(radsimp::collect_const(&e, &args.sympify(), numbers))
        }
        "radsimp" => {
            let [e, symbolic, max_terms] = args.bind(["expr", "symbolic", "max_terms"], 1);
            let max_terms = match max_terms {
                None => radsimp::MaxTerms::Count(4),
                Some(Obj::Expr(m)) if !m.is_Integer() => radsimp::MaxTerms::Object(m),
                // (an int is greater than a float f when it is greater than
                // floor(f); never than nan or inf)
                Some(Obj::Float(f)) if f.is_nan() || f >= usize::MAX as f64 => {
                    radsimp::MaxTerms::Count(usize::MAX)
                }
                Some(Obj::Float(f)) => radsimp::MaxTerms::Count(f.max(0.0).floor() as usize),
                Some(n) => radsimp::MaxTerms::Count(small(&n, "max_terms").max(0) as usize),
            };
            let e = basic(e, name);
            expr(radsimp::radsimp_with(&e, flag(symbolic, true), &max_terms))
        }
        "rad_rationalize" => {
            let [num, den] = args.bind(["num", "den"], 2);
            let (n, d) = radsimp::rad_rationalize(&basic(num, name), &basic(den, name));
            pair(n, d)
        }
        "split_surds" => {
            let [e] = args.bind(["expr"], 1);
            let (g, a, b) = radsimp::split_surds(&basic(e, name));
            Obj::tuple(exprs(vec![g, a, b]))
        }
        _ => return Err(args),
    })
}

/// `sympy.simplify.sqrtdenest.<name>(*args)`.
fn sqrtdenest_function(name: &str, mut args: Args) -> Result<Obj, Args> {
    let optional = |e: Option<Expr>| e.map_or(Obj::None, expr);
    Ok(match name {
        "sqrtdenest" => {
            let [e, max_iter] = args.bind(["expr", "max_iter"], 1);
            let max_iter = max_iter.map_or(3, |n| small(&n, "max_iter").max(0) as usize);
            expr(sqrtdenest::sqrtdenest(&sympified(e), max_iter))
        }
        "is_sqrt" | "is_algebraic" => {
            let [e] = args.bind(["expr"], 1);
            let e = basic(e, name);
            Obj::Bool(if name == "is_sqrt" {
                sqrtdenest::is_sqrt(&e)
            } else {
                sqrtdenest::is_algebraic(&e)
            })
        }
        "sqrt_depth" => {
            let [e] = args.bind(["p"], 1);
            Obj::Int(sqrtdenest::sqrt_depth(&basic(e, name)).into())
        }
        "_subsets" => {
            let [n] = args.bind(["n"], 1);
            let n = small(&n.expect("required"), "_subsets");
            if n > 20 {
                not_ported("_subsets of this size");
            }
            let row = |v: Vec<bool>| {
                Obj::list(v.iter().map(|b| Obj::Int(i64::from(*b).into())).collect())
            };
            let rows = sqrtdenest::subsets(n.max(0) as usize).into_iter().map(row);
            Obj::list(rows.collect())
        }
        "_sqrt_match" => {
            let [e] = args.bind(["p"], 1);
            let found = sqrtdenest::sqrt_match(&basic(e, name));
            Obj::list(found.map_or(vec![], |m| exprs(vec![m.a, m.b, m.r])))
        }
        "_sqrtdenest_rec" => {
            let [e] = args.bind(["expr"], 1);
            match sqrtdenest::sqrtdenest_rec(&basic(e, name)) {
                Ok(e) => expr(e),
                Err(_) => raise(ErrorKind::SqrtdenestStopIteration, ""),
            }
        }
        "_sqrt_symbolic_denest" => {
            let [a, b, r] = args.bind(["a", "b", "r"], 3).map(sympified);
            optional(sqrtdenest::sqrt_symbolic_denest(&a, &b, &r))
        }
        "_sqrt_numeric_denest" => {
            let [a, b, r, d2] = args.bind(["a", "b", "r", "d2"], 4).map(sympified);
            optional(sqrtdenest::sqrt_numeric_denest(&a, &b, &r, &d2))
        }
        "sqrt_biquadratic_denest" => {
            let [e, a, b, r, d2] = args.bind(["expr", "a", "b", "r", "d2"], 5).map(sympified);
            optional(sqrtdenest::sqrt_biquadratic_denest(&e, &a, &b, &r, &d2))
        }
        _ => return Err(args),
    })
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &["collect", "normal", "powsimp", "radsimp", "separate"];

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if name == "normal" {
        let [] = args.bind([], 0);
        return expr(e.normal());
    }
    args.pos.insert(0, expr(e.clone()));
    match name {
        "collect" => {
            // def collect(self, syms, func=None, evaluate=True, ...)
            if args.pos.len() < 4 && !args.kw.iter().any(|(k, _)| k == "evaluate") {
                args.kw.push(("evaluate".to_string(), Obj::Bool(true)));
            }
            collect(args)
        }
        "powsimp" => powsimp(args),
        "radsimp" => {
            radsimp_function(name, args).unwrap_or_else(|_| unreachable!("radsimp is routed"))
        }
        "separate" => {
            let [e, deep, force] = args.bind(["self", "deep", "force"], 1);
            let e = basic(e, name);
            let (deep, force) = (flag(deep, false), flag(force, false));
            expr(crate::expand::expand_power_base(&e, deep, force))
        }
        _ => not_ported(format!("the method {name}")),
    }
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
