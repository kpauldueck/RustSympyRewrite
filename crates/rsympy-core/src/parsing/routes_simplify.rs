//! The functions of `sympy.simplify` by name, beyond [`super::routes`]:
//! `radsimp` and its relatives, `sqrtdenest`, `posify`.

use crate::cse;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::powsimp;
use crate::radsimp;
use crate::sqrtdenest;

use super::calls;
use super::dispatch;
use super::eval::{Args, sympify_expr, type_name};
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_gaps::{dict, expr, exprs, int, pair};

fn one(mut args: Args, name: &'static str) -> Expr {
    let [e] = args.bind([name], 1);
    sympify_expr(&e.expect("required"))
}

/// `simplify(expr)` where nothing is left to do: `expr` is an atom, or a
/// matrix of atoms. The rest of `simplify` is not ported.
fn simplify_simple(args: &Args) -> Option<Obj> {
    let ([o], []) = (&args.pos[..], &args.kw[..]) else {
        return None;
    };
    let atom = |e: &Expr| e.args().is_empty() && e.is_a(Tag::Expr);
    let o = super::eval::sympify(o);
    match super::matobj::matrix(&o) {
        // MatrixBase._eval_simplify: each entry, in a new matrix
        Some(m) => m.flat().iter().all(atom).then(|| super::matobj::wrap(m)),
        None => atom(o.as_expr()?).then_some(o),
    }
}

/// `trigsimp(expr)` and `trigsimp(expr, recursive=True)` (which the default
/// method ignores) without trigonometric or hyperbolic functions: `futrig`
/// leaves that alone. The rest of `trigsimp` is not ported.
fn trigsimp_simple(args: &Args) -> Option<Obj> {
    let [Obj::Expr(e)] = &args.pos[..] else {
        return None;
    };
    let plain = e.is_a(Tag::Expr)
        && args.kw.iter().all(|(k, _)| k == "recursive")
        && !e.has_a(Tag::TrigonometricFunction)
        && !e.has_a(Tag::HyperbolicFunction);
    plain.then(|| args.pos[0].clone())
}

/// Calls the SymPy function called `target`.
pub(super) fn function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.simplify.") else {
        return Err(args);
    };
    if name == "simplify.simplify" {
        return simplify_simple(&args).ok_or(args);
    }
    if name == "trigsimp.trigsimp" {
        return trigsimp_simple(&args).ok_or(args);
    }
    Ok(match name {
        "radsimp.radsimp" => {
            let [e, symbolic, max_terms] = args.bind(["expr", "symbolic", "max_terms"], 1);
            let max_terms = match max_terms {
                None => 4,
                Some(Obj::Int(i)) => i.as_i64().unwrap_or(i64::MAX),
                Some(o) => not_ported(format!("radsimp with max_terms a {}", type_name(&o))),
            };
            let e = sympify_expr(&e.expect("required"));
            expr(radsimp::radsimp(&e, flag(symbolic, true), max_terms))
        }
        "radsimp.rad_rationalize" => {
            let [n, d] = args.bind(["num", "den"], 2).map(|e| e.expect("required"));
            let (n, d) = radsimp::rad_rationalize(&sympify_expr(&n), &sympify_expr(&d));
            pair(n, d)
        }
        "radsimp.split_surds" => {
            let (g, a, b) = radsimp::split_surds(&one(args, "expr"));
            Obj::tuple(vec![expr(g), expr(a), expr(b)])
        }
        "radsimp._split_gcd" => {
            args.no_more_keywords();
            let v: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            let (g, b1, b2) = radsimp::split_gcd(&v);
            Obj::tuple(vec![expr(g), Obj::list(exprs(b1)), Obj::list(exprs(b2))])
        }
        "radsimp.rcollect" => {
            args.no_more_keywords();
            let v: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            expr(radsimp::rcollect(&v[0], &v[1..]))
        }
        "radsimp.collect_abs" => expr(radsimp::collect_abs(&one(args, "expr"))),
        "radsimp.collect_sqrt" => {
            let [e, evaluate] = args.bind(["expr", "evaluate"], 1);
            let e = sympify_expr(&e.expect("required"));
            if given(evaluate).map_or_else(crate::ctx::evaluate, |v| v.truthy()) {
                expr(radsimp::collect_sqrt(&e))
            } else {
                let (terms, n) = radsimp::collect_sqrt_terms(&e);
                Obj::tuple(vec![Obj::tuple(exprs(terms)), int(n)])
            }
        }
        "radsimp.collect_const" => {
            let numbers = flag(args.take("Numbers"), true);
            args.no_more_keywords();
            let v: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            expr(radsimp::collect_const(&v[0], &v[1..], numbers))
        }
        "radsimp.fraction_expand" | "radsimp.expand_fraction" => {
            let e = args.pos[0].clone();
            expand(&e, args, "frac")
        }
        "radsimp.numer_expand" | "radsimp.expand_numer" => {
            let (n, d) = parts(&args);
            let n = sympify_expr(&expand(&expr(n), args, "numer"));
            expr(crate::ops::div(&n, &d))
        }
        "radsimp.denom_expand" | "radsimp.expand_denom" => {
            let (n, d) = parts(&args);
            let d = sympify_expr(&expand(&expr(d), args, "denom"));
            expr(crate::ops::div(&n, &d))
        }
        "sqrtdenest.sqrtdenest" => {
            let [e, max_iter] = args.bind(["expr", "max_iter"], 1);
            let n = match max_iter {
                None => 3,
                Some(Obj::Int(i)) => i.as_i64().unwrap_or(i64::MAX),
                Some(o) => not_ported(format!("sqrtdenest with max_iter a {}", type_name(&o))),
            };
            expr(sqrtdenest::sqrtdenest(
                &sympify_expr(&e.expect("required")),
                n,
            ))
        }
        "sqrtdenest.is_sqrt" => Obj::Bool(sqrtdenest::is_sqrt(&one(args, "expr"))),
        "sqrtdenest.is_algebraic" => Obj::Bool(sqrtdenest::is_algebraic(&one(args, "p"))),
        "sqrtdenest.sqrt_depth" => int(sqrtdenest::sqrt_depth(&one(args, "p"))),
        "sqrtdenest._sqrt_match" => {
            let v = sqrtdenest::sqrt_match(&one(args, "p"));
            Obj::list(v.map_or_else(Vec::new, |v| exprs(v.to_vec())))
        }
        "sqrtdenest._subsets" => {
            let n = match args.pos.first() {
                Some(Obj::Int(i)) => i.as_i64().filter(|n| (1..20).contains(n)),
                _ => None,
            };
            let Some(n) = n else {
                not_ported("_subsets of this");
            };
            let sets = sqrtdenest::subsets(n as usize).into_iter();
            Obj::list(
                sets.map(|v| Obj::list(v.into_iter().map(int).collect()))
                    .collect(),
            )
        }
        "cse_opts.sub_pre" => expr(crate::simplify::sub_pre(&one(args, "e"))),
        "cse_opts.sub_post" => expr(crate::simplify::sub_post(&one(args, "e"))),
        "cse_main.preprocess_for_cse" | "cse_main.postprocess_for_cse" => {
            let [e, o] = args
                .bind(["expr", "optimizations"], 2)
                .map(|o| o.expect("required"));
            let (e, o) = (sympify_expr(&e), optimizations(Some(o)));
            expr(if name.ends_with("preprocess_for_cse") {
                cse::preprocess(&e, &o)
            } else {
                cse::postprocess(&e, &o)
            })
        }
        "cse_main.reps_toposort" => {
            let [r] = args.bind(["r"], 1);
            toposorted(replacements(&r.expect("required")))
        }
        "cse_main.cse_separate" => {
            let [r, e] = args.bind(["r", "e"], 2).map(|o| o.expect("required"));
            cse_separate(&r, &e)
        }
        "cse_main.cse_release_variables" => {
            let [r, e] = args.bind(["r", "e"], 2).map(|o| o.expect("required"));
            cse_release_variables(&r, &e)
        }
        "cse_main.cse" => run_cse(args),
        "simplify.posify" => {
            let [e] = args.bind(["eq"], 1);
            let (new, back) = match e.expect("required") {
                Obj::List(l) => {
                    let v: Vec<Expr> = l.borrow().iter().map(sympify_expr).collect();
                    let (v, back) = powsimp::posify_seq(&v);
                    (Obj::list(exprs(v)), back)
                }
                Obj::Tuple(_) => not_ported("posify of a tuple"),
                e => {
                    let (e, back) = powsimp::posify(&sympify_expr(&e));
                    (expr(e), back)
                }
            };
            let back = back.into_iter().map(|(k, v)| (expr(k), expr(v)));
            Obj::tuple(vec![new, dict(back.collect())])
        }
        _ => return Err(args),
    })
}

/// `fraction(expr, exact=hints.get('exact', False))`.
fn parts(args: &Args) -> (Expr, Expr) {
    let exact = args.kw.iter().find(|(k, _)| k == "exact");
    let exact = exact.is_some_and(|(_, v)| v.truthy());
    crate::exprtools::fraction(&sympify_expr(&args.pos[0]), exact)
}

/// `e.expand(hint=True, **hints)`.
fn expand(e: &Obj, mut args: Args, hint: &str) -> Obj {
    args.pos.clear();
    args.kw.insert(0, (hint.into(), Obj::Bool(true)));
    calls::call_method(e, "expand", args)
}

/// A list of `(symbol, expression)` pairs.
fn replacements(r: &Obj) -> Vec<(Expr, Expr)> {
    let items = dispatch::iterate(r);
    let two = |o: &Obj| match &dispatch::iterate(o)[..] {
        [a, b] => (sympify_expr(a), sympify_expr(b)),
        _ => not_ported("a replacement that is no pair"),
    };
    items.iter().map(two).collect()
}

fn pairs(v: Vec<(Expr, Expr)>) -> Obj {
    Obj::list(v.into_iter().map(|(a, b)| pair(a, b)).collect())
}

/// `cse_separate(r, e)`.
fn cse_separate(r: &Obj, e: &Obj) -> Obj {
    let mut r = replacements(r);
    let mut rest = Vec::new();
    for w in dispatch::iterate(e) {
        match w.as_expr() {
            Some(w) if w.is_cls(C::Equality) && w.arg(0).is_Symbol() => {
                r.push((w.arg(0).clone(), w.arg(1).clone()));
            }
            _ => rest.push(w),
        }
    }
    Obj::list(vec![toposorted(r), Obj::list(rest)])
}

/// `reps_toposort(r)`: its `sympify(r)` makes Tuples of the pairs.
fn toposorted(r: Vec<(Expr, Expr)>) -> Obj {
    let sorted = cse::reps_toposort(r).into_iter();
    let tuple = |(a, b)| expr(crate::containers::tuple(vec![a, b]));
    Obj::list(sorted.map(tuple).collect())
}

/// `cse_release_variables(r, e)`.
fn cse_release_variables(r: &Obj, e: &Obj) -> Obj {
    if !r.truthy() {
        return Obj::tuple(vec![r.clone(), e.clone()]);
    }
    let e: Vec<Expr> = dispatch::iterate(e).iter().map(sympify_expr).collect();
    let (rv, esyms) = cse::cse_release_variables(&replacements(r), e);
    let step = |(a, b): (Expr, Option<Expr>)| Obj::tuple(vec![expr(a), b.map_or(Obj::None, expr)]);
    Obj::tuple(vec![
        Obj::list(rv.into_iter().map(step).collect()),
        Obj::tuple(exprs(esyms)),
    ])
}

/// The `optimizations` argument of `cse`.
fn optimizations(o: Option<Obj>) -> Vec<cse::Optimization<'static>> {
    let list = match given(o) {
        None => return vec![],
        Some(Obj::Str(t)) if &*t == "basic" => return cse::basic_optimizations(),
        Some(o @ (Obj::List(_) | Obj::Tuple(_))) => dispatch::iterate(&o),
        Some(_) => not_ported("cse with these optimizations"),
    };
    type Callback = Box<dyn Fn(&Expr) -> Expr>;
    let callback = |f: &Obj| {
        let f = given(Some(f.clone()))?;
        let run = move |e: &Expr| sympify_expr(&dispatch::call(&f, vec![expr(e.clone())], vec![]));
        Some(Box::new(run) as Callback)
    };
    let both = |o: &Obj| match &dispatch::iterate(o)[..] {
        [pre, post] => (callback(pre), callback(post)),
        _ => not_ported("cse with these optimizations"),
    };
    list.iter().map(both).collect()
}

/// `cse(exprs, symbols, optimizations, postprocess, order, ignore, list)`.
fn run_cse(mut args: Args) -> Obj {
    let [exprs, symbols, optimize, postprocess, order, ignore, list] = args.bind(
        [
            "exprs",
            "symbols",
            "optimizations",
            "postprocess",
            "order",
            "ignore",
            "list",
        ],
        1,
    );
    let exprs = exprs.expect("required");
    // _cse_homogeneous: the same type as `exprs`
    let same_type = !flag(list, true);
    let (single, items) = match &exprs {
        Obj::List(_) | Obj::Tuple(_) => (false, dispatch::iterate(&exprs)),
        Obj::Set(v) if v.len() <= 1 => (false, v.to_vec()),
        Obj::Set(_) => not_ported("cse of a set: hash order"),
        Obj::Dict(d) if same_type => (false, d.borrow().iter().map(|p| p.1.clone()).collect()),
        Obj::Int(_) | Obj::Float(_) => (true, vec![expr(sympify_expr(&exprs))]),
        Obj::Str(_) if same_type => (true, vec![expr(sympify_expr(&exprs))]),
        Obj::Expr(_) => (true, vec![exprs.clone()]),
        o => not_ported(format!("cse of a {}", type_name(o))),
    };
    let known = |o: &Obj| match o {
        Obj::Expr(e) => Some(e.clone()),
        Obj::Int(_) | Obj::Float(_) | Obj::Str(_) => None,
        o => not_ported(format!("cse of a {}", type_name(o))),
    };
    let nodes: Vec<Option<Expr>> = items.iter().map(known).collect();
    let options = cse::Options {
        symbols: match given(symbols) {
            None => cse::Symbols::Numbered(0),
            Some(o) => {
                cse::Symbols::Given(dispatch::iterate(&o).iter().map(sympify_expr).collect())
            }
        },
        optimizations: optimizations(optimize),
        canonical: !matches!(order, Some(Obj::Str(t)) if &*t == "none"),
        ignore: ignore.map_or_else(Vec::new, |o| {
            dispatch::iterate(&o).iter().map(sympify_expr).collect()
        }),
    };
    let (r, reduced) = cse::cse(&nodes, options);
    let mut reduced: Vec<Obj> = reduced
        .into_iter()
        .zip(items)
        .map(|(new, old)| new.map_or(old, expr))
        .collect();
    let r = pairs(r);
    let reduced = match &exprs {
        _ if !same_type => Obj::list(reduced),
        Obj::Str(_) => Obj::str(&sympify_expr(&reduced[0]).to_string()),
        _ if single => reduced.remove(0),
        Obj::Tuple(_) => Obj::tuple(reduced),
        Obj::Set(_) => Obj::Set(std::rc::Rc::new(reduced)),
        Obj::Dict(d) => {
            let keys = d.borrow().iter().map(|p| p.0.clone()).collect::<Vec<_>>();
            dict(keys.into_iter().zip(reduced).collect())
        }
        _ => Obj::list(reduced),
    };
    match given(postprocess) {
        None => Obj::tuple(vec![r, reduced]),
        Some(f) => dispatch::call(&f, vec![r, reduced], vec![]),
    }
}
