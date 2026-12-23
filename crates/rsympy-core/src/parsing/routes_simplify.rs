//! The functions of `sympy.simplify` by name, beyond [`super::routes`]:
//! `radsimp` and its relatives, `sqrtdenest`, `posify`.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::powsimp;
use crate::radsimp;
use crate::sqrtdenest;

use super::calls;
use super::eval::{Args, sympify_expr, type_name};
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_gaps::{dict, expr, exprs, int, pair};

fn one(mut args: Args, name: &'static str) -> Expr {
    let [e] = args.bind([name], 1);
    sympify_expr(&e.expect("required"))
}

/// Calls the SymPy function called `target`.
pub(super) fn function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.simplify.") else {
        return Err(args);
    };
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
