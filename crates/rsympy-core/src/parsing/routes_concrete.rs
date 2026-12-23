//! `sympy.concrete` by name: `summation`, `product`, the delta functions,
//! and the methods of `Sum` and `Product`.

use crate::concrete;
use crate::concrete_doit as doit;
use crate::delta;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;

use super::dispatch;
use super::eval::{Args, sympify_expr, type_name};
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_gaps::{expr, int, limits_of, pair};

/// The limit `(k, a, b)` given to a delta function.
fn range(o: &Obj) -> delta::Range {
    let v = dispatch::iterate(o);
    let [k, a, b] = &v[..] else {
        not_ported("a delta sum with limits that are not three");
    };
    let ints = matches!((a, b), (Obj::Int(_), Obj::Int(_)));
    delta::Range {
        python: ints,
        ..delta::Range::new(&sympify_expr(k), &sympify_expr(a), &sympify_expr(b))
    }
}

/// Calls the SymPy function called `target`.
pub(super) fn function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.concrete.") else {
        return Err(args);
    };
    Ok(expr(match name {
        "summations.summation" | "products.product" => {
            args.no_more_keywords();
            let Some((f, rest)) = args.pos.split_first() else {
                return Err(args);
            };
            let (f, limits) = (sympify_expr(f), limits_of(rest));
            if name.ends_with("product") {
                doit::product(&f, &limits)
            } else {
                doit::summation(&f, &limits)
            }
        }
        "delta.deltaproduct" => {
            let [f, limit] = args.bind(["f", "limit"], 2);
            delta::deltaproduct(
                &sympify_expr(&f.expect("required")),
                &range(&limit.expect("required")),
            )
        }
        "delta.deltasummation" => {
            let [f, limit, no] = args.bind(["f", "limit", "no_piecewise"], 2);
            let (f, limit) = (f.expect("required"), limit.expect("required"));
            delta::deltasummation(&sympify_expr(&f), &range(&limit), flag(no, false))
        }
        "delta._extract_delta"
        | "delta._has_simple_delta"
        | "delta._expand_delta"
        | "delta._is_simple_delta" => {
            let [e, index] = args
                .bind(["expr", "index"], 2)
                .map(|o| o.expect("required"));
            let (e, index) = (sympify_expr(&e), sympify_expr(&index));
            match name {
                "delta._extract_delta" => {
                    let (d, rest) = delta::extract_delta(&e, &index);
                    return Ok(match d {
                        Some(d) => pair(d, rest),
                        None => Obj::tuple(vec![Obj::None, expr(rest)]),
                    });
                }
                "delta._has_simple_delta" => {
                    return Ok(Obj::Bool(delta::has_simple_delta(&e, &index)));
                }
                "delta._is_simple_delta" => {
                    return Ok(Obj::Bool(delta::is_simple_delta(&e, &index)));
                }
                _ => delta::expand_delta(&e, &index),
            }
        }
        "delta._simplify_delta" | "delta._remove_multiple_delta" => {
            let [e] = args.bind(["expr"], 1).map(|o| o.expect("required"));
            if name.ends_with("_simplify_delta") {
                delta::simplify_delta(&sympify_expr(&e))
            } else {
                delta::remove_multiple_delta(&sympify_expr(&e))
            }
        }
        _ => return Err(args),
    }))
}

pub(super) fn has_method(e: &Expr, name: &str) -> bool {
    matches!(e.cls(), C::Sum | C::Product)
        && matches!(
            name,
            "index" | "reverse_order" | "reorder" | "reorder_limit" | "change_index"
        )
}

/// `e.name(*args)`.
pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !has_method(e, name) {
        return Err(args);
    }
    // an index as a number or as a variable
    let position = |o: &Obj| match o {
        Obj::Int(i) => i.as_i64().unwrap_or(i64::MAX),
        o => doit::index(e, &sympify_expr(o)) as i64,
    };
    let at = |o: &Obj| {
        let i = position(o);
        let n = concrete::limits(e).len() as i64;
        usize::try_from(if i < 0 { i + n } else { i }).unwrap_or(usize::MAX)
    };
    Ok(match name {
        "index" => {
            let [x] = args.bind(["x"], 1).map(|o| o.expect("required"));
            int(doit::index(e, &sympify_expr(&x)) as i64)
        }
        "reverse_order" => {
            args.no_more_keywords();
            let v: Vec<i64> = args.pos.iter().map(position).collect();
            expr(doit::reverse_order(e, &v))
        }
        "reorder_limit" => {
            let [x, y] = args.bind(["x", "y"], 2).map(|o| o.expect("required"));
            expr(doit::reorder_limit(e, at(&x), at(&y)))
        }
        "reorder" => {
            args.no_more_keywords();
            let mut new = e.clone();
            for r in &args.pos {
                let v = dispatch::iterate(r);
                let [x, y] = &v[..] else {
                    crate::error::raise(
                        crate::error::ErrorKind::ValueError,
                        "Invalid number of arguments",
                    );
                };
                new = doit::reorder_limit(&new, at(x), at(y));
            }
            expr(new)
        }
        _ => {
            let [var, trafo, new] = args.bind(["var", "trafo", "newvar"], 2);
            let var = sympify_expr(&var.expect("required"));
            let trafo = match trafo.expect("required") {
                Obj::Expr(t) => t,
                o => not_ported(format!("change_index with a {}", type_name(&o))),
            };
            let new = given(new).map_or_else(|| var.clone(), |o| sympify_expr(&o));
            expr(doit::change_index(e, &var, &trafo, &new))
        }
    })
}
