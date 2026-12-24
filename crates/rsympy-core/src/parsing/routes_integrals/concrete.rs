//! Names of the concrete area.

use rsympy_num::{Int, Rational};

use crate::concrete::summations::{self, telescopic};
use crate::concrete::with_int_limits::{self, LimitRef};
use crate::concrete::{self, Limit, delta, gosper, guess, products};
use crate::containers::tuple;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify, sympify_expr, type_name};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{dict, expr, exprs, flag, fuzzy, given, small, string};

use super::Method;

fn sum_or_product(e: &Expr) -> bool {
    matches!(e.cls(), C::Sum | C::Product)
}

fn is_sum(e: &Expr) -> bool {
    e.is_cls(C::Sum)
}

fn with_limits(e: &Expr) -> bool {
    e.is_a(Tag::ExprWithLimits)
}

pub(super) const METHODS: &[Method] = &[
    ("_eval_interval", sum_or_product),
    ("change_index", sum_or_product),
    ("doit", sum_or_product),
    ("euler_maclaurin", is_sum),
    ("index", sum_or_product),
    ("is_absolutely_convergent", is_sum),
    ("is_convergent", sum_or_product),
    ("reorder", sum_or_product),
    ("reorder_limit", sum_or_product),
    ("reverse_order", sum_or_product),
];

/// A limit given to `Sum(f, *symbols)`: a Python list or tuple may hold
/// `None`.
fn limit(o: &Obj) -> Limit {
    let items = match o {
        Obj::Tuple(t) => t.to_vec(),
        Obj::List(l) => l.borrow().clone(),
        o => return Limit::Expr(sympify_expr(o)),
    };
    let item = |o: &Obj| match sympify(o) {
        Obj::None => None,
        Obj::Expr(e) => Some(e),
        o => not_ported(format!("a limit with a {}", type_name(&o))),
    };
    Limit::Seq(items.iter().map(item).collect())
}

/// `(x, a, b)` as a function that indexes it takes it.
fn triple(o: Option<Obj>) -> Expr {
    let o = o.expect("required");
    let items: Vec<Expr> = dispatch::iterate(&o).iter().map(sympify_expr).collect();
    if items.len() != 3 {
        not_ported("a limit of other than three items");
    }
    tuple(items)
}

/// Whether both bounds of a limit are Python ints.
fn python_ints(o: &Option<Obj>) -> bool {
    let Some(Obj::Tuple(t)) = o else { return false };
    t.len() == 3 && t[1..].iter().all(|o| matches!(o, Obj::Int(_)))
}

fn limit_ref(o: &Obj) -> LimitRef {
    match o {
        Obj::Expr(e) => LimitRef::Var(e.clone()),
        o => LimitRef::Position(small(o, "the position of a limit")),
    }
}

/// The rational numbers of a list.
fn rationals(o: Option<Obj>) -> Vec<Rational> {
    let o = o.expect("required");
    dispatch::iterate(&o)
        .iter()
        .map(|o| {
            sympify_expr(o)
                .as_rational()
                .unwrap_or_else(|| not_ported("guessing from numbers that are not rational"))
        })
        .collect()
}

fn expression(o: Option<Obj>) -> Expr {
    sympify_expr(&o.expect("required"))
}

fn optional(e: Option<Expr>) -> Obj {
    e.map_or(Obj::None, expr)
}

fn symbol_or(o: Option<Obj>, default: &str) -> Expr {
    o.map_or_else(|| crate::symbol::symbol(default), |o| sympify_expr(&o))
}

/// The keyword arguments as hints.
fn hints(args: &mut Args) -> Hints {
    let mut hints = Hints::default();
    for (k, v) in std::mem::take(&mut args.kw) {
        match v {
            Obj::Bool(b) => hints.set(&k, HintValue::Bool(b)),
            _ => not_ported(format!("doit with this {k}")),
        }
    }
    hints
}

fn rational_interpolate(mut args: Args) -> Obj {
    let [data, degnum, x] = args.bind(["data", "degnum", "X"], 2);
    let data: Vec<(Expr, Expr)> = dispatch::iterate(&data.expect("required"))
        .iter()
        .map(|p| match dispatch::iterate(p).as_slice() {
            [x, y] => (sympify_expr(x), sympify_expr(y)),
            _ => not_ported("rational_interpolate of points that are no pairs"),
        })
        .collect();
    let degnum: i64 = small(&degnum.expect("required"), "degnum");
    let Ok(degnum) = usize::try_from(degnum) else {
        not_ported("rational_interpolate of negative degree");
    };
    let x = symbol_or(x, "x");
    expr(crate::polys::polyfuncs::rational_interpolate(
        &data, degnum, &x,
    ))
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "sympy.polys.polyfuncs.rational_interpolate" {
        return Ok(rational_interpolate(args));
    }
    let Some(name) = target.strip_prefix("sympy.concrete.") else {
        return Err(args);
    };
    Ok(match name {
        "summations.summation" | "products.product" => {
            args.no_more_keywords();
            let Some((f, symbols)) = args.pos.split_first() else {
                raise(ErrorKind::TypeError, "missing a required argument")
            };
            let f = sympify_expr(f);
            let symbols: Vec<Limit> = symbols.iter().map(limit).collect();
            expr(if name == "products.product" {
                products::product(&f, &symbols)
            } else {
                summations::summation(&f, &symbols)
            })
        }
        "delta.deltasummation" => {
            let [f, limit, no_piecewise] = args.bind(["f", "limit", "no_piecewise"], 2);
            expr(delta::deltasummation(
                &expression(f),
                &triple(limit),
                flag(no_piecewise, false),
            ))
        }
        "delta.deltaproduct" => {
            let [f, limit] = args.bind(["f", "limit"], 2);
            let ints = python_ints(&limit);
            let l = triple(limit);
            expr(delta::deltaproduct_with(
                &expression(f),
                l.arg(0),
                l.arg(1),
                l.arg(2),
                ints,
            ))
        }
        "delta._simplify_delta" => {
            let [e] = args.bind(["expr"], 1);
            expr(delta::simplify_delta(&expression(e)))
        }
        "delta._extract_delta" => {
            let [e, index] = args.bind(["expr", "index"], 2);
            let (delta, rest) = delta::extract_delta(&expression(e), &expression(index));
            Obj::tuple(vec![optional(delta), expr(rest)])
        }
        "summations.eval_sum_residue" => {
            let [f, limits] = args.bind(["f", "i_a_b"], 2);
            optional(summations::eval_sum_residue(
                &expression(f),
                &triple(limits),
            ))
        }
        "summations.telescopic" => {
            let [l, r, limits] = args.bind(["L", "R", "limits"], 3);
            optional(telescopic(&expression(l), &expression(r), &triple(limits)))
        }
        "summations._dummy_with_inherited_properties_concrete" => {
            let [limits] = args.bind(["limits"], 1);
            optional(summations::dummy_with_inherited_properties(&triple(limits)))
        }
        "expr_with_limits._process_limits" => {
            let discrete = args.take("discrete");
            args.no_more_keywords();
            if given(discrete.clone()).is_none()
                && !args.pos.iter().all(|o| matches!(o, Obj::Tuple(_)))
            {
                not_ported("_process_limits(discrete=None)");
            }
            let symbols: Vec<Limit> = args.pos.iter().map(limit).collect();
            let (limits, orientation) = concrete::process_limits(&symbols, flag(discrete, false));
            Obj::tuple(vec![
                Obj::list(limits.into_iter().map(|l| expr(tuple(l))).collect()),
                Obj::Int(Int::from(orientation)),
            ])
        }
        "gosper.gosper_sum" => {
            let [f, k] = args.bind(["f", "k"], 2);
            let k = match k {
                Some(Obj::Expr(k)) if !k.is_cls(C::Tuple) => k,
                k => triple(k),
            };
            optional(gosper::gosper_sum(&expression(f), &k))
        }
        "gosper.gosper_normal" => {
            let [f, g, n, polys] = args.bind(["f", "g", "n", "polys"], 3);
            let [f, g, n] = [f, g, n].map(expression);
            if flag(polys, true) {
                let (a, b, c) = gosper::gosper_normal_polys(&f, &g, &n);
                return Ok(Obj::tuple(vec![
                    expr(a.expr()),
                    expr(b.expr()),
                    expr(c.expr()),
                ]));
            }
            let (a, b, c) = gosper::gosper_normal(&f, &g, &n);
            Obj::tuple(exprs(vec![a, b, c]))
        }
        "gosper.gosper_term" => {
            let [f, n] = args.bind(["f", "n"], 2);
            optional(gosper::gosper_term(&expression(f), &expression(n)))
        }
        "guess.find_simple_recurrence_vector" => {
            let [l] = args.bind(["l"], 1);
            let v = guess::find_simple_recurrence_vector(&rationals(l));
            Obj::list(v.into_iter().map(Obj::Int).collect())
        }
        "guess.find_simple_recurrence" => {
            let [v, a, n] = args.bind(["v", "A", "N"], 1);
            let a = a.unwrap_or_else(|| {
                Obj::UndefFunction(crate::functions::undefined_function("a", &[]))
            });
            let call = |e: Expr| sympify_expr(&dispatch::call(&a, vec![expr(e)], vec![]));
            expr(guess::find_simple_recurrence(
                &rationals(v),
                &call,
                &symbol_or(n, "n"),
            ))
        }
        "guess.rationalize" => {
            let [x, maxcoeff] = args.bind(["x", "maxcoeff"], 1);
            let Some(Obj::Expr(x)) = x else {
                not_ported("rationalize of a Python number");
            };
            let maxcoeff = maxcoeff.map_or_else(|| Expr::integer(10000), |m| sympify_expr(&m));
            expr(guess::rationalize(&x, &maxcoeff))
        }
        "guess.guess_generating_function_rational" => {
            let [v, x] = args.bind(["v", "X"], 1);
            optional(guess::guess_generating_function_rational(
                &rationals(v),
                &symbol_or(x, "x"),
            ))
        }
        "guess.guess_generating_function" => {
            let [v, x, types, maxsqrtn] = args.bind(["v", "X", "types", "maxsqrtn"], 1);
            let types = types.map_or_else(
                || vec!["all".to_string()],
                |t| {
                    dispatch::iterate(&t)
                        .iter()
                        .map(|t| string(t, "a type"))
                        .collect()
                },
            );
            let found = guess::guess_generating_function(
                &rationals(v),
                &symbol_or(x, "x"),
                &types,
                maxsqrtn.map_or(2, |m| small(&m, "maxsqrtn")),
            );
            dict(
                found.iter().map(|(k, v)| (k.clone(), expr(v.clone()))),
                |k| Obj::str(&k),
            )
        }
        "guess.guess" => {
            let [l, all, evaluate, niter, variables] =
                args.bind(["l", "all", "evaluate", "niter", "variables"], 1);
            let variables: Option<Vec<Expr>> =
                given(variables).map(|v| dispatch::iterate(&v).iter().map(sympify_expr).collect());
            Obj::list(exprs(guess::guess(
                &rationals(l),
                flag(all, false),
                flag(evaluate, true),
                niter.map_or(2, |n| small(&n, "niter")),
                variables.as_deref(),
            )))
        }
        _ => return Err(args),
    })
}

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    let positions = |args: &Args| -> Vec<LimitRef> {
        args.no_more_keywords();
        args.pos.iter().map(limit_ref).collect()
    };
    match name {
        "doit" => {
            let hints = hints(&mut args);
            args.bind::<0>([], 0);
            expr(e.doit(&hints))
        }
        "change_index" => {
            let [var, trafo, newvar] = args.bind(["var", "trafo", "newvar"], 2);
            let newvar = given(newvar).map(|v| sympify_expr(&v));
            expr(with_int_limits::change_index(
                e,
                &expression(var),
                &expression(trafo),
                newvar.as_ref(),
            ))
        }
        "index" => {
            let [x] = args.bind(["x"], 1);
            Obj::Int(Int::from(with_int_limits::index(e, &expression(x)) as i64))
        }
        "reorder" => {
            args.no_more_keywords();
            // (each pair is looked at only when its turn comes)
            let mut new = e.clone();
            for r in &args.pos {
                let r = dispatch::iterate(r);
                let [r0, r1] = r.as_slice() else {
                    raise(ErrorKind::ValueError, "Invalid number of arguments")
                };
                let at = |r| with_int_limits::position(e, &limit_ref(r));
                new = with_int_limits::reorder_limit(&new, at(r0), at(r1));
            }
            expr(new)
        }
        "reorder_limit" => {
            let [x, y] = args.bind(["x", "y"], 2);
            let at = |o: Option<Obj>| small(&o.expect("required"), "the position of a limit");
            expr(with_int_limits::reorder_limit(e, at(x), at(y)))
        }
        "reverse_order" => {
            let indices = positions(&args);
            expr(if is_sum(e) {
                summations::reverse_order(e, &indices)
            } else {
                products::reverse_order(e, &indices)
            })
        }
        "is_convergent" => {
            args.bind::<0>([], 0);
            expr(if is_sum(e) {
                summations::is_convergent(e)
            } else {
                products::product_is_convergent(e)
            })
        }
        "is_absolutely_convergent" => {
            args.bind::<0>([], 0);
            expr(summations::is_absolutely_convergent(e))
        }
        "euler_maclaurin" => {
            let [m, n, eps, eval_integral] = args.bind(["m", "n", "eps", "eval_integral"], 0);
            let count = |o: Option<Obj>| o.map_or(0, |o| small(&o, "a number of terms"));
            let (value, error) = summations::euler_maclaurin(
                e,
                count(m),
                count(n),
                &eps.map_or_else(s::zero, |o| sympify_expr(&o)),
                flag(eval_integral, true),
            );
            Obj::tuple(vec![expr(value), expr(error)])
        }
        "_eval_interval" => {
            let [x, a, b] = args.bind(["x", "a", "b"], 3).map(expression);
            expr(concrete::eval_interval(e, &x, &a, &b))
        }
        _ => not_ported(format!("the method {name}")),
    }
}

pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if !with_limits(e) {
        return None;
    }
    Some(match name {
        "function" => expr(e.arg(0).clone()),
        "term" if e.is_cls(C::Product) => expr(e.arg(0).clone()),
        "limits" => Obj::tuple(exprs(concrete::limits(e).to_vec())),
        "variables" => Obj::list(exprs(concrete::variables(e))),
        "bound_symbols" => Obj::list(exprs(concrete::bound_symbols(e))),
        "has_finite_limits" => fuzzy(concrete::has_finite_limits(e)),
        "has_reversed_limits" => fuzzy(concrete::has_reversed_limits(e)),
        "has_empty_sequence" if sum_or_product(e) => fuzzy(concrete::has_empty_sequence(e)),
        _ => return None,
    })
}
