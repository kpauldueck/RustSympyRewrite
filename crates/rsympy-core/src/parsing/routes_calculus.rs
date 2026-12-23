//! Routes to `sympy.calculus` (see [`super::routes`]).

use super::dispatch::iterate;
use super::eval::{Args, sympify_expr, type_error, type_name};
use super::pyobj::Obj;
use super::utilities::iterable;
use crate::calculus::{self, singularities, util};
use crate::derivative::{Points, as_finite_difference, finite_diff_weights};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::sets;

fn required(o: Option<Obj>) -> Obj {
    o.expect("required")
}

fn given(o: Option<Obj>) -> Option<Expr> {
    o.filter(|o| !matches!(o, Obj::None))
        .map(|o| sympify_expr(&o))
}

fn value_error(message: &str) -> ! {
    raise(ErrorKind::ValueError, message)
}

/// The numbers of a list; Python's floats would be reckoned with as such.
fn numbers(o: &Obj) -> Vec<Expr> {
    match o {
        Obj::List(_) | Obj::Tuple(_) => {}
        Obj::Expr(e) if e.is_cls(C::Tuple) => {}
        o => not_ported(format!("finite differences at a {}", type_name(o))),
    }
    let items = iterate(o);
    if items
        .iter()
        .any(|i| !matches!(i, Obj::Int(_) | Obj::Expr(_)))
    {
        not_ported("finite differences at what is no int and no expression");
    }
    items.iter().map(sympify_expr).collect()
}

/// The `order` of a derivative, as `finite_diff_weights` checks it.
fn order(o: &Obj) -> usize {
    let order = sympify_expr(o);
    if !order.is_number() {
        value_error("Cannot handle symbolic order.");
    }
    if crate::ops::lt(&order, &s::zero()).truthy() {
        value_error("Negative derivative order illegal.");
    }
    match order.is_Integer().then(|| order.p().as_i64()).flatten() {
        Some(n) => n as usize,
        None if order.is_integer() == Some(true) => not_ported("a derivative of this order"),
        None => value_error("Non-integer order illegal"),
    }
}

fn points(o: Option<Obj>) -> Points {
    match o {
        None => Points::Step(s::one()),
        Some(o) if iterable(&o) => Points::List(iterate(&o).iter().map(sympify_expr).collect()),
        Some(o) => Points::Step(sympify_expr(&o)),
    }
}

/// `tuple(o) if iterable(o) else (o,)`.
fn several(o: Option<Obj>) -> Vec<Expr> {
    match o {
        None => Vec::new(),
        Some(Obj::Set(v)) => v.iter().map(sympify_expr).collect(),
        Some(o) if iterable(&o) => iterate(&o).iter().map(sympify_expr).collect(),
        Some(o) => vec![sympify_expr(&o)],
    }
}

/// See [`super::routes::call_function`].
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(
        match target.strip_prefix("sympy.calculus.").unwrap_or_default() {
            "euler.euler_equations" => {
                let [l, funcs, vars] = args.bind(["L", "funcs", "vars"], 1);
                let l = sympify_expr(&required(l));
                Obj::list(
                    calculus::euler_equations(&l, several(funcs), several(vars))
                        .into_iter()
                        .map(Obj::Expr)
                        .collect(),
                )
            }
            "finite_diff.finite_diff_weights" => {
                let [m, xs, x0] = args.bind(["order", "x_list", "x0"], 2);
                let m = order(&required(m));
                let xs = numbers(&required(xs));
                let x0 = x0.map_or_else(s::one, |o| sympify_expr(&o));
                // (what is never set is an int 0, not S.Zero)
                let entry = |(m, n, nu): (usize, usize, usize), e: Expr| match nu > n || m > n {
                    true => Obj::Int(0.into()),
                    false => Obj::Expr(e),
                };
                let weights = finite_diff_weights(m, &xs, &x0).into_iter().enumerate();
                Obj::list(
                    weights
                        .map(|(m, rows)| {
                            let rows = rows.into_iter().enumerate().map(|(n, row)| {
                                let row = row.into_iter().enumerate();
                                Obj::list(row.map(|(nu, e)| entry((m, n, nu), e)).collect())
                            });
                            Obj::list(rows.collect())
                        })
                        .collect(),
                )
            }
            "finite_diff.apply_finite_diff" => {
                let [m, xs, ys, x0] = args.bind(["order", "x_list", "y_list", "x0"], 3);
                let (xs, ys) = (numbers(&required(xs)), numbers(&required(ys)));
                if xs.len() != ys.len() {
                    value_error("x_list and y_list not equal in length.");
                }
                let x0 = x0.map_or_else(s::zero, |o| sympify_expr(&o));
                Obj::Expr(calculus::apply_finite_diff(
                    order(&required(m)),
                    &xs,
                    &ys,
                    &x0,
                ))
            }
            "finite_diff._as_finite_diff" => {
                let [d, p, x0, wrt] = args.bind(["derivative", "points", "x0", "wrt"], 1);
                let d = sympify_expr(&required(d));
                let (x0, wrt) = (given(x0), given(wrt));
                Obj::Expr(as_finite_difference(
                    &d,
                    &points(p),
                    x0.as_ref(),
                    wrt.as_ref(),
                ))
            }
            "finite_diff.differentiate_finite" => {
                let p = points(args.take("points"));
                let (x0, wrt) = (given(args.take("x0")), given(args.take("wrt")));
                let evaluate = args.take("evaluate").is_some_and(|o| o.truthy());
                args.no_more_keywords();
                if args.pos.is_empty() {
                    type_error("differentiate_finite() missing 1 required argument: 'expr'");
                }
                let e = sympify_expr(&args.pos.remove(0));
                Obj::Expr(calculus::differentiate_finite(
                    &e,
                    &args.sympify(),
                    &p,
                    x0.as_ref(),
                    wrt.as_ref(),
                    evaluate,
                ))
            }
            name if name.starts_with("util.") || name.starts_with("singularities.") => {
                return on_sets(name, args);
            }
            _ => return Err(args),
        },
    )
}

/// `f(expr, symbol, domain)`; `default`: the domain may be left out.
fn on_domain(f: fn(&Expr, &Expr, &Expr) -> Expr, mut args: Args, default: bool) -> Obj {
    let [e, symbol, domain] = args.bind(["f", "symbol", "domain"], if default { 2 } else { 3 });
    let domain = domain.map_or_else(sets::reals, |d| sympify_expr(&d));
    let (e, symbol) = (sympify_expr(&required(e)), sympify_expr(&required(symbol)));
    Obj::Expr(f(&e, &symbol, &domain))
}

/// `f(expression, interval=S.Reals, symbol=None)`.
fn monotonicity(f: fn(&Expr, &Expr, Option<&Expr>) -> Option<bool>, mut args: Args) -> Obj {
    let [e, interval, symbol] = args.bind(["expression", "interval", "symbol"], 1);
    let interval = interval.map_or_else(sets::reals, |i| sympify_expr(&i));
    let e = sympify_expr(&required(e));
    f(&e, &interval, given(symbol).as_ref()).map_or(Obj::None, Obj::Bool)
}

/// The functions of `util` and `singularities`.
fn on_sets(name: &str, mut args: Args) -> Result<Obj, Args> {
    let or_none = |e: Option<Expr>| e.map_or(Obj::None, Obj::Expr);
    Ok(match name {
        "util.continuous_domain" => on_domain(util::continuous_domain, args, false),
        "util.function_range" => on_domain(util::function_range, args, false),
        "util.stationary_points" => on_domain(util::stationary_points, args, true),
        "util.maximum" => on_domain(util::maximum, args, true),
        "util.minimum" => on_domain(util::minimum, args, true),
        "util.not_empty_in" => {
            args.no_more_keywords();
            if args.pos.is_empty() {
                type_error("not_empty_in() missing 1 required positional argument");
            }
            let set = sympify_expr(&args.pos.remove(0));
            or_none(util::not_empty_in(&set, &args.sympify()))
        }
        "util.periodicity" => {
            let [f, symbol, check] = args.bind(["f", "symbol", "check"], 2);
            let (f, symbol) = (sympify_expr(&required(f)), sympify_expr(&required(symbol)));
            let check = check.is_some_and(|c| c.truthy());
            or_none(util::periodicity(&f, &symbol, check))
        }
        "util.lcim" => {
            let [v] = args.bind(["numbers"], 1);
            let v: Vec<Expr> = iterate(&required(v)).iter().map(sympify_expr).collect();
            or_none(util::lcim(&v))
        }
        "util.is_convex" => {
            let domain = given(args.take("domain")).unwrap_or_else(sets::reals);
            args.no_more_keywords();
            if args.pos.is_empty() {
                type_error("is_convex() missing 1 required positional argument: 'f'");
            }
            let f = sympify_expr(&args.pos.remove(0));
            Obj::Bool(util::is_convex(&f, &args.sympify(), &domain))
        }
        "singularities.singularities" => {
            let [e, symbol, domain] = args.bind(["expression", "symbol", "domain"], 2);
            let (e, symbol) = (sympify_expr(&required(e)), sympify_expr(&required(symbol)));
            let domain = given(domain);
            Obj::Expr(singularities::singularities(&e, &symbol, domain.as_ref()))
        }
        "singularities.is_increasing" => monotonicity(singularities::is_increasing, args),
        "singularities.is_strictly_increasing" => {
            monotonicity(singularities::is_strictly_increasing, args)
        }
        "singularities.is_decreasing" => monotonicity(singularities::is_decreasing, args),
        "singularities.is_strictly_decreasing" => {
            monotonicity(singularities::is_strictly_decreasing, args)
        }
        "singularities.is_monotonic" => monotonicity(singularities::is_monotonic, args),
        _ => return Err(args),
    })
}
