//! Routes to `sympy.calculus` (see [`super::routes`]).

use crate::accumbounds;
use crate::calculus::finite_diff::{self, Scalar};
use crate::calculus::{euler, singularities, util};
use crate::derivative::{self, Points, as_finite_difference};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::ClassId as C;
use crate::numbers::{int_valued, s};
use crate::sets;

use super::ast::Kind;
use super::dispatch;
use super::eval::{Args, binop, sympify_expr, sympify_strict};
use super::pyobj::Obj;
use super::routes::{basic, expr, expr_items, exprs, flag, fuzzy, given, small, sympified};

/// `f(expr, symbol, domain)`; `default`: the domain may be left out.
fn on_domain(f: fn(&Expr, &Expr, &Expr) -> Expr, mut args: Args, default: bool) -> Obj {
    let required = if default { 2 } else { 3 };
    let [e, symbol, domain] = args.bind(["f", "symbol", "domain"], required);
    let what = args.name.as_str();
    let domain = domain.map_or_else(sets::reals, |d| basic(Some(d), what));
    expr(f(&basic(e, what), &basic(symbol, what), &domain))
}

/// `tuple(o) if iterable(o) else (o,)`, nothing for a missing argument.
fn as_tuple(o: Option<Obj>) -> Vec<Expr> {
    match o {
        None => vec![],
        Some(Obj::Expr(e)) if !e.is_cls(C::Tuple) => vec![e],
        // (the order of a larger set would be the result's)
        Some(Obj::Set(items)) if items.len() < 2 => items.iter().map(sympify_expr).collect(),
        Some(o) => expr_items(&o, "euler_equations"),
    }
}

impl Scalar for Obj {
    fn int(i: i64) -> Obj {
        Obj::Int(i.into())
    }
    fn one() -> Obj {
        expr(s::one())
    }
    fn add(&self, other: &Obj) -> Obj {
        binop(Kind::Add, self, other)
    }
    fn sub(&self, other: &Obj) -> Obj {
        binop(Kind::Sub, self, other)
    }
    fn mul(&self, other: &Obj) -> Obj {
        binop(Kind::Mult, self, other)
    }
    fn div(&self, other: &Obj) -> Obj {
        binop(Kind::Div, self, other)
    }
}

/// The `order` of a finite difference: `S(order)`, a nonnegative integer.
fn order(o: Option<Obj>) -> usize {
    let n = sympified(o);
    let bad = |what: &str| -> ! { raise(ErrorKind::ValueError, what) };
    if !n.is_number() {
        bad("Cannot handle symbolic order.");
    }
    if n.is_extended_negative() == Some(true) {
        bad("Negative derivative order illegal.");
    }
    if n.is_Float() && !int_valued(&n) || n.is_Rational() && !n.is_Integer() {
        bad("Non-integer order illegal");
    }
    let n = small(&expr(n), "a finite difference order");
    usize::try_from(n).expect("checked")
}

/// The items of a sequence, as they are.
fn sequence(o: Option<Obj>) -> Vec<Obj> {
    dispatch::iterate(&o.expect("required"))
}

/// The `points`, `x0` and `wrt` of a finite difference.
fn points(o: Option<Obj>) -> Points {
    match o {
        None => Points::Step(s::one()),
        Some(o @ (Obj::List(_) | Obj::Tuple(_))) => Points::List(expr_items(&o, "points")),
        Some(Obj::Expr(e)) if e.is_cls(C::Tuple) => Points::List(e.args().to_vec()),
        Some(o) => Points::Step(sympify_expr(&o)),
    }
}

fn optional(o: Option<Obj>) -> Option<Expr> {
    given(o).map(|o| sympify_expr(&o))
}

/// `f(expression, interval=S.Reals, symbol=None)`.
fn monotonicity(f: fn(&Expr, &Expr, Option<&Expr>) -> Option<bool>, mut args: Args) -> Obj {
    let [e, interval, symbol] = args.bind(["expression", "interval", "symbol"], 1);
    let interval = interval.map_or_else(sets::reals, |i| basic(Some(i), "an interval"));
    fuzzy(f(&sympified(e), &interval, optional(symbol).as_ref()))
}

/// The keywords of `diff`.
fn derivative_options(args: &mut Args) -> derivative::Options {
    let [evaluate, simplify] = ["evaluate", "simplify"].map(|k| flag(args.take(k), true));
    if let Some((k, _)) = args.kw.first() {
        not_ported(format!("diff with {k}"));
    }
    derivative::Options { evaluate, simplify }
}

/// The hints of `doit(**hints)`.
fn hints(args: &mut Args) -> Hints {
    let mut hints = Hints::default();
    for (k, v) in std::mem::take(&mut args.kw) {
        match v {
            Obj::Bool(b) => hints.set(&k, HintValue::Bool(b)),
            _ => not_ported("doit with this hint"),
        }
    }
    args.bind::<0>([], 0);
    hints
}

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.calculus.accumulationbounds.AccumulationBounds" => {
            let [min, max] = args.bind(["min", "max"], 2);
            let end = |o: Option<Obj>| sympify_strict(&o.expect("required"));
            expr(accumbounds::new(&end(min), &end(max)))
        }
        "sympy.core.function.diff" => {
            let options = derivative_options(&mut args);
            let [f, symbols @ ..] = args.pos.as_slice() else {
                return Err(args);
            };
            let symbols: Vec<Expr> = symbols.iter().map(sympify_expr).collect();
            expr(derivative::diff_function(
                &sympify_expr(f),
                &symbols,
                options,
            ))
        }
        "sympy.calculus.euler.euler_equations" => {
            let [l, funcs, vars] = args.bind(["L", "funcs", "vars"], 1);
            let l = basic(l, "euler_equations");
            Obj::list(exprs(euler::euler_equations(
                &l,
                &as_tuple(funcs),
                &as_tuple(vars),
            )))
        }
        "sympy.calculus.util.continuous_domain" => on_domain(util::continuous_domain, args, false),
        "sympy.calculus.util.function_range" => on_domain(util::function_range, args, false),
        "sympy.calculus.util.stationary_points" => on_domain(util::stationary_points, args, true),
        "sympy.calculus.util.maximum" => on_domain(util::maximum, args, true),
        "sympy.calculus.util.minimum" => on_domain(util::minimum, args, true),
        "sympy.calculus.util.not_empty_in" => {
            args.no_more_keywords();
            let [set, syms @ ..] = args.pos.as_slice() else {
                return Err(args);
            };
            let syms: Vec<Expr> = syms.iter().map(sympify_expr).collect();
            let set = basic(Some(set.clone()), "not_empty_in");
            util::not_empty_in(&set, &syms).map_or(Obj::None, expr)
        }
        "sympy.calculus.util.periodicity" => {
            let [f, symbol, check] = args.bind(["f", "symbol", "check"], 2);
            let f = basic(f, "periodicity");
            let symbol = basic(symbol, "periodicity");
            util::periodicity(&f, &symbol, flag(check, false)).map_or(Obj::None, expr)
        }
        "sympy.calculus.util.lcim" => {
            let [numbers] = args.bind(["numbers"], 1);
            let numbers = expr_items(&numbers.expect("required"), "lcim");
            util::lcim(&numbers).map_or(Obj::None, expr)
        }
        "sympy.calculus.util.is_convex" => {
            let domain = given(args.take("domain"));
            args.no_more_keywords();
            let [f, syms @ ..] = args.pos.as_slice() else {
                return Err(args);
            };
            let syms: Vec<Expr> = syms.iter().map(sympify_expr).collect();
            let domain = domain.map_or_else(sets::reals, |d| basic(Some(d), "is_convex"));
            Obj::Bool(util::is_convex(&sympify_strict(f), &syms, &domain))
        }
        "sympy.calculus.singularities.singularities" => {
            let [e, symbol, domain] = args.bind(["expression", "symbol", "domain"], 2);
            let (e, symbol) = (basic(e, "singularities"), basic(symbol, "singularities"));
            let domain = optional(domain);
            expr(singularities::singularities(&e, &symbol, domain.as_ref()))
        }
        "sympy.calculus.singularities.is_increasing" => {
            monotonicity(singularities::is_increasing, args)
        }
        "sympy.calculus.singularities.is_strictly_increasing" => {
            monotonicity(singularities::is_strictly_increasing, args)
        }
        "sympy.calculus.singularities.is_decreasing" => {
            monotonicity(singularities::is_decreasing, args)
        }
        "sympy.calculus.singularities.is_strictly_decreasing" => {
            monotonicity(singularities::is_strictly_decreasing, args)
        }
        "sympy.calculus.singularities.is_monotonic" => {
            monotonicity(singularities::is_monotonic, args)
        }
        "sympy.calculus.finite_diff.finite_diff_weights" => {
            let [n, xs, x0] = args.bind(["order", "x_list", "x0"], 2);
            let x0 = x0.unwrap_or_else(|| expr(s::one()));
            let weights = finite_diff::finite_diff_weights(order(n), &sequence(xs), &x0);
            let rows = |m: Vec<Vec<Obj>>| Obj::list(m.into_iter().map(Obj::list).collect());
            Obj::list(weights.into_iter().map(rows).collect())
        }
        "sympy.calculus.finite_diff.apply_finite_diff" => {
            let [n, xs, ys, x0] = args.bind(["order", "x_list", "y_list", "x0"], 3);
            let x0 = x0.unwrap_or_else(|| expr(s::zero()));
            finite_diff::apply_finite_diff(order(n), &sequence(xs), &sequence(ys), &x0)
        }
        "sympy.calculus.finite_diff._as_finite_diff" => {
            let [d, at, x0, wrt] = args.bind(["derivative", "points", "x0", "wrt"], 1);
            let (x0, wrt) = (optional(x0), optional(wrt));
            expr(as_finite_difference(
                &basic(d, "_as_finite_diff"),
                &points(at),
                x0.as_ref(),
                wrt.as_ref(),
            ))
        }
        "sympy.calculus.finite_diff.differentiate_finite" => {
            let [at, x0, wrt, evaluate] = ["points", "x0", "wrt", "evaluate"].map(|k| args.take(k));
            args.no_more_keywords();
            let [e, symbols @ ..] = args.pos.as_slice() else {
                return Err(args);
            };
            let symbols: Vec<Expr> = symbols.iter().map(sympify_expr).collect();
            let (x0, wrt) = (optional(x0), optional(wrt));
            expr(finite_diff::differentiate_finite(
                &basic(Some(e.clone()), "differentiate_finite"),
                &symbols,
                &points(at),
                x0.as_ref(),
                wrt.as_ref(),
                flag(evaluate, false),
            ))
        }
        "sympy.sets.fancysets.ImageSet" => {
            args.no_more_keywords();
            let [flambda, rest @ ..] = args.pos.as_slice() else {
                return Err(args);
            };
            let flambda = basic(Some(flambda.clone()), "ImageSet");
            let rest = rest.iter().map(sympify_strict).collect();
            expr(sets::image_set(&flambda, rest))
        }
        "sympy.sets.conditionset.ConditionSet" => {
            let [sym, condition, base_set] = args.bind(["sym", "condition", "base_set"], 2);
            let [sym, condition] = [sym, condition].map(sympified);
            let base_set = base_set.map_or_else(sets::universal_set, |b| sympify_strict(&b));
            expr(sets::conditionset::new(&sym, &condition, &base_set))
        }
        _ => return Err(args),
    })
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[
    "as_finite_difference",
    "diff",
    "doit",
    "intersection",
    "union",
];

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if name == "diff" {
        let options = derivative_options(&mut args);
        return expr(derivative::diff_with(e, &args.sympify(), options));
    }
    if name == "doit" {
        return expr(e.doit(&hints(&mut args)));
    }
    if name == "as_finite_difference" {
        let [at, x0, wrt] = args.bind(["points", "x0", "wrt"], 0);
        let (x0, wrt) = (optional(x0), optional(wrt));
        return expr(as_finite_difference(
            e,
            &points(at),
            x0.as_ref(),
            wrt.as_ref(),
        ));
    }
    if !accumbounds::is_bounds(e) {
        not_ported(format!("the method {name}"));
    }
    let [other] = args.bind(["other"], 1);
    // (a Python number is no AccumBounds or FiniteSet either)
    let other = sympified(other);
    let result = if name == "union" {
        accumbounds::union(e, &other)
    } else {
        accumbounds::intersection(e, &other)
    };
    result.map_or(Obj::None, expr)
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if e.is_Derivative() {
        return Some(match name {
            "expr" => expr(e.arg(0).clone()),
            "variables" => Obj::tuple(exprs(derivative::variables(e))),
            "variable_count" => Obj::tuple(exprs(e.args()[1..].to_vec())),
            "derivative_count" => expr(derivative::derivative_count(e)),
            "canonical" => expr(derivative::canonical(e)),
            _ => return None,
        });
    }
    if !accumbounds::is_bounds(e) {
        return None;
    }
    Some(expr(match name {
        "min" => e.arg(0).clone(),
        "max" => e.arg(1).clone(),
        "delta" => accumbounds::delta(e),
        "mid" => accumbounds::mid(e),
        _ => return None,
    }))
}
