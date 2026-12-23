//! Routes of `sympy.calculus`: see [`super::routes`].

use crate::accumbounds;
use crate::calculus::{euler, util};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::sets;

use super::eval::{Args, sympify_expr, sympify_strict};
use super::pyobj::Obj;
use super::routes::{basic, expr, expr_items, exprs, flag, given, sympified};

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
        Some(o) => expr_items(&o, "euler_equations"),
    }
}

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.calculus.accumulationbounds.AccumulationBounds" => {
            let [min, max] = args.bind(["min", "max"], 2);
            let end = |o: Option<Obj>| sympify_strict(&o.expect("required"));
            expr(accumbounds::new(&end(min), &end(max)))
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
pub(super) const METHODS: &[&str] = &["intersection", "union"];

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if !accumbounds::is_bounds(e) {
        not_ported(format!("the method {name}"));
    }
    let [other] = args.bind(["other"], 1);
    let other = basic(other, name);
    let result = if name == "union" {
        accumbounds::union(e, &other)
    } else {
        accumbounds::intersection(e, &other)
    };
    result.map_or(Obj::None, expr)
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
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
