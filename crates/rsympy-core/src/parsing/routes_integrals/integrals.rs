//! Names of the integrals area: `integrate`, `line_integrate`, the methods
//! of `Integral`, and `doit`, `integrate` and `diff` of every expression.

use crate::concrete::Limit;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::{ClassId as C, Tag};
use crate::integrals::engine::{IntegrateHints, Integrated, doit_separate, integrate_separate};
use crate::integrals::interval::{eval_interval, piecewise_eval_integral, piecewise_integrate};
use crate::integrals::methods;
use crate::integrals::{deltafunctions, singularityfunctions, trigonometry};
use crate::parsing::eval::{Args, limit_arg, sympify_expr, type_error, type_name};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{expr, expr_items, flag, given, pair, string, sympified};

use super::Method;

fn integral(e: &Expr) -> bool {
    e.is_integral()
}

fn is_expr(e: &Expr) -> bool {
    e.is_a(Tag::Expr)
}

fn is_piecewise(e: &Expr) -> bool {
    e.is_cls(C::Piecewise)
}

pub(super) const METHODS: &[Method] = &[
    ("doit", integral),
    ("integrate", |e| {
        // (a series has a method of its own)
        is_expr(e) && !e.is_a(Tag::SeriesBase) || e.is_cls(C::Equality)
    }),
    ("transform", integral),
    ("as_sum", integral),
    ("principal_value", integral),
    ("_eval_integral", is_piecewise),
    ("piecewise_integrate", is_piecewise),
    ("_eval_interval", is_expr),
    ("is_same", is_expr),
    ("is_simple", |e| e.is_cls(C::DiracDelta)),
];

fn optional(o: Option<Expr>) -> Obj {
    o.map_or(Obj::None, expr)
}

fn integrated(r: Integrated) -> Obj {
    match r {
        Integrated::Expr(e) => expr(e),
        Integrated::Separate(f, c) => pair(f, c),
    }
}

/// `meijerg`, `conds`, `risch`, `heurisch` and `manual`, taken out of the
/// keywords.
fn integrate_hints(args: &mut Args) -> IntegrateHints {
    let mut get = |k: &str| given(args.take(k)).map(|v| v.truthy());
    let mut h = IntegrateHints {
        meijerg: get("meijerg"),
        conds: None,
        risch: get("risch"),
        heurisch: get("heurisch"),
        manual: get("manual"),
    };
    h.conds = args.take("conds").map(|c| match c {
        Obj::Str(t) => t.to_string(),
        _ => raise(ErrorKind::ValueError, "conds must be a string"),
    });
    h
}

/// The keywords as the `**hints` of `doit`.
fn hints(args: &mut Args) -> Hints {
    let mut h = Hints::default();
    for (k, v) in std::mem::take(&mut args.kw) {
        let v = match v {
            Obj::None => HintValue::None,
            Obj::Bool(b) => HintValue::Bool(b),
            Obj::Int(i) => HintValue::Int(i),
            Obj::Str(t) => HintValue::Str((&*t).into()),
            Obj::Expr(e) => HintValue::Expr(e),
            v => not_ported(format!("a {} as a hint of doit", type_name(&v))),
        };
        h.set(&k, v);
    }
    h
}

fn integrate(mut args: Args) -> Obj {
    let h = integrate_hints(&mut args);
    if !args.kw.is_empty() {
        not_ported("integrate with other keywords");
    }
    let Some((f, limits)) = args.pos.split_first() else {
        type_error("Integral.__new__() missing 1 required positional argument: 'function'");
    };
    if let Obj::Expr(e) = f
        && e.is_a(Tag::SeriesBase)
    {
        // the method of the series, for the Integral that its function gives
        let args = Args::new(limits.to_vec(), vec![]);
        return crate::parsing::routes::call_method(e, "integrate", args);
    }
    let limits: Vec<Limit> = limits.iter().map(limit_arg).collect();
    integrated(integrate_separate(&sympify_expr(f), &limits, &h))
}

/// `Curve((x(t), y(t)), (t, tmin, tmax))`, for sequences of these lengths.
fn curve(args: &Args) -> Option<Expr> {
    let ([function, limits], []) = (args.pos.as_slice(), args.kw.as_slice()) else {
        return None;
    };
    let parts = |o: &Obj, n: usize| {
        let items: Vec<Expr> = match o {
            Obj::List(l) => l.borrow().iter().map(sympify_expr).collect(),
            Obj::Tuple(t) => t.iter().map(sympify_expr).collect(),
            Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().to_vec(),
            _ => return None,
        };
        (items.len() == n).then(|| crate::containers::tuple(items))
    };
    let args = vec![parts(function, 2)?, parts(limits, 3)?];
    Some(crate::construct::raw(C::Curve, args))
}

fn line_integrate(mut args: Args) -> Obj {
    let [field, curve, vars] = args.bind(["field", "curve", "vars"], 3);
    let curve = match curve.expect("required") {
        Obj::Expr(c) if c.class_name() == "Curve" => c,
        Obj::Expr(_) => not_ported("line_integrate over this curve"),
        _ => raise(
            ErrorKind::ValueError,
            "Expecting Curve entity as second argument.",
        ),
    };
    let vars = expr_items(&vars.expect("required"), "line_integrate");
    expr(methods::line_integrate(
        &sympified(field),
        curve.arg(0).args(),
        curve.arg(1),
        &vars,
    ))
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let two = |args: &mut Args, first: &str| {
        let [f, x] = args.bind([first, "x"], 2);
        (sympified(f), sympified(x))
    };
    Ok(match target {
        "sympy.integrals.integrals.integrate" => integrate(args),
        "sympy.geometry.curve.Curve" => match curve(&args) {
            Some(c) => expr(c),
            None => return Err(args),
        },
        "sympy.integrals.integrals.line_integrate" => line_integrate(args),
        "sympy.integrals.deltafunctions.deltaintegrate" => {
            let (f, x) = two(&mut args, "f");
            optional(deltafunctions::deltaintegrate(&f, &x))
        }
        "sympy.integrals.deltafunctions.change_mul" => {
            let (node, x) = two(&mut args, "node");
            let (d, g) = deltafunctions::change_mul(&node, &x);
            Obj::tuple(vec![optional(d), optional(g)])
        }
        "sympy.integrals.singularityfunctions.singularityintegrate" => {
            let (f, x) = two(&mut args, "f");
            optional(singularityfunctions::singularityintegrate(&f, &x))
        }
        "sympy.integrals.trigonometry.trigintegrate" => {
            let [f, x, conds] = args.bind(["f", "x", "conds"], 2);
            let conds = conds.map_or("piecewise".to_string(), |c| string(&c, "conds"));
            let (f, x) = (sympified(f), sympified(x));
            optional(trigonometry::trigintegrate(&f, &x, &conds))
        }
        _ => return Err(args),
    })
}

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        "doit" => {
            let h = hints(&mut args);
            args.bind::<0>([], 0);
            if integral(e) {
                integrated(doit_separate(e, &h))
            } else {
                expr(e.doit(&h))
            }
        }
        "integrate" => {
            // Expr.integrate(*args, **kwargs)
            args.pos.insert(0, Obj::Expr(e.clone()));
            integrate(args)
        }
        "is_same" => {
            args.pos.insert(0, Obj::Expr(e.clone()));
            crate::parsing::routes::call_function("sympy.core.basic.Basic.is_same", args)
                .unwrap_or_else(|_| not_ported("is_same"))
        }
        "transform" => {
            let [x, u] = args.bind(["x", "u"], 2);
            let Some(Obj::Expr(x)) = x else {
                not_ported("transform of a Python object");
            };
            let (u, uvar) = match u.expect("required") {
                Obj::Tuple(t) => match t.as_slice() {
                    [u, v] => (sympify_expr(u), Some(sympify_expr(v))),
                    _ => raise(ErrorKind::ValueError, "too many values to unpack"),
                },
                u => (sympify_expr(&u), None),
            };
            expr(methods::transform(e, &x, &u, uvar.as_ref()))
        }
        "as_sum" => {
            let [n, method, evaluate] = args.bind(["n", "method", "evaluate"], 0);
            let n = given(n).map(|n| sympify_expr(&n));
            let method = method.map_or("midpoint".to_string(), |m| string(&m, "a method"));
            let evaluate = flag(evaluate, true);
            expr(methods::as_sum(e, n.as_ref(), &method, evaluate))
        }
        "principal_value" => {
            let h = integrate_hints(&mut args);
            args.bind::<0>([], 0);
            expr(methods::principal_value(e, &h))
        }
        "piecewise_integrate" | "_eval_integral" => {
            let h = integrate_hints(&mut args);
            let [x, first] = args.bind(["x", "_first"], 1);
            let x = sympified(x);
            if name == "piecewise_integrate" {
                return expr(piecewise_integrate(e, &x, &h));
            }
            expr(piecewise_eval_integral(e, &x, flag(first, true), &h))
        }
        "_eval_interval" => {
            let [x, a, b] = args.bind(["x", "a", "b"], 3);
            let bound = |o: Option<Obj>| given(o).map(|o| sympify_expr(&o));
            let (a, b) = (bound(a), bound(b));
            expr(eval_interval(e, &sympified(x), a.as_ref(), b.as_ref()))
        }
        "is_simple" => {
            let [x] = args.bind(["x"], 1);
            Obj::Bool(deltafunctions::is_simple(e, &sympified(x)))
        }
        _ => not_ported(format!("the method {name}")),
    }
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
