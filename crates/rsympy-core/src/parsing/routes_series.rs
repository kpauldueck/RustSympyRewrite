//! Routes of the series methods of `Expr` and `series.series`: see [`super::routes`].

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::generated::{Method, Tag};
use crate::numbers::s;
use crate::series::protocol;

use super::eval::Args;
use super::pyobj::Obj;
use super::routes::{expr, flag, given, pair, small, string, sympified};

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.series.series.series" => {
            let [e, x, x0, n, dir] = args.bind(["expr", "x", "x0", "n", "dir"], 1);
            series(&sympified(e), x, x0, n, dir, None, None)
        }
        "sympy.series.aseries.aseries" => {
            let [e, x, n, bound, hir] = args.bind(["expr", "x", "n", "bound", "hir"], 1);
            aseries(&sympified(e), x, n, bound, hir)
        }
        _ => return Err(args),
    })
}

fn optional(o: Option<Obj>) -> Option<Expr> {
    given(o).map(|o| sympified(Some(o)))
}

/// An expression argument with the default 0.
fn or_zero(o: Option<Obj>) -> Expr {
    o.map_or_else(s::zero, |o| sympified(Some(o)))
}

fn direction(o: Option<Obj>) -> String {
    o.map_or_else(|| "+".to_string(), |o| string(&o, "a direction"))
}

fn terms(o: Option<Obj>) -> i64 {
    o.map_or(6, |n| small(&n, "a number of terms"))
}

fn series(
    e: &Expr,
    x: Option<Obj>,
    x0: Option<Obj>,
    n: Option<Obj>,
    dir: Option<Obj>,
    logx: Option<Obj>,
    cdir: Option<Obj>,
) -> Obj {
    // (a str for the variable: `if not self.has(x): return self` in SymPy,
    // which takes no str for a symbol)
    if matches!(x, Some(Obj::Str(_))) {
        if matches!(n, Some(Obj::None)) {
            not_ported("lseries in a str");
        }
        return expr(e.clone());
    }
    if matches!(n, Some(Obj::None)) {
        return lseries(e, x, x0, dir, logx, cdir);
    }
    if matches!(&n, Some(Obj::Expr(n)) if n.is_cls(C::Infinity)) && e.is_Function() {
        // (`range(n)`)
        let x = optional(x);
        if x.as_ref().is_none_or(|x| e.args().contains(x)) {
            raise(ErrorKind::TypeError, "Cannot convert oo to int");
        }
        not_ported("a series of oo terms");
    }
    expr(protocol::series(
        e,
        optional(x).as_ref(),
        &or_zero(x0),
        terms(n),
        &direction(dir),
        optional(logx).as_ref(),
        &or_zero(cdir),
    ))
}

fn lseries(
    e: &Expr,
    x: Option<Obj>,
    x0: Option<Obj>,
    dir: Option<Obj>,
    logx: Option<Obj>,
    cdir: Option<Obj>,
) -> Obj {
    let x = optional(x);
    if x.is_none() && e.free_symbols().is_empty() {
        // self, not a generator
        return expr(e.clone());
    }
    let terms = protocol::lseries(
        e,
        x.as_ref(),
        &or_zero(x0),
        &direction(dir),
        optional(logx).as_ref(),
        &or_zero(cdir),
    );
    Obj::iter(terms.map(Obj::Expr))
}

fn aseries(e: &Expr, x: Option<Obj>, n: Option<Obj>, bound: Option<Obj>, hir: Option<Obj>) -> Obj {
    let bound = bound.map_or(0, |b| small(&b, "a bound"));
    expr(protocol::aseries(
        e,
        optional(x).as_ref(),
        terms(n),
        bound,
        flag(hir, false),
    ))
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[
    "_eval_as_leading_term",
    "_eval_nseries",
    "_taylor_term",
    "as_leading_term",
    "aseries",
    "dir",
    "extract_leading_order",
    "getO",
    "getn",
    "leadterm",
    "lseries",
    "nseries",
    "removeO",
    "series",
    "taylor_term",
];

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if !e.is_a(Tag::Expr) {
        not_ported(format!("the method {name} of a {}", e.class_name()));
    }
    let none = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    match name {
        "removeO" => {
            none(&mut args);
            expr(protocol::remove_o(e))
        }
        "getO" => {
            none(&mut args);
            protocol::get_o(e).map_or(Obj::None, expr)
        }
        "getn" => {
            none(&mut args);
            protocol::getn(e).map_or(Obj::None, expr)
        }
        "leadterm" => {
            let [x, logx, cdir] = args.bind(["x", "logx", "cdir"], 1);
            if let Some(Obj::Str(x)) = &x {
                // (a str is no base and no free symbol of the term)
                let x = sympified(Some(Obj::Str(x.clone())));
                let (logx, cdir) = (optional(logx), or_zero(cdir));
                let l = protocol::as_leading_term(e, &x, logx.as_ref(), &cdir);
                return pair(
                    crate::radsimp::collect(&l, &[x], None, false),
                    crate::numbers::s::zero(),
                );
            }
            let (c, ex) =
                protocol::leadterm(e, &sympified(x), optional(logx).as_ref(), &or_zero(cdir));
            pair(c, ex)
        }
        "as_leading_term" => {
            let logx = optional(args.take("logx"));
            let cdir = or_zero(args.take("cdir"));
            args.no_more_keywords();
            // one symbol after the other
            let symbols = args.sympify();
            expr(symbols.iter().fold(e.clone(), |c, x| {
                protocol::as_leading_term(&c, x, logx.as_ref(), &cdir)
            }))
        }
        "_eval_as_leading_term" => {
            let [x, logx, cdir] = args.bind(["x", "logx", "cdir"], 3);
            let (logx, cdir) = (optional(logx), or_zero(cdir));
            protocol::eval_as_leading_term(e, &sympified(x), logx.as_ref(), &cdir)
                .map_or(Obj::None, expr)
        }
        "_eval_nseries" => {
            // these three have a default for logx
            let owner = e.method_owner(Method::EvalNseries);
            let optional_logx = matches!(owner, "loggamma" | "SingularityFunction" | "Integral");
            let required = if optional_logx { 2 } else { 3 };
            let [x, n, logx, cdir] = args.bind(["x", "n", "logx", "cdir"], required);
            let (n, logx, cdir) = (sympified(n), optional(logx), or_zero(cdir));
            expr(protocol::eval_nseries(
                e,
                &sympified(x),
                &n,
                logx.as_ref(),
                &cdir,
            ))
        }
        "nseries" => {
            let [x, x0, n, dir, logx, cdir] = args.bind(["x", "x0", "n", "dir", "logx", "cdir"], 0);
            // (`x not in self.free_symbols` for a str)
            if matches!(x, Some(Obj::Str(_))) {
                return expr(e.clone());
            }
            let x = optional(x);
            if let Some(x) = &x
                && !e.free_symbols().contains(x)
            {
                return expr(e.clone());
            }
            let (x0, dir) = (or_zero(x0), direction(dir));
            match x {
                Some(x) if !x0.truthy() && dir == "+" => {
                    let (logx, cdir) = (optional(logx), or_zero(cdir));
                    let n = n.map_or_else(|| Expr::integer(6), |n| sympified(Some(n)));
                    expr(protocol::eval_nseries(e, &x, &n, logx.as_ref(), &cdir))
                }
                x => expr(protocol::series(
                    e,
                    x.as_ref(),
                    &x0,
                    terms(n),
                    &dir,
                    None,
                    &or_zero(cdir),
                )),
            }
        }
        "series" => {
            let [x, x0, n, dir, logx, cdir] = args.bind(["x", "x0", "n", "dir", "logx", "cdir"], 0);
            series(e, x, x0, n, dir, logx, cdir)
        }
        "lseries" => {
            let [x, x0, dir, logx, cdir] = args.bind(["x", "x0", "dir", "logx", "cdir"], 0);
            lseries(e, x, x0, dir, logx, cdir)
        }
        "aseries" => {
            let [x, n, bound, hir] = args.bind(["x", "n", "bound", "hir"], 0);
            aseries(e, x, n, bound, hir)
        }
        "dir" => {
            let [x, cdir] = args.bind(["x", "cdir"], 2);
            expr(protocol::dir(e, &sympified(x), &sympified(cdir)))
        }
        "taylor_term" | "_taylor_term" => {
            args.no_more_keywords();
            if args.pos.len() < 2 {
                not_ported(format!("{name} without n and x"));
            }
            let n = small(&args.pos[0], "a term number");
            // (None stands for no previous term)
            let rest = args.pos.split_off(1);
            let rest: Vec<Expr> = rest
                .into_iter()
                .filter(|o| !matches!(o, Obj::None))
                .map(|o| sympified(Some(o)))
                .collect();
            if name == "taylor_term" {
                return expr(protocol::taylor_term(e, n, &rest[0], &rest[1..]));
            }
            if !e.is_Pow() {
                not_ported("_taylor_term of anything but a Pow");
            }
            expr(crate::series::power::binomial_taylor_term(e, n, &rest[0]))
        }
        "extract_leading_order" => {
            let [symbols, point] = args.bind(["symbols", "point"], 1);
            if !e.is_Add() || given(point).is_some() {
                not_ported("extract_leading_order with these arguments");
            }
            let symbols = match symbols {
                Some(o @ (Obj::List(_) | Obj::Tuple(_))) => super::routes::expr_items(&o, name),
                o => vec![sympified(o)],
            };
            let terms = crate::order::extract_leading_order(e, &symbols, None);
            Obj::tuple(terms.into_iter().map(|(t, o)| pair(t, o)).collect())
        }
        _ => not_ported(format!("the method {name}")),
    }
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
