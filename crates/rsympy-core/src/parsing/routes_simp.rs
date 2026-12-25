//! Routes of `simplify.simplify`, `ratsimp` and `combsimp`: see [`super::routes`].

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::py::PyDict;
use crate::simplify::constant::{self, Constancy, ConstantFlags, Equality};
use crate::simplify::dotprod::dotprodsimp_with_flag;
use crate::simplify::separate::{self, SeparateBy, VarKey};
use crate::simplify::sums::{self, CombineBy};
use crate::simplify::{Measure, SimplifyOptions, combsimp, ratsimp, simplify_with, special};

use super::dispatch;
use super::eval::{Args, Num, num, sympify, sympify_expr};
use super::pyobj::Obj;
use super::routes::{basic, dict, expr, flag, fuzzy, given, small, sympified};

/// The `measure` argument of `simplify`.
pub(super) fn measure(f: &Obj) -> Option<Measure> {
    if matches!(f, Obj::Entry(e) if e.target == "sympy.core.function.count_ops") {
        return None;
    }
    let f = f.clone();
    Some(Rc::new(move |e: &Expr| {
        let value = dispatch::call(&f, vec![expr(e.clone())], vec![]);
        match num(&value) {
            Some(Num::I(i)) => i.to_f64().unwrap_or(f64::INFINITY),
            Some(Num::F(x)) => x,
            _ if value.as_expr().is_some_and(Expr::is_Number) => {
                let x = dispatch::call(
                    &dispatch::object("builtins.float", true),
                    vec![value.clone()],
                    vec![],
                );
                match num(&x) {
                    Some(Num::F(x)) => x,
                    _ => unreachable!("a float"),
                }
            }
            _ => not_ported("simplify with a measure that gives no Python number"),
        }
    }))
}

/// The `ratio` argument of `simplify`.
fn ratio(r: &Obj) -> f64 {
    match (r, num(r)) {
        (Obj::Expr(e), _) if e.is_cls(C::Infinity) => f64::INFINITY,
        (_, Some(Num::I(i))) => i.to_f64().unwrap_or(f64::INFINITY),
        (_, Some(Num::F(x))) => x,
        (Obj::Expr(e), _) if e.is_Rational() => crate::numbers::number_float(e),
        _ => not_ported("simplify with this ratio"),
    }
}

/// The keyword arguments of `simplify`, `simplify.<keyword>` taken out of
/// `args`. (It ignores keywords it does not know.)
pub(crate) fn simplify_options(args: &mut Args) -> SimplifyOptions {
    let mut opts = SimplifyOptions::default();
    if let Some(r) = args.take("ratio") {
        opts.ratio = ratio(&r);
    }
    if let Some(f) = args.take("measure") {
        opts.measure = measure(&f);
    }
    if let Some(r) = args.take("rational") {
        opts.rational = given(Some(r)).map(|r| r.truthy());
    }
    opts.inverse = flag(args.take("inverse"), false);
    opts.doit = flag(args.take("doit"), true);
    args.kw.clear();
    opts
}

fn simplify(mut args: Args) -> Obj {
    let names = ["ratio", "measure", "rational", "inverse", "doit"];
    if args.pos.len() > 1 {
        let given = args.pos.split_off(1);
        if given.len() > names.len() {
            not_ported("simplify with these arguments");
        }
        args.kw
            .extend(names.iter().map(|n| (*n).to_string()).zip(given));
    }
    let opts = simplify_options(&mut args);
    let [e] = args.bind(["expr"], 1);
    let e = match e {
        // sympify(expr, rational=rational)
        Some(text @ Obj::Str(_)) if opts.rational != Some(false) => {
            let rational = opts.rational.map_or(Obj::None, Obj::Bool);
            sympify_expr(&super::calls::call_sympify(Args {
                name: "sympify".to_string(),
                pos: vec![text],
                kw: vec![("rational".to_string(), rational)],
            }))
        }
        e => sympified(e),
    };
    expr(simplify_with(&e, &opts))
}

fn restore(d: PyDict<Expr, Expr>) -> Obj {
    dict(d.into_iter().map(|(k, v)| (k, expr(v))), expr)
}

fn posify(e: Obj) -> Obj {
    let many: Vec<Obj> = match &e {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::Set(_) | Obj::Dict(_) => not_ported("posify of a set or dict"),
        _ => {
            let (e, reps) = crate::simplify::posify(&sympify_expr(&e));
            return Obj::tuple(vec![expr(e), restore(reps)]);
        }
    };
    let eqs: Vec<Expr> = many.iter().map(sympify_expr).collect();
    let (eqs, reps) = separate::posify_all(&eqs);
    let eqs = eqs.into_iter().map(Obj::Expr).collect();
    let eqs = match e {
        Obj::List(_) => Obj::list(eqs),
        _ => Obj::tuple(eqs),
    };
    Obj::tuple(vec![eqs, restore(reps)])
}

fn separatevars(mut args: Args) -> Obj {
    let [e, symbols, as_dict, force] = args.bind(["expr", "symbols", "dict", "force"], 1);
    let e = sympified(e);
    let force = flag(force, false);
    if !flag(as_dict, false) {
        return expr(separate::separatevars(&e, force));
    }
    let by = match symbols {
        None => SeparateBy::All,
        Some(Obj::None) => SeparateBy::Nothing,
        Some(o) if !o.truthy() => SeparateBy::All,
        Some(Obj::List(l)) => SeparateBy::Symbols(l.borrow().iter().map(sympify_expr).collect()),
        Some(Obj::Tuple(t)) => SeparateBy::Symbols(t.iter().map(sympify_expr).collect()),
        Some(_) => not_ported("separatevars with these symbols"),
    };
    let key = |k: VarKey| match k {
        VarKey::Symbol(e) => expr(e),
        VarKey::Coeff => Obj::str("coeff"),
    };
    match separate::separatevars_dict(&e, &by, force) {
        None => Obj::None,
        Some(d) => dict(d.into_iter().map(|(k, v)| (k, expr(v))), key),
    }
}

/// `nfloat(expr, n, exponent, dkeys)`.
fn nfloat(e: &Obj, n: i64, exponent: bool, dkeys: bool) -> Obj {
    let one = |e: &Obj| nfloat(e, n, exponent, dkeys);
    match e {
        Obj::List(l) => Obj::list(l.borrow().iter().map(one).collect()),
        Obj::Tuple(t) => Obj::tuple(t.iter().map(one).collect()),
        Obj::Dict(d) => {
            let items = d.borrow();
            let item = |(k, v): &(Obj, Obj)| (if dkeys { one(k) } else { k.clone() }, one(v));
            Obj::Dict(Rc::new(RefCell::new(items.iter().map(item).collect())))
        }
        Obj::Matrix(m) => super::matobj::wrap(
            m.borrow()
                .applyfunc(&mut |e| crate::nfloat::nfloat(e, n, exponent)),
        ),
        Obj::Set(v) => super::eval::new_set(v.iter().map(one).collect()),
        Obj::Expr(d) if d.is_cls(C::Dict) => {
            let one = |e: &Expr| sympify_expr(&one(&expr(e.clone())));
            let items = d.args().iter().map(|p| {
                let k = if dkeys {
                    one(p.arg(0))
                } else {
                    p.arg(0).clone()
                };
                crate::containers::tuple(vec![k, one(p.arg(1))])
            });
            expr(crate::containers::dict(items.collect()))
        }
        e => expr(crate::nfloat::nfloat(&sympify_expr(e), n, exponent)),
    }
}

/// `f(self, other, method=0)`.
fn combine(f: fn(&Expr, &Expr, CombineBy) -> Expr, mut args: Args) -> Obj {
    let [a, b, method] = args.bind(["self", "other", "method"], 2);
    let method = match method.map_or(0, |m| small(&m, "a method")) {
        0 => CombineBy::Limits,
        1 => CombineBy::Functions,
        _ => not_ported("this method of combining sums"),
    };
    expr(f(&basic(a, "a sum"), &basic(b, "a sum"), method))
}

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    // f(expr)
    let plain = |f: fn(&Expr) -> Expr, mut args: Args| {
        let [e] = args.bind(["expr"], 1);
        expr(f(&sympified(e)))
    };
    if target == "sympy.core.function.nfloat" {
        let [e, n, exponent, dkeys] = args.bind(["expr", "n", "exponent", "dkeys"], 1);
        let n = n.map_or(15, |n| small(&n, "a precision"));
        let e = e.expect("required");
        return Ok(nfloat(&e, n, flag(exponent, false), flag(dkeys, false)));
    }
    let Some(name) = target
        .strip_prefix("sympy.simplify.simplify.")
        .or_else(|| target.strip_prefix("sympy.simplify."))
    else {
        return Err(args);
    };
    Ok(match name {
        "simplify" => simplify(args),
        "separatevars" => separatevars(args),
        "posify" => {
            let [e] = args.bind(["eq"], 1);
            posify(sympify(&e.expect("required")))
        }
        "hypersimp" => {
            let [f, k] = args.bind(["f", "k"], 2);
            special::hypersimp(&sympified(f), &basic(k, "hypersimp")).map_or(Obj::None, expr)
        }
        "hypersimilar" => {
            let [f, g, k] = args.bind(["f", "g", "k"], 3);
            let k = basic(k, "hypersimilar");
            fuzzy(special::hypersimilar(&sympified(f), &sympified(g), &k))
        }
        "inversecombine" => plain(special::inversecombine, args),
        "kroneckersimp" => plain(special::kroneckersimp, args),
        "besselsimp" => plain(crate::simplify::bessel::besselsimp, args),
        "nthroot" => {
            let [e, n, max_len, prec] = args.bind(["expr", "n", "max_len", "prec"], 2);
            if prec.is_some() {
                not_ported("nthroot with a prec");
            }
            let max_len = max_len.map_or(4, |m| small(&m, "a max_len"));
            let max_len = usize::try_from(max_len)
                .unwrap_or_else(|_| not_ported("nthroot with a negative max_len"));
            expr(special::nthroot(&sympified(e), &sympified(n), max_len))
        }
        "dotprodsimp" => {
            let [e, withsimp] = args.bind(["expr", "withsimp"], 1);
            let (e, simplified) = dotprodsimp_with_flag(&sympified(e));
            if flag(withsimp, false) {
                Obj::tuple(vec![expr(e), Obj::Bool(simplified)])
            } else {
                expr(e)
            }
        }
        "sum_combine" => {
            let [t] = args.bind(["s_t"], 1);
            let terms = super::routes::expr_items(&t.expect("required"), "sum_combine");
            expr(sums::sum_combine(terms))
        }
        "sum_add" => combine(sums::sum_add, args),
        "product_mul" => combine(sums::product_mul, args),
        "sum_simplify" | "product_simplify" => {
            let opts = simplify_options(&mut args);
            let [e] = args.bind(["s"], 1);
            let f = if name == "sum_simplify" {
                sums::sum_simplify
            } else {
                sums::product_simplify
            };
            expr(f(&basic(e, name), &opts))
        }
        "factor_sum" if args.pos.len() == 1 && args.kw.is_empty() => plain(sums::factor_sum, args),
        "combsimp.combsimp" => plain(combsimp::combsimp, args),
        "ratsimp.ratsimp" => plain(ratsimp::ratsimp, args),
        _ => return Err(args),
    })
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &["simplify", "is_constant", "equals", "combsimp", "ratsimp"];

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        "simplify" => {
            let opts = simplify_options(&mut args);
            let [] = args.bind([], 0);
            expr(simplify_with(e, &opts))
        }
        "equals" => {
            let failing = args.take("failing_expression");
            let [other, by_position] = args.bind(["other", "failing_expression"], 1);
            let other = other.expect("required");
            let failing = flag(failing.or(by_position), false);
            let other = match sympify(&other) {
                Obj::Expr(o) => o,
                _ => not_ported("equals with this other"),
            };
            if !failing || !e.is_a(crate::generated::Tag::Expr) {
                return fuzzy(crate::relational::equals(e, &other));
            }
            match constant::equals_or_expression(e, &other) {
                Equality::Known(v) => fuzzy(v),
                Equality::Failing(diff) => expr(diff),
            }
        }
        "is_constant" => {
            let flags = ConstantFlags {
                simplify: flag(args.take("simplify"), true),
                failing_number: flag(args.take("failing_number"), false),
            };
            args.kw.clear();
            let wrt: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            match constant::is_constant_with(e, &wrt, flags) {
                Constancy::Known(v) => fuzzy(v),
                Constancy::Number(n) => expr(n),
            }
        }
        "combsimp" => {
            let [] = args.bind([], 0);
            expr(combsimp::combsimp(e))
        }
        "ratsimp" => {
            let [] = args.bind([], 0);
            expr(ratsimp::ratsimp(e))
        }
        _ => not_ported(format!("the method {name}")),
    }
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
