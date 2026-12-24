//! More of SymPy's functions, methods and attributes by name, beyond
//! [`super::routes`]: the objects that are no plain expressions (sets,
//! containers, `Sum` and `Integral`, `AccumBounds`, `Lambda`), and the
//! methods that evaluate (`doit`, `diff`, `rewrite`).
//!
//! [`method`], [`class_method`] and [`function`] give the arguments back,
//! and [`attribute`] gives `None`, for what has no route here.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;

use crate::accumbounds;
use crate::basic::{self, Pattern, SubsArgs};
use crate::concrete;
use crate::containers;
use crate::ctx;
use crate::derivative;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{self, HintValue, Hints, lambda};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::sets;

use super::calls;
use super::dispatch;
use super::eval::{
    self, Args, index, is_plain, py_eq, sympify_expr, sympify_strict, type_error, type_name,
};
use super::pyobj::Obj;
use super::routes;
use super::routes_classes;
use super::routes_misc;
use super::routes_numbers;
use super::routes_simplify;

pub(super) fn expr(e: Expr) -> Obj {
    Obj::Expr(e)
}

pub(super) fn fuzzy(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

pub(super) fn int(i: impl Into<Int>) -> Obj {
    Obj::Int(i.into())
}

pub(super) fn exprs(v: Vec<Expr>) -> Vec<Obj> {
    v.into_iter().map(Obj::Expr).collect()
}

pub(super) fn pair(a: Expr, b: Expr) -> Obj {
    Obj::tuple(vec![expr(a), expr(b)])
}

pub(super) fn dict(items: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(items)))
}

pub(super) fn set(v: Vec<Expr>) -> Obj {
    Obj::Set(Rc::new(exprs(v)))
}

pub(super) fn flag(o: Option<Obj>, default: bool) -> bool {
    o.map_or(default, |v| v.truthy())
}

pub(super) fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

/// `_sympify` of a required argument.
fn strict(o: Option<Obj>) -> Expr {
    sympify_strict(&o.expect("required"))
}

fn small(o: &Obj, what: &str) -> i64 {
    match index(o).and_then(|i| i.as_i64()) {
        Some(i) if i.unsigned_abs() < 1 << 31 => i,
        _ => not_ported(format!("{what} of this type or size")),
    }
}

/// The items of a Python or SymPy sequence.
pub(super) fn items(o: &Obj, what: &str) -> Vec<Obj> {
    match o {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => exprs(e.args().to_vec()),
        _ => not_ported(format!("{what} with a {}", type_name(o))),
    }
}

/// Keyword hints, as `doit`, `rewrite` and `expand` pass them on.
pub(super) fn hints(kw: Vec<(String, Obj)>, what: &str) -> Hints {
    let mut hints = Hints::default();
    for (k, v) in kw {
        let v = match v {
            Obj::Bool(b) => HintValue::Bool(b),
            Obj::Int(i) => HintValue::Int(i),
            Obj::None => HintValue::None,
            Obj::Expr(e) => HintValue::Expr(e),
            _ => not_ported(format!("{what} with this {k}")),
        };
        hints.set(&k, v);
    }
    hints
}

/// The `*symbols` of `diff`.
fn variables(v: &[Obj]) -> Vec<Expr> {
    v.iter()
        .map(|o| match o {
            Obj::List(_) => not_ported("ArrayDerivative"),
            Obj::Tuple(t) if matches!(t.first(), Some(Obj::List(_) | Obj::Tuple(_))) => {
                not_ported("ArrayDerivative")
            }
            o => sympify_expr(o),
        })
        .collect()
}

fn diff_options(args: &mut Args) -> derivative::Options {
    let evaluate = flag(args.take("evaluate"), true);
    let simplify = flag(args.take("simplify"), true);
    if !args.kw.is_empty() {
        not_ported("diff with other options");
    }
    derivative::Options { evaluate, simplify }
}

/// The name of a `rewrite` rule: `rule.__name__`, or the class's.
fn rule_name(o: &Obj) -> String {
    match o {
        Obj::Str(t) => t.to_string(),
        Obj::Entry(e) => {
            let name = e.target.rsplit('.').next().expect("a name");
            name.to_string()
        }
        Obj::UndefFunction(f) => f.name.to_string(),
        Obj::Expr(e) => e.class_name().to_string(),
        o => not_ported(format!("rewrite in terms of a {}", type_name(o))),
    }
}

// ---------------------------------------------------------------------------
// methods

/// Whether [`method`] has a route for `e.name(...)`.
pub(super) fn has_method(e: &Expr, name: &str) -> bool {
    let set = e.is_a(Tag::Set);
    if routes_numbers::has_method(e, name) || routes_misc::has_method(e, name) {
        return true;
    }
    match name {
        "rewrite" | "doit" | "as_dummy" => true,
        // Basic's, which routes::call_method knows; the containers and sets
        // that have one of their own are below
        "atoms" | "compare" | "dummy_eq" | "find" | "has" | "has_free" | "has_xfree" | "match"
        | "replace" | "xreplace" | "count" | "subs" | "matches" => true,
        "diff" => e.is_a(Tag::Expr) || e.is_a(Tag::BooleanFunction),
        "evalf" | "n" => !is_plain(e),
        "intersect"
        | "union"
        | "contains"
        | "is_subset"
        | "is_superset"
        | "issubset"
        | "issuperset"
        | "is_proper_subset"
        | "is_proper_superset"
        | "is_disjoint"
        | "isdisjoint"
        | "complement"
        | "powerset"
        | "symmetric_difference"
        | "as_relational"
        | "_contains"
            if set =>
        {
            true
        }
        "intersection" | "union" if e.is_cls(C::AccumulationBounds) => true,
        "contains" if e.is_cls(C::Order) => true,
        "simplify" if e.is_a(Tag::Expr) && is_plain(e) || set => true,
        "_eval_func" => e.is_cls(C::SetExpr),
        "as_set" => e.is_a(Tag::Boolean) || set,
        "flatten" => e.is_cls(C::ProductSet),
        "tuple_count" | "index" if e.is_cls(C::Tuple) => true,
        "get" | "keys" | "values" | "items" => e.is_cls(C::Dict),
        "rcall" => true,
        "_new_rawargs" => matches!(e.cls(), C::Add | C::Mul),
        "removeO" | "getO" => e.is_a(Tag::Expr),
        "as_expr" => e.is_a(Tag::Expr),
        "equals" => is_plain(e),
        "taylor_term" => e.is_a(Tag::Application),
        "as_finite_difference" => e.is_cls(C::Derivative),
        "to_nnf" | "to_anf" | "simplify" if e.is_a(Tag::Boolean) && !e.is_a(Tag::Expr) => true,
        "simplify" => e.is_a(Tag::Expr),
        "to_nnf" => e.is_a(Tag::Boolean),
        "as_expr_set_pairs" | "_intervals" | "piecewise_integrate" => e.is_cls(C::Piecewise),
        _ => false,
    }
}

/// `e.name(*args, **kwargs)`.
pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !has_method(e, name) {
        return Err(args);
    }
    args.name = name.to_string();
    let args = match routes_misc::method(e, name, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let mut args = match routes_numbers::method(e, name, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let none = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    let is_set = e.is_a(Tag::Set);
    let one = |args: &mut Args, name: &str| -> Expr {
        let [x] = args.bind([name], 1);
        sympify_expr(&x.expect("required"))
    };
    Ok(match name {
        "rewrite" => {
            let deep = flag(args.take("deep"), true);
            let hints = hints(std::mem::take(&mut args.kw), "rewrite");
            let Some((rule, pattern)) = args.pos.split_last() else {
                return Ok(expr(e.clone()));
            };
            let pattern: Vec<Pattern> = match pattern {
                // if iterable(pattern[0]): pattern = pattern[0]
                [p @ (Obj::List(_) | Obj::Tuple(_))] => {
                    items(p, name).iter().map(routes::pattern).collect()
                }
                p => p.iter().map(routes::pattern).collect(),
            };
            expr(crate::rewrite::rewrite(
                e,
                &pattern,
                &rule_name(rule),
                deep,
                &hints,
            ))
        }
        "doit" => {
            if !args.pos.is_empty() {
                type_error("doit() takes 1 positional argument");
            }
            expr(e.doit(&hints(args.kw, name)))
        }
        "diff" => {
            let options = diff_options(&mut args);
            expr(derivative::diff_with(e, &variables(&args.pos), options))
        }
        "as_dummy" => {
            none(&mut args);
            expr(if e.is_a(Tag::Symbol) {
                crate::symbol::as_dummy(e)
            } else {
                crate::binding::as_dummy(e)
            })
        }
        "atoms" | "compare" | "dummy_eq" | "find" | "has_free" | "has_xfree" | "match"
        | "replace" | "xreplace" | "count" | "matches" => {
            return Ok(routes::call_method(e, name, args));
        }
        "has" | "evalf" | "n" => return Ok(calls::call_method(&expr(e.clone()), name, args)),
        "subs" => {
            // the keywords, and a class as the thing to replace
            let simultaneous = flag(args.take("simultaneous"), false);
            let hack2 = flag(args.take("hack2"), false);
            args.no_more_keywords();
            return subs(e, args, simultaneous, hack2);
        }
        "rcall" => {
            args.no_more_keywords();
            expr(rcall(e, &args.sympify()))
        }
        "_new_rawargs" => {
            let _ = args.take("reeval");
            args.no_more_keywords();
            expr(new_rawargs(e, args.sympify()))
        }
        "removeO" => {
            none(&mut args);
            expr(remove_o(e))
        }
        "getO" => {
            none(&mut args);
            get_o(e).map_or(Obj::None, expr)
        }
        "as_expr" => {
            args.no_more_keywords();
            if !args.pos.is_empty() {
                not_ported("as_expr with generators");
            }
            expr(e.clone())
        }
        "equals" => {
            let [other, failing] = args.bind(["other", "failing_expression"], 1);
            if flag(failing, false) {
                not_ported("equals with failing_expression");
            }
            let other = sympify_expr(&other.expect("required"));
            if e.is_a(Tag::Relational) {
                fuzzy(crate::relational::equals(e, &other))
            } else if e.is_a(Tag::Boolean) && !e.is_a(Tag::Expr) {
                Obj::Bool(crate::logic::boolalg::boolean_equals(e, &other))
            } else if !other.is_a(Tag::Expr) {
                // other = sympify(other); if not isinstance(other, Expr)
                Obj::Bool(false)
            } else {
                fuzzy(crate::rounding::expr_equals(e, &other))
            }
        }
        "to_nnf" => {
            let [simplify] = args.bind(["simplify"], 0);
            expr(crate::logic::boolalg::to_nnf_method(
                e,
                flag(simplify, true),
            ))
        }
        "to_anf" => {
            let [deep] = args.bind(["deep"], 0);
            expr(crate::logic::boolalg::to_anf_method(e, flag(deep, true)))
        }
        // (SetExpr's)
        "_eval_func" => {
            let [f] = args.bind(["func"], 1);
            let f = sympify_expr(&f.expect("required"));
            let set = sets::arith::set_function(&f, e.arg(0));
            let set = set.unwrap_or_else(|| sets::image_set(&f, vec![e.arg(0).clone()]));
            expr(crate::construct::raw(C::SetExpr, vec![set]))
        }
        "simplify" if e.is_a(Tag::Expr) || is_set => {
            if !args.pos.is_empty() {
                type_error("simplify() takes 1 positional argument");
            }
            expr(crate::logic::simplify::by_name(e, args.kw))
        }
        "simplify" => {
            if !args.pos.is_empty() || !args.kw.is_empty() {
                not_ported("simplify with options");
            }
            expr(if e.is_a(Tag::Relational) {
                crate::relational::simplify(e)
            } else {
                crate::logic::simplify::simplify(e)
            })
        }
        "taylor_term" => {
            args.no_more_keywords();
            if args.pos.len() < 2 {
                type_error("taylor_term() missing required arguments");
            }
            let n = small(&args.pos[0], "taylor_term");
            let rest: Vec<Expr> = args.pos[1..].iter().map(sympify_expr).collect();
            expr(taylor_term(e.cls(), n, &rest[0], &rest[1..]))
        }
        "as_finite_difference" => {
            let [points, x0, wrt] = args.bind(["points", "x0", "wrt"], 0);
            let x0 = given(x0).map(|x| sympify_expr(&x));
            let wrt = given(wrt).map(|x| sympify_expr(&x));
            let points = match points {
                None => derivative::Points::Step(s::one()),
                Some(o @ (Obj::List(_) | Obj::Tuple(_))) => {
                    derivative::Points::List(items(&o, name).iter().map(sympify_expr).collect())
                }
                Some(Obj::Expr(t)) if t.is_cls(C::Tuple) => {
                    derivative::Points::List(t.args().to_vec())
                }
                Some(o) => derivative::Points::Step(sympify_expr(&o)),
            };
            expr(derivative::as_finite_difference(
                e,
                &points,
                x0.as_ref(),
                wrt.as_ref(),
            ))
        }
        "as_expr_set_pairs" => {
            let [domain] = args.bind(["domain"], 0);
            let domain = given(domain).map(|d| sympify_expr(&d));
            let v = functions::piecewise::as_expr_set_pairs(e, domain.as_ref());
            Obj::list(v.into_iter().map(|(a, b)| pair(a, b)).collect())
        }
        "_intervals" | "piecewise_integrate" => return Err(args),
        // ------------------------------------------------------ containers
        "tuple_count" => {
            let [v] = args.bind(["value"], 1);
            let v = v.expect("required");
            int(e
                .args()
                .iter()
                .filter(|a| py_eq(&expr((*a).clone()), &v))
                .count() as i64)
        }
        "index" => {
            let [v, start, stop] = args.bind(["value", "start", "stop"], 1);
            let at = |o: Option<Obj>| given(o).map(|o| small(&o, "an index"));
            let i = containers::tuple_index(
                e,
                &sympify_expr(&v.expect("required")),
                at(start),
                at(stop),
            );
            int(i as i64)
        }
        "get" => {
            let [key, default] = args.bind(["key", "default"], 1);
            let default = default.unwrap_or(Obj::None);
            let key = key.expect("required");
            match eval::convert(&key) {
                Some(key) => containers::dict_get(e, &key).map_or(default, expr),
                None => default,
            }
        }
        "keys" | "values" | "items" => return Err(args),
        // ------------------------------------------------------------ sets
        "intersection" if !is_set => {
            let other = one(&mut args, "other");
            accumbounds::intersection(e, &other).map_or(Obj::None, expr)
        }
        "union" if !is_set => {
            let other = one(&mut args, "other");
            accumbounds::union(e, &other).map_or(Obj::None, expr)
        }
        "contains" if !is_set => {
            let other = one(&mut args, "expr");
            fuzzy(crate::order::contains(e, &other))
        }
        "intersect" => expr(sets::intersection(vec![e.clone(), one(&mut args, "other")])),
        "union" => expr(sets::union(vec![e.clone(), one(&mut args, "other")])),
        "contains" => {
            let [other] = args.bind(["other"], 1);
            expr(sets::contains(e, &strict(other)))
        }
        "_contains" => {
            let [other] = args.bind(["other"], 1);
            let other = match other.expect("required") {
                Obj::Expr(e) => e,
                o if matches!(e.cls(), C::ImageSet | C::FiniteSet) => sympify_strict(&o),
                _ => return Err(args),
            };
            if e.is_cls(C::PowerSet) {
                not_ported("PowerSet._contains");
            }
            sets::contains_(e, &other).map_or(Obj::None, expr)
        }
        "is_subset" | "issubset" => fuzzy(sets::is_subset(e, &set_arg(&mut args))),
        "is_superset" | "issuperset" => fuzzy(sets::is_superset(e, &set_arg(&mut args))),
        "is_proper_subset" => fuzzy(sets::is_proper_subset(e, &set_arg(&mut args))),
        "is_proper_superset" => fuzzy(sets::is_proper_superset(e, &set_arg(&mut args))),
        "is_disjoint" | "isdisjoint" => Obj::Bool(sets::is_disjoint(e, &one(&mut args, "other"))),
        "complement" => {
            let [u] = args.bind(["universe"], 1);
            expr(sets::complement(&strict(u), e))
        }
        "symmetric_difference" => expr(sets::symmetric_difference(e, &one(&mut args, "other"))),
        "powerset" => {
            none(&mut args);
            expr(sets::powerset(e))
        }
        "as_set" => {
            none(&mut args);
            expr(if is_set {
                e.clone()
            } else {
                sets::as_set::as_set(e)
            })
        }
        "as_relational" => {
            args.no_more_keywords();
            expr(sets::as_relational(e, &args.sympify()))
        }
        "flatten" => {
            none(&mut args);
            expr(sets::product_flatten(e))
        }
        _ => return Err(args),
    })
}

/// The argument of `is_subset` and its relatives, which must be a set.
fn set_arg(args: &mut Args) -> Expr {
    let [other] = args.bind(["other"], 1);
    match other.expect("required") {
        Obj::Expr(e) if e.is_a(Tag::Set) => e,
        o => raise(ErrorKind::ValueError, format!("Unknown argument '{o:?}'")),
    }
}

/// `e.subs(*args, simultaneous=simultaneous)`.
fn subs(e: &Expr, args: Args, simultaneous: bool, hack2: bool) -> Result<Obj, Args> {
    if !simultaneous && !hack2 {
        return Ok(calls::call_method(&expr(e.clone()), "subs", args));
    }
    let side = |o: &Obj| match o {
        Obj::List(_) | Obj::UndefFunction(_) | Obj::Entry(_) => {
            not_ported(format!("subs with a {}", type_name(o)))
        }
        o => sympify_expr(o),
    };
    let old_new = |o: &Obj| match items(o, "subs").as_slice() {
        [a, b] => (side(a), side(b)),
        _ => raise(ErrorKind::ValueError, "not two values to unpack"),
    };
    let pairs = match args.pos.as_slice() {
        [a, b] => SubsArgs::Pair(side(a), side(b)),
        [Obj::Dict(d)] => {
            SubsArgs::Unordered(d.borrow().iter().map(|(a, b)| (side(a), side(b))).collect())
        }
        [o @ (Obj::List(_) | Obj::Tuple(_))] => {
            SubsArgs::Sequence(items(o, "subs").iter().map(old_new).collect())
        }
        _ => return Err(args),
    };
    Ok(expr(basic::subs_with_hints(e, pairs, simultaneous, hack2)))
}

/// `Basic.rcall(*args)`.
fn rcall(e: &Expr, args: &[Expr]) -> Expr {
    // if callable(expr_to_call) and hasattr(expr_to_call, 'args') ...
    if e.is_cls(C::Lambda) || e.is_cls(C::IdentityFunction) {
        return lambda::call(e, args);
    }
    if e.is_a(Tag::Predicate) {
        return crate::assumptions::apply(e, args.to_vec());
    }
    if e.is_Symbol() {
        not_ported("rcall of a Symbol");
    }
    if e.args().is_empty() {
        return e.clone();
    }
    e.func(e.args().iter().map(|a| rcall(a, args)).collect())
}

/// `AssocOp._new_rawargs(*args)`.
fn new_rawargs(e: &Expr, args: Vec<Expr>) -> Expr {
    let commutative = if e.is_commutative() == Some(false) {
        None
    } else {
        Some(e.is_commutative())
    };
    crate::construct::assoc_from_args(e.cls(), args, commutative)
}

/// `e.removeO()`.
pub(super) fn remove_o(e: &Expr) -> Expr {
    match e.cls() {
        C::Order => s::zero(),
        C::Add => {
            let args = e.args();
            if !args.iter().any(Expr::is_Order) {
                return e.clone();
            }
            // _new_rawargs(*[a for a in args if not a.is_Order])
            new_rawargs(e, args.iter().filter(|a| !a.is_Order()).cloned().collect())
        }
        _ => e.clone(),
    }
}

/// `e.getO()`.
fn get_o(e: &Expr) -> Option<Expr> {
    match e.cls() {
        C::Order => Some(e.clone()),
        C::Add => {
            let o: Vec<Expr> = e.args().iter().filter(|a| a.is_Order()).cloned().collect();
            (!o.is_empty()).then(|| new_rawargs(e, o))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// attributes

/// `e.name`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let arg = |i: usize| Some(expr(e.arg(i).clone()));
    let cls = e.cls();
    if let Some(v) = routes_classes::attribute(e, name).or_else(|| routes_misc::attribute(e, name))
    {
        return Some(v);
    }
    if !is_plain(e) {
        match name {
            "args" => return Some(Obj::tuple(exprs(e.args().to_vec()))),
            "free_symbols" => return Some(set(e.free_symbols())),
            "is_number" => return Some(Obj::Bool(e.is_a(Tag::Expr) && e.is_number())),
            _ => {}
        }
        if let Some(f) = name
            .strip_prefix("is_")
            .and_then(crate::facts::Fact::from_name)
        {
            return Some(fuzzy(e.is(f)));
        }
        if let Some(v) = routes::attribute(e, name) {
            return Some(v);
        }
    }
    match (cls, name) {
        (_, "is_comparable") if e.is_a(Tag::Expr) => return Some(Obj::Bool(e.is_comparable())),
        (_, "_diff_wrt") if e.is_a(Tag::Expr) => {
            return Some(Obj::Bool(derivative::diff_wrt(e)));
        }
        (_, "binary_symbols") if is_plain(e) => {
            return Some(set(crate::relational::binary_symbols(e)));
        }
        (_, "canonical_variables") => {
            return Some(dict(
                crate::binding::canonical_variables(e)
                    .iter()
                    .map(|(k, v)| (expr(k.clone()), expr(v.clone())))
                    .collect(),
            ));
        }
        (_, "bound_symbols") => {
            return crate::binding::bound_symbols(e).map(|v| Obj::list(exprs(v)));
        }
        (C::Float, "_mpf_") => {
            let (m, _) = e.as_float()?;
            return Some(Obj::tuple(vec![
                int(i64::from(m.sign)),
                Obj::Int(m.man.clone()),
                int(m.exp),
                int(m.bc),
            ]));
        }
        (C::BooleanTrue | C::BooleanFalse, "canonical") => return Some(expr(e.clone())),
        (C::BooleanTrue, "negated") => return Some(expr(s::false_())),
        (C::BooleanFalse, "negated") => return Some(expr(s::true_())),
        (C::Exp, "exp") => return arg(0),
        (C::Exp, "base") => return Some(expr(s::exp1())),
        (C::ExprCondPair, "expr") => return arg(0),
        (C::ExprCondPair, "cond") => return arg(1),
        (C::Lambda | C::IdentityFunction, _) => {
            return Some(match name {
                "expr" => expr(lambda::expr(e)),
                "signature" => expr(lambda::signature(e)),
                "variables" => Obj::tuple(exprs(lambda::variables(e))),
                "is_identity" => Obj::Bool(lambda::is_identity(e)),
                _ => return None,
            });
        }
        (C::Derivative, _) => {
            return Some(match name {
                "expr" => return arg(0),
                "variables" => Obj::tuple(exprs(derivative::variables(e))),
                "_wrt_variables" => Obj::list(
                    e.args()[1..]
                        .iter()
                        .map(|t| expr(t.arg(0).clone()))
                        .collect(),
                ),
                "variable_count" => Obj::tuple(exprs(e.args()[1..].to_vec())),
                "derivative_count" => expr(derivative::derivative_count(e)),
                "canonical" => expr(derivative::canonical(e)),
                _ => return None,
            });
        }
        (C::Subs, _) => {
            return match name {
                "expr" => arg(0),
                "variables" => arg(1),
                "point" => arg(2),
                _ => None,
            };
        }
        (C::Integral | C::Sum | C::Product, _) => {
            return Some(match name {
                "function" => return arg(0),
                "limits" => Obj::tuple(exprs(concrete::limits(e).to_vec())),
                "variables" => Obj::list(exprs(concrete::variables(e))),
                "has_finite_limits" if cls != C::Integral => fuzzy(concrete::has_finite_limits(e)),
                "has_reversed_limits" if cls != C::Integral => {
                    fuzzy(concrete::has_reversed_limits(e))
                }
                "has_empty_sequence" if cls != C::Integral => {
                    fuzzy(concrete::has_empty_sequence(e))
                }
                "term" => return arg(0),
                _ => return None,
            });
        }
        (C::AccumulationBounds, _) => {
            return match name {
                "min" => arg(0),
                "max" => arg(1),
                "delta" => Some(expr(accumbounds::delta(e))),
                "mid" => Some(expr(accumbounds::mid(e))),
                _ => None,
            };
        }
        _ => {}
    }
    if !e.is_a(Tag::Set) {
        return None;
    }
    Some(match (cls, name) {
        (_, "inf") => expr(sets::inf(e)),
        (_, "sup") => expr(sets::sup(e)),
        (_, "is_empty") => fuzzy(sets::is_empty(e)),
        (_, "is_finite_set") => fuzzy(sets::is_finite_set(e)),
        (_, "is_iterable") => fuzzy(sets::is_iterable(e)),
        (_, "is_EmptySet") => {
            crate::ctx::warn_deprecated();
            if e.is_cls(C::EmptySet) {
                Obj::Bool(true)
            } else {
                Obj::None
            }
        }
        // (a class attribute of Set, and of the one class)
        (_, "is_Union") => Obj::Bool(e.is_cls(C::Union)),
        (_, "boundary") => expr(sets::boundary(e)),
        (_, "interior") => expr(sets::interior(e)),
        (_, "closure") => expr(sets::closure(e)),
        (_, "is_open") => fuzzy(sets::is_open(e)),
        (_, "is_closed") => fuzzy(sets::is_closed(e)),
        // FiniteSet._measure is the int 0, and EmptySet's
        (C::FiniteSet | C::EmptySet | C::Union, "measure") => {
            let m = sets::measure(e);
            if m.is_cls(C::Zero) { int(0) } else { expr(m) }
        }
        (_, "measure") => expr(sets::measure(e)),
        (C::Interval, "start" | "left" | "_inf") => return arg(0),
        (C::Interval, "end" | "right" | "_sup") => return arg(1),
        (C::Interval, "left_open") => return arg(2),
        (C::Interval, "right_open") => return arg(3),
        (C::Interval, "is_left_unbounded") => Obj::Bool(
            e.arg(0).is_cls(C::NegativeInfinity)
                || *e.arg(0) == crate::numbers::float_from_f64(f64::NEG_INFINITY),
        ),
        (C::Interval, "is_right_unbounded") => Obj::Bool(
            e.arg(1).is_cls(C::Infinity)
                || *e.arg(1) == crate::numbers::float_from_f64(f64::INFINITY),
        ),
        (C::Range, "start") => return arg(0),
        (C::Range, "stop") => return arg(1),
        (C::Range, "step") => return arg(2),
        (C::Range, "size") => expr(sets::range::size(e)),
        (C::Range, "reversed") => expr(sets::range::reversed(e)),
        (C::ConditionSet, "sym") => return arg(0),
        (C::ConditionSet, "condition") => return arg(1),
        (C::ConditionSet, "base_set") => return arg(2),
        (C::ImageSet, "lamda") => return arg(0),
        (C::ImageSet, "base_sets") => Obj::tuple(exprs(e.args()[1..].to_vec())),
        (C::ImageSet, "base_pset") => expr(sets::product_flatten(&sets::product_set(
            e.args()[1..].to_vec(),
        ))),
        (C::ImageSet, "base_set") => {
            let sets = &e.args()[1..];
            expr(if sets.len() == 1 {
                sets[0].clone()
            } else {
                sets::product_flatten(&sets::product_set(sets.to_vec()))
            })
        }
        (C::PowerSet, "arg") => return arg(0),
        (C::ProductSet, "sets") => Obj::tuple(exprs(e.args().to_vec())),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// methods and attributes of classes

/// `obj.name(*args)` for a class (or another object that is no SymPy
/// object).
pub(super) fn class_method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    args.name = name.to_string();
    let Obj::Entry(entry) = obj else {
        return Err(args);
    };
    if name == "from_real" && entry.target == "sympy.sets.fancysets.ComplexRegion" {
        return routes_misc::class_method(C::CartesianComplexRegion, name, args);
    }
    let Some(cls) = eval::basic_class(entry) else {
        return Err(args);
    };
    let mut args = match routes_misc::class_method(cls, name, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    Ok(match (cls, name) {
        (C::Add | C::Mul, "make_args") => {
            let [e] = args.bind(["expr"], 1);
            let e = sympify_expr(&e.expect("required"));
            Obj::tuple(exprs(if e.is_cls(cls) {
                e.args().to_vec()
            } else {
                vec![e]
            }))
        }
        (C::Intersection, "_handle_finite_sets") => {
            let [v] = args.bind(["args"], 1);
            let v = dispatch::iterate(&v.expect("required"));
            let v: Vec<Expr> = v.iter().map(sympify_expr).collect();
            sets::handlers::handle_finite_sets(&v).map_or(Obj::None, expr)
        }
        (C::And | C::Or, "make_args") => {
            let [e] = args.bind(["expr"], 1);
            let e = sympify_expr(&e.expect("required"));
            set(crate::logic::boolalg::make_args(cls, &e))
        }
        (C::Add | C::Mul, "_combine_inverse") => {
            let [l, r] = args.bind(["lhs", "rhs"], 2);
            let (l, r) = (
                sympify_expr(&l.expect("required")),
                sympify_expr(&r.expect("required")),
            );
            expr(if cls == C::Add {
                crate::matching::add_combine_inverse(&l, &r)
            } else {
                crate::matching::mul_combine_inverse(&l, &r)
            })
        }
        (C::Tuple, "fromiter") => {
            let [it] = args.bind(["args"], 1);
            let v = dispatch::iterate(&it.expect("required"));
            expr(containers::tuple(v.iter().map(sympify_expr).collect()))
        }
        (C::Derivative, "_sort_variable_count") => {
            let [vc] = args.bind(["vc"], 1);
            let vc = items(&vc.expect("required"), name)
                .iter()
                .map(|t| match items(t, name).as_slice() {
                    [v, c] => (sympify_expr(v), sympify_expr(c)),
                    _ => raise(ErrorKind::ValueError, "not two values to unpack"),
                })
                .collect();
            Obj::list(
                derivative::sort_variable_count(vc)
                    .into_iter()
                    .map(|(v, c)| expr(containers::tuple(vec![v, c])))
                    .collect(),
            )
        }
        _ => return Err(args),
    })
}

/// `obj.name` for a class or an undefined function.
pub(super) fn class_attribute(obj: &Obj, name: &str) -> Option<Obj> {
    if let Obj::UndefFunction(f) = obj {
        return Some(match name {
            "name" | "__name__" => Obj::str(&f.name),
            "nargs" => nargs(&functions::application::undefined_nargs(f)),
            "_diff_wrt" => Obj::Bool(false),
            _ => return None,
        });
    }
    let Obj::Entry(entry) = obj else {
        return None;
    };
    if entry.target == "sympy.core.add.global_parameters" {
        return Some(Obj::Bool(match name {
            "exp_is_pow" => ctx::exp_is_pow(),
            "evaluate" => ctx::evaluate(),
            "distribute" => ctx::distribute(),
            _ => return None,
        }));
    }
    routes_misc::class_attribute(eval::basic_class(entry)?, name)
}

/// `nargs` as the set SymPy keeps it as.
fn nargs(n: &functions::Nargs) -> Obj {
    expr(match n {
        functions::Nargs::Naturals0 => sets::naturals0(),
        functions::Nargs::Finite(v) => {
            sets::finite_set(v.iter().map(|i| Expr::integer(*i)).collect())
        }
    })
}

// ---------------------------------------------------------------------------
// functions

/// Calls the SymPy function (or class) called `target`.
pub(super) fn function(target: &str, args: Args) -> Result<Obj, Args> {
    let args = match routes_classes::function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let args = match routes_misc::function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let args = match routes_simplify::function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let mut args = match routes_numbers::function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    Ok(match target {
        "sympy.core.function.diff" => {
            let options = diff_options(&mut args);
            let Some((f, v)) = args.pos.split_first() else {
                type_error("diff() missing 1 required positional argument: 'f'");
            };
            let f = match f {
                Obj::Expr(e) => e.clone(),
                Obj::Int(_) | Obj::Float(_) => sympify_expr(f),
                _ => return Err(args),
            };
            expr(derivative::diff_function(&f, &variables(v), options))
        }
        "sympy.parsing.sympy_parser.parse_expr" => return parse_expr(args),
        "sympy.functions.elementary.piecewise.piecewise_fold" => {
            let [e, evaluate] = args.bind(["expr", "evaluate"], 1);
            let evaluate = match evaluate {
                None => Some(true),
                Some(Obj::None) => None,
                Some(v) => Some(v.truthy()),
            };
            expr(functions::piecewise::piecewise_fold(
                &sympify_expr(&e.expect("required")),
                evaluate,
            ))
        }
        "sympy.functions.elementary.piecewise.piecewise_exclusive" => {
            let skip = flag(args.take("skip_nan"), false);
            let deep = flag(args.take("deep"), true);
            let [e] = args.bind(["expr"], 1);
            expr(functions::piecewise::piecewise_exclusive(
                &sympify_expr(&e.expect("required")),
                skip,
                deep,
            ))
        }
        "sympy.functions.elementary.miscellaneous.real_root" => {
            let [arg, n, evaluate] = args.bind(["arg", "n", "evaluate"], 1);
            let n = given(n).map(|n| sympify_expr(&n));
            expr(functions::misc::real_root(
                &sympify_expr(&arg.expect("required")),
                n.as_ref(),
                given(evaluate).map(|v| v.truthy()),
            ))
        }
        "sympy.sets.sets.imageset" => {
            args.no_more_keywords();
            return imageset(args);
        }
        "sympy.core.function._mexpand" => {
            let [e, recursive] = args.bind(["expr", "recursive"], 1);
            let recursive = flag(recursive, false);
            let Some(e) = given(e) else {
                return Ok(Obj::None);
            };
            let mut e = strict(Some(e));
            loop {
                let was = e.clone();
                e = crate::expand::expand_mul(&crate::expand::expand_multinomial(&e, true), true);
                if !recursive || e == was {
                    return Ok(expr(e));
                }
            }
        }
        "sympy.logic.boolalg.as_Boolean" => {
            let [e] = args.bind(["e"], 1);
            let e = e.expect("required");
            match &e {
                Obj::Expr(e) => expr(crate::logic::boolalg::as_boolean(e)),
                Obj::Bool(b) => expr(if *b { s::true_() } else { s::false_() }),
                Obj::Int(i) if i.is_zero() => expr(s::false_()),
                Obj::Int(i) if *i == Int::from(1) => expr(s::true_()),
                _ => type_error(format!("expecting bool or Boolean, not `{e:?}`.")),
            }
        }
        "sympy.logic.boolalg.truth_table" => {
            let input = flag(args.take("input"), true);
            let [e, v] = args.bind(["expr", "variables"], 2);
            let v: Vec<Expr> = items(&v.expect("required"), "truth_table")
                .iter()
                .map(sympify_expr)
                .collect();
            let table =
                crate::logic::boolmap::truth_table(&sympify_expr(&e.expect("required")), &v);
            Obj::list(
                table
                    .into_iter()
                    .map(|(term, value)| {
                        if input {
                            Obj::tuple(vec![
                                Obj::list(term.into_iter().map(int).collect()),
                                expr(value),
                            ])
                        } else {
                            expr(value)
                        }
                    })
                    .collect(),
            )
        }
        "sympy.logic.boolalg.bool_map" => {
            let [a, b] = args.bind(["bool1", "bool2"], 2);
            let (a, b) = (
                sympify_expr(&a.expect("required")),
                sympify_expr(&b.expect("required")),
            );
            use crate::logic::boolmap::{BoolMap, bool_map};
            match bool_map(&a, &b) {
                BoolMap::False => Obj::Bool(false),
                BoolMap::None => Obj::None,
                BoolMap::Empty => dict(vec![]),
                BoolMap::Map(f, m) => Obj::tuple(vec![
                    expr(f),
                    dict(
                        m.iter()
                            .map(|(k, v)| (expr(k.clone()), expr(v.clone())))
                            .collect(),
                    ),
                ]),
            }
        }
        "sympy.logic.boolalg.anf_coeffs" => {
            let [v] = args.bind(["truthvalues"], 1);
            let v: Vec<i64> = items(&v.expect("required"), "anf_coeffs")
                .iter()
                .map(|o| small(o, "a bit"))
                .collect();
            Obj::list(
                crate::logic::boolalg::anf_coeffs(&v)
                    .into_iter()
                    .map(int)
                    .collect(),
            )
        }
        "sympy.logic.boolalg.term_to_integer" => {
            let [t] = args.bind(["term"], 1);
            let v: Vec<i64> = match t.expect("required") {
                Obj::Str(t) => t
                    .chars()
                    .map(|c| i64::from(c.to_digit(10).unwrap_or_else(|| not_ported("this term"))))
                    .collect(),
                o => items(&o, "term_to_integer")
                    .iter()
                    .map(|o| small(o, "a bit"))
                    .collect(),
            };
            Obj::Int(crate::logic::boolalg::term_to_integer(&v))
        }
        "sympy.logic.boolalg._convert_to_varsSOP" | "sympy.logic.boolalg._convert_to_varsPOS" => {
            let [m, v] = args.bind(["minterm", "variables"], 2);
            let m: Vec<i64> = items(&m.expect("required"), "a term")
                .iter()
                .map(|o| small(o, "a bit"))
                .collect();
            let v: Vec<Expr> = items(&v.expect("required"), "a term")
                .iter()
                .map(sympify_expr)
                .collect();
            expr(if target.ends_with("SOP") {
                crate::logic::boolalg::convert_to_vars_sop(&m, &v)
            } else {
                crate::logic::boolalg::convert_to_vars_pos(&m, &v)
            })
        }
        "sympy.functions.elementary.exponential.match_real_imag" => {
            let [e] = args.bind(["expr"], 1);
            match functions::exponential::match_real_imag(&strict(e)) {
                Some((a, b)) => pair(a, b),
                None => Obj::tuple(vec![Obj::None, Obj::None]),
            }
        }
        _ => {
            if let Some(name) = target.strip_prefix("builtins.") {
                return builtin(name, args);
            }
            return Err(args);
        }
    })
}

/// `imageset(*args)`.
fn imageset(args: Args) -> Result<Obj, Args> {
    if args.pos.len() < 2 {
        raise(
            ErrorKind::ValueError,
            format!("imageset expects at least 2 args, got: {}", args.pos.len()),
        );
    }
    let symbolic = |o: &Obj| match o {
        Obj::Expr(e) => e.is_symbol(),
        Obj::Tuple(t) => t.iter().all(|o| matches!(o, Obj::Expr(e) if e.is_symbol())),
        _ => false,
    };
    let (f, rest) = if args.pos.len() > 2 && symbolic(&args.pos[0]) {
        let f = lambda::lambda(&sympify_expr(&args.pos[0]), &sympify_expr(&args.pos[1]));
        (f, &args.pos[2..])
    } else {
        let f = match &args.pos[0] {
            Obj::Expr(e) if e.is_cls(C::Lambda) || e.is_cls(C::IdentityFunction) => e.clone(),
            Obj::Entry(_) | Obj::Lambda(_) | Obj::UndefFunction(_) => return Err(args),
            o => type_error(format!(
                "expecting lambda, Lambda, or FunctionClass, not '{}'.",
                type_name(o)
            )),
        };
        (f, &args.pos[1..])
    };
    let sets: Vec<Expr> = rest.iter().map(sympify_strict).collect();
    if !sets.iter().all(|x| x.is_a(Tag::Set)) {
        raise(
            ErrorKind::ValueError,
            "arguments after mapping should be sets",
        );
    }
    Ok(expr(sets::arith::imageset(&f, sets)))
}

/// `parse_expr(s, local_dict, transformations, global_dict, evaluate)`.
fn parse_expr(mut args: Args) -> Result<Obj, Args> {
    let [text, local, transformations, global, evaluate] = args.bind(
        [
            "s",
            "local_dict",
            "transformations",
            "global_dict",
            "evaluate",
        ],
        1,
    );
    if given(global).is_some() {
        not_ported("parse_expr with a global_dict");
    }
    let Some(Obj::Str(text)) = text else {
        not_ported("parse_expr of what is no string");
    };
    let locals = match given(local) {
        None => None,
        Some(Obj::Dict(d)) => {
            let mut out = PyDict::new();
            for (k, v) in d.borrow().iter() {
                let Obj::Str(k) = k else {
                    not_ported("parse_expr with locals not named by strings");
                };
                out.insert(k.to_string(), v.clone());
            }
            Some(out)
        }
        Some(_) => type_error("expecting local_dict to be a dict"),
    };
    let list = match transformations {
        None => super::STANDARD_TRANSFORMATIONS.to_vec(),
        Some(o @ Obj::Tuple(_)) => items(&o, "parse_expr")
            .iter()
            .map(|t| match t {
                Obj::Entry(e) => e
                    .target
                    .rsplit('.')
                    .next()
                    .and_then(super::transformation)
                    .unwrap_or_else(|| not_ported(format!("the transformation {}", e.target))),
                _ => not_ported("a transformation of this kind"),
            })
            .collect(),
        Some(Obj::Str(t)) if &*t == "all" => super::transformation_group("all").to_vec(),
        Some(Obj::Str(t)) if &*t == "implicit" => super::transformation_group("implicit").to_vec(),
        Some(_) => not_ported("parse_expr with these transformations"),
    };
    Ok(super::parse_expr_with(
        &text,
        locals,
        &list,
        None,
        flag(evaluate, true),
    ))
}

/// Python's own functions on SymPy objects.
fn builtin(name: &str, mut args: Args) -> Result<Obj, Args> {
    match (name, args.pos.as_slice()) {
        ("list" | "tuple" | "set", []) if args.kw.is_empty() => {
            return Ok(match name {
                "list" => Obj::list(vec![]),
                "tuple" => Obj::tuple(vec![]),
                _ => Obj::Set(Rc::new(vec![])),
            });
        }
        ("list" | "tuple" | "set", [o]) if args.kw.is_empty() => {
            let v = dispatch::iterate(o);
            return Ok(match name {
                "list" => Obj::list(v),
                "tuple" => Obj::tuple(v),
                _ => eval::new_set(v),
            });
        }
        ("len", [Obj::Expr(e)]) if !is_plain(e) => {
            return Ok(match e.cls() {
                C::Tuple => int(e.args().len() as i64),
                C::Dict => int(containers::dict_keys(e).len() as i64),
                _ if e.is_a(Tag::Set) => Obj::Int(sets::iter::len(e)),
                _ => type_error(format!("object of type '{}' has no len()", e.class_name())),
            });
        }
        (
            "len",
            [o @ (Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Set(_) | Obj::PyRange(..))],
        ) => {
            return Ok(int(match o {
                Obj::List(l) => l.borrow().len(),
                Obj::Tuple(t) => t.len(),
                Obj::Dict(d) => d.borrow().len(),
                Obj::Set(v) => v.len(),
                Obj::PyRange(a, b, c) => super::pyobj::py_range(*a, *b, *c).count(),
                _ => unreachable!("matched"),
            } as i64));
        }
        ("divmod", [Obj::Expr(a), b]) => {
            let (a, b) = (a.clone(), sympify_strict(b));
            return divmod(&a, &b);
        }
        ("divmod", [a, Obj::Expr(b)]) => {
            let (a, b) = (sympify_strict(a), b.clone());
            return divmod(&a, &b);
        }
        ("type", [Obj::Entry(e)]) => {
            let _ = e;
        }
        _ => {}
    }
    args.name = name.to_string();
    Err(args)
}

/// `divmod(a, b)` of two SymPy objects.
fn divmod(a: &Expr, b: &Expr) -> Result<Obj, Args> {
    if a.is_Number() && b.is_Number() {
        if a.is_infinite() == Some(true) || a.is_cls(C::NaN) || b.is_cls(C::NaN) {
            return Ok(pair(s::nan(), s::nan()));
        }
        return Ok(expr(crate::number_methods::number_divmod(a, b)));
    }
    // Expr.__divmod__: floor(self / other), Mod(self, other)
    let q = functions::call(C::Floor, vec![ops::div(a, b)]);
    Ok(pair(q, functions::mod_(a, b)))
}

// ---------------------------------------------------------------------------
// constructors

/// `cls(*args, **kwargs)` for the classes [`eval`] has no constructor for.
pub(super) fn construct(cls: C, args: Args) -> Result<Expr, Args> {
    use sets::singleton;
    // S.Zero's class and the other singletons, called without arguments
    if args.pos.is_empty()
        && args.kw.is_empty()
        && let Some(e) = singleton(cls).or_else(|| number_singleton(cls))
    {
        return Ok(e);
    }
    let mut args = match routes_classes::construct(cls, args) {
        Ok(e) => return Ok(e),
        Err(args) => args,
    };
    Ok(match cls {
        C::Xor if args.kw.iter().any(|(k, _)| k == "remove_true") => {
            let remove_true = flag(args.take("remove_true"), true);
            args.no_more_keywords();
            crate::logic::boolalg::xor_with(args.sympify(), remove_true)
        }
        C::AccumulationBounds => {
            let [a, b] = args.bind(["min", "max"], 2);
            accumbounds::new(&strict(a), &strict(b))
        }
        C::Str => {
            let [name] = args.bind(["name"], 1);
            match name.expect("required") {
                Obj::Str(t) => crate::symbol::str(&t),
                o => type_error(format!("name should be a string, not {}", type_name(&o))),
            }
        }
        C::Range => {
            args.no_more_keywords();
            if args.pos.iter().any(|a| matches!(a, Obj::None)) {
                return Err(args);
            }
            if let [Obj::PyRange(..)] = args.pos.as_slice() {
                type_error("use sympify(range(...)) to convert range to Range");
            }
            sets::range::new(&args.sympify_strict())
        }
        C::ImageSet => {
            args.no_more_keywords();
            let Some((f, rest)) = args.pos.split_first() else {
                type_error("ImageSet needs a Lambda");
            };
            let f = match f {
                Obj::Expr(e) => e.clone(),
                _ => raise(ErrorKind::ValueError, "First argument must be a Lambda"),
            };
            sets::image_set(&f, rest.iter().map(sympify_strict).collect())
        }
        C::ConditionSet => {
            let [sym, condition, base] = args.bind(["sym", "condition", "base_set"], 2);
            let base = base.map_or_else(
                || singleton(C::UniversalSet).expect("a singleton"),
                |b| sympify_strict(&b),
            );
            let condition = match condition.expect("required") {
                Obj::Expr(e) => e,
                Obj::Bool(b) => sympify_strict(&Obj::Bool(b)),
                Obj::Set(v) if !v.is_empty() => {
                    crate::ctx::warn_deprecated();
                    let zero =
                        |lhs: &Obj| crate::relational::equality(&sympify_strict(lhs), &s::zero());
                    crate::logic::boolalg::and(v.iter().map(zero).collect())
                }
                o => match o {
                    Obj::Lambda(_) | Obj::Entry(_) => not_ported("ConditionSet of a function"),
                    o => type_error(format!("expecting bool or Boolean, not `{o:?}`.")),
                },
            };
            sets::conditionset::new(&strict(sym), &condition, &base)
        }
        C::Contains => {
            let [x, set, evaluate] = args.bind(["x", "s", "evaluate"], 2);
            if matches!(set, Some(Obj::None)) {
                type_error("expecting Set, not NoneType");
            }
            sets::contains_new(
                &sympify_expr(&x.expect("required")),
                &sympify_expr(&set.expect("required")),
                given(evaluate).map(|v| v.truthy()),
            )
        }
        C::PowerSet => {
            let [a, _evaluate] = args.bind(["arg", "evaluate"], 1);
            sets::power_set(&strict(a))
        }
        C::ProductSet => {
            if !args.kw.is_empty() {
                return Err(args);
            }
            let given = match args.pos.as_slice() {
                [o @ (Obj::List(_) | Obj::Tuple(_) | Obj::Iter(_))] => {
                    crate::ctx::warn_deprecated();
                    dispatch::iterate(o)
                }
                v => v.to_vec(),
            };
            let given: Vec<Obj> = given.iter().map(eval::sympify).collect();
            let is_set = |o: &Obj| matches!(o, Obj::Expr(e) if e.is_a(Tag::Set));
            if !given.iter().all(is_set) {
                type_error("Arguments to ProductSet should be of type Set");
            }
            sets::product_set(given.iter().map(sympify_expr).collect())
        }
        C::Subs => {
            let [e, v, p] = args.bind(["expr", "variables", "point"], 3);
            let seq = |o: Option<Obj>| match o.expect("required") {
                Obj::List(l) => sympify_expr(&Obj::tuple(l.borrow().clone())),
                o => sympify_expr(&o),
            };
            crate::subs_node::subs_node(&sympify_expr(&e.expect("required")), &seq(v), &seq(p))
        }
        C::Dict => {
            args.no_more_keywords();
            match args.pos.as_slice() {
                [Obj::Dict(_)] => eval::convert(&args.pos[0]).expect("a dict"),
                // (a defaultdict is a dict)
                [Obj::Py(o)]
                    if let Some(d) = o.as_any().downcast_ref::<super::ext::DefaultDict>() =>
                {
                    let items = d.0.borrow().clone();
                    eval::convert(&Obj::Dict(Rc::new(RefCell::new(items)))).expect("a dict")
                }
                _ => containers::dict(args.sympify()),
            }
        }
        C::CartesianComplexRegion => {
            let [sets_] = args.bind(["sets"], 1);
            sets::cartesian_complex_region(&sympify_expr(&sets_.expect("required")))
        }
        C::ExprCondPair => {
            args.no_more_keywords();
            functions::piecewise::expr_cond_pair_args(&args.sympify())
        }
        C::Integral | C::Sum | C::Product => {
            // a None or a list among the limits
            args.no_more_keywords();
            let Some((f, rest)) = args.pos.split_first() else {
                return Err(args);
            };
            concrete::new(cls, &sympify_expr(f), &limits_of(rest))
        }
        _ => return Err(args),
    })
}

/// The `*symbols` of a Sum, with a None or a list among them.
pub(super) fn limits_of(v: &[Obj]) -> Vec<concrete::Limit> {
    let item = |x: &Obj| match x {
        Obj::None => None,
        x => Some(sympify_expr(x)),
    };
    let limit = |o: &Obj| match o {
        Obj::Tuple(_) | Obj::List(_) => {
            concrete::Limit::Seq(items(o, "a limit").iter().map(item).collect())
        }
        o => concrete::Limit::Expr(sympify_expr(o)),
    };
    v.iter().map(limit).collect()
}

fn number_singleton(cls: C) -> Option<Expr> {
    Some(match cls {
        C::Zero => s::zero(),
        C::One => s::one(),
        C::NegativeOne => s::negative_one(),
        C::Half => s::half(),
        C::Infinity => s::infinity(),
        C::NegativeInfinity => s::negative_infinity(),
        C::NaN => s::nan(),
        C::ComplexInfinity => s::complex_infinity(),
        C::ImaginaryUnit => s::imaginary_unit(),
        C::Exp1 => s::exp1(),
        C::Pi => s::pi(),
        C::EulerGamma => s::euler_gamma(),
        C::Catalan => s::catalan(),
        C::GoldenRatio => s::golden_ratio(),
        C::TribonacciConstant => s::tribonacci_constant(),
        C::BooleanTrue => s::true_(),
        C::BooleanFalse => s::false_(),
        C::IdentityFunction => functions::misc::identity_function(),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// Python's protocols on objects that are no plain expressions

/// `e == o` for a container or set and a Python object.
pub(super) fn eq_python(e: &Expr, o: &Obj) -> Option<bool> {
    Some(match (e.cls(), o) {
        // self.args == other
        (C::Tuple, Obj::Tuple(t)) => {
            t.len() == e.args().len()
                && e.args()
                    .iter()
                    .zip(t.iter())
                    .all(|(a, b)| py_eq(&expr(a.clone()), b))
        }
        // self == Dict(other)
        (C::Dict, Obj::Dict(_)) => *e == sympify_strict(o),
        (C::FiniteSet, Obj::Set(v)) => {
            let args = e.args();
            args.len() == v.len()
                && args
                    .iter()
                    .all(|a| v.iter().any(|b| py_eq(&expr(a.clone()), b)))
        }
        // Expr.__eq__: a sympified container is no Expr
        _ if is_plain(e) && matches!(o, Obj::Set(_) | Obj::Dict(_)) => false,
        (
            _,
            Obj::None
            | Obj::Str(_)
            | Obj::List(_)
            | Obj::Ellipsis
            | Obj::Int(_)
            | Obj::Float(_)
            | Obj::Complex(..)
            | Obj::Tuple(_)
            | Obj::Set(_)
            | Obj::Dict(_),
        ) if !e.is_a(Tag::Expr) => false,
        _ => return None,
    })
}

/// `item in e`.
pub(super) fn contains(e: &Expr, item: &Obj) -> Option<bool> {
    Some(match e.cls() {
        C::Tuple => e.args().iter().any(|a| py_eq(&expr(a.clone()), item)),
        C::Dict => match eval::convert(item) {
            Some(k) => containers::dict_get(e, &k).is_some(),
            None => false,
        },
        C::AccumulationBounds => accumbounds::contains(e, &sympify_strict(item)),
        _ if e.is_a(Tag::Set) => sets::is_in(&sympify_strict(item), e),
        _ => return None,
    })
}

/// `e[index]`.
pub(super) fn subscript(e: &Expr, idx: &Obj) -> Option<Obj> {
    let at = |o: &Obj| given(Some(o.clone())).map(|o| small(&o, "an index"));
    Some(expr(match (e.cls(), idx) {
        (C::Tuple, Obj::Slice(v)) => containers::tuple_slice(e, at(&v.0), at(&v.1), at(&v.2)),
        (C::Tuple, i) => match index(i) {
            Some(i) => containers::tuple_item(e, i.as_i64().unwrap_or(i64::MAX)),
            None => type_error("tuple indices must be integers or slices"),
        },
        (C::Dict, key) => match eval::convert(key) {
            Some(k) => containers::dict_item(e, &k),
            None => raise(ErrorKind::KeyError, "a key"),
        },
        (C::Range, Obj::Slice(v)) => sets::range::slice(e, at(&v.0), at(&v.1), at(&v.2)),
        (C::Range, i) => sets::range::item(
            e,
            &index(i).unwrap_or_else(|| type_error("indices must be integers")),
        ),
        _ => return None,
    }))
}

/// The first `limit` items of `iter(e)`, and whether that is all of them.
pub(super) fn iterate(e: &Expr, limit: usize) -> Option<(Vec<Obj>, bool)> {
    let of_products = matches!(e.cls(), C::ProductSet | C::DisjointUnion);
    let v = match e.cls() {
        // (its items are Python tuples)
        C::Union | C::Intersection | C::Complement | C::DisjointUnion
            if basic::has(e, &[crate::basic::Pattern::Class(C::ProductSet)]) =>
        {
            return None;
        }
        C::Tuple => return Some((exprs(e.args().to_vec()), true)),
        C::Dict => return Some((exprs(containers::dict_keys(e)), true)),
        _ if e.is_a(Tag::Set) => sets::iter::iter(e),
        _ => return None,
    };
    let mut out = Vec::new();
    for x in v {
        if out.len() == limit {
            return Some((out, false));
        }
        out.push(if of_products {
            Obj::tuple(exprs(x.args().to_vec()))
        } else {
            expr(x)
        });
    }
    Some((out, true))
}

/// `cls.taylor_term(n, x, *previous)`.
fn taylor_term(cls: C, n: i64, x: &Expr, previous: &[Expr]) -> Expr {
    use crate::functions::{exponential, hyperbolic, trigonometric};
    match cls {
        C::Exp => exponential::exp_taylor_term(n, x, previous.last()),
        C::Log if n > 0 && !previous.is_empty() => {
            not_ported("log.taylor_term with previous terms")
        }
        C::Log => exponential::log_taylor_term(n, x),
        C::Sinh
        | C::Tanh
        | C::Asinh
        | C::Atanh
        | C::Cosh
        | C::Sech
        | C::Coth
        | C::Csch
        | C::Acosh
        | C::Acoth
        | C::Asech
        | C::Acsch => hyperbolic::taylor_term(cls, n, x, previous),
        _ => trigonometric::taylor_term(cls, n, x, previous),
    }
}
