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
use crate::basic::{self, SubsArgs};
use crate::concrete;
use crate::containers;
use crate::ctx;
use crate::derivative;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{self, HintValue, Hints, lambda};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::py::PyDict;
use crate::sets;

use super::calls;
use super::dispatch;
use super::eval::{
    self, Args, index, is_plain, py_eq, sympify_expr, sympify_strict, type_error, type_name,
};
use super::namespace::{NsEntry, NsKind};
use super::pyobj::Obj;
use super::routes;
use super::routes_assumptions;
use super::routes_classes;
use super::routes_core;
use super::routes_misc;
use super::routes_numbers;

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
    Obj::Dict(Rc::new(RefCell::new(items.into())))
}

pub(super) fn set(v: Vec<Expr>) -> Obj {
    Obj::set(exprs(v))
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
    super::routes_array::variables(v)
}

// ---------------------------------------------------------------------------
// methods

/// Whether [`method`] has a route for `e.name(...)`.
pub(super) fn has_method(e: &Expr, name: &str) -> bool {
    if routes_core::has_method(e, name)
        || routes_numbers::has_method(e, name)
        || routes_misc::has_method(e, name)
    {
        return true;
    }
    match name {
        "rewrite" | "doit" | "as_dummy" => true,
        "doit_numerically" => e.is_Derivative(),
        "as_leading_term" | "limit" if e.is_cls(C::TupleArg) => true,
        "eval_zeta_function" => e.is_cls(C::Sum),
        "refine" => e.is_a(Tag::Basic),
        "eval" => e.is_a(Tag::Predicate),
        // Basic's, which routes::call_method knows; the containers and sets
        // that have one of their own are below
        "atoms" | "compare" | "dummy_eq" | "find" | "has" | "has_free" | "has_xfree" | "match"
        | "replace" | "xreplace" | "count" | "subs" | "matches" => true,
        "diff" => e.is_a(Tag::Expr) || e.is_a(Tag::BooleanFunction),
        "evalf" | "n" => !is_plain(e),
        "contains" if e.is_cls(C::Order) => true,
        "tuple_count" | "index" if e.is_cls(C::Tuple) => true,
        "get" | "keys" | "values" | "items" => e.is_cls(C::Dict),
        "rcall" => true,
        "_eval_is_commutative" => matches!(e.cls(), C::Add | C::Mul | C::MatMul),
        "_new_rawargs" | "as_two_terms" | "_matches_commutative" => {
            matches!(e.cls(), C::Add | C::Mul)
        }
        "removeO" | "getO" => e.is_a(Tag::Expr),
        "as_expr" => e.is_a(Tag::Expr),
        "equals" => is_plain(e),
        "to_nnf" | "to_anf" | "simplify" if e.is_a(Tag::Boolean) && !e.is_a(Tag::Expr) => true,
        "to_nnf" => e.is_a(Tag::Boolean),
        "_intervals" | "piecewise_integrate" => e.is_cls(C::Piecewise),
        _ => false,
    }
}

/// `e.name(*args, **kwargs)`.
pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !has_method(e, name) {
        return Err(args);
    }
    args.name = name.to_string();
    let args = match routes_core::method(e, name, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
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
    let one = |args: &mut Args, name: &str| -> Expr {
        let [x] = args.bind([name], 1);
        sympify_expr(&x.expect("required"))
    };
    Ok(match name {
        "doit_numerically" if e.is_Derivative() => {
            let z0 = one(&mut args, "z0");
            expr(crate::random::doit_numerically(e, &z0))
        }
        "as_leading_term" if e.is_cls(C::TupleArg) => {
            let options = std::mem::take(&mut args.kw);
            let made = e.args().iter().map(|f| {
                let f = expr(f.clone());
                sympify_expr(&dispatch::method(
                    &f,
                    name,
                    args.pos.clone(),
                    options.clone(),
                ))
            });
            expr(crate::functions::special::hyper::tuple_arg(made.collect()))
        }
        "limit" if e.is_cls(C::TupleArg) => {
            let [x, xlim, dir] = args.bind(["x", "xlim", "dir"], 2);
            let (x, xlim) = (x.expect("required"), xlim.expect("required"));
            let dir = dir.unwrap_or_else(|| Obj::str("+"));
            let limit = dispatch::object("sympy.series.limits.limit", false);
            let made = e.args().iter().map(|f| {
                let given = vec![expr(f.clone()), x.clone(), xlim.clone(), dir.clone()];
                sympify_expr(&dispatch::call(&limit, given, vec![]))
            });
            expr(crate::functions::special::hyper::tuple_arg(made.collect()))
        }
        "eval_zeta_function" => {
            let [f, limits] = args.bind(["f", "limits"], 2);
            let f = sympify_expr(&f.expect("required"));
            let limits = dispatch::iterate(&limits.expect("required"));
            let [i, a, b] = &limits.iter().map(sympify_expr).collect::<Vec<_>>()[..] else {
                not_ported("eval_zeta_function without two bounds");
            };
            crate::concrete::summations::eval_zeta_function(e, &f, i, a, b).map_or(Obj::None, expr)
        }
        "eval" if e.is_a(Tag::Predicate) => routes_assumptions::eval_predicate(e, args),
        "_eval_is_commutative" => {
            none(&mut args);
            // _fuzzy_group(a.is_commutative for a in self.args)
            let all: Vec<_> = e.args().iter().map(Expr::is_commutative).collect();
            match all.contains(&None) {
                true => Obj::None,
                false => Obj::Bool(!all.contains(&Some(false))),
            }
        }
        "doit" => {
            if !args.pos.is_empty() {
                type_error("doit() takes 1 positional argument");
            }
            expr(e.doit(&hints(args.kw, name)))
        }
        "diff" => {
            let options = calls::derivative_options(&mut args);
            expr(derivative::diff_with(e, &variables(&args.pos), options))
        }
        "refine" => expr(super::routes_assumptions::refine_method(e, &mut args)),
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
        "as_two_terms" => {
            none(&mut args);
            let v = e.args().to_vec();
            Obj::tuple(exprs(match v.len() {
                1 if e.is_Mul() => vec![Expr::integer(1), e.clone()],
                2 if e.is_Mul() => v,
                _ => vec![v[0].clone(), new_rawargs(e, v[1..].to_vec())],
            }))
        }
        "_matches_commutative" => {
            let [x, d, old] = args.bind(["expr", "repl_dict", "old"], 1);
            let d = given(d).map(|d| routes::rule(&d, name));
            let x = sympify_expr(&x.expect("required"));
            let old = flag(old, false);
            routes::repl(crate::matching::matches_commutative(e, &x, d.as_ref(), old))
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
            let other = other.expect("required");
            if e.is_a(Tag::Boolean)
                && !e.is_a(Tag::Expr)
                && !e.is_a(Tag::Relational)
                && !e.has_a(Tag::Relational)
                && matches!(
                    other,
                    Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Str(_) | Obj::None
                )
            {
                // other.has(Relational)
                super::objects::attribute_error(&other, "has");
            }
            let other = sympify_expr(&other);
            if flag(failing, false) && e.is_a(Tag::Expr) {
                return Ok(match crate::polyhooks::equals(e, &other) {
                    Some(b) => Obj::Bool(b),
                    None => not_ported("equals with failing_expression"),
                });
            }
            if e.is_a(Tag::Relational) {
                fuzzy(crate::relational::equals(e, &other))
            } else if e.is_a(Tag::Boolean) && !e.is_a(Tag::Expr) {
                Obj::Bool(crate::logic::boolalg::boolean_equals(e, &other))
            } else if !other.is_a(Tag::Expr) {
                // other = sympify(other); if not isinstance(other, Expr)
                Obj::Bool(false)
            } else {
                fuzzy(crate::relational::equals(e, &other))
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
        "simplify" if matches!(e.cls(), C::BooleanTrue | C::BooleanFalse) => expr(e.clone()),
        "simplify" => {
            // (BooleanAtom.simplify takes anything)
            if matches!(e.cls(), C::BooleanTrue | C::BooleanFalse) {
                return Ok(expr(e.clone()));
            }
            if !args.pos.is_empty() || !args.kw.is_empty() {
                not_ported("simplify with options");
            }
            expr(if e.is_a(Tag::Relational) {
                crate::relational::simplify(e)
            } else {
                crate::logic::simplify::simplify(e)
            })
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
        "keys" | "values" | "items" if e.is_cls(C::Dict) => {
            none(&mut args);
            Obj::list(match name {
                "keys" => exprs(containers::dict_keys(e)),
                "values" => (containers::dict_items(e).into_iter())
                    .map(|(_, v)| Obj::Expr(v))
                    .collect(),
                _ => (containers::dict_items(e).into_iter())
                    .map(|(k, v)| Obj::tuple(vec![Obj::Expr(k), Obj::Expr(v)]))
                    .collect(),
            })
        }
        "keys" | "values" | "items" => return Err(args),
        // ---------------------------------------------------------- Order
        "contains" => {
            let other = one(&mut args, "expr");
            fuzzy(crate::order::contains(e, &other))
        }
        _ => return Err(args),
    })
}

/// `e.subs(*args, simultaneous=simultaneous)`.
fn subs(e: &Expr, args: Args, simultaneous: bool, hack2: bool) -> Result<Obj, Args> {
    if let Some(v) = routes_core::subs_with_class(e, &args.pos, simultaneous) {
        return Ok(v);
    }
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
        // (the items of a dict, a Mapping, ...)
        [o @ Obj::Inst(_)] => {
            let pairs = super::objects::facts::pairs_of(o).map(Obj::dict);
            let given = match pairs.or_else(|| super::pyrun::python_value(o)) {
                Some(d @ Obj::Dict(_)) => d,
                _ => Obj::list(super::dispatch::iterate(o)),
            };
            return subs(e, Args::new(vec![given], vec![]), simultaneous, hack2);
        }
        // (a generator)
        [o @ (Obj::Iter(_) | Obj::Run(_))] => {
            SubsArgs::Sequence(dispatch::iterate(o).iter().map(old_new).collect())
        }
        [Obj::Set(_) | Obj::FrozenSet(_)] => not_ported("simultaneous subs with a set"),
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
    // (a Symbol is no callable: Symbol.__call__ is gone)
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
    if let Some(v) = routes_classes::attribute(e, name)
        .or_else(|| routes_misc::attribute(e, name))
        .or_else(|| routes_core::attribute(e, name))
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
        // (`bound_symbols = variables` in the class)
        (C::Subs, "bound_symbols") => return arg(1),
        (_, "bound_symbols") if !matches!(cls, C::Lambda | C::IdentityFunction) => {
            return crate::binding::bound_symbols(e).map(|v| Obj::list(exprs(v)));
        }
        (cls, "_mpf_") if cls == C::Float || crate::codegen::fnodes::is_literal(cls) => {
            let (m, _) = e.as_float()?;
            return Some(Obj::tuple(vec![
                int(i64::from(m.sign)),
                Obj::Int(m.man.clone()),
                int(m.exp.clone()),
                int(m.bc),
            ]));
        }
        (C::BooleanTrue | C::BooleanFalse, "canonical") => return Some(expr(e.clone())),
        (C::BooleanTrue, "negated") => return Some(expr(s::false_())),
        (C::BooleanFalse, "negated") => return Some(expr(s::true_())),
        (C::Subs, _) => {
            return match name {
                "expr" => arg(0),
                "variables" => arg(1),
                "point" => arg(2),
                _ => None,
            };
        }
        (
            C::Integral
            | C::NonElementaryIntegral
            | C::IndexedIntegral
            | C::Sum
            | C::Product
            | C::AddWithLimits
            | C::ExprWithLimits
            | C::ExprWithIntLimits,
            _,
        ) => {
            let discrete = !e.is_integral();
            return Some(match name {
                "function" => return arg(0),
                "limits" => Obj::tuple(exprs(concrete::limits(e).to_vec())),
                "variables" => Obj::list(exprs(concrete::variables(e))),
                "has_finite_limits" if discrete => fuzzy(concrete::has_finite_limits(e)),
                "has_reversed_limits" if discrete => fuzzy(concrete::has_reversed_limits(e)),
                "has_empty_sequence" if discrete => fuzzy(concrete::has_empty_sequence(e)),
                "term" => return arg(0),
                _ => return None,
            });
        }
        _ => {}
    }
    None
}

// ---------------------------------------------------------------------------
// methods and attributes of classes

/// `obj.name(*args)` for a class (or another object that is no SymPy
/// object).
pub(super) fn class_method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    args.name = name.to_string();
    args = match routes_core::class_method(obj, name, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let Obj::Entry(entry) = obj else {
        return Err(args);
    };
    if name == "from_real" && entry.target == "sympy.sets.fancysets.ComplexRegion" {
        return routes_misc::class_method(C::CartesianComplexRegion, name, args);
    }
    if name == "convert" && entry.target == "sympy.sets.ordinals.Ordinal" {
        return routes_classes::function("sympy.sets.ordinals.Ordinal.convert", args);
    }
    if let Some(class) = entry
        .target
        .strip_prefix("sympy.functions.combinatorial.numbers.")
        && let Some(v) = super::utilities::counting::class_method(class, name, &mut args)
    {
        return Ok(v);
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
            let v = crate::logic::boolalg::make_args(cls, &e);
            Obj::frozenset(v.into_iter().map(expr).collect())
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
        // cls(*args, **assumptions)
        (_, "fromiter") if !args.pos.is_empty() => {
            let items = dispatch::iterate(&args.pos.remove(0));
            if !args.pos.is_empty() {
                type_error("fromiter() takes 2 positional arguments");
            }
            dispatch::call(obj, items, args.kw)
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
    if let Some(v) = routes_core::class_attribute(obj, name) {
        return Some(v);
    }
    if let Obj::UndefFunction(f) = obj {
        return Some(match name {
            "name" | "__name__" => Obj::str(&f.name),
            "nargs" => nargs(&functions::application::undefined_nargs(f)),
            "_diff_wrt" => Obj::Bool(false),
            "_imp_" => f.imp?.get(),
            // (`fdiff` or `eval` that the class was made with)
            _ if let Some((_, m)) = f.methods.iter().find(|(k, _)| &**k == name) => m.object(),
            _ => {
                // the facts that follow from the given ones are values
                let fact = crate::facts::Fact::from_name(name.strip_prefix("is_")?)?;
                Obj::Bool(f.assumptions.get(fact)?)
            }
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
    if entry.target == "sympy.matrices.utilities._dotprodsimp_state" && name == "state" {
        return Some(crate::matrices::simp::dotprodsimp_state().map_or(Obj::None, Obj::Bool));
    }
    if name == "from_index_summation" && entry.target.starts_with("sympy.matrices.expressions.") {
        return Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    }
    if entry.target == "sympy.sets.sets.Set" && name == "_infimum_key" {
        return Some(dispatch::object("sympy.sets.sets.Set._infimum_key", false));
    }
    if evaluates(entry, name) {
        return Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    }
    if name == "__name__" && entry.kind == NsKind::Type {
        return entry.target.rsplit('.').next().map(Obj::str);
    }
    let class = eval::basic_class(entry)?;
    // (those of the class `type` are not in the table)
    let known = matches!(name, "mro" | "register") || name.starts_with('_');
    if !known && !super::calls::class_has(class, name) {
        let class = crate::generated::CLASSES[class as usize].name;
        raise(
            ErrorKind::AttributeError,
            format!("type object '{class}' has no attribute '{name}'"),
        );
    }
    None
}

/// Whether [`evaluate`] knows the class method: those of `sympy.logic.boolalg`.
pub(super) fn evaluates(entry: &NsEntry, name: &str) -> bool {
    matches!(name, "eval" | "binary_check_and_simplify")
        && super::eval::basic_class(entry).is_some_and(|c| has_tag(c, Tag::BooleanFunction))
}

fn has_tag(c: C, tag: Tag) -> bool {
    crate::generated::CLASSES[c as usize].tags >> tag as u8 & 1 == 1
}

/// `cls.eval(*args)` of a function, and `binary_check_and_simplify`.
pub(super) fn evaluate(entry: &NsEntry, name: &str, args: Args) -> Obj {
    let cls = super::eval::basic_class(entry).expect("evaluates() said so");
    if !args.kw.is_empty() {
        not_ported(format!("{name} with keyword arguments"));
    }
    if name != "eval" {
        let v = args
            .pos
            .iter()
            .map(|a| crate::logic::boolalg::as_boolean(&sympify_expr(a)));
        return Obj::list(v.map(Obj::Expr).collect());
    }
    let args = args.sympify_strict();
    // (these are made by their own `__new__`; `Application.eval` is a stub)
    if matches!(cls, C::And | C::Or | C::Xor | C::Equivalent) {
        return Obj::None;
    }
    // (`None` is what stays as it is, but for the two that build the node)
    let e = crate::logic::boolalg::new_boolfunc(cls, args.clone(), None);
    let same = e.is_cls(cls) && e.args() == args;
    match same && !matches!(cls, C::ITE | C::Implies) {
        true => Obj::None,
        false => Obj::Expr(e),
    }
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
    let args = match super::frontends::lark::function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let args = match routes_classes::function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let args = match routes_core::function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let args = match routes_misc::function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let mut args = match routes_numbers::function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    Ok(match target {
        path if path.starts_with("sympy.parsing.sympy_parser.") => {
            let mut args = args;
            let (pos, kw) = (args.pos.clone(), args.kw.clone());
            return super::pyfunc::function(path, &mut args).ok_or(Args {
                name: args.name,
                pos,
                kw,
            });
        }
        "sympy.parsing.autolev.parse_autolev" => super::frontends::autolev::route(args),
        "sympy.parsing.latex.parse_latex" => super::frontends::latex::route(args),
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
        "sympy.logic.boolalg.simplify_univariate" => {
            let [e] = args.bind(["expr"], 1);
            match e.expect("required") {
                Obj::Expr(e) => Obj::Expr(crate::logic::simplify::simplify_univariate(&e)),
                o => o,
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
        _ => return Err(args),
    })
}

/// The `Lambda` that `imageset` makes of a Python function with these
/// parameters.
fn of_function(f: &Obj, parameters: &[String]) -> Expr {
    let call = |vars: &[Expr]| {
        let vars = vars.iter().cloned().map(Obj::Expr).collect();
        sympify_strict(&eval::call(f, vars, vec![]))
    };
    let dummies: Vec<Expr> = parameters
        .iter()
        .map(|_| crate::symbol::dummy(None, &[]))
        .collect();
    let at_dummies = call(&dummies);
    let vars: Vec<Expr> = parameters
        .iter()
        .map(|p| {
            // (the name changes only if the expression has a symbol of that
            // name, which it can if the function captured one)
            let symbols =
                crate::basic::atoms(&at_dummies, &[crate::basic::Pattern::Tag(Tag::Symbol)]);
            if symbols.iter().any(|s| s.to_string() == *p) {
                not_ported("imageset of a function that names its parameter like a symbol");
            }
            crate::symbol::symbol(p)
        })
        .collect();
    let body = call(&vars);
    lambda::lambda(&containers::tuple(vars), &body)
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
            Obj::Lambda(l) => of_function(&args.pos[0], &l.parameters()),
            Obj::Entry(_) | Obj::UndefFunction(_) => return Err(args),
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
    let Some(Obj::Str(text)) = text else {
        not_ported("parse_expr of what is no string");
    };
    let names = |o: Option<Obj>, what: &str| match given(o)? {
        Obj::Dict(d) => {
            let mut out = PyDict::new();
            for (k, v) in d.borrow().iter() {
                let Obj::Str(k) = k else {
                    not_ported("parse_expr with names that are no strings");
                };
                out.insert(k.to_string(), v.clone());
            }
            Some(out)
        }
        _ => type_error(format!("expecting {what} to be a dict")),
    };
    let locals = names(local, "local_dict");
    let globals = names(global, "global_dict");
    let list = match transformations {
        Some(o) if !o.truthy() => Vec::new(),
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
                Obj::Tuple(_) | Obj::List(_) | Obj::Str(_) | Obj::Int(_) | Obj::None => {
                    let name = eval::type_name(t);
                    type_error(format!("'{name}' object is not callable"))
                }
                _ => not_ported("a transformation of this kind"),
            })
            .collect(),
        Some(Obj::Str(t)) => super::transformation_group(&t).to_vec(),
        Some(_) => not_ported("parse_expr with these transformations"),
    };
    Ok(super::parse_expr_with(
        &text,
        locals,
        &list,
        globals,
        flag(evaluate, true),
    ))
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
                // (a defaultdict is a dict)
                [Obj::Py(o)]
                    if let Some(d) = o.as_any().downcast_ref::<super::ext::DefaultDict>() =>
                {
                    let items = d.0.borrow().clone();
                    eval::convert(&Obj::Dict(Rc::new(RefCell::new(items)))).expect("a dict")
                }
                [Obj::Dict(_) | Obj::Inst(_)] => match eval::convert(&args.pos[0]) {
                    Some(e) => e,
                    None => match super::pyrun::classes::converted(&args.pos[0]) {
                        Some(d @ Obj::Dict(_)) => eval::sympify_strict(&d),
                        _ => not_ported("a Dict of this"),
                    },
                },
                _ => containers::dict(args.sympify()),
            }
        }
        C::ExprCondPair => {
            args.no_more_keywords();
            functions::piecewise::expr_cond_pair_args(&args.sympify())
        }
        C::Integral
        | C::NonElementaryIntegral
        | C::IndexedIntegral
        | C::Sum
        | C::Product
        | C::AddWithLimits
        | C::ExprWithLimits
        | C::ExprWithIntLimits => {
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
        _ => return None,
    })
}

/// `e[index]`.
pub(super) fn subscript(e: &Expr, idx: &Obj) -> Option<Obj> {
    let at = |o: &Obj| given(Some(o.clone())).map(|o| small(&o, "an index"));
    Some(expr(match (e.cls(), idx) {
        (C::Tuple | C::ExprCondPair, Obj::Slice(v)) => {
            containers::tuple_slice(e, at(&v.0), at(&v.1), at(&v.2))
        }
        (C::Tuple | C::ExprCondPair, i) => match index(i) {
            Some(i) => containers::tuple_item(e, i.as_i64().unwrap_or(i64::MAX)),
            None => type_error("tuple indices must be integers or slices"),
        },
        (C::Dict, key) => match eval::convert(key) {
            Some(k) => containers::dict_item(e, &k),
            None => raise(ErrorKind::KeyError, "a key"),
        },
        _ => return None,
    }))
}

/// `list(e)` for a Tuple or a Dict.
pub(super) fn iterate(e: &Expr) -> Option<Vec<Obj>> {
    match e.cls() {
        C::Tuple | C::ExprCondPair => Some(exprs(e.args().to_vec())),
        C::Dict => Some(exprs(containers::dict_keys(e))),
        _ => None,
    }
}
