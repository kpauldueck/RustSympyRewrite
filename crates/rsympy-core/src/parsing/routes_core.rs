//! Routes to parts of `sympy.core` that expressions seldom need: the checks
//! of assumptions, `_symbol`, `kernS`, the arguments breadth first, `gcd_terms`
//! of a sequence, `get_integer_part`, and `subs` with a function class.

use rsympy_num::Int;

use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools;
use crate::facts::Fact;
use crate::functions::FunctionClass;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::subs_class::{self, SubsItem};
use crate::sympify::{SympifyOptions, sympify_str_with};

use super::dispatch;
use super::eval::{self, Args, index, sympify_expr, type_error, type_name};
use super::pyobj::Obj;
use super::routes_gaps::{dict, expr, exprs, flag, given, items, set};

fn required(o: Option<Obj>) -> Obj {
    o.expect("required")
}

/// The `FunctionClass` that `o` is, if it is one.
pub(super) fn function_class(o: &Obj) -> Option<FunctionClass> {
    match o {
        Obj::UndefFunction(f) => Some(FunctionClass::Undefined(f.clone())),
        Obj::Entry(e) => {
            let cls = eval::basic_class(e)?;
            (crate::generated::CLASSES[cls as usize].tags >> Tag::Application as u8 & 1 == 1)
                .then_some(FunctionClass::Defined(cls))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// assumptions

/// `assumptions(expr)`: the known facts of `expr`, by name.
fn assumptions(e: &Expr) -> Vec<(Fact, bool)> {
    if e.is_Symbol() {
        // assumptions0
        let facts = e.assumptions_kb().items(false);
        return facts
            .into_iter()
            .filter_map(|(f, v)| Some((f, v?)))
            .collect();
    }
    crate::generated::ALL_FACTS
        .iter()
        .filter_map(|f| Some((*f, e.is(*f)?)))
        .collect()
}

fn fact_dict(v: Vec<(Fact, Option<bool>)>) -> Obj {
    dict(
        v.into_iter()
            .map(|(f, b)| (Obj::str(f.name()), b.map_or(Obj::None, Obj::Bool)))
            .collect(),
    )
}

/// The keywords of `failing_assumptions` and `check_assumptions`.
fn wanted(args: &mut Args) -> Vec<(Fact, Obj)> {
    std::mem::take(&mut args.kw)
        .into_iter()
        .map(|(k, v)| match Fact::from_name(&k) {
            Some(f) if matches!(v, Obj::None | Obj::Bool(_)) => (f, v),
            _ => not_ported(format!("the assumption {k} of this value")),
        })
        .collect()
}

/// `check_assumptions(expr, against=None, **assume)`.
fn check_assumptions(mut args: Args) -> Obj {
    let against = args.take("against");
    let mut assume: Vec<(Fact, Option<bool>)> = wanted(&mut args)
        .into_iter()
        .map(|(f, v)| (f, matches!(v, Obj::Bool(_)).then(|| v.truthy())))
        .collect();
    let [e, positional] = args.bind(["expr", "against"], 1);
    let e = sympify_expr(&required(e));
    if let Some(against) = given(against.or(positional)) {
        if !assume.is_empty() {
            raise(
                ErrorKind::ValueError,
                "Expecting `against` or `assume`, not both.",
            );
        }
        assume = assumptions(&sympify_expr(&against))
            .into_iter()
            .map(|(f, b)| (f, Some(b)))
            .collect();
    }
    let mut known = Obj::Bool(true);
    let mut mismatch = false;
    for (f, v) in assume {
        let Some(v) = v else { continue };
        match e.is(f) {
            None => known = Obj::None,
            Some(b) => mismatch |= b != v,
        }
    }
    if mismatch { Obj::Bool(false) } else { known }
}

/// The facts of a `check` argument: all of them without one.
fn facts_named(check: Option<Obj>) -> Vec<Fact> {
    let Some(check) = check else {
        return crate::generated::ALL_FACTS.to_vec();
    };
    dispatch::iterate(&check)
        .iter()
        .map(|o| match o {
            Obj::Str(n) => {
                Fact::from_name(n).unwrap_or_else(|| not_ported("an unknown assumption"))
            }
            _ => not_ported("an assumption that is no string"),
        })
        .collect()
}

/// `common_assumptions(exprs, check=None)`.
fn common_assumptions(mut args: Args) -> Obj {
    let [v, check] = args.bind(["exprs", "check"], 1);
    let check = facts_named(given(check));
    let v: Vec<Expr> = items(&required(v), "common_assumptions")
        .iter()
        .map(sympify_expr)
        .collect();
    let Some((first, rest)) = v.split_first() else {
        return dict(vec![]);
    };
    let rest: Vec<_> = rest.iter().map(assumptions).collect();
    let common = assumptions(first)
        .into_iter()
        .filter(|p| check.contains(&p.0) && rest.iter().all(|r| r.contains(p)))
        .map(|(f, b)| (f, Some(b)))
        .collect();
    fact_dict(common)
}

// ---------------------------------------------------------------------------
// symbols and strings

/// `_symbol(s, matching_symbol, **assumptions)`.
fn symbol(name: &Obj, matching: Option<Expr>, kw: &[(String, Obj)]) -> Expr {
    match name {
        Obj::Str(n) => match matching {
            Some(m) if m.name() == Some(&**n) => m,
            _ => crate::symbol::symbol_with(n, &eval::assumptions(kw)),
        },
        Obj::Expr(e) if e.is_Symbol() => e.clone(),
        _ => raise(
            ErrorKind::ValueError,
            "symbol must be string for symbol name or Symbol",
        ),
    }
}

/// `numbered_string_incr(s)`: the number at the end of `s` counted up.
fn next_name(name: &str) -> String {
    let stem = name.trim_end_matches(|c: char| c.is_ascii_digit());
    let n: Int = match &name[stem.len()..] {
        "" => Int::ZERO,
        digits => &digits.parse::<Int>().expect("digits") + &Int::ONE,
    };
    format!("{stem}{n}")
}

/// `uniquely_named_symbol(xname, exprs, compare, modify, **assumptions)`.
fn uniquely_named_symbol(mut args: Args) -> Obj {
    let names = ["xname", "exprs", "compare", "modify"];
    let mut bound: [Option<Obj>; 4] = names.map(|n| args.take(n));
    let kw = std::mem::take(&mut args.kw);
    for (slot, o) in bound.iter_mut().zip(std::mem::take(&mut args.pos)) {
        *slot = Some(o);
    }
    let [name, v, compare, modify] = bound;
    if given(compare).is_some() || given(modify).is_some() {
        not_ported("uniquely_named_symbol with compare or modify");
    }
    let Some(name) = name else {
        type_error("uniquely_named_symbol() missing 1 required positional argument");
    };
    let (name, default) = match &name {
        Obj::Tuple(_) | Obj::List(_) => match items(&name, "a name").as_slice() {
            [n, d] => (n.clone(), given(Some(d.clone())).map(|d| sympify_expr(&d))),
            _ => raise(ErrorKind::ValueError, "not two values to unpack"),
        },
        _ => (name, None),
    };
    let mut x = match &name {
        Obj::Str(n) => n.to_string(),
        Obj::Expr(e) if e.is_Symbol() => e.name().expect("a Symbol").to_string(),
        _ => not_ported("str() of this name"),
    };
    let v = match v {
        None => vec![],
        Some(o @ (Obj::Tuple(_) | Obj::List(_) | Obj::Set(_))) => {
            items(&o, "exprs").iter().map(sympify_expr).collect()
        }
        Some(Obj::Expr(e)) if e.is_a(Tag::Expr) => vec![e],
        Some(_) => not_ported("uniquely_named_symbol with these exprs"),
    };
    let taken: Vec<String> = v
        .iter()
        .flat_map(|e| e.atoms_where(|a| a.is_a(Tag::Symbol) || a.is_a(Tag::AppliedUndef)))
        .map(|a| match a.is_a(Tag::Symbol) {
            true => a.name().expect("a Symbol").to_string(),
            false => a.class_name().to_string(),
        })
        .collect();
    while taken.contains(&x) {
        x = next_name(&x);
    }
    expr(symbol(&Obj::str(&x), default, &kw))
}

/// `kernS(s)`: `sympify(s)` without distributing a number over a sum in
/// parentheses.
fn kern_s(s: &str) -> Obj {
    let quoted = s.contains('"') || s.contains('\'');
    let mut plain = s.to_string();
    let count = |c: char| s.chars().filter(|x| *x == c).count();
    let mut text: Vec<char> = s.chars().collect();
    let mut hit = false;
    if s.contains('(') && !quoted {
        if count('(') != count(')') {
            raise(ErrorKind::SympifyError, "unmatched left parenthesis");
        }
        // strip all space from s
        let t: String = s.split_whitespace().collect();
        plain.clone_from(&t);
        // now use space to represent a symbol that will
        // step 1. turn potential 2-arg Muls into 3-arg versions
        // 1a. *( -> * *(
        let t = t.replace("*(", "* *(").replace("** *", "**");
        // 2. handle the implied multiplication of a negated
        // parenthesized expression in two steps
        // 2a:  -(...)  -->  -( *(...)
        let target: Vec<char> = "-( *(".chars().collect();
        let mut t: Vec<char> = t.replace("-(", "-( *(").chars().collect();
        // 2b: double the matching closing parenthesis
        // -( *(...)  -->  -( *(...))
        let mut i = 0;
        let mut nest = 0;
        while let Some(at) = t
            .get(i..)
            .and_then(|r| r.windows(target.len()).position(|w| *w == target[..]))
        {
            let mut j = i + at + target.len() - 1;
            while j < t.len() {
                match t[j] {
                    '(' => nest += 1,
                    ')' => nest -= 1,
                    _ => {}
                }
                if nest == 0 {
                    break;
                }
                j += 1;
            }
            t.insert(j.min(t.len()), ')');
            i = j + 2; // the first char after 2nd )
        }
        if t.contains(&' ') {
            if t.contains(&'_') {
                // (its name goes on with random letters)
                not_ported("kernS of a string with an underscore");
            }
            for c in &mut t {
                if *c == ' ' {
                    *c = '_';
                }
            }
            hit = true;
        }
        text = t;
    }
    let read = |t: &str| sympify_str_with(t, SympifyOptions::default());
    if !hit {
        return read(&text.into_iter().collect::<String>());
    }
    let text: String = text.into_iter().collect();
    let v = match crate::error::catch_kind(ErrorKind::TypeError, || read(&text)) {
        Some(v) => v,
        // maybe it didn't like the kern; use un-kerned s
        None => return read(&plain),
    };
    fn clear(o: &Obj, kern: &Expr) -> Obj {
        let each = |v: &[Obj]| v.iter().map(|o| clear(o, kern)).collect::<Vec<_>>();
        match o {
            Obj::List(v) => Obj::list(each(&v.borrow())),
            Obj::Tuple(v) => Obj::tuple(each(v)),
            Obj::Set(_) => not_ported("kernS of a set"),
            Obj::Expr(e) => {
                let pairs = crate::basic::SubsArgs::Unordered(vec![(kern.clone(), s::one())]);
                expr(crate::basic::subs_with_hints(e, pairs, false, true))
            }
            o => o.clone(),
        }
    }
    clear(&v, &crate::symbol::symbol("_"))
}

// ---------------------------------------------------------------------------
// traversal

/// `iterargs(expr)`: `expr` and all its args, breadth first.
fn iterargs(e: &Expr) -> Vec<Expr> {
    let mut v = vec![e.clone()];
    let mut i = 0;
    while i < v.len() {
        v.extend(v[i].clone().args().iter().cloned());
        i += 1;
    }
    v
}

/// `iterfreeargs(expr, _first)`: the same without what is bound.
fn iterfreeargs(e: &Expr, first: bool) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut args = vec![e.clone()];
    let mut i = 0;
    while i < args.len() {
        let mut x = args[i].clone();
        out.push(x.clone());
        if first && crate::binding::bound_symbols(&x).is_some() {
            let void: Vec<Pattern> = crate::binding::canonical_variables(&x)
                .iter()
                .map(|(_, v)| Pattern::Expr(v.clone()))
                .collect();
            // (the loop variable of the generator is i too)
            for y in iterfreeargs(&crate::binding::as_dummy(&x), false) {
                if !has(&y, &void) {
                    out.push(y.clone());
                }
                x = y;
            }
        }
        args.extend(x.args().iter().cloned());
        i += 1;
    }
    out
}

// ---------------------------------------------------------------------------
// functions

/// Calls the SymPy function called `target`.
pub(super) fn function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.core.") else {
        return Err(args);
    };
    Ok(match name {
        "assumptions.assumptions" => {
            let [e, check] = args.bind(["expr", "_check"], 1);
            let check = facts_named(given(check));
            let mut v = assumptions(&sympify_expr(&required(e)));
            v.retain(|p| check.contains(&p.0));
            fact_dict(v.into_iter().map(|(f, b)| (f, Some(b))).collect())
        }
        "assumptions.common_assumptions" => common_assumptions(args),
        "assumptions.failing_assumptions" => {
            let assume = wanted(&mut args);
            let [e] = args.bind(["expr"], 1);
            let e = sympify_expr(&required(e));
            let failed = assume.into_iter().filter_map(|(f, v)| {
                let test = e.is(f);
                let same = match (&v, test) {
                    (Obj::None, None) => true,
                    (Obj::Bool(a), Some(b)) => *a == b,
                    _ => false,
                };
                (!same).then_some((f, test))
            });
            fact_dict(failed.collect())
        }
        "assumptions.check_assumptions" => check_assumptions(args),
        "symbol._symbol" => {
            let matching = args.take("matching_symbol");
            let kw = std::mem::take(&mut args.kw);
            let [name, m] = args.bind(["s", "matching_symbol"], 1);
            let m = given(matching.or(m)).map(|m| sympify_expr(&m));
            expr(symbol(&required(name), m, &kw))
        }
        "symbol.uniquely_named_symbol" => uniquely_named_symbol(args),
        "sympify.kernS" => {
            let [t] = args.bind(["s"], 1);
            match required(t) {
                Obj::Str(t) => kern_s(&t),
                _ => not_ported("kernS of an object that is no string"),
            }
        }
        "traversal.iterargs" => {
            let [e] = args.bind(["expr"], 1);
            Obj::list(exprs(iterargs(&sympify_expr(&required(e)))))
        }
        "traversal.iterfreeargs" => {
            let [e, first] = args.bind(["expr", "_first"], 1);
            let e = sympify_expr(&required(e));
            Obj::list(exprs(iterfreeargs(&e, flag(first, true))))
        }
        "exprtools._gcd_terms" => {
            let [t, prim, fraction] = args.bind(["terms", "isprimitive", "fraction"], 1);
            let (prim, fraction) = (flag(prim, false), flag(fraction, true));
            let (a, b, c) = match required(t) {
                Obj::Expr(e) => exprtools::_gcd_terms(&e, prim, fraction),
                o @ (Obj::List(_) | Obj::Tuple(_)) => {
                    let v: Vec<Expr> = items(&o, name).iter().map(sympify_expr).collect();
                    exprtools::_gcd_terms_seq(&v, prim, fraction)
                }
                o => not_ported(format!("_gcd_terms of a {}", type_name(&o))),
            };
            Obj::tuple(exprs(vec![a, b, c]))
        }
        "exprtools.decompose_power_rat" => {
            let [e] = args.bind(["expr"], 1);
            let (b, x) = exprtools::decompose_power_rat(&sympify_expr(&required(e)));
            Obj::tuple(exprs(vec![b, x]))
        }
        "evalf.get_integer_part" => {
            let [e, no, options, ints] = args.bind(["expr", "no", "options", "return_ints"], 3);
            let no = match index(&required(no)).and_then(|n| n.as_i64()) {
                Some(1) => 1,
                Some(-1) => -1,
                _ => not_ported("get_integer_part with this direction"),
            };
            let e = match required(e) {
                Obj::Expr(e) => e,
                _ => not_ported("get_integer_part of a Python object"),
            };
            match required(options) {
                Obj::Dict(d) if d.borrow().is_empty() => {}
                _ => not_ported("get_integer_part with options"),
            }
            if !flag(ints, false) && !e.is_cls(C::ComplexInfinity) {
                not_ported("get_integer_part without return_ints");
            }
            let (re, im) = crate::evalf::integer_part_ints(&e, no);
            Obj::tuple(vec![Obj::Int(re), Obj::Int(im)])
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// attributes and methods

/// `e.name`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    Some(match name {
        "assumptions0" if e.is_Symbol() => fact_dict(
            assumptions(e)
                .into_iter()
                .map(|(f, b)| (f, Some(b)))
                .collect(),
        ),
        "_sorted_args" if e.is_cls(C::Basic) => Obj::tuple(exprs(e.args().to_vec())),
        "_sorted_args" if e.is_Atom() => raise(
            ErrorKind::AttributeError,
            "Atoms have no args. It might be necessary to make a check for \
             Atoms in the calling code.",
        ),
        "_sorted_args" if e.is_Add() => {
            let mut v = e.args().to_vec();
            crate::compare::sorted_default(&mut v);
            Obj::tuple(exprs(v))
        }
        "numerator" if e.is_Rational() => Obj::Int(e.p()),
        "denominator" if e.is_Rational() => Obj::Int(e.q()),
        "expr_free_symbols" => {
            crate::ctx::warn_deprecated();
            set(expr_free_symbols(e))
        }
        _ => return None,
    })
}

/// `e.expr_free_symbols`.
fn expr_free_symbols(e: &Expr) -> Vec<Expr> {
    if e.is_cls(C::Subs) {
        let mut v = expr_free_symbols(e.arg(0));
        v.retain(|x| !e.arg(1).args().contains(x));
        return v; // (a Tuple has none)
    }
    if e.is_cls(C::Indexed) || e.is_a(Tag::Expr) && e.is_Atom() {
        return vec![e.clone()];
    }
    if !e.is_a(Tag::Expr) {
        return vec![];
    }
    let mut out: Vec<Expr> = Vec::new();
    for x in e.args().iter().flat_map(expr_free_symbols) {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

/// An `old` or `new` of `subs` that may be a function class.
fn subs_item(o: &Obj, is_old: bool) -> Option<SubsItem> {
    Some(match (function_class(o), o) {
        (Some(c), _) => SubsItem::Class(c),
        (None, Obj::Str(t)) if is_old => crate::basic::sympify_old_str(t).into(),
        (None, Obj::Str(t)) => crate::basic::sympify_new_str(t).into(),
        (None, o) => eval::convert(o)?.into(),
    })
}

/// `e.subs(*args, simultaneous=simultaneous)` when a function class is among
/// the args; `None` when there is none, or an object of another kind.
pub(super) fn subs_with_class(e: &Expr, args: &[Obj], simultaneous: bool) -> Option<Obj> {
    let mut unordered = false;
    let pairs: Vec<(Obj, Obj)> = match args {
        [o, n] => vec![(o.clone(), n.clone())],
        [Obj::Dict(d)] => {
            unordered = true;
            d.borrow().clone()
        }
        [Obj::List(_) | Obj::Tuple(_)] => items(&args[0], "subs")
            .iter()
            .map(|p| match p {
                Obj::List(_) | Obj::Tuple(_) => match items(p, "subs").as_slice() {
                    [o, n] => Some((o.clone(), n.clone())),
                    _ => None,
                },
                _ => None,
            })
            .collect::<Option<_>>()?,
        _ => return None,
    };
    let is_class = |o: &Obj| function_class(o).is_some();
    if !pairs.iter().any(|(o, n)| is_class(o) || is_class(n)) {
        return None;
    }
    let pairs = pairs
        .iter()
        .map(|(o, n)| Some((subs_item(o, true)?, subs_item(n, false)?)))
        .collect::<Option<_>>()?;
    Some(match subs_class::subs(e, pairs, unordered, simultaneous) {
        SubsItem::Expr(e) => expr(e),
        SubsItem::Class(FunctionClass::Defined(c)) => super::routes::class_named(c),
        SubsItem::Class(FunctionClass::Undefined(f)) => Obj::UndefFunction(f),
    })
}

/// `cls.name` for a function class: what `FunctionClass` defines for
/// `obj.free_symbols` of a mixed sequence.
pub(super) fn class_attribute(obj: &Obj, name: &str) -> Option<Obj> {
    function_class(obj)?;
    match name {
        "free_symbols" => Some(set(vec![])),
        _ => None,
    }
}

/// `cls.xreplace(rule, **_)`: `rule.get(cls, cls)`.
pub(super) fn class_method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if name == "from_real"
        && matches!(obj, Obj::Entry(e) if e.target == "sympy.sets.fancysets.ComplexRegion")
    {
        return super::routes_misc::class_method(C::CartesianComplexRegion, name, args);
    }
    if name == "_handle_finite_sets"
        && matches!(obj, Obj::Entry(e) if e.target == "sympy.sets.sets.Intersection")
    {
        let [v] = args.bind(["args"], 1);
        let v: Vec<Expr> = items(&required(v), name).iter().map(sympify_expr).collect();
        return Ok(crate::sets::handlers::handle_finite_sets(&v).map_or(Obj::None, expr));
    }
    if name != "xreplace" || function_class(obj).is_none() {
        return Err(args);
    }
    args.kw.clear();
    let [rule] = args.bind(["rule"], 1);
    let rule = required(rule);
    let Obj::Dict(d) = &rule else {
        not_ported("xreplace of a class with this rule");
    };
    let found = d
        .borrow()
        .iter()
        .find(|(k, _)| function_class(k) == function_class(obj))
        .map(|(_, v)| v.clone());
    Ok(found.unwrap_or_else(|| obj.clone()))
}

/// Whether [`method`] has a route for `e.name(...)`.
pub(super) fn has_method(e: &Expr, name: &str) -> bool {
    match name {
        "gcd" | "lcm" | "cofactors" => e.is_Number(),
        "floor" | "ceiling" => e.is_cls(C::ComplexInfinity),
        "fromiter" => e.is_cls(C::Tuple),
        "as_poly" => e.is_cls(C::Equality),
        "simplify" => e.is_a(Tag::Set),
        "_eval_func" => e.is_cls(C::SetExpr),
        _ => false,
    }
}

/// `e.name(*args, **kwargs)`.
pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !has_method(e, name) {
        return Err(args);
    }
    Ok(match name {
        "gcd" | "lcm" | "cofactors" => {
            let both_rational = args.pos.len() == 1
                && e.is_Rational()
                && eval::convert(&args.pos[0]).is_some_and(|o| o.is_Rational());
            if both_rational {
                return Err(args);
            }
            // Number.gcd: sympy.polys.polytools.gcd(self, other)
            let [o] = args.bind(["other"], 1);
            let f = dispatch::object(&format!("sympy.polys.polytools.{name}"), false);
            let o = expr(sympify_expr(&required(o)));
            dispatch::call(&f, vec![expr(e.clone()), o], vec![])
        }
        "floor" | "ceiling" => {
            args.bind::<0>([], 0);
            expr(e.clone())
        }
        "fromiter" => {
            let [v] = args.bind(["args"], 1);
            let v = dispatch::iterate(&required(v));
            expr(crate::containers::tuple(
                v.iter().map(sympify_expr).collect(),
            ))
        }
        "simplify" => {
            args.pos.insert(0, expr(e.clone()));
            let f = dispatch::object("sympy.simplify.simplify.simplify", false);
            dispatch::call(&f, args.pos, args.kw)
        }
        "_eval_func" => {
            let [f] = args.bind(["func"], 1);
            let f = sympify_expr(&required(f));
            if !f.is_cls(C::Lambda) && !f.is_cls(C::IdentityFunction) {
                not_ported("SetExpr._eval_func of this function");
            }
            let set = crate::sets::arith::set_function(&f, e.arg(0))
                .unwrap_or_else(|| crate::sets::image_set(&f, vec![e.arg(0).clone()]));
            expr(crate::construct::raw(C::SetExpr, vec![set]))
        }
        "as_poly" => {
            let d = crate::ops::sub(e.arg(0), e.arg(1));
            super::calls::call_method(&expr(d), name, args)
        }
        _ => return Err(args),
    })
}

/// `isqrt(n)` for a SymPy number: `int(n)` is taken first.
pub(super) fn isqrt(n: &Obj) -> Obj {
    let n = match n {
        Obj::Int(n) => n.clone(),
        Obj::Expr(e) if e.is_Rational() => {
            if e.is_negative() == Some(true) {
                raise(ErrorKind::ValueError, "n must be nonnegative");
            }
            e.p().floor_div(&e.q()).expect("a denominator")
        }
        _ => not_ported("isqrt of this object"),
    };
    n.isqrt().map_or_else(
        || raise(ErrorKind::ValueError, "n must be nonnegative"),
        Obj::Int,
    )
}
