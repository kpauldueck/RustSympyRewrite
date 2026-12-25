//! `assumptions`, `check_assumptions` and the others of
//! `sympy.core.assumptions` that ask an object for its facts.

use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::facts::Fact;

use super::super::dispatch;
use super::super::eval::{Args, py_eq, sympify};
use super::super::pyobj::Obj;
use super::{dict, is_none, required};

/// `getattr(o, 'is_' + fact, None)`.
fn is(o: &Obj, fact: &str) -> Obj {
    match catch(|| dispatch::attribute(o, &format!("is_{fact}"))) {
        Ok(v) => v,
        Err(e) if e.kind == ErrorKind::AttributeError => Obj::None,
        Err(e) => reraise(e),
    }
}

fn fact_name(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        _ => not_ported("a fact that is no string"),
    }
}

/// `Symbol.assumptions0`.
fn assumptions0(e: &Expr) -> Option<Vec<(Obj, Obj)>> {
    let kb = e.symbol_data()?.assumptions0;
    Some(
        kb.items(false)
            .into_iter()
            .filter_map(|(f, v)| Some((Obj::str(f.name()), Obj::Bool(v?))))
            .collect(),
    )
}

/// `assumptions(expr, _check)`.
fn assumptions(o: &Obj, check: Option<&[String]>) -> Vec<(Obj, Obj)> {
    let n = sympify(o);
    if let Obj::Expr(e) = &n
        && e.is_Symbol()
    {
        let all = assumptions0(e).unwrap_or_default();
        let wanted = |k: &Obj| check.is_none_or(|c| c.contains(&fact_name(k)));
        return all.into_iter().filter(|(k, _)| wanted(k)).collect();
    }
    let all: Vec<String> = match check {
        Some(c) => c.to_vec(),
        None => Fact::all().map(|f| f.name().to_string()).collect(),
    };
    let value = |k: String| {
        let v = dispatch::attribute(&n, &format!("is_{k}"));
        (!is_none(&v)).then(|| (Obj::str(&k), v))
    };
    all.into_iter().filter_map(value).collect()
}

/// `common_assumptions(exprs, check)`.
fn common(exprs: &Obj, check: Option<Vec<String>>) -> Vec<(Obj, Obj)> {
    if check.as_ref().is_some_and(Vec::is_empty) || !exprs.truthy() {
        return vec![];
    }
    let all: Vec<Vec<(Obj, Obj)>> = dispatch::iterate(&sympify(exprs))
        .iter()
        .map(|e| assumptions(e, check.as_deref()))
        .collect();
    let same =
        |k: &Obj, v: &Obj| (all.iter()).all(|a| a.iter().any(|(j, w)| py_eq(j, k) && py_eq(v, w)));
    (all[0].iter())
        .filter(|(k, v)| same(k, v))
        .cloned()
        .collect()
}

/// `check_assumptions(expr, against, **assume)`.
fn check(e: &Obj, against: Option<Obj>, assume: Vec<(String, Obj)>) -> Obj {
    let e = sympify(e);
    let assume = match against {
        None | Some(Obj::None) => assume,
        Some(a) => {
            if !assume.is_empty() {
                raise(
                    ErrorKind::ValueError,
                    "Expecting `against` or `assume`, not both.",
                );
            }
            (assumptions(&a, None).into_iter())
                .map(|(k, v)| (fact_name(&k), v))
                .collect()
        }
    };
    let mut known = Obj::Bool(true);
    for (k, v) in assume {
        if is_none(&v) {
            continue;
        }
        match is(&e, &k) {
            Obj::None => known = Obj::None,
            w if !py_eq(&v, &w) => return Obj::Bool(false),
            _ => {}
        }
    }
    known
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.core.assumptions.") else {
        return Err(args);
    };
    let names = |o: Option<Obj>| match o {
        None | Some(Obj::None) => None,
        Some(o) => {
            let mut v: Vec<String> = vec![];
            for k in dispatch::iterate(&o) {
                let k = fact_name(&k);
                if !v.contains(&k) {
                    v.push(k);
                }
            }
            Some(v)
        }
    };
    Ok(match name {
        "assumptions" => {
            let [e, check] = args.bind(["expr", "_check"], 1);
            dict(assumptions(&required(e), names(check).as_deref()))
        }
        "common_assumptions" => {
            let [e, check] = args.bind(["exprs", "check"], 1);
            dict(common(&required(e), names(check)))
        }
        "failing_assumptions" => {
            let kw = std::mem::take(&mut args.kw);
            let [e] = args.bind(["expr"], 1);
            let e = sympify(&required(e));
            let failed = kw.into_iter().filter_map(|(k, v)| {
                let test = is(&e, &k);
                // `test is not assumptions[k]`
                let same = match (&test, &v) {
                    (Obj::None, Obj::None) => true,
                    (Obj::Bool(a), Obj::Bool(b)) => a == b,
                    _ => false,
                };
                (!same).then(|| (Obj::str(&k), test))
            });
            dict(failed.collect())
        }
        "check_assumptions" => {
            let against = args.take("against");
            let e = args.take("expr");
            let kw = std::mem::take(&mut args.kw);
            for (k, v) in [("against", against), ("expr", e)] {
                if let Some(v) = v {
                    args.kw.push((k.to_string(), v));
                }
            }
            let [e, against] = args.bind(["expr", "against"], 1);
            check(&required(e), against, kw)
        }
        _ => return Err(args),
    })
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let symbol = |o: &Obj| match o {
        Obj::Entry(e) => matches!(
            e.target,
            "sympy.core.symbol.Symbol" | "sympy.core.symbol.Dummy" | "sympy.core.symbol.Wild"
        ),
        Obj::Expr(e) => e.is_Symbol(),
        _ => false,
    };
    if name != "_sanitize" || !symbol(o) {
        return Err(args);
    }
    let [assumptions, _] = args.bind(["assumptions", "obj"], 1);
    let Obj::Dict(d) = required(assumptions) else {
        not_ported("_sanitize of this object")
    };
    let mut d = d.borrow_mut();
    let commutative = |k: &Obj| matches!(k, Obj::Str(s) if &**s == "commutative");
    if let Some((_, v)) = d.iter().find(|(k, _)| commutative(k)) {
        // fuzzy_bool
        match v {
            Obj::None => raise(
                ErrorKind::ValueError,
                "commutativity must be True or False.",
            ),
            v if !py_eq(v, &Obj::Bool(true)) && !py_eq(v, &Obj::Bool(false)) => raise(
                ErrorKind::ValueError,
                "commutativity must be True or False.",
            ),
            _ => {}
        }
    }
    d.retain(|(_, v)| !is_none(v));
    for (_, v) in d.iter_mut() {
        *v = Obj::Bool(v.truthy());
    }
    Ok(Obj::None)
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = o else { return None };
    if name != "assumptions0" {
        return None;
    }
    match assumptions0(e) {
        Some(v) => Some(dict(v)),
        // Basic.assumptions0
        None if crate::parsing::members::owner(e.info().path, name)
            != Some("sympy.core.basic.Basic") =>
        {
            None
        }
        None => Some(dict(vec![])),
    }
}
