//! `sympy.sandbox.indexed_integrals`: `IndexedIntegral`, an Integral over
//! indexed objects.

use std::rc::Rc;

use crate::concrete::{self, Limit};
use crate::expr::{AttrValue, Expr};
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::parsing::areas::Area;
use crate::parsing::eval::{Args, sympify, type_error};
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;
use crate::symbol::dummy;

const PATH: &str = "sympy.sandbox.indexed_integrals.IndexedIntegral";

/// `IndexedIntegral._indexed_process_limits(limits)`: each `Indexed` that is
/// a variable gets a Dummy, and the limits are written with these.
fn process_limits(limits: &[Obj]) -> (PyDict<Expr, Expr>, Vec<Limit>) {
    let mut repl: PyDict<Expr, Expr> = PyDict::new();
    // (`r` of the loop: a variable that comes a second time gets the Dummy
    // that was made last, whichever it was for)
    let mut last: Option<Expr> = None;
    let mut out = vec![];
    for i in limits {
        let limit = super::concrete::limit(i);
        let first = match &limit {
            Limit::Expr(e) if e.is_cls(C::Tuple) => e.args().first().cloned(),
            Limit::Expr(e) => Some(e.clone()),
            Limit::Seq(v) => v.first().cloned().flatten(),
        };
        let Some(v) = first.filter(|v| v.is_cls(C::Indexed)) else {
            out.push(limit);
            continue;
        };
        if repl.get(&v).is_none() {
            let r = dummy(Some(&v.to_string()), &[]);
            repl.insert(v, r.clone());
            last = Some(r);
        }
        let r = last.clone();
        out.push(Limit::Seq(match limit {
            Limit::Expr(e) if e.is_cls(C::Tuple) => {
                let rest = e.args()[1..].iter().cloned().map(Some);
                std::iter::once(r).chain(rest).collect()
            }
            Limit::Expr(_) => vec![r],
            Limit::Seq(v) => std::iter::once(r).chain(v.into_iter().skip(1)).collect(),
        }));
    }
    (repl, out)
}

/// `IndexedIntegral(function, *limits)`.
fn new(function: &Obj, limits: &[Obj]) -> Expr {
    let (repl, limits) = process_limits(limits);
    let Obj::Expr(function) = sympify(function) else {
        type_error("the function is no expression")
    };
    let made = concrete::integral(&function.xreplace(&repl), &limits);
    if !made.is_cls(C::Integral) {
        return made;
    }
    let pairs = |swap: bool| {
        let pair = |(k, v): (&Expr, &Expr)| {
            let (k, v) = if swap { (v, k) } else { (k, v) };
            (AttrValue::Expr(k.clone()), AttrValue::Expr(v.clone()))
        };
        AttrValue::Dict(repl.iter().map(pair).collect())
    };
    let attrs = vec![
        ("_indexed_repl", pairs(false)),
        ("_indexed_reverse_repl", pairs(true)),
    ];
    Expr::make_with_attrs(C::IndexedIntegral, made.args().to_vec(), attrs)
}

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    if target != PATH || !args.kw.is_empty() {
        return Err(args);
    }
    let Some((function, limits)) = args.pos.split_first() else {
        type_error("IndexedIntegral.__new__() missing 1 required positional argument: 'function'")
    };
    Ok(Obj::Expr(new(function, limits)))
}

/// The `Integral` of the same args.
fn plain(e: &Expr) -> Expr {
    crate::construct::raw(C::Integral, e.args().to_vec())
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    match o {
        Obj::Expr(e) if e.is_cls(C::IndexedIntegral) => match name {
            "doit" => Some(Obj::Method(Rc::new((o.clone(), name.to_string())))),
            // the properties of Integral
            "function"
            | "limits"
            | "variables"
            | "free_symbols"
            | "bound_symbols"
            | "is_number"
            | "has_finite_limits"
            | "has_infinite_limits"
            | "has_reversed_limits" => {
                Some(crate::parsing::eval::getattr(&Obj::Expr(plain(e)), name))
            }
            _ => e.attr(name).map(AttrValue::to_obj),
        },
        _ => None,
    }
}

fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match o {
        Obj::Expr(e) if e.is_cls(C::IndexedIntegral) && name == "doit" => {
            let [] = args.bind([], 0);
            let mut back = PyDict::new();
            if let Some(AttrValue::Dict(v)) = e.attr("_indexed_reverse_repl") {
                for (k, v) in v {
                    if let (AttrValue::Expr(k), AttrValue::Expr(v)) = (k, v) {
                        back.insert(k.clone(), v.clone());
                    }
                }
            }
            Ok(Obj::Expr(plain(e).doit(&Hints::default()).xreplace(&back)))
        }
        // (the function and the limits decide it, as for an Integral)
        Obj::Expr(e) if e.is_cls(C::IndexedIntegral) && name == "_eval_is_zero" => {
            let v = crate::integrals::eval_is_zero(e);
            Ok(v.map_or(Obj::None, Obj::Bool))
        }
        _ => Err(args),
    }
}

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    ..Area::NONE
};
