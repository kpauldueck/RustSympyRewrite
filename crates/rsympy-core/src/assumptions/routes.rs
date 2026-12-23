//! The names of `sympy.assumptions` (see `parsing::areas`): `Q`, calling its
//! predicates, `ask`, and the attributes of the objects they make.

use super::relation::binrel;
use super::{P, wrapper};
use crate::assumptions;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::parsing::Obj;
use crate::parsing::areas::Area;
use crate::parsing::eval::{Args, sympify_expr};
use crate::symbol::symbol;

pub(crate) static AREA: Area = Area {
    call,
    attribute: |obj, name| match obj {
        Obj::Entry(e) if e.target == "object:AssumptionKeys" => Some(predicate(name)),
        Obj::Expr(e) => attribute(e, name),
        _ => None,
    },
    call_object: |obj, args| match obj {
        Obj::Expr(f) if assumptions::is_predicate(f) => Ok(call_predicate(f, &args)),
        _ => Err(args),
    },
    ..Area::NONE
};

/// `Q.<name>`.
fn predicate(name: &str) -> Obj {
    match P::by_name(name) {
        Some(p) => Obj::Expr(p.expr()),
        None if name.starts_with("__") => not_ported(format!("Q.{name}")),
        None => raise(
            ErrorKind::AttributeError,
            format!("'AssumptionKeys' object has no attribute '{name}'"),
        ),
    }
}

/// `predicate(*args)`.
fn call_predicate(f: &Expr, args: &Args) -> Obj {
    if !args.kw.is_empty() {
        raise(ErrorKind::TypeError, "a predicate takes no keywords");
    }
    let args = args.pos.iter().map(sympify_expr).collect();
    Obj::Expr(assumptions::apply(f, args))
}

fn fuzzy(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

/// The assumptions argument of `ask`: `True` when not given.
fn given(a: Option<Obj>) -> Expr {
    a.map_or_else(s::true_, |a| sympify_expr(&a))
}

/// The assumptions argument of the wrapper module, `None` by default.
fn optional(a: Option<Obj>) -> Option<Expr> {
    a.filter(|a| !matches!(a, Obj::None))
        .map(|a| sympify_expr(&a))
}

/// `sympy.assumptions.<name>(*args)`.
fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.assumptions.") else {
        return Err(args);
    };
    Ok(match name {
        "ask.ask" => {
            let [prop, a, context] = args.bind(["proposition", "assumptions", "context"], 1);
            if context.is_some() {
                not_ported("ask with a context");
            }
            let prop = sympify_expr(&prop.expect("required"));
            fuzzy(assumptions::ask(&prop, &given(a)))
        }
        "assume.Predicate" | "assume.UndefinedPredicate" => {
            let [name, handlers] = args.bind(["name", "handlers"], 1);
            if handlers.is_some() {
                not_ported("Predicate with handlers");
            }
            Obj::Expr(match name.expect("required") {
                Obj::Str(n) => assumptions::undefined_predicate(&n),
                Obj::Expr(n) if n.is_cls(C::Str) => {
                    assumptions::undefined_predicate(n.name().expect("a Str"))
                }
                o => not_ported(format!("Predicate({o:?})")),
            })
        }
        "assume.AppliedPredicate" | "relation.binrel.AppliedBinaryRelation" => {
            if !args.kw.is_empty() || args.pos.is_empty() {
                return Err(args);
            }
            let cls = if name.starts_with("assume") {
                C::AppliedPredicate
            } else {
                C::AppliedBinaryRelation
            };
            let args = args.pos.iter().map(sympify_expr).collect();
            Obj::Expr(assumptions::applied_new(cls, args))
        }
        "wrapper.AssumptionsWrapper" => {
            let [e, a] = args.bind(["expr", "assumptions"], 1);
            let e = sympify_expr(&e.expect("required"));
            Obj::Expr(wrapper::wrap(&e, optional(a).as_ref()))
        }
        "wrapper.is_infinite" | "wrapper.is_extended_real" | "wrapper.is_extended_nonnegative" => {
            let [e, a] = args.bind(["obj", "assumptions"], 1);
            let e = sympify_expr(&e.expect("required"));
            let f = match name {
                "wrapper.is_infinite" => wrapper::is_infinite,
                "wrapper.is_extended_real" => wrapper::is_extended_real,
                _ => wrapper::is_extended_nonnegative,
            };
            fuzzy(f(&e, optional(a).as_ref()))
        }
        "facts.get_known_facts" => {
            let [x] = args.bind(["x"], 0);
            let x = optional(x).unwrap_or_else(|| symbol("x"));
            Obj::Expr(assumptions::facts::get_known_facts(&x))
        }
        "facts.get_known_facts_keys" => {
            args.bind::<0>([], 0);
            Obj::list(
                assumptions::PREDICATES
                    .iter()
                    .filter(|(p, _, _)| !p.is_binary_relation())
                    .map(|(p, _, _)| Obj::Expr(p.expr()))
                    .collect(),
            )
        }
        _ => return Err(args),
    })
}

/// `e.<name>` for predicates and what applying them makes.
fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if assumptions::is_predicate(e) {
        return match (name, P::of(e)) {
            ("name", Some(p)) => Some(Obj::str(p.name())),
            ("name", None) => Some(Obj::Expr(e.arg(0).clone())),
            ("handler", None) => Some(Obj::None),
            _ => None,
        };
    }
    if !assumptions::is_applied(e) {
        return None;
    }
    Some(match name {
        "function" => Obj::Expr(assumptions::function(e).clone()),
        "arguments" => Obj::tuple(
            assumptions::arguments(e)
                .iter()
                .cloned()
                .map(Obj::Expr)
                .collect(),
        ),
        "arg" => Obj::Expr(assumptions::arg(e).clone()),
        "binary_symbols" => Obj::Set(std::rc::Rc::new(
            crate::relational::binary_symbols(e)
                .into_iter()
                .map(Obj::Expr)
                .collect(),
        )),
        _ if e.is_cls(C::AppliedBinaryRelation) => Obj::Expr(match name {
            "lhs" => binrel::lhs(e).clone(),
            "rhs" => binrel::rhs(e).clone(),
            "reversed" => binrel::reversed(e),
            "reversedsign" => binrel::reversedsign(e),
            "negated" => binrel::negated(e),
            _ => return None,
        }),
        _ => return None,
    })
}
