//! The methods of `sympy.core.basic.Basic` for an `Atom` that is an object of
//! its own here (the classes of `liealgebras`): one without `args`, equal to
//! every other object of its class.

use crate::compare::cmp_name;

use super::super::dispatch;
use super::super::eval::{Args, py_eq, type_error};
use super::super::routes::{expr, isinstance};
use super::*;

/// `o.name(*args)`; the arguments are given back for a method of the class
/// itself.
pub(super) fn method(o: &Obj, i: &Instance, name: &str, mut args: Args) -> Result<Obj, Args> {
    let itself = || Ok(o.clone());
    let set = |v: Vec<Obj>| Obj::Set(Rc::new(v));
    match name {
        // (these take any arguments)
        "rcall" | "rewrite" => return itself(),
        "simplify" | "doit" | "as_content_primitive" | "count_ops" => {
            let most = usize::from(name == "count_ops" || name == "as_content_primitive");
            if args.pos.len() > most {
                type_error(format!(
                    "{name}() takes {} positional arguments but {} were given",
                    most + 1,
                    args.pos.len() + 1
                ));
            }
            return Ok(match name {
                "as_content_primitive" => {
                    Obj::tuple(vec![expr(crate::numbers::s::one()), o.clone()])
                }
                "count_ops" => int(0),
                _ => o.clone(),
            });
        }
        _ => {}
    }
    Ok(match name {
        "as_dummy" => {
            args.bind::<0>([], 0);
            o.clone()
        }
        "refine" => {
            args.bind(["assumption"], 0);
            o.clone()
        }
        "could_extract_minus_sign" => {
            args.bind::<0>([], 0);
            Obj::Bool(false)
        }
        "atoms" => {
            args.no_more_keywords();
            // (an object among the arguments stands for its class)
            let is_a = |t: &Obj| match t {
                Obj::Inst(t) => t.path() == i.path(),
                t if !matches!(t, Obj::Entry(_)) => false,
                t => isinstance(o, t),
            };
            let all = args.pos.is_empty() || args.pos.iter().any(is_a);
            set(if all { vec![o.clone()] } else { vec![] })
        }
        "has" | "has_free" => {
            args.no_more_keywords();
            if name == "has_free" && args.pos.iter().any(|a| matches!(a, Obj::Matrix(_))) {
                return Err(args);
            }
            let is_a = |t: &Obj| match t {
                Obj::Entry(_) if name == "has" => isinstance(o, t),
                t => py_eq(o, t),
            };
            Obj::Bool(args.pos.iter().any(is_a))
        }
        "dummy_eq" | "is_same" | "count" | "find" => {
            let more = if name == "is_same" {
                "approx"
            } else {
                "symbol"
            };
            let names = if name == "find" {
                ["query", "group"]
            } else {
                ["other", more]
            };
            if args.pos.len() + args.kw.len() > 1 {
                return Err(args);
            }
            let [other, _] = args.bind(names, 1);
            let other = other.expect("required");
            let found = match &other {
                Obj::Entry(_) if matches!(name, "count" | "find") => isinstance(o, &other),
                other => py_eq(o, other),
            };
            match name {
                "count" => int(i64::from(found)),
                "find" => set(if found { vec![o.clone()] } else { vec![] }),
                _ => Obj::Bool(found),
            }
        }
        "compare" => {
            let [other] = args.bind(["other"], 1);
            let class = match other.expect("required") {
                Obj::Inst(j) if super::super::instance::is_basic(&j) => j.class_name(),
                Obj::Expr(e) => e.class_name().to_string(),
                _ => return Ok(int(-1)),
            };
            int(cmp_name(&i.class_name(), &class) as i64)
        }
        "subs" | "replace" if args.pos.len() == 2 && args.kw.is_empty() => {
            if name == "replace" && !matches!(args.pos[0], Obj::Expr(_) | Obj::Inst(_)) {
                return Err(args);
            }
            match py_eq(o, &args.pos[0]) {
                true => args.pos.swap_remove(1),
                false => o.clone(),
            }
        }
        "subs" | "xreplace" if matches!(args.pos[..], [Obj::Dict(_)]) && args.kw.is_empty() => {
            let Obj::Dict(d) = &args.pos[0] else {
                unreachable!("a dict")
            };
            let d = d.borrow();
            let new = d.iter().find(|(old, _)| py_eq(o, old));
            match new {
                // (`subs` replaces in the value too)
                Some(_) if name == "subs" && d.len() > 1 => {
                    not_ported("several substitutions at once in an object of its own")
                }
                Some((_, new)) => new.clone(),
                None => o.clone(),
            }
        }
        "matches" | "match" if args.pos.len() == 1 && args.kw.is_empty() => {
            match py_eq(o, &args.pos[0]) {
                true => Obj::Dict(Rc::default()),
                false => Obj::None,
            }
        }
        "class_key" | "sort_key" => {
            let [_order] = args.bind(["order"], 0);
            let class = Obj::tuple(vec![int(2), int(0), Obj::str(&i.class_name())]);
            if name == "class_key" {
                return Ok(class);
            }
            let one = expr(crate::numbers::s::one());
            let text = Obj::str(&format!("{}()", i.class_name()));
            Obj::tuple(vec![
                class,
                Obj::tuple(vec![int(1), Obj::tuple(vec![text])]),
                dispatch::method(&one, "sort_key", vec![], vec![]),
                one,
            ])
        }
        _ => return Err(args),
    })
}

/// `o.name`.
pub(super) fn attribute(name: &str) -> Option<Obj> {
    use crate::generated::FACT_NAMES as FACTS;
    Some(match name {
        "assumptions0" | "canonical_variables" => Obj::Dict(Rc::default()),
        "expr_free_symbols" => {
            crate::ctx::warn_deprecated();
            Obj::Set(Rc::default())
        }
        "free_symbols" => Obj::Set(Rc::default()),
        "is_comparable" => Obj::Bool(false),
        "kind" => dispatch::object("sympy.core.kind.UndefinedKind", false),
        _ if name.strip_prefix("is_").is_some_and(|f| FACTS.contains(&f)) => Obj::None,
        _ => return None,
    })
}
