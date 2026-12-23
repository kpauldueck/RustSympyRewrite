//! Names of the manual area.

use std::collections::HashMap;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::integrals::manual::{self, Field, Rule, RuleClass, RuleRef};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr};

use super::Method;

fn is_expr(e: &Expr) -> bool {
    e.is_a(Tag::Expr)
}

pub(super) const METHODS: &[Method] = &[];

const MODULE: &str = "sympy.integrals.manualintegrate.";

/// A rule as a Python object. `seen` has the rules that are objects
/// already: one that is in two places stays one object.
fn instance(r: &RuleRef, seen: &mut Seen) -> Obj {
    if let Some(o) = seen.get(&Rc::as_ptr(r)) {
        return o.clone();
    }
    let class = r.class;
    let names = ["integrand", "variable"];
    let fields = [&r.integrand, &r.variable];
    let attributes = (names.iter().chain(class.fields()))
        .zip(fields.into_iter().chain(&r.fields))
        .map(|(name, f)| (*name, field_obj(f, seen)))
        .collect();
    let path = format!("{MODULE}{}", class.name());
    let i = Instance::new(&path, Obj::None, attributes);
    i.cached(|| r.clone());
    let o = Obj::Inst(i);
    seen.insert(Rc::as_ptr(r), o.clone());
    o
}

type Seen = HashMap<*const Rule, Obj>;

fn rule_obj(r: &RuleRef) -> Obj {
    instance(r, &mut Seen::new())
}

fn field_obj(f: &Field, seen: &mut Seen) -> Obj {
    match f {
        Field::None => Obj::None,
        Field::Int(i) => Obj::Int((*i).into()),
        Field::Bool(b) => Obj::Bool(*b),
        Field::Expr(e) => expr(e.clone()),
        Field::Exprs(v) => Obj::list(v.iter().cloned().map(expr).collect()),
        Field::Rule(r) => instance(r, seen),
        Field::Rules(v) => Obj::list(v.iter().map(|r| instance(r, seen)).collect()),
        Field::Cases(v) => Obj::list(
            v.iter()
                .map(|(r, cond)| Obj::tuple(vec![instance(r, seen), field_obj(cond, seen)]))
                .collect(),
        ),
    }
}

/// The class of a rule object.
fn class_of(o: &Obj) -> Option<(&Rc<Instance>, RuleClass)> {
    let Obj::Inst(i) = o else { return None };
    let class = RuleClass::by_name(i.path().strip_prefix(MODULE)?)?;
    Some((i, class))
}

/// The rule that `o` is.
fn rule_of(o: &Obj) -> Option<RuleRef> {
    let (i, class) = class_of(o)?;
    let read = || {
        let field = |name: &str| obj_field(&i.get(name));
        let fields = class.fields().iter().map(|n| field(n)).collect();
        Rule::new(class, field("integrand"), field("variable"), fields)
    };
    Some((*i.cached(read)).clone())
}

fn obj_field(o: &Obj) -> Field {
    let bad = |o: &Obj| -> ! { not_ported(format!("a rule with the value {o:?}")) };
    match o {
        Obj::None => Field::None,
        Obj::Int(i) => Field::Int(i.as_i64().unwrap_or_else(|| bad(o))),
        Obj::Bool(b) => Field::Bool(*b),
        Obj::Expr(e) => Field::Expr(e.clone()),
        Obj::List(v) => {
            let v = v.borrow();
            match v.first() {
                Some(Obj::Tuple(_)) => Field::Cases(
                    v.iter()
                        .map(|c| match c {
                            Obj::Tuple(t) if t.len() == 2 => {
                                let rule = rule_of(&t[0]).unwrap_or_else(|| bad(o));
                                (rule, obj_field(&t[1]))
                            }
                            _ => bad(o),
                        })
                        .collect(),
                ),
                Some(Obj::Inst(_)) => Field::Rules(
                    v.iter()
                        .map(|r| rule_of(r).unwrap_or_else(|| bad(o)))
                        .collect(),
                ),
                _ => Field::Exprs(
                    v.iter()
                        .map(|e| match e {
                            Obj::Expr(e) => e.clone(),
                            _ => bad(o),
                        })
                        .collect(),
                ),
            }
        }
        _ => rule_of(o).map_or_else(|| bad(o), Field::Rule),
    }
}

/// `rule.name(*args)`.
pub(super) fn object_method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    if !matches!(name, "eval" | "contains_dont_know") {
        return Err(args);
    }
    let Some(rule) = rule_of(o) else {
        return Err(args);
    };
    args.no_more_keywords();
    if !args.pos.is_empty() {
        raise(ErrorKind::TypeError, format!("{name}() takes no arguments"));
    }
    Ok(if name == "eval" {
        expr(rule.eval())
    } else {
        Obj::Bool(rule.contains_dont_know())
    })
}

/// `a == b` for a rule: a dataclass is equal only to instances of its class.
pub(super) fn object_eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (rule_of(a), rule_of(b)) {
        (None, None) => None,
        (Some(a), Some(b)) => Some(*a == *b),
        _ => Some(false),
    }
}

/// The `(old, new)` pairs `manual_subs(expr, *args)` goes through.
fn manual_subs_pairs(args: &[Obj]) -> Vec<(Expr, Expr)> {
    let pair = |old: &Obj, new: &Obj| (sympify_expr(old), sympify_expr(new));
    match args {
        [Obj::Dict(d)] => d.borrow().iter().map(|(old, new)| pair(old, new)).collect(),
        [Obj::Expr(e)] if is_expr(e) => raise(
            ErrorKind::ValueError,
            "Expected an iterable of (old, new) pairs",
        ),
        [seq] => dispatch::iterate(seq)
            .iter()
            .map(|item| match dispatch::iterate(item).as_slice() {
                [old, new] => pair(old, new),
                _ => raise(ErrorKind::ValueError, "too many values to unpack"),
            })
            .collect(),
        [old, new] => vec![pair(old, new)],
        _ => raise(
            ErrorKind::ValueError,
            "subs accepts either 1 or 2 arguments",
        ),
    }
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    let of_both = |args: &mut Args| {
        let [f, x] = args.bind(["integrand", "symbol"], 2);
        (basic(f, "an integral"), basic(x, "the symbol"))
    };
    Ok(match name {
        "manualintegrate" => {
            let [f, var] = args.bind(["f", "var"], 2);
            expr(manual::manualintegrate(
                &basic(f, "manualintegrate"),
                &basic(var, "manualintegrate"),
            ))
        }
        "integral_steps" => {
            // (**options are ignored)
            args.kw.retain(|(k, _)| k == "integrand" || k == "symbol");
            let (f, x) = of_both(&mut args);
            rule_obj(&manual::integral_steps(&f, &x))
        }
        "find_substitutions" => {
            let [f, x, u] = args.bind(["integrand", "symbol", "u_var"], 3);
            let what = "find_substitutions";
            let found =
                manual::find_substitutions(&basic(f, what), &basic(x, what), &basic(u, what));
            Obj::list(
                found
                    .into_iter()
                    .map(|(u, c, f)| Obj::tuple(vec![expr(u), expr(c), expr(f)]))
                    .collect(),
            )
        }
        "_parts_rule" => {
            let (f, x) = of_both(&mut args);
            match manual::parts_rule_step(&f, &x) {
                None => Obj::None,
                Some(p) => Obj::tuple(vec![
                    expr(p.u),
                    expr(p.dv),
                    expr(p.v),
                    expr(p.du),
                    rule_obj(&p.v_step),
                ]),
            }
        }
        "manual_diff" => {
            let [f, x] = args.bind(["f", "symbol"], 2);
            expr(manual::manual_diff(
                &basic(f, "manual_diff"),
                &basic(x, "manual_diff"),
            ))
        }
        "manual_subs" => {
            args.no_more_keywords();
            let Some((e, rest)) = args.pos.split_first() else {
                raise(ErrorKind::TypeError, "manual_subs() missing 'expr'");
            };
            let pairs = manual_subs_pairs(rest);
            expr(manual::manual_subs(
                &basic(Some(e.clone()), "manual_subs"),
                &pairs,
            ))
        }
        _ => return Err(args),
    })
}

pub(super) fn call_method(_e: &Expr, _name: &str, _args: Args) -> Obj {
    unreachable!("not in METHODS")
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
