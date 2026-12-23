//! Names of the manual area.

use std::rc::Rc;

use crate::derivative;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::integrals::manual::{self, Field, Rule, RuleRef};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::pyobj::{Obj, PyObject};
use crate::parsing::routes::{basic, expr, flag, fuzzy, given, sympified};

use super::Method;

fn is_expr(e: &Expr) -> bool {
    e.is_a(Tag::Expr)
}

pub(super) const METHODS: &[Method] = &[
    ("diff", is_expr),
    ("equals", is_expr),
    ("is_algebraic_expr", is_expr),
];

const MODULE: &str = "sympy.integrals.manualintegrate.";

/// A rule as a Python object.
struct PyRule(RuleRef);

fn rule_obj(r: &RuleRef) -> Obj {
    Obj::Object(Rc::new(PyRule(r.clone())))
}

fn field_obj(f: &Field) -> Obj {
    match f {
        Field::None => Obj::None,
        Field::Int(i) => Obj::Int((*i).into()),
        Field::Bool(b) => Obj::Bool(*b),
        Field::Expr(e) => expr(e.clone()),
        Field::Exprs(v) => Obj::list(v.iter().cloned().map(expr).collect()),
        Field::Rule(r) => rule_obj(r),
        Field::Rules(v) => Obj::list(v.iter().map(rule_obj).collect()),
        Field::Cases(v) => Obj::list(
            v.iter()
                .map(|(r, cond)| Obj::tuple(vec![rule_obj(r), field_obj(cond)]))
                .collect(),
        ),
    }
}

impl PyObject for PyRule {
    fn class_path(&self) -> String {
        format!("{MODULE}{}", self.0.class.name())
    }

    fn text(&self) -> String {
        manual::encode(&self.0)
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        self.0.get(name).map(field_obj)
    }

    fn call_method(&self, name: &str, args: &[Obj]) -> Option<Obj> {
        let answer = match name {
            "eval" => |r: &Rule| expr(r.eval()),
            "contains_dont_know" => |r: &Rule| Obj::Bool(r.contains_dont_know()),
            _ => return None,
        };
        if !args.is_empty() {
            raise(ErrorKind::TypeError, format!("{name}() takes no arguments"));
        }
        Some(answer(&self.0))
    }

    fn py_eq(&self, other: &Obj) -> bool {
        // (a dataclass is equal only to instances of its class)
        match other {
            Obj::Object(o) => o
                .as_any()
                .downcast_ref::<PyRule>()
                .is_some_and(|o| *o.0 == *self.0),
            _ => false,
        }
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
}

pub(super) fn decode_object(class_path: &str, text: &str) -> Option<Obj> {
    let name = class_path.strip_prefix(MODULE)?;
    manual::RuleClass::by_name(name)?;
    Some(rule_obj(&manual::decode(text)))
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
    if target == "sympy.core.function.diff" && !args.pos.is_empty() {
        let f = sympify_expr(&args.pos.remove(0));
        let options = diff_options(&mut args);
        let vars = diff_variables(&args.pos);
        return Ok(expr(derivative::diff_function(&f, &vars, options)));
    }
    if target == "sympy.functions.elementary.piecewise.piecewise_fold" {
        let [e, evaluate] = args.bind(["expr", "evaluate"], 1);
        // (evaluate=True is the default; None is another value)
        let evaluate = match evaluate {
            None => Some(true),
            Some(Obj::None) => None,
            Some(v) => Some(v.truthy()),
        };
        let e = basic(e, "piecewise_fold");
        return Ok(expr(crate::functions::piecewise::piecewise_fold(
            &e, evaluate,
        )));
    }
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

/// The keywords of `diff`.
fn diff_options(args: &mut Args) -> derivative::Options {
    let evaluate = args.take("evaluate");
    if let Some((k, _)) = args.kw.first() {
        not_ported(format!("diff with {k}"));
    }
    if flag(evaluate, true) {
        derivative::EVALUATED
    } else {
        derivative::UNEVALUATED
    }
}

/// The `*symbols` of `diff`: SymPy objects, ints and tuples.
fn diff_variables(pos: &[Obj]) -> Vec<Expr> {
    pos.iter().map(sympify_expr).collect()
}

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        "diff" => {
            let options = diff_options(&mut args);
            let vars = diff_variables(&args.pos);
            expr(derivative::diff_with(e, &vars, options))
        }
        "equals" => {
            let [other, failing] = args.bind(["other", "failing_expression"], 1);
            if given(failing).is_some_and(|f| f.truthy()) {
                not_ported("equals with failing_expression");
            }
            fuzzy(manual::equals(e, &sympified(other)))
        }
        "is_algebraic_expr" => {
            args.no_more_keywords();
            let mut syms: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
            if syms.is_empty() {
                syms = e.free_symbols();
                if syms.is_empty() {
                    return Obj::Bool(true);
                }
            }
            fuzzy(e.eval_is_algebraic_expr(&syms))
        }
        _ => unreachable!("not in METHODS"),
    }
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
