//! `sympy.functions`, `sympy.logic` and `sympy.sets` where the arguments or
//! the answers are not SymPy objects: `polarify`, `conjuncts`,
//! `Intersection._handle_finite_sets`, sets of things that are no sets, ...

use std::rc::Rc;

use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints, complexes};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg;
use crate::relational::CmpOp;
use crate::sets;

use super::super::ast::Kind;
use super::super::eval::{Args, sympify_expr, type_error};
use super::super::pyobj::Obj;
use super::super::routes::{basic, exprs, flag, given, sympified};
use super::{dict, expr, required};

const COMPLEXES: &str = "sympy.functions.elementary.complexes.";

/// Whether `sympify(o)` is no SymPy object.
fn foreign(o: &Obj) -> bool {
    matches!(o, Obj::None | Obj::List(_) | Obj::Set(_) | Obj::Dict(_))
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix(COMPLEXES) {
        return complex(name, args);
    }
    Ok(match target {
        "sympy.logic.boolalg.conjuncts" | "sympy.logic.boolalg.disjuncts" => {
            let [e] = args.bind(["expr"], 1);
            let e = sympified(e);
            Obj::FrozenSet(Rc::new(exprs(if target.ends_with("conjuncts") {
                boolalg::conjuncts(&e)
            } else {
                boolalg::disjuncts(&e)
            })))
        }
        "sympy.logic.boolalg.ITE"
            if args.pos.len() == 3
                && args
                    .pos
                    .iter()
                    .any(|o| matches!(o, Obj::None | Obj::List(_))) =>
        {
            type_error("expecting bool or Boolean")
        }
        "sympy.sets.contains.Contains"
            if matches!(args.pos.as_slice(), [_, s] if foreign(s)) && args.kw.is_empty() =>
        {
            type_error("expecting Set")
        }
        "sympy.sets.sets.Union" | "sympy.sets.sets.Intersection"
            if args.kw.is_empty() && args.pos.iter().any(|o| matches!(o, Obj::List(_))) =>
        {
            if target.ends_with("Union") {
                // `arg.is_Union` of the list
                raise(
                    ErrorKind::AttributeError,
                    "'list' object has no attribute 'is_FiniteSet'",
                );
            }
            type_error("unhashable type: 'list'")
        }
        "sympy.sets.sets.ProductSet" if args.kw.is_empty() => match args.pos.as_slice() {
            [Obj::Set(v)] => {
                let set = sets::finite_set(v.iter().map(sympify_expr).collect());
                expr(sets::product_set(vec![set]))
            }
            [Obj::None] => type_error("Arguments to ProductSet should be of type Set"),
            _ => return Err(args),
        },
        "sympy.functions.special.delta_functions.Heaviside"
            if args.kw.iter().any(|(k, _)| k == "H0") && args.pos.len() == 1 =>
        {
            let h0 = args.take("H0").expect("found above");
            args.pos.push(h0);
            super::super::dispatch::call(
                &super::super::dispatch::object(target, true),
                args.pos,
                args.kw,
            )
        }
        "builtins.iter" => match args.pos.as_slice() {
            [Obj::Expr(e)] if e.is_cls(C::DisjointUnion) => {
                if sets::is_iterable(e) != Some(true) {
                    raise(ErrorKind::ValueError, "the DisjointUnion is not iterable.");
                }
                return Err(args);
            }
            _ => return Err(args),
        },
        _ => return Err(args),
    })
}

fn complex(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "polarify" => {
            let [eq, subs, lift] = args.bind(["eq", "subs", "lift"], 1);
            let (eq, reps) =
                complexes::polarify(&sympified(eq), flag(subs, true), flag(lift, false));
            match reps {
                None => expr(eq),
                Some(reps) => {
                    let reps = reps.into_iter().map(|(a, b)| (expr(a), expr(b))).collect();
                    Obj::tuple(vec![expr(eq), dict(reps)])
                }
            }
        }
        "unpolarify" => {
            let [eq, subs, exponents] = args.bind(["eq", "subs", "exponents_only"], 1);
            let eq = required(eq);
            if let Obj::Bool(_) = eq {
                return Ok(eq);
            }
            let eq = sympify_expr(&eq);
            expr(match given(subs) {
                None => complexes::unpolarify(&eq, flag(exponents, false)),
                Some(Obj::Dict(d)) if d.borrow().is_empty() => {
                    complexes::unpolarify(&eq, flag(exponents, false))
                }
                Some(Obj::Dict(d)) => complexes::unpolarify_subs(
                    &eq,
                    (d.borrow().iter())
                        .map(|(k, v)| (sympify_expr(k), sympify_expr(v)))
                        .collect(),
                ),
                Some(_) => not_ported("unpolarify with these subs"),
            })
        }
        "unbranched_argument" => {
            let [arg] = args.bind(["arg"], 1);
            expr(complexes::unbranched_argument(&sympified(arg)))
        }
        _ => return Err(args),
    })
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Entry(e) = o {
        return Ok(match (e.target, name) {
            ("sympy.sets.sets.Intersection", "_handle_finite_sets") => {
                let [v] = args.bind(["args"], 1);
                let Obj::List(v) = required(v) else {
                    not_ported("_handle_finite_sets of these sets");
                };
                let v: Vec<Expr> = (v.borrow().iter())
                    .map(|o| basic(Some(o.clone()), name))
                    .collect();
                sets::handlers::handle_finite_sets(&v).map_or(Obj::None, expr)
            }
            _ => return Err(args),
        });
    }
    let Obj::Expr(e) = o else {
        return Err(args);
    };
    Ok(match name {
        "expand" if e.is_a(Tag::Expr) && args.pos.is_empty() => {
            // a hint that is an expression: `wrt` of `DiracDelta`
            if !(args.kw.iter()).any(|(k, v)| k == "wrt" && matches!(v, Obj::Expr(_)))
                || (args.kw.iter()).any(|(k, _)| k == "modulus")
            {
                return Err(args);
            }
            let mut hints = Hints::default();
            let mut deep = true;
            for (k, v) in &args.kw {
                match (k.as_str(), v) {
                    ("deep", v) => deep = v.truthy(),
                    (_, Obj::Bool(b)) => hints.set(k, HintValue::Bool(*b)),
                    (_, Obj::Expr(e)) => hints.set(k, HintValue::Expr(e.clone())),
                    _ => return Err(args),
                }
            }
            expr(e.expand(deep, &hints))
        }
        "_eval_func" if e.is_cls(C::SetExpr) => {
            let [f] = args.bind(["func"], 1);
            let f = match required(f) {
                Obj::Expr(f) if f.is_cls(C::Lambda) => f,
                _ => not_ported("SetExpr._eval_func of this function"),
            };
            let set = e.arg(0);
            let image = sets::arith::set_function(&f, set)
                .unwrap_or_else(|| sets::image_set(&f, vec![set.clone()]));
            expr(e.func(vec![image]))
        }
        _ => return Err(args),
    })
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = o else { return None };
    Some(match name {
        "pargs" if e.is_cls(C::Heaviside) => {
            let mut v = e.args().to_vec();
            if v[1].is_cls(C::Half) {
                v.truncate(1);
            }
            Obj::tuple(exprs(v))
        }
        "is_EmptySet" if e.is_a(Tag::Set) => {
            ctx::warn_deprecated();
            if e.is_cls(C::EmptySet) {
                Obj::Bool(true)
            } else {
                Obj::None
            }
        }
        "is_Union" if e.is_a(Tag::Set) => Obj::Bool(e.is_cls(C::Union)),
        "_argset" if matches!(e.cls(), C::Union | C::Intersection) => {
            Obj::FrozenSet(Rc::new(exprs(e.args().to_vec())))
        }
        _ => return None,
    })
}

/// `a < b` where one is a set or an ordinal and the other a Python object:
/// `Set.__le__` ... return `NotImplemented`.
pub(super) fn order(_op: CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    let set = |o: &Obj| matches!(o, Obj::Expr(e) if e.is_cls(C::FiniteSet) || e.is_a(Tag::Set) && !e.info().area);
    let number = |o: &Obj| matches!(o, Obj::Int(_) | Obj::Float(_));
    if (set(a) && number(b)) || (number(a) && set(b)) {
        type_error("no ordering between a set and a number");
    }
    None
}

/// `set ** o`: `Set.__pow__` returns `NotImplemented` or raises for what is
/// no number.
pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    match (a, b) {
        (Obj::Expr(e), Obj::Set(_)) if op == Kind::Pow && e.is_a(Tag::Set) => {
            type_error("unsupported operand type(s) for ** or pow(): a Set and 'set'")
        }
        _ => None,
    }
}
