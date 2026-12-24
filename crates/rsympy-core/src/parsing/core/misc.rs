//! What is left of `sympy.core` for Python objects: `subs` with classes,
//! `replace(map=True)`, `find(group=True)`, `uniquely_named_symbol`, the
//! `defaultdict`s of `as_powers_dict` and `as_coefficients_dict`, ...

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::FunctionClass;
use crate::generated::{ClassId as C, Tag};
use crate::matching::{self, ReplaceOptions};
use crate::relational::CmpOp;
use crate::subs_class::{self, SubsItem};
use crate::traversal;

use super::super::ast::Kind;
use super::super::eval::{Args, application_class, convert, sympify_expr, type_error, type_name};
use super::super::pyobj::Obj;
use super::super::routes::{self, basic, exprs, flag, given, string};
use super::{dict, expr, int, mpnum};

/// The function class `o` is, if it is one.
fn function_class(o: &Obj) -> Option<FunctionClass> {
    match o {
        Obj::UndefFunction(f) => Some(FunctionClass::Undefined(f.clone())),
        o => application_class(o).map(FunctionClass::Defined),
    }
}

fn items(o: &Obj) -> Option<Vec<Obj>> {
    Some(match o {
        Obj::Tuple(v) | Obj::Set(v) | Obj::FrozenSet(v) => v.to_vec(),
        Obj::List(v) => v.borrow().clone(),
        Obj::Expr(e) if e.is_cls(C::Tuple) || e.is_cls(C::FiniteSet) => {
            e.args().iter().cloned().map(Obj::Expr).collect()
        }
        _ => return None,
    })
}

/// The `(old, new)` pairs of `subs` and whether they have no order, for the
/// arguments the evaluator's own `subs` does not take.
fn subs_pairs(pos: &[Obj]) -> Option<(Vec<(Obj, Obj)>, bool)> {
    let pair = |o: &Obj| match items(o)?.as_slice() {
        [a, b] => Some((a.clone(), b.clone())),
        _ => None,
    };
    let (pairs, unordered) = match pos {
        [a, b] => (vec![(a.clone(), b.clone())], false),
        [Obj::Dict(d)] => (d.borrow().clone(), true),
        [Obj::Inst(i)] if i.is("collections.defaultdict") => match i.base() {
            Obj::Dict(d) => return Some((d.borrow().clone(), true)),
            _ => return None,
        },
        [o @ (Obj::Set(_) | Obj::FrozenSet(_))] => {
            let pairs = items(o)?.iter().map(pair).collect::<Option<_>>()?;
            return Some((pairs, true));
        }
        [o] => (items(o)?.iter().map(pair).collect::<Option<_>>()?, false),
        _ => return None,
    };
    let class = |o: &Obj| function_class(o).is_some();
    pairs
        .iter()
        .any(|(a, b)| class(a) || class(b))
        .then_some((pairs, unordered))
}

/// `e.subs(*args, simultaneous=...)` with classes or sets among the
/// arguments.
fn subs(e: &Expr, mut args: Args) -> Result<Obj, Args> {
    let Some((pairs, unordered)) = subs_pairs(&args.pos) else {
        return Err(args);
    };
    let simultaneous = args.take("simultaneous").is_some_and(|v| v.truthy());
    args.pos.clear();
    args.no_more_keywords();
    let item = |o: &Obj, new: bool| match function_class(o) {
        Some(c) => SubsItem::Class(c),
        None => SubsItem::Expr(match o {
            Obj::Str(s) if new => crate::basic::sympify_new_str(s),
            Obj::Str(s) => crate::basic::sympify_old_str(s),
            Obj::List(_) => raise(ErrorKind::SympifyError, "a list"),
            o => convert(o).unwrap_or_else(|| not_ported(format!("subs with a {}", type_name(o)))),
        }),
    };
    let pairs = (pairs.iter())
        .map(|(a, b)| (item(a, false), item(b, true)))
        .collect();
    Ok(match subs_class::subs(e, pairs, unordered, simultaneous) {
        SubsItem::Expr(e) => Obj::Expr(e),
        SubsItem::Class(FunctionClass::Undefined(f)) => Obj::UndefFunction(f),
        SubsItem::Class(FunctionClass::Defined(c)) => {
            super::dispatch::object(crate::generated::CLASSES[c as usize].path, true)
        }
    })
}

/// `_symbol(s, matching_symbol, **assumptions)`.
fn symbol(s: &Obj, matching: Option<&Obj>, kw: Vec<(String, Obj)>) -> Obj {
    match s {
        Obj::Str(t) => match matching {
            Some(Obj::Expr(m)) if m.is_Symbol() => {
                if m.name() == Some(t) {
                    return expr(m.clone());
                }
                new_symbol(t, kw)
            }
            None | Some(Obj::None) => new_symbol(t, kw),
            Some(_) => not_ported("_symbol with this matching symbol"),
        },
        Obj::Expr(e) if e.is_Symbol() => s.clone(),
        _ => raise(
            ErrorKind::ValueError,
            "symbol must be string for symbol name or Symbol",
        ),
    }
}

fn new_symbol(name: &str, kw: Vec<(String, Obj)>) -> Obj {
    super::dispatch::call(
        &super::dispatch::object("sympy.core.symbol.Symbol", true),
        vec![Obj::str(name)],
        kw,
    )
}

/// `numbered_string_incr(s)`.
fn numbered_string_incr(s: &str) -> String {
    if s.is_empty() {
        return "0".to_string();
    }
    // (the first character is never looked at as a digit's predecessor)
    let digits = s.chars().rev().take_while(|c| c.is_ascii_digit()).count();
    let (head, tail) = s.split_at(s.len() - digits);
    let n: rsympy_num::Int = if tail.is_empty() {
        (-1).into()
    } else {
        tail.parse().expect("digits")
    };
    format!("{head}{}", n + rsympy_num::Int::from(1))
}

/// `uniquely_named_symbol(xname, exprs, compare, modify, **assumptions)`.
fn uniquely_named_symbol(mut args: Args) -> Obj {
    let known = ["xname", "exprs", "compare", "modify"];
    let kw: Vec<(String, Obj)> = std::mem::take(&mut args.kw);
    let (own, assumptions): (Vec<_>, Vec<_>) = kw
        .into_iter()
        .partition(|(k, _)| known.contains(&k.as_str()));
    args.kw = own;
    let [xname, exprs, compare, modify] = args.bind(known, 1);
    let mut xname = xname.expect("required");
    let mut default = None;
    if let Some(v) = items(&xname) {
        let [x, d] = v.as_slice() else {
            raise(ErrorKind::ValueError, "not two values to unpack")
        };
        (xname, default) = (x.clone(), Some(d.clone()));
    }
    let compare = |o: Obj| match &compare {
        None => Obj::str(&text(&o)),
        Some(f) => super::dispatch::call(f, vec![o], vec![]),
    };
    let mut x = compare(xname);
    let exprs = exprs.unwrap_or(Obj::None);
    if !exprs.truthy() {
        return symbol(&x, default.as_ref(), assumptions);
    }
    let list = items(&exprs).unwrap_or_else(|| vec![exprs.clone()]);
    let mut names: Vec<String> = Vec::new();
    for e in &list {
        let e = basic(Some(e.clone()), "uniquely_named_symbol");
        for a in traversal::preorder_traversal(&e, traversal::Keys::None) {
            if a.is_Symbol() {
                names.extend(a.name().map(str::to_string));
            } else if a.is_a(Tag::AppliedUndef) {
                names.push(a.class_name().to_string());
            }
        }
    }
    while names
        .iter()
        .any(|n| super::super::eval::py_eq(&x, &compare(Obj::str(n.as_str()))))
    {
        x = match &modify {
            Some(f) => super::dispatch::call(f, vec![x], vec![]),
            None => Obj::str(&numbered_string_incr(&string(&x, "the name of a symbol"))),
        };
    }
    symbol(&x, default.as_ref(), assumptions)
}

/// `str(o)` of a string or a Symbol.
fn text(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        Obj::Expr(e) if e.is_Symbol() => e.name().expect("a Symbol").to_string(),
        o => not_ported(format!("uniquely_named_symbol of a {}", type_name(o))),
    }
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.core.symbol.uniquely_named_symbol" => uniquely_named_symbol(args),
        "sympy.core.symbol._symbol" => {
            let known = ["s", "matching_symbol"];
            let kw = std::mem::take(&mut args.kw);
            let (own, assumptions): (Vec<_>, Vec<_>) = kw
                .into_iter()
                .partition(|(k, _)| known.contains(&k.as_str()));
            args.kw = own;
            let [s, matching] = args.bind(known, 1);
            symbol(&s.expect("required"), matching.as_ref(), assumptions)
        }
        "sympy.core.traversal.iterargs" => {
            let [e] = args.bind(["expr"], 1);
            Obj::list(exprs(traversal::iterargs(&basic(e, "iterargs")).collect()))
        }
        "sympy.core.traversal.iterfreeargs" => {
            let [e, first] = args.bind(["expr", "_first"], 1);
            if !flag(first, true) {
                not_ported("iterfreeargs with _first");
            }
            Obj::list(exprs(
                traversal::iterfreeargs(&basic(e, "iterfreeargs")).collect(),
            ))
        }
        "sympy.core.basic.Basic.is_same" => {
            let given_approx = args.kw.iter().any(|(k, _)| k == "approx") || args.pos.len() > 2;
            let same = match args.pos.as_slice() {
                [Obj::Expr(_), Obj::Expr(_), ..] => None,
                [a, b] if !given_approx => is_same(a, b),
                _ => None,
            };
            match same {
                Some(b) => {
                    args.no_more_keywords();
                    Obj::Bool(b)
                }
                None => return Err(args),
            }
        }
        "sympy.core.numbers.seterr" => {
            let [divide] = args.bind(["divide"], 0);
            crate::ctx::seterr(flag(divide, false));
            Obj::None
        }
        // (a Fraction or a PythonMPQ)
        "sympy.core.numbers.Rational" => match args.pos.as_slice() {
            [o @ (Obj::Inst(_) | Obj::Elem(_))] if args.kw.is_empty() => match convert(o) {
                Some(e) if e.is_Rational() => expr(e),
                _ => return Err(args),
            },
            _ => return Err(args),
        },
        "sympy.core.numbers.Number" => match args.pos.as_slice() {
            [Obj::Str(s)]
                if super::super::namespace::default_global(s)
                    .is_some_and(|e| e.kind == super::super::namespace::NsKind::Type) =>
            {
                raise(ErrorKind::ValueError, "String did not evaluate to a Number")
            }
            _ => return Err(args),
        },
        "sympy.core.numbers.mpf_norm" => {
            let [mpf, prec] = args.bind(["mpf", "prec"], 2);
            mpnum::mpf_tuple(&mpf_norm(&mpf.expect("required"), prec))
        }
        "sympy.core.containers.Dict" => match args.pos.as_slice() {
            [Obj::Inst(i)] if i.is("collections.defaultdict") => super::dispatch::call(
                &super::dispatch::object(target, true),
                vec![i.base()],
                vec![],
            ),
            _ => return Err(args),
        },
        "sympy.core.multidimensional.vectorize" => {
            args.no_more_keywords();
            if !(args.pos.iter()).all(|a| matches!(a, Obj::Int(_) | Obj::Bool(_) | Obj::Str(_))) {
                type_error("a is of invalid type");
            }
            Obj::Inst(super::Instance::new(
                super::VECTORIZE,
                Obj::None,
                vec![("mdargs", Obj::tuple(args.pos))],
            ))
        }
        _ => return Err(args),
    })
}

/// `Basic.is_same(a, b)` when not both are SymPy objects: the traversal
/// goes into iterables, and other objects are compared with their classes.
fn is_same(a: &Obj, b: &Obj) -> Option<bool> {
    let flat = |o: &Obj| match o {
        Obj::Int(_)
        | Obj::Float(_)
        | Obj::Str(_)
        | Obj::Bool(_)
        | Obj::None
        | Obj::Entry(_)
        | Obj::UndefFunction(_) => Some(vec![o.clone()]),
        // (postorder)
        Obj::Expr(e) => Some(exprs(traversal::postorder_traversal(
            e,
            traversal::Keys::None,
        ))),
        Obj::List(_) | Obj::Tuple(_) => {
            let mut out = Vec::new();
            for i in items(o)? {
                match &i {
                    Obj::Expr(e) => out.extend(exprs(traversal::postorder_traversal(
                        e,
                        traversal::Keys::None,
                    ))),
                    Obj::Int(_) | Obj::Float(_) => out.push(i),
                    _ => return None,
                }
            }
            out.push(o.clone());
            Some(out)
        }
        _ => None,
    };
    let (a, b) = (flat(a)?, flat(b)?);
    let number = |o: &Obj| matches!(o, Obj::Expr(e) if e.is_Number());
    if a.len() != b.len() {
        return Some(false);
    }
    Some(a.iter().zip(&b).all(|(a, b)| {
        (!number(a) || number(b))
            && super::super::eval::py_eq(a, b)
            && match (a, b) {
                (Obj::Expr(a), Obj::Expr(b)) => a.cls() == b.cls(),
                _ => std::mem::discriminant(a) == std::mem::discriminant(b),
            }
    }))
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Entry(en) = o {
        return Ok(match (en.target, name) {
            ("sympy.core.numbers.Float", "_new") => {
                let [mpf, prec, zero] = args.bind(["_mpf_", "_prec", "zero"], 2);
                let mpf = mpf.expect("required");
                let zero = flag(zero, true);
                let special = |z: &[i64]| {
                    matches!(&mpf, Obj::Tuple(t) if t.len() == 4
                        && t.iter().zip(z).all(|(a, b)| super::super::eval::py_eq(a, &int(*b))))
                };
                let precision = routes::small(prec.as_ref().expect("required"), "a precision");
                let m = mpf_norm(&mpf, prec);
                // only the zero as mpmath writes it is S.Zero
                expr(crate::numbers::float_new(
                    m,
                    precision,
                    zero && special(&[0; 4]),
                ))
            }
            ("sympy.core.numbers.Rational", "from_coprime_ints") => {
                let [p, q] = args.bind(["p", "q"], 2);
                match (p, q) {
                    (Some(Obj::Int(p)), Some(Obj::Int(q))) if q.is_positive() => {
                        expr(crate::numbers::from_coprime_ints(p, q))
                    }
                    _ => not_ported("Rational.from_coprime_ints of these numbers"),
                }
            }
            _ => return Err(args),
        });
    }
    let Obj::Expr(e) = o else {
        return Err(args);
    };
    Ok(match name {
        "subs" => return subs(e, args),
        "nsimplify" if e.is_a(Tag::Expr) => {
            args.pos.insert(0, o.clone());
            super::function_kw("sympy.simplify.simplify.nsimplify", args)
        }
        "find" => {
            let group = match args.pos.get(1) {
                Some(g) => g.truthy(),
                None => (args.kw.iter()).any(|(k, v)| k == "group" && v.truthy()),
            };
            if !group {
                return Err(args);
            }
            let [q, _] = args.bind(["query", "group"], 1);
            let found = matching::find_group(e, &routes::query(&q.expect("required")));
            dict(
                (found.iter())
                    .map(|(k, n)| (expr(k.clone()), int(*n as i64)))
                    .collect(),
            )
        }
        "replace" => {
            let extra = args.pos.len() > 2 || !args.kw.is_empty();
            if !extra {
                return Err(args);
            }
            let [q, v, map, simultaneous, exact] =
                args.bind(["query", "value", "map", "simultaneous", "exact"], 2);
            let value = routes::replace_value(&v.expect("required"));
            let options = ReplaceOptions {
                simultaneous: flag(simultaneous, true),
                exact: given(exact).map(|e| e.truthy()),
            };
            let query = routes::query(&q.expect("required"));
            let (new, mapping) = matching::replace(e, &query, &value, options);
            if !flag(map, false) {
                return Ok(expr(new));
            }
            let mapping = (mapping.iter())
                .map(|(k, v)| (expr(k.clone()), expr(v.clone())))
                .collect();
            Obj::tuple(vec![expr(new), dict(mapping)])
        }
        "has_free" => {
            // (more than one argument, one of them an iterable)
            if (args.pos.iter()).any(|o| {
                matches!(
                    o,
                    Obj::Set(_) | Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::FrozenSet(_)
                )
            }) {
                type_error("Expecting 1 or more Basic args, not a single iterable");
            }
            return Err(args);
        }
        "has" if args.pos.iter().any(|o| matches!(o, Obj::Str(_))) => {
            // `_sympify(str)` fails, and `has` goes on with the string
            let rest: Vec<Obj> = std::mem::take(&mut args.pos)
                .into_iter()
                .filter(|o| !matches!(o, Obj::Str(_)))
                .collect();
            args.no_more_keywords();
            if rest.is_empty() {
                return Ok(Obj::Bool(false));
            }
            return Ok(super::dispatch::method(o, "has", rest, vec![]));
        }
        "rcall" => {
            args.no_more_keywords();
            expr(rcall(e, &args.pos))
        }
        _ => return Err(args),
    })
}

/// `Basic._recursive_call(expr_to_call, on_args)`.
fn rcall(e: &Expr, on: &[Obj]) -> Expr {
    if e.is_Symbol() {
        return e.clone(); // XXX Calling a Symbol creates an UndefinedFunction
    }
    if e.is_cls(C::Lambda) || e.is_a(Tag::Predicate) {
        return sympify_expr(&super::dispatch::call(
            &expr(e.clone()),
            on.to_vec(),
            vec![],
        ));
    }
    if e.args().is_empty() && !e.info().area {
        return e.clone();
    }
    if e.info().area {
        not_ported(format!("rcall of a {}", e.class_name()));
    }
    let args: Vec<Expr> = e.args().iter().map(|a| rcall(a, on)).collect();
    e.func(args)
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = o else {
        return match (o, name) {
            (Obj::UndefFunction(_), "free_symbols") => Some(Obj::Set(Rc::new(vec![]))),
            (Obj::UndefFunction(_), "is_number") => Some(Obj::Bool(false)),
            _ => None,
        };
    };
    match name {
        "_sorted_args" => {
            if e.args().is_empty() && !e.is_cls(C::Tuple) {
                raise(
                    ErrorKind::AttributeError,
                    "Atoms have no args. It might be necessary to make a check for Atoms in the \
                     calling code.",
                );
            }
            Some(if e.is_Mul() {
                Obj::tuple(exprs(crate::compare::as_ordered_factors(e, None)))
            } else if e.is_Add() || e.is_cls(C::Dict) {
                let mut v = e.args().to_vec();
                crate::compare::sorted_default(&mut v);
                Obj::tuple(exprs(v))
            } else if e.info().area {
                not_ported(format!("_sorted_args of a {}", e.class_name()));
            } else {
                Obj::tuple(exprs(e.args().to_vec()))
            })
        }
        _ => None,
    }
}

/// `mpf_norm(mpf, prec)`.
fn mpf_norm(mpf: &Obj, prec: Option<Obj>) -> rsympy_mpf::Mpf {
    let prec = routes::small(&prec.expect("required"), "a precision");
    let m = mpnum::raw_mpf(mpf);
    if m.man.is_zero() && m.bc != 0 {
        return m; // an infinity or nan
    }
    rsympy_mpf::normalize(m.sign, m.man, m.exp, m.bc, prec, rsympy_mpf::Rnd::Nearest)
}

/// The dict of a `defaultdict`.
fn default_dict(o: &Obj) -> Option<Obj> {
    match o {
        Obj::Inst(i) if i.is("collections.defaultdict") => Some(i.base()),
        _ => None,
    }
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let plain = |o: &Obj| match o {
        Obj::Dict(_) => Some(o.clone()),
        o => default_dict(o),
    };
    match (default_dict(a), default_dict(b)) {
        (None, None) => None,
        _ => Some(super::super::eval::py_eq(&plain(a)?, &plain(b)?)),
    }
}

pub(super) fn order(_op: CmpOp, _a: &Obj, _b: &Obj) -> Option<Obj> {
    None
}

pub(super) fn binop(_op: Kind, _a: &Obj, _b: &Obj) -> Option<Obj> {
    None
}

pub(super) fn iterate(_o: &Obj) -> Option<Vec<Obj>> {
    None
}
