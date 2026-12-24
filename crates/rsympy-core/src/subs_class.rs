//! `Basic.subs` when `old` or `new` is a function class rather than an
//! expression: `f(x).subs(f, g)`, `sin(x).subs(sin, cos)`,
//! `exp(x).subs(exp, y)`, `(x**2).subs(x, f)`.
//!
//! Ported from `Basic.subs`/`_subs` (`sympy/core/basic.py`),
//! `Application._eval_subs` (`function.py`) and the branches of
//! `Pow._eval_subs` and `exp._eval_subs` that a class can reach. A class
//! never equals an expression, `is_Add`, `is_Mul`, `is_Pow` are false for it
//! and it is not an instance of anything the other `_eval_subs` methods
//! test for, so every other method leaves the node to its args.

use crate::basic::{self, SubsArgs, fallback_with, is_illegal, is_same, subs_hint};
use crate::compare::{SortKey, default_sort_key, key_eq, key_lt, nodes, py_sort_by};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::FunctionClass;
use crate::generated::{ClassId as C, Method};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

/// An `old` or `new` of `subs`, or its result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SubsItem {
    /// A SymPy object.
    Expr(Expr),
    /// A function class: `sin`, `Function('f')`.
    Class(FunctionClass),
}

impl From<Expr> for SubsItem {
    fn from(e: Expr) -> SubsItem {
        SubsItem::Expr(e)
    }
}

impl From<FunctionClass> for SubsItem {
    fn from(c: FunctionClass) -> SubsItem {
        SubsItem::Class(c)
    }
}

/// `_aresame(a, b)`.
fn same(a: &SubsItem, b: &SubsItem) -> bool {
    match (a, b) {
        (SubsItem::Expr(a), SubsItem::Expr(b)) => is_same(a, b),
        (SubsItem::Class(a), SubsItem::Class(b)) => a == b,
        _ => false,
    }
}

/// `-_nodes(x)`, `default_sort_key(x)`.
fn unordered_key(x: &SubsItem) -> (f64, SortKey) {
    match x {
        SubsItem::Expr(e) => (-nodes(e), default_sort_key(e, None)),
        SubsItem::Class(c) => {
            // neither a Basic nor iterable: `(0, 0, type(item).__name__),
            // (1, (str(item),)), S.One.sort_key(), S.One`
            let meta = match c {
                FunctionClass::Defined(_) | FunctionClass::Python(_) => "FunctionClass",
                FunctionClass::Undefined(_) => "UndefinedFunction",
            };
            let t = SortKey::tuple;
            let key = t(vec![
                t(vec![
                    SortKey::Int(0),
                    SortKey::Int(0),
                    SortKey::Str(meta.to_string()),
                ]),
                t(vec![
                    SortKey::Int(1),
                    t(vec![SortKey::Str(c.head().name().to_string())]),
                ]),
                default_sort_key(&s::one(), None),
                SortKey::Num(s::one()),
            ]);
            (-1.0, key)
        }
    }
}

/// `expr.subs(pairs, simultaneous=simultaneous)` where the `(old, new)`
/// pairs may hold function classes; `unordered` when they came from a dict
/// or a set. The result is a class when a class replaced the whole
/// expression (`x.subs(x, f)`).
pub fn subs(
    expr: &Expr,
    pairs: Vec<(SubsItem, SubsItem)>,
    unordered: bool,
    simultaneous: bool,
) -> SubsItem {
    let exprs: Option<Vec<(Expr, Expr)>> = pairs
        .iter()
        .map(|p| match p {
            (SubsItem::Expr(o), SubsItem::Expr(n)) => Some((o.clone(), n.clone())),
            _ => None,
        })
        .collect();
    if let Some(v) = exprs {
        let args = if unordered {
            SubsArgs::Unordered(v)
        } else {
            SubsArgs::Sequence(v)
        };
        return SubsItem::Expr(basic::subs(expr, args, simultaneous));
    }

    // skip if there is no change
    let mut sequence: Vec<(SubsItem, SubsItem)> =
        pairs.into_iter().filter(|(a, b)| !same(a, b)).collect();

    if unordered {
        // sequence_dict = dict(sequence)
        let mut d: Vec<(SubsItem, SubsItem)> = Vec::new();
        for (k, v) in sequence {
            match d.iter_mut().find(|(k2, _)| *k2 == k) {
                Some(slot) => slot.1 = v,
                None => d.push((k, v)),
            }
        }
        let mut keyed: Vec<_> = d.into_iter().map(|p| (unordered_key(&p.0), p)).collect();
        py_sort_by(&mut keyed, |a, b| {
            let ((na, ka), (nb, kb)) = (&a.0, &b.0);
            na < nb || (na == nb && !key_eq(ka, kb) && key_lt(ka, kb))
        });
        sequence = keyed.into_iter().map(|(_, p)| p).collect();
        // do infinities first
        if !simultaneous {
            let redo: Vec<usize> = (0..sequence.len())
                .filter(|&i| matches!(&sequence[i].1, SubsItem::Expr(e) if is_illegal(e)))
                .collect();
            for i in redo.into_iter().rev() {
                let item = sequence.remove(i);
                sequence.insert(0, item);
            }
        }
    }

    let mut rv = expr.clone();
    if simultaneous {
        let mut reps: PyDict<Expr, Expr> = PyDict::new();
        let m = crate::symbol::dummy(Some("subs_m"), &[]);
        for (old, new) in &sequence {
            let SubsItem::Expr(new) = new else {
                // `new.is_commutative` is the class's property object
                raise(
                    ErrorKind::ValueError,
                    "Dummy commutativity must be True or False.",
                )
            };
            let com = new.is_commutative().unwrap_or(true);
            let d = crate::symbol::dummy(Some("subs_d"), &[(crate::Fact::Commutative, com)]);
            rv = subs_old(&rv, old, &ops::mul(&d, &m), true);
            reps.insert(d, new.clone());
        }
        reps.insert(m, s::one()); // get rid of m
        return SubsItem::Expr(basic::xreplace(&rv, &reps));
    }
    for (old, new) in &sequence {
        match (old, new) {
            (_, SubsItem::Expr(new)) => rv = subs_old(&rv, old, new, false),
            (SubsItem::Class(o), new) => rv = class_subs(&rv, o, new, false),
            (SubsItem::Expr(o), SubsItem::Class(n)) => match new_class_subs(&rv, o, n) {
                SubsItem::Expr(e) => rv = e,
                // if not isinstance(rv, Basic): break
                class => return class,
            },
        }
    }
    SubsItem::Expr(rv)
}

/// `e._subs(old, new, hack2=hack2)` for an expression `new`.
fn subs_old(e: &Expr, old: &SubsItem, new: &Expr, hack2: bool) -> Expr {
    match old {
        SubsItem::Expr(old) => subs_hint(e, old, new, hack2),
        SubsItem::Class(old) => class_subs(e, old, &SubsItem::Expr(new.clone()), hack2),
    }
}

/// `new(*args)` when `new.is_Function and callable(new)`: a function class
/// or a Lambda.
fn callable(new: &SubsItem) -> bool {
    match new {
        SubsItem::Class(_) => true,
        SubsItem::Expr(e) => matches!(e.cls(), C::Lambda | C::IdentityFunction),
    }
}

fn call(new: &SubsItem, args: Vec<Expr>) -> Expr {
    match new {
        SubsItem::Class(c) => c.call(args),
        SubsItem::Expr(e) => crate::functions::lambda::call(e, &args),
    }
}

/// `len(args) in new.nargs`, for a callable `new`.
fn accepts(new: &SubsItem, n: usize) -> bool {
    match new {
        SubsItem::Class(c) => c.head().nargs(),
        SubsItem::Expr(e) => crate::functions::lambda::nargs(e),
    }
    .contains(n as i64)
}

/// `e._subs(old, new, hack2=hack2)` for a function class `old`.
fn class_subs(e: &Expr, old: &FunctionClass, new: &SubsItem, hack2: bool) -> Expr {
    // _aresame(self, old) is false
    match class_eval_subs(e, old, new) {
        Some(rv) => rv,
        None => fallback_with(e, &|a| class_subs(a, old, new, hack2), hack2),
    }
}

/// `e._eval_subs(old, new)` for a function class `old`.
fn class_eval_subs(e: &Expr, old: &FunctionClass, new: &SubsItem) -> Option<Expr> {
    // (an _eval_subs calls `_subs(old, new)` without the hints)
    let sub = |a: &Expr| class_subs(a, old, new, false);
    let old_is_exp = *old == FunctionClass::Defined(C::Exp);
    match e.method_owner(Method::EvalSubs) {
        // `old == -self` is false: a Number stays as it is
        "Number" => Some(e.clone()),
        // `self == old`; `old.is_Pow`; `not old.is_Add`; `not old.is_Mul`;
        // `isinstance(old, Xor)`
        "Basic" | "Infinity" | "NegativeInfinity" | "Symbol" | "Add" | "Mul" | "Xor" => None,
        "Pow" => {
            let (base, exp) = (e.arg(0), e.arg(1));
            if exp.is_cls(C::AccumulationBounds) {
                let (b, x) = (sub(base), sub(exp));
                if x.is_cls(C::AccumulationBounds) {
                    return Some(crate::accumbounds::rpow(&x, &b));
                }
                return Some(crate::power::pow(&b, &x));
            }
            // old == exp and self.base == S.Exp1
            if old_is_exp && base.is_cls(C::Exp1) {
                return Some(replace_exp(new, sub(exp)));
            }
            None
        }
        "Piecewise" => Some(crate::functions::piecewise::piecewise_subs(e, &sub)),
        "And" | "Or" => Some(crate::logic::subs::and_or(e, &sub, None)),
        "exp" => {
            // if old is exp and not new.is_Function
            if old_is_exp && !is_function(new) {
                return Some(replace_exp(new, sub(e.arg(0))));
            }
            application_eval_subs(e, old, new)
        }
        "Application" => application_eval_subs(e, old, new),
        "Derivative" => {
            let with_class = || -> Expr { not_ported("Subs with a function class among its args") };
            let introduced = |syms: &PyDict<Expr, Expr>| match new {
                SubsItem::Expr(new) => basic::xreplace(new, syms).free_symbols(),
                SubsItem::Class(_) => vec![],
            };
            Some(crate::derivative::subs_args(
                e,
                false,
                &sub,
                &introduced,
                &with_class,
            ))
        }
        "Subs" => {
            let (vars, pt) = (e.arg(1).args(), e.arg(2).args());
            if vars.iter().any(|v| sub(v) != *v) {
                not_ported("Subs with a function class among its args");
            }
            Some(crate::subs_node::subs_seq(
                &sub(e.arg(0)),
                vars.to_vec(),
                pt.iter().map(sub).collect(),
            ))
        }
        "ExprWithLimits" => {
            let change = crate::concrete::Change {
                undefined: matches!(old, FunctionClass::Undefined(_)),
                old: None,
                new: match new {
                    SubsItem::Expr(new) => Some(new),
                    SubsItem::Class(_) => None,
                },
                sub: &sub,
                // (func.subs(old, new) differs from _subs only in skipping
                // a substitution that changes nothing)
                subs: &sub,
            };
            Some(crate::concrete::eval_subs_with(e, &change))
        }
        "Order" => None,
        o => not_ported(format!("{o}._eval_subs with a function class")),
    }
}

/// `new.is_Function`.
fn is_function(new: &SubsItem) -> bool {
    match new {
        SubsItem::Class(_) => true,
        SubsItem::Expr(e) => e.is_Function(),
    }
}

/// What replaces `exp(arg)` when `old` is the class `exp`: `new(arg)` for a
/// callable, else `new**arg`.
fn replace_exp(new: &SubsItem, arg: Expr) -> Expr {
    match new {
        SubsItem::Expr(e) if !callable(new) => ops::pow(e, &arg),
        _ => call(new, vec![arg]),
    }
}

/// `Application._eval_subs(old, new)`.
fn application_eval_subs(e: &Expr, old: &FunctionClass, new: &SubsItem) -> Option<Expr> {
    if callable(new) && FunctionClass::of(e).as_ref() == Some(old) && accepts(new, e.args().len()) {
        let args = e
            .args()
            .iter()
            .map(|i| class_subs(i, old, new, false))
            .collect();
        return Some(call(new, args));
    }
    None
}

/// `e._subs(old, new)` for an expression `old` and a function class `new`.
/// A power of `old` becomes a call, `new(exponent)`; anywhere else the
/// class lands among the args of a node, which the class of that node
/// rejects.
fn new_class_subs(e: &Expr, old: &Expr, new: &FunctionClass) -> SubsItem {
    if is_same(e, old) {
        return SubsItem::Class(new.clone());
    }
    let neg_class = || -> ! {
        raise(
            ErrorKind::TypeError,
            "bad operand type for unary -: a function class",
        )
    };
    if e.is_cls(C::And) || e.is_cls(C::Or) {
        boolean_class_subs(e, old, new);
    }
    // exp._eval_subs: `old is S.Exp1 and new.is_Function` makes `old` the class
    if e.is_cls(C::Exp) && old.is_cls(C::Exp1) {
        let old = FunctionClass::Defined(C::Exp);
        return SubsItem::Expr(class_subs(e, &old, &SubsItem::Class(new.clone()), false));
    }
    match e.method_owner(Method::EvalSubs) {
        "Number" => {
            // if old == -self: return -new
            if *old == ops::neg(e) {
                neg_class();
            }
            return SubsItem::Expr(e.clone());
        }
        "Pow" if e.arg(0) == old => {
            // new(self.exp._subs(old, new))
            let SubsItem::Expr(arg) = new_class_subs(e.arg(1), old, new) else {
                class_as_arg(e, new, true)
            };
            return SubsItem::Expr(new.call(vec![arg]));
        }
        "exp" if old.is_cls(C::Exp1) => {
            // old = exp, for Function._eval_subs
            let exp = FunctionClass::of(e).expect("exp");
            let new = SubsItem::Class(new.clone());
            if let Some(rv) = application_eval_subs(e, &exp, &new) {
                return SubsItem::Expr(rv);
            }
        }
        "And" | "Or" => {
            return SubsItem::Expr(crate::logic::subs::and_or_class(
                e,
                old,
                &|i| match new_class_subs(i, old, new) {
                    SubsItem::Expr(i) => Some(i),
                    SubsItem::Class(_) => None,
                },
            ));
        }
        "Basic" | "Application" | "Infinity" | "NegativeInfinity" => {}
        _ => {
            // The other methods put `new` in an expression, if they use it
            // at all: a stand-in shows whether they do.
            let d = crate::symbol::dummy(Some("subs_new"), &[]);
            if let Some(rv) = basic::eval_subs(e, old, &d) {
                if rv.has(&d) {
                    not_ported(format!(
                        "{}._eval_subs with a function class for `new`",
                        e.class_name()
                    ));
                }
                return SubsItem::Expr(rv);
            }
        }
    }
    // fallback
    let mut args = Vec::with_capacity(e.args().len());
    let mut class_arg = false;
    let mut hit = false;
    for (i, a) in e.args().iter().enumerate() {
        if e.is_cls(C::Lambda) && i == 0 && a.has(old) {
            // A Tuple takes the class as an item.
            class_arg = true;
            continue;
        }
        match new_class_subs(a, old, new) {
            SubsItem::Expr(x) => {
                hit |= !is_same(&x, a);
                args.push(x);
            }
            SubsItem::Class(_) => class_arg = true,
        }
    }
    if class_arg {
        class_as_arg(e, new, false);
    }
    SubsItem::Expr(if hit { e.func(args) } else { e.clone() })
}

/// The loop of `And._eval_subs` and `Or._eval_subs` over the args, for what
/// it raises when the class `new` gets into one: a `TypeError` once the
/// other args are done, anything else at once. `self.func(*args)` rejects
/// the class itself.
fn boolean_class_subs(e: &Expr, old: &Expr, new: &FunctionClass) {
    let absorbing = if e.is_cls(C::And) {
        C::BooleanFalse
    } else {
        C::BooleanTrue
    };
    let mut bad = None;
    let mut class_arg = false;
    for a in e.args() {
        match crate::error::catch(|| new_class_subs(a, old, new)) {
            Ok(SubsItem::Expr(x)) if x.is_cls(absorbing) => return,
            Ok(SubsItem::Expr(_)) => {}
            Ok(SubsItem::Class(_)) => class_arg = true,
            Err(err) if err.kind == ErrorKind::TypeError => {
                bad.get_or_insert(err);
            }
            Err(err) => crate::error::reraise(err),
        }
    }
    if let Some(err) = bad {
        crate::error::reraise(err);
    }
    if class_arg {
        raise(ErrorKind::SympifyError, "SympifyError: a function class");
    }
}

/// `self.func(*args)` with the function class `new` among the args; or
/// `new(new)`, when an exponent came out as the class itself (`called`).
fn class_as_arg(e: &Expr, new: &FunctionClass, called: bool) -> ! {
    if !called && (e.is_Add() || e.is_Mul() || e.is_Pow() || e.is_Relational()) {
        raise(ErrorKind::SympifyError, "SympifyError: a function class");
    }
    if e.is_cls(C::Lambda) {
        // BadSignatureError
        raise(
            ErrorKind::TypeError,
            "signature should be only tuples and symbols",
        );
    }
    if matches!(new, FunctionClass::Undefined(_)) && (called || e.is_cls(C::AppliedUndef)) {
        raise(
            ErrorKind::TypeError,
            "Invalid argument: expecting an expression, not a function class",
        );
    }
    // (each defined function does something else with a class: `Mod(f, 2)`
    // is 0, and `f(sin)` keeps the class as its argument)
    not_ported(format!("{} of a function class", e.class_name()))
}
