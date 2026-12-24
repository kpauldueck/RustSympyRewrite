//! `sympy.unify`: the structural unification of expressions.

use std::rc::Rc;

use super::{dict, items, required};
use crate::generated::{ClassId as C, Tag};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, basic_class, py_eq};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::{Obj, PyIter};
use crate::parsing::utilities::kbins;

pub(super) const COMPOUND: &str = "sympy.unify.core.Compound";
pub(super) const VARIABLE: &str = "sympy.unify.core.Variable";

/// What is unified.
#[derive(Clone)]
enum Term {
    /// `Variable(arg)`.
    Var(Obj),
    /// `Compound(op, args)`.
    Compound(Obj, Rc<[Term]>),
    /// Any other object.
    Leaf(Obj),
    /// A tuple of terms.
    Args(Rc<[Term]>),
}

impl PartialEq for Term {
    fn eq(&self, other: &Term) -> bool {
        match (self, other) {
            (Term::Var(a), Term::Var(b)) | (Term::Leaf(a), Term::Leaf(b)) => py_eq(a, b),
            (Term::Compound(f, a), Term::Compound(g, b)) => py_eq(f, g) && a == b,
            (Term::Args(a), Term::Args(b)) => a == b,
            _ => false,
        }
    }
}

/// `s`: a dict of terms.
type Subst = Vec<(Term, Term)>;
type Found = Box<dyn Iterator<Item = Subst>>;

fn none() -> Found {
    Box::new(std::iter::empty())
}

fn one(s: Subst) -> Found {
    Box::new(std::iter::once(s))
}

/// An iterator made when its first item is asked for.
fn lazy(f: impl FnOnce() -> Found + 'static) -> Found {
    Box::new(std::iter::once_with(f).flatten())
}

/// `core.unify(x, y, s, is_associative=..., is_commutative=...)`.
fn unify(x: Term, y: Term, s: Subst) -> Found {
    if x == y {
        return one(s);
    }
    match (x, y) {
        (v @ Term::Var(_), t) | (t, v @ Term::Var(_)) => unify_var(v, t, s),
        (Term::Compound(f, a), Term::Compound(g, b)) => {
            // (two different classes do not unify)
            if !py_eq(&f, &g) {
                return none();
            }
            if !is_associative(&f) {
                return match a.len() == b.len() {
                    true => unify(Term::Args(a), Term::Args(b), s),
                    false => none(),
                };
            }
            let commutative = is_commutative(&f, &a) && is_commutative(&f, &b);
            let (a, b) = if a.len() < b.len() { (a, b) } else { (b, a) };
            let pack = move |parts: Vec<Vec<Term>>| -> Term {
                Term::Args(
                    parts
                        .into_iter()
                        .map(|mut p| match p.len() {
                            1 => p.remove(0),
                            _ => Term::Compound(f.clone(), p.into()),
                        })
                        .collect(),
                )
            };
            Box::new(
                all_combinations(a, b, commutative)
                    .into_iter()
                    .flat_map(move |(aa, bb)| unify(pack(aa), pack(bb), s.clone())),
            )
        }
        (Term::Args(a), Term::Args(b)) if a.len() == b.len() => {
            // (two empty ones are equal)
            let (tail_a, tail_b): (Rc<[Term]>, Rc<[Term]>) = (a[1..].into(), b[1..].into());
            Box::new(unify(a[0].clone(), b[0].clone(), s).flat_map(move |head| {
                let (a, b) = (tail_a.clone(), tail_b.clone());
                lazy(move || unify(Term::Args(a), Term::Args(b), head))
            }))
        }
        _ => none(),
    }
}

fn unify_var(var: Term, x: Term, s: Subst) -> Found {
    if let Some((_, v)) = s.iter().find(|(k, _)| *k == var) {
        let v = v.clone();
        return unify(v, x, s);
    }
    if occur_check(&var, &x) {
        return none();
    }
    let mut s = s;
    s.push((var, x));
    one(s)
}

/// Whether `var` is in `x`.
fn occur_check(var: &Term, x: &Term) -> bool {
    var == x
        || match x {
            Term::Compound(_, args) | Term::Args(args) => args.iter().any(|a| occur_check(var, a)),
            _ => false,
        }
}

type Split = Vec<Vec<Term>>;

/// `allcombinations(A, B, 'commutative' or 'associative')`.
fn all_combinations(a: Rc<[Term]>, b: Rc<[Term]>, commutative: bool) -> Vec<(Split, Split)> {
    let (small, big) = if a.len() < b.len() {
        (a.len(), b.len())
    } else {
        (b.len(), a.len())
    };
    // (`bg == B`: B is the larger one, or both are the same)
    let b_is_big = a.len() < b.len() || a == b;
    let ones = |v: &[Term]| -> Split { v.iter().map(|t| vec![t.clone()]).collect() };
    let partition = |v: &[Term], part: &[Vec<usize>]| -> Split {
        part.iter()
            .map(|ind| ind.iter().map(|i| v[*i].clone()).collect())
            .collect()
    };
    kbins_of(big, small, commutative)
        .iter()
        .map(|part| match b_is_big {
            true => (ones(&a), partition(&b, part)),
            false => (partition(&a, part), ones(&b)),
        })
        .collect()
}

/// `kbins(list(range(n)), k, ordered=11 or None)`.
fn kbins_of(n: usize, k: usize, commutative: bool) -> Vec<Vec<Vec<usize>>> {
    let range = Obj::list((0..n).map(|i| super::int(i as i64)).collect());
    let numbers = |o: &Obj| items(o).iter().map(|i| super::small(i) as usize).collect();
    kbins(&range, k as i64, commutative.then_some(11))
        .iter()
        .map(|part| items(part).iter().map(numbers).collect())
        .collect()
}

// ---------------------------------------------------------------------------
// usympy

/// `sympy_associative(op)`. (Of a class that is no class of the core none
/// of the operators is a base.)
fn is_associative(op: &Obj) -> bool {
    class(op).is_some_and(|c| {
        is_subclass(c, Tag::AssocOp) || matches!(c, C::Union | C::Intersection | C::FiniteSet)
    })
}

/// `is_commutative(Compound(op, args))`.
fn is_commutative(op: &Obj, args: &[Term]) -> bool {
    match class(op) {
        Some(C::Add | C::Union | C::Intersection | C::FiniteSet) => true,
        Some(C::Mul) => args.iter().all(|a| {
            let v = dispatch::attribute(&construct(a), "is_commutative");
            v.truthy()
        }),
        _ => false,
    }
}

fn class(op: &Obj) -> Option<C> {
    match op {
        Obj::Entry(e) => basic_class(e),
        _ => None,
    }
}

fn is_subclass(c: C, tag: Tag) -> bool {
    crate::generated::CLASSES[c as usize].tags >> tag as u8 & 1 == 1
}

/// `deconstruct(s, variables)`.
fn deconstruct(s: &Obj, variables: &[Obj]) -> Term {
    if variables.iter().any(|v| py_eq(s, v)) {
        return Term::Var(s.clone());
    }
    match s {
        Obj::Inst(i) if i.is(VARIABLE) => Term::Var(i.get("arg")),
        Obj::Expr(e) if !e.is_Atom() => Term::Compound(
            dispatch::attribute(s, "func"),
            e.args()
                .iter()
                .map(|a| deconstruct(&Obj::Expr(a.clone()), variables))
                .collect(),
        ),
        s => read(s),
    }
}

/// `construct(t)`.
fn construct(t: &Term) -> Obj {
    match t {
        Term::Var(v) | Term::Leaf(v) => v.clone(),
        Term::Args(v) => Obj::tuple(v.iter().map(write).collect()),
        Term::Compound(op, args) => {
            let args = args.iter().map(construct).collect();
            let unevaluated = class(op).is_some_and(|c| {
                is_subclass(c, Tag::AssocOp) || matches!(c, C::Pow | C::FiniteSet)
            });
            let kw = match unevaluated {
                true => vec![("evaluate".to_string(), Obj::Bool(false))],
                false => vec![],
            };
            dispatch::call(op, args, kw)
        }
    }
}

/// The term an object is.
fn read(o: &Obj) -> Term {
    match o {
        Obj::Inst(i) if i.is(VARIABLE) => Term::Var(i.get("arg")),
        Obj::Inst(i) if i.is(COMPOUND) => Term::Compound(
            i.get("op"),
            items(&i.get("args")).iter().map(read).collect(),
        ),
        Obj::Tuple(v) => Term::Args(v.iter().map(read).collect()),
        o => Term::Leaf(o.clone()),
    }
}

/// The object a term is.
fn write(t: &Term) -> Obj {
    match t {
        Term::Leaf(o) => o.clone(),
        Term::Args(v) => Obj::tuple(v.iter().map(write).collect()),
        Term::Var(v) => Obj::Inst(Instance::new(VARIABLE, Obj::None, vec![("arg", v.clone())])),
        Term::Compound(op, args) => {
            let args = Obj::tuple(args.iter().map(write).collect());
            let attributes = vec![("op", op.clone()), ("args", args)];
            Obj::Inst(Instance::new(COMPOUND, Obj::None, attributes))
        }
    }
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.unify.") else {
        return Err(args);
    };
    let variables = |o: Option<Obj>| o.map_or_else(Vec::new, |o| items(&o));
    Ok(match name {
        "core.Compound" => {
            let [op, a] = args.bind(["op", "args"], 2).map(required);
            Obj::Inst(Instance::new(
                COMPOUND,
                Obj::None,
                vec![("op", op), ("args", a)],
            ))
        }
        "core.Variable" => {
            let [arg] = args.bind(["arg"], 1).map(required);
            Obj::Inst(Instance::new(VARIABLE, Obj::None, vec![("arg", arg)]))
        }
        "usympy.deconstruct" => {
            let [s, v] = args.bind(["s", "variables"], 1);
            write(&deconstruct(&required(s), &variables(v)))
        }
        "usympy.construct" => {
            let [t] = args.bind(["t"], 1).map(required);
            construct(&read(&t))
        }
        "usympy.rebuild" => {
            let [s] = args.bind(["s"], 1).map(required);
            construct(&deconstruct(&s, &[]))
        }
        "usympy.unify" => {
            let [x, y, s, v] = args.bind(["x", "y", "s", "variables"], 2);
            let v = variables(v);
            let decons = move |o: &Obj| deconstruct(o, &v);
            let s = match s {
                Some(Obj::Dict(d)) => {
                    let d = d.borrow();
                    d.iter().map(|(k, v)| (decons(k), decons(v))).collect()
                }
                _ => Vec::new(),
            };
            let (x, y) = (required(x), required(y));
            let found = lazy(move || unify(decons(&x), decons(&y), s));
            Obj::Iter(Rc::new(PyIter::new(found.map(|d| {
                dict(
                    d.iter()
                        .map(|(k, v)| (construct(k), construct(v)))
                        .collect(),
                )
            }))))
        }
        "core.allcombinations" => {
            let [a, b, ordered] = args.bind(["A", "B", "ordered"], 3).map(required);
            let commutative = match &ordered {
                Obj::Str(s) if &**s == "commutative" => true,
                Obj::Str(s) if &**s == "associative" => false,
                _ => crate::error::not_ported("allcombinations with this ordered"),
            };
            let (Obj::Tuple(a), Obj::Tuple(b)) = (&a, &b) else {
                crate::error::not_ported("allcombinations of what is no tuple");
            };
            let terms = |v: &[Obj]| -> Rc<[Term]> { v.iter().map(read).collect() };
            let tuples = |v: Split| {
                Obj::tuple(
                    v.iter()
                        .map(|p| Obj::tuple(p.iter().map(write).collect()))
                        .collect(),
                )
            };
            let all = all_combinations(terms(a), terms(b), commutative);
            Obj::Iter(Rc::new(PyIter::new(
                all.into_iter()
                    .map(move |(a, b)| Obj::tuple(vec![tuples(a), tuples(b)])),
            )))
        }
        _ => return Err(args),
    })
}

/// `a == b` for two objects of the same class.
pub(super) fn eq(a: &Instance, b: &Instance) -> Option<bool> {
    let same = |name| py_eq(&a.get(name), &b.get(name));
    match a.path().as_str() {
        COMPOUND => Some(same("op") && same("args")),
        VARIABLE => Some(same("arg")),
        _ => None,
    }
}

/// Is this an object of `sympy.unify.core`?
pub(super) fn ours(i: &Instance) -> bool {
    matches!(i.path().as_str(), COMPOUND | VARIABLE)
}
