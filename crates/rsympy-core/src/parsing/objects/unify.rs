//! `sympy.unify`: the structural unification of expressions.

use std::rc::Rc;

use super::{dict, items, required};
use crate::error::not_ported;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, basic_class, py_eq, sympify_expr};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::{Obj, PyIter};
use crate::parsing::pyrun::Closure;
use crate::parsing::utilities::kbins;

pub(super) const COMPOUND: &str = "sympy.unify.core.Compound";
pub(super) const VARIABLE: &str = "sympy.unify.core.Variable";
pub(super) const COND_VARIABLE: &str = "sympy.unify.core.CondVariable";

/// The module and name of the function that `rewriterule` returns.
const REWRITE: (&str, &str) = ("sympy.unify.rewrite", "rewriterule.<locals>.rewrite_rl");
/// The same of `mk_matchtype`.
const MATCHTYPE: (&str, &str) = ("sympy.unify.usympy", "mk_matchtype.<locals>.matchtype");

/// What is unified.
#[derive(Clone)]
enum Term {
    /// `Variable(arg)`.
    Var(Obj),
    /// `CondVariable(arg, valid)`.
    Cond(Obj, Obj),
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
            (Term::Cond(a, f), Term::Cond(b, g)) => py_eq(a, b) && py_eq(f, g),
            (Term::Compound(f, a), Term::Compound(g, b)) => py_eq(f, g) && a == b,
            (Term::Args(a), Term::Args(b)) => a == b,
            _ => false,
        }
    }
}

impl Term {
    fn is_variable(&self) -> bool {
        matches!(self, Term::Var(_) | Term::Cond(..))
    }
}

/// `is_associative` and `is_commutative` of `**fns`.
#[derive(Clone)]
enum Rules {
    /// Those of `usympy`.
    Sympy,
    /// Python functions; without one nothing is.
    Given([Option<Obj>; 2]),
}

impl Rules {
    fn ask(&self, which: usize, op: &Obj, args: &Rc<[Term]>) -> bool {
        match (self, which) {
            (Rules::Sympy, 0) => is_associative(op),
            (Rules::Sympy, _) => is_commutative(op, args) == Some(true),
            (Rules::Given(fns), _) => fns[which].as_ref().is_some_and(|f| {
                let x = write(&Term::Compound(op.clone(), args.clone()));
                eval::call(f, vec![x], vec![]).truthy()
            }),
        }
    }

    fn associative(&self, op: &Obj, args: &Rc<[Term]>) -> bool {
        self.ask(0, op, args)
    }

    fn commutative(&self, op: &Obj, args: &Rc<[Term]>) -> bool {
        self.ask(1, op, args)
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
fn unify(x: Term, y: Term, s: Subst, fns: Rules) -> Found {
    if x == y {
        return one(s);
    }
    if x.is_variable() {
        return unify_var(x, y, s, fns);
    }
    if y.is_variable() {
        return unify_var(y, x, s, fns);
    }
    match (x, y) {
        (Term::Compound(f, a), Term::Compound(g, b)) => {
            let ops = match py_eq(&f, &g) {
                true => one(s),
                false => unify(read(&f), read(&g), s, fns.clone()),
            };
            Box::new(ops.flat_map(move |s| unify_nodes((&f, &a), (&g, &b), s, &fns)))
        }
        (Term::Args(a), Term::Args(b)) if a.len() == b.len() => {
            // (two empty ones are equal)
            let (tail_a, tail_b): (Rc<[Term]>, Rc<[Term]>) = (a[1..].into(), b[1..].into());
            let heads = unify(a[0].clone(), b[0].clone(), s, fns.clone());
            Box::new(heads.flat_map(move |head| {
                let (a, b, fns) = (tail_a.clone(), tail_b.clone(), fns.clone());
                lazy(move || unify(Term::Args(a), Term::Args(b), head, fns))
            }))
        }
        _ => none(),
    }
}

/// `op` and `args` of a `Compound`.
type Node<'a> = (&'a Obj, &'a Rc<[Term]>);

/// The same for two `Compound`s once their `op`s are unified.
fn unify_nodes(x: Node, y: Node, s: Subst, fns: &Rules) -> Found {
    if !(fns.associative(x.0, x.1) && fns.associative(y.0, y.1)) {
        return match x.1.len() == y.1.len() {
            true => unify(
                Term::Args(x.1.clone()),
                Term::Args(y.1.clone()),
                s,
                fns.clone(),
            ),
            false => none(),
        };
    }
    let (a, b) = if x.1.len() < y.1.len() {
        (x, y)
    } else {
        (y, x)
    };
    let commutative = fns.commutative(x.0, x.1) && fns.commutative(y.0, y.1);
    let pack = |op: &Obj| {
        let op = op.clone();
        move |parts: Vec<Vec<Term>>| -> Term {
            let unpacked = |mut p: Vec<Term>| match p.len() {
                1 => p.remove(0),
                _ => Term::Compound(op.clone(), p.into()),
            };
            Term::Args(parts.into_iter().map(unpacked).collect())
        }
    };
    let (pack_a, pack_b, fns) = (pack(a.0), pack(b.0), fns.clone());
    let all = all_combinations(a.1.clone(), b.1.clone(), commutative);
    Box::new(
        all.into_iter()
            .flat_map(move |(aa, bb)| unify(pack_a(aa), pack_b(bb), s.clone(), fns.clone())),
    )
}

fn unify_var(var: Term, x: Term, s: Subst, fns: Rules) -> Found {
    if let Some((_, v)) = s.iter().find(|(k, _)| *k == var) {
        let v = v.clone();
        return unify(v, x, s, fns);
    }
    if occur_check(&var, &x) {
        return none();
    }
    if let Term::Cond(_, valid) = &var
        && !eval::call(valid, vec![write(&x)], vec![]).truthy()
    {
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
fn is_commutative(op: &Obj, args: &[Term]) -> Option<bool> {
    match class(op)? {
        C::Add | C::MatAdd | C::Union | C::Intersection | C::FiniteSet => Some(true),
        C::Mul | C::MatMul => Some(args.iter().all(|a| {
            let v = dispatch::attribute(&construct(a), "is_commutative");
            v.truthy()
        })),
        _ => None,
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
        Obj::Inst(i) if i.is(COND_VARIABLE) => Term::Cond(i.get("arg"), i.get("valid")),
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
        Term::Var(v) | Term::Cond(v, _) | Term::Leaf(v) => v.clone(),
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
        Obj::Inst(i) if i.is(COND_VARIABLE) => Term::Cond(i.get("arg"), i.get("valid")),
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
        Term::Cond(v, valid) => {
            let attributes = vec![("arg", v.clone()), ("valid", valid.clone())];
            Obj::Inst(Instance::new(COND_VARIABLE, Obj::None, attributes))
        }
        Term::Compound(op, args) => {
            let args = Obj::tuple(args.iter().map(write).collect());
            let attributes = vec![("op", op.clone()), ("args", args)];
            Obj::Inst(Instance::new(COMPOUND, Obj::None, attributes))
        }
    }
}

/// `usympy.unify(x, y, s, variables)`.
fn matches(
    x: &Obj,
    y: &Obj,
    s: &[(Obj, Obj)],
    variables: &[Obj],
) -> impl Iterator<Item = Match> + use<> {
    let decons = |o: &Obj| deconstruct(o, variables);
    let s = s.iter().map(|(k, v)| (decons(k), decons(v))).collect();
    let found = unify(decons(x), decons(y), s, Rules::Sympy);
    found.map(|d| {
        d.iter()
            .map(|(k, v)| (construct(k), construct(v)))
            .collect::<Match>()
    })
}

/// A dict that `usympy.unify` gives.
type Match = Vec<(Obj, Obj)>;

/// `matchtype(x)` that `mk_matchtype(typ)` made.
fn matchtype(typ: Obj, x: &Obj) -> Obj {
    let builtin = |name: &str, a: &Obj| {
        let f = dispatch::object(name, false);
        dispatch::call(&f, vec![a.clone(), typ.clone()], vec![]).truthy()
    };
    Obj::Bool(
        builtin("builtins.isinstance", x)
            || matches!(x, Obj::Inst(i) if i.is(COMPOUND)
                && builtin("builtins.issubclass", &i.get("op"))),
    )
}

/// `rewrite_rl(expr, assumptions=True)` that `rewriterule` made, or
/// [`matchtype`].
pub(in crate::parsing) fn call_closure(f: &Closure, args: &mut Args) -> Option<Obj> {
    if (f.module.as_str(), f.name.as_str()) == MATCHTYPE {
        let typ = f.captured.borrow()[0].1.clone();
        let [x] = args.bind(["x"], 1).map(required);
        return Some(matchtype(typ, &x));
    }
    if (f.module.as_str(), f.name.as_str()) != REWRITE {
        return None;
    }
    let get = |name: &str| {
        let captured = f.captured.borrow();
        let found = captured.iter().find(|(k, _)| k == name);
        found.expect("it is captured").1.clone()
    };
    let [e, assumptions] = args.bind(["expr", "assumptions"], 1);
    let (e, assumptions) = (required(e), assumptions.unwrap_or(Obj::Bool(true)));
    let [source, target, variables] = ["source", "target", "variables"].map(get);
    let [condition, assume] = ["condition", "assume"].map(get);
    let variables = items(&variables);
    let rewrite = move |m: Match| -> Option<Obj> {
        if condition.truthy() {
            let value = |v: &Obj| m.iter().find(|(k, _)| py_eq(k, v)).map(|x| x.1.clone());
            let values = variables.iter().map(|v| value(v).unwrap_or(v.clone()));
            if !eval::call(&condition, values.collect(), vec![]).truthy() {
                return None;
            }
        }
        let m = m
            .iter()
            .map(|(k, v)| (sympify_expr(k), sympify_expr(v)))
            .collect();
        if assume.truthy() {
            let proposition = crate::basic::xreplace(&sympify_expr(&assume), &m);
            if crate::assumptions::ask(&proposition, &sympify_expr(&assumptions)) != Some(true) {
                return None;
            }
        }
        // (a number of Python has nothing to replace in it)
        if matches!(target, Obj::Int(_) | Obj::Bool(_) | Obj::Float(_)) {
            return Some(target.clone());
        }
        let new = Obj::Expr(crate::strategies::tools::subs(&m)(&sympify_expr(&target)));
        Some(match &new {
            Obj::Expr(e) if e.is_a(Tag::Expr) => construct(&deconstruct(&new, &[])),
            _ => new,
        })
    };
    let variables = items(&get("variables"));
    let found = std::iter::once_with(move || matches(&source, &e, &[], &variables)).flatten();
    let found = found.filter_map(rewrite);
    Some(Obj::Iter(Rc::new(PyIter::new(found))))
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
        "core.CondVariable" => {
            let [arg, valid] = args.bind(["arg", "valid"], 2).map(required);
            let attributes = vec![("arg", arg), ("valid", valid)];
            Obj::Inst(Instance::new(COND_VARIABLE, Obj::None, attributes))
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
            let s = match s {
                Some(Obj::Dict(d)) => d.borrow().clone(),
                _ => Vec::new(),
            };
            let (x, y) = (required(x), required(y));
            let found = std::iter::once_with(move || matches(&x, &y, &s, &v)).flatten();
            Obj::Iter(Rc::new(PyIter::new(found.map(dict))))
        }
        "usympy.is_associative" => {
            let [x] = args.bind(["x"], 1).map(required);
            Obj::Bool(matches!(read(&x), Term::Compound(op, _) if is_associative(&op)))
        }
        "usympy.is_commutative" => {
            let [x] = args.bind(["x"], 1).map(required);
            match read(&x) {
                Term::Compound(op, args) => is_commutative(&op, &args).map_or(Obj::None, Obj::Bool),
                _ => Obj::Bool(false),
            }
        }
        "usympy.sympy_associative" => {
            let [op] = args.bind(["op"], 1).map(required);
            Obj::Bool(is_associative(&op))
        }
        "usympy.sympy_commutative" => {
            let [op] = args.bind(["op"], 1).map(required);
            Obj::Bool(matches!(
                class(&op),
                Some(C::Add | C::MatAdd | C::Union | C::Intersection | C::FiniteSet)
            ))
        }
        "usympy.mk_matchtype" => {
            let [typ] = args.bind(["typ"], 1).map(required);
            let captured = vec![("typ".to_string(), typ)];
            Closure::object(MATCHTYPE.0, MATCHTYPE.1, 0, captured)
        }
        "rewrite.rewriterule" => {
            let names = ["source", "target", "variables", "condition", "assume"];
            let [source, target, variables, condition, assume] = args.bind(names, 2);
            let captured = vec![
                ("assume", assume.unwrap_or(Obj::None)),
                ("condition", condition.unwrap_or(Obj::None)),
                ("source", required(source)),
                ("target", required(target)),
                ("variables", variables.unwrap_or(Obj::tuple(vec![]))),
            ];
            // assumptions=True
            let defaults = (Closure::DEFAULTS, Obj::tuple(vec![Obj::Bool(true)]));
            let captured = captured.into_iter().chain([defaults]);
            let captured = captured.map(|(k, v)| (k.to_string(), v));
            Closure::object(REWRITE.0, REWRITE.1, 0, captured.collect())
        }
        "core.assoc" => {
            let [d, key, val] = args.bind(["d", "key", "val"], 3).map(required);
            assoc(&d, key, val)
        }
        "core.is_args" => {
            let [x] = args.bind(["x"], 1).map(required);
            Obj::Bool(matches!(x, Obj::Tuple(_) | Obj::List(_) | Obj::Set(_)))
        }
        "core.occur_check" => {
            let [var, x] = args.bind(["var", "x"], 2).map(required);
            Obj::Bool(occurs(&var, &x))
        }
        "core.unpack" => {
            let [x] = args.bind(["x"], 1).map(required);
            match &x {
                Obj::Inst(i) if i.is(COMPOUND) => match &items(&i.get("args"))[..] {
                    [a] => a.clone(),
                    _ => x.clone(),
                },
                _ => x,
            }
        }
        "core.unify_var" => {
            let names = ["var", "x", "s", "is_associative", "is_commutative"];
            let [var, x, s, associative, commutative] = args.bind(names, 3);
            let Some(Obj::Dict(s)) = s else {
                not_ported("unify_var with other than a dict");
            };
            let s = s.borrow().iter().map(|(k, v)| (read(k), read(v))).collect();
            let (var, x) = (read(&required(var)), read(&required(x)));
            let found = if var.is_variable() {
                let fns = Rules::Given([associative, commutative]);
                lazy(move || unify_var(var, x, s, fns))
            } else {
                not_ported("unify_var of what is no variable")
            };
            let found = found.map(|d| dict(d.iter().map(|(k, v)| (write(k), write(v))).collect()));
            Obj::Iter(Rc::new(PyIter::new(found)))
        }
        "core.index" => {
            let [it, ind] = args.bind(["it", "ind"], 2).map(required);
            index(&it, &ind)
        }
        "core.partition" => {
            let [it, part] = args.bind(["it", "part"], 2).map(required);
            of_type(&it, items(&part).iter().map(|i| index(&it, i)).collect())
        }
        "core.unify" => {
            let names = ["x", "y", "s", "is_associative", "is_commutative"];
            let [x, y, s, associative, commutative] = args.bind(names, 2);
            let s: Vec<(Obj, Obj)> = match s {
                Some(Obj::Dict(d)) => d.borrow().clone(),
                _ => Vec::new(),
            };
            let term = |o: &Obj| match o {
                Obj::List(_) | Obj::Set(_) => not_ported("unify of a list or a set"),
                o => read(o),
            };
            let (x, y) = (term(&required(x)), term(&required(y)));
            let s = s.iter().map(|(k, v)| (term(k), term(v))).collect();
            let fns = Rules::Given([associative, commutative]);
            let found = lazy(move || unify(x, y, s, fns));
            let found = found.map(|d| dict(d.iter().map(|(k, v)| (write(k), write(v))).collect()));
            Obj::Iter(Rc::new(PyIter::new(found)))
        }
        "core.allcombinations" => {
            let [a, b, ordered] = args.bind(["A", "B", "ordered"], 3).map(required);
            let commutative = match &ordered {
                Obj::Str(s) if &**s == "commutative" => true,
                Obj::Str(s) if &**s == "associative" => false,
                _ => not_ported("allcombinations with this ordered"),
            };
            let (Obj::Tuple(a), Obj::Tuple(b)) = (&a, &b) else {
                not_ported("allcombinations of what is no tuple");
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

/// `type(it)(found)`.
fn of_type(it: &Obj, found: Vec<Obj>) -> Obj {
    match it {
        Obj::Tuple(_) => Obj::tuple(found),
        Obj::List(_) => Obj::list(found),
        o => not_ported(format!("index of a {}", eval::type_name(o))),
    }
}

/// `index(it, ind)`.
fn index(it: &Obj, ind: &Obj) -> Obj {
    let at = |i: &Obj| dispatch::subscript(it, i);
    of_type(it, items(ind).iter().map(at).collect())
}

/// `d = d.copy(); d[key] = val`.
pub(in crate::parsing) fn assoc(d: &Obj, key: Obj, val: Obj) -> Obj {
    let Obj::Dict(d) = d else {
        not_ported("assoc of other than a dict");
    };
    let mut d = d.borrow().clone();
    match d.iter_mut().find(|(k, _)| py_eq(k, &key)) {
        Some(slot) => slot.1 = val,
        None => d.push((key, val)),
    }
    dict(d)
}

/// `occur_check(var, x)`.
fn occurs(var: &Obj, x: &Obj) -> bool {
    py_eq(var, x)
        || match x {
            Obj::Inst(i) if i.is(COMPOUND) => occurs(var, &i.get("args")),
            Obj::Tuple(_) | Obj::List(_) | Obj::Set(_) => items(x).iter().any(|a| occurs(var, a)),
            _ => false,
        }
}

/// `str(i)`, which is `repr` for SymPy's printers too.
pub(super) fn py_str(i: &Instance) -> Option<String> {
    let text = |o: &Obj| {
        let str = dispatch::object("builtins.str", true);
        let t = dispatch::call(&str, vec![o.clone()], vec![]);
        match t {
            Obj::Str(s) => s.to_string(),
            _ => unreachable!("str() gives a string"),
        }
    };
    match i.path() {
        COMPOUND => {
            let args: Vec<String> = items(&i.get("args")).iter().map(text).collect();
            Some(format!("{}[{}]", text(&i.get("op")), args.join(", ")))
        }
        VARIABLE | COND_VARIABLE => Some(format!("{}({})", i.class_name(), text(&i.get("arg")))),
        _ => None,
    }
}

/// `a == b` for two objects of the same class.
pub(super) fn eq(a: &Instance, b: &Instance) -> Option<bool> {
    let same = |name| py_eq(&a.get(name), &b.get(name));
    match a.path() {
        COMPOUND => Some(same("op") && same("args")),
        VARIABLE => Some(same("arg")),
        COND_VARIABLE => Some(same("arg") && same("valid")),
        _ => None,
    }
}

/// Is this an object of `sympy.unify.core`?
pub(super) fn ours(i: &Instance) -> bool {
    matches!(i.path(), COMPOUND | VARIABLE | COND_VARIABLE)
}
