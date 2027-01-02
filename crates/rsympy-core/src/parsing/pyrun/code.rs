//! Code that runs again and again, made ready to run.
//!
//! The evaluator walks the nodes of [`super::ast`], which name their fields
//! and may change. What runs a second time (the body of a loop, a function,
//! the element of a comprehension) is turned into the trees here first, with
//! every constant made, every operator known, and beside each name where its
//! value was the last time. They call the same operators, attributes and
//! functions as the evaluator, and leave to it ([`X::Tree`], [`S::Tree`])
//! whatever they have no form for, so both give the same answers.

use std::cell::{Cell, OnceCell, RefCell};
use std::rc::Rc;

use rsympy_num::{HashSet, Int};

use super::classes::{self, Seen};
use super::{Code, Flow, Frame, Function, Scope, ScopeKind, augment, items, methods, run, steps};
use crate::parsing::ast::{self, Kind, N, V};
use crate::parsing::domainmatrix;
use crate::parsing::eval::{self, Args, Evaluator, Given};
use crate::parsing::namespace::{self, NsEntry};
use crate::parsing::objects;
use crate::parsing::pyobj::{Obj, PyIter};
use crate::plotting::numeric;

/// The one copy of a name that the variables and the code share, so that
/// they are compared by address.
pub(in crate::parsing) fn id(name: &str) -> &'static str {
    thread_local! {
        static NAMES: RefCell<HashSet<&'static str>> = RefCell::default();
    }
    NAMES.with_borrow_mut(|names| match names.get(name) {
        Some(n) => *n,
        None => {
            let n = crate::py::intern(name);
            names.insert(n);
            n
        }
    })
}

/// When code is made ready. It must do the same either way, which
/// `tests/python_code.rs` checks.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Ready {
    Never,
    /// A loop at once, anything else as it runs for the second time.
    Again,
    Always,
}

thread_local! {
    static READY: Cell<Ready> = const { Cell::new(Ready::Again) };
}

/// From now on, code of this thread is made ready then. (For tests.)
pub fn make_ready(when: Ready) {
    READY.set(when);
}

/// Whether what ran before if `again` says so is made ready now.
fn is_time(at_once: bool, again: &Cell<bool>) -> bool {
    match READY.get() {
        Ready::Never => false,
        Ready::Again => at_once || again.replace(true),
        Ready::Always => true,
    }
}

/// What the interpreter made of a node.
#[derive(Default)]
pub(in crate::parsing) struct Slot {
    /// Whether it ran before.
    again: Cell<bool>,
    made: OnceCell<Option<Box<Made>>>,
}

impl std::fmt::Debug for Slot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("..")
    }
}

enum Made {
    X(X),
    S(S),
    T(T),
}

impl Slot {
    fn get(&self, at_once: bool, make: impl FnOnce() -> Option<Made>) -> Option<&Made> {
        if let Some(made) = self.made.get() {
            return made.as_deref();
        }
        if !is_time(at_once, &self.again) {
            return None;
        }
        self.made.get_or_init(|| make().map(Box::new)).as_deref()
    }

    /// The expression `n`, whose slot this is, unless it runs for the first
    /// time or has no form here.
    pub(super) fn expression(&self, n: &N, at_once: bool) -> Option<&X> {
        let make = || match X::of(n) {
            X::Tree(_) => None,
            x => Some(Made::X(x)),
        };
        match self.get(at_once, make) {
            Some(Made::X(x)) => Some(x),
            _ => None,
        }
    }

    /// The same for a statement.
    pub(super) fn statement(&self, n: &N, is_loop: bool) -> Option<&S> {
        let make = || match S::of(n) {
            S::Tree(_) => None,
            s => Some(Made::S(s)),
        };
        // (most loops go around more than once)
        match self.get(is_loop, make) {
            Some(Made::S(s)) => Some(s),
            _ => None,
        }
    }

    /// The same for what a value is assigned to.
    pub(super) fn target(&self, n: &N) -> Option<&T> {
        let make = || match T::of(n) {
            T::Tree(_) => None,
            t => Some(Made::T(t)),
        };
        match self.get(false, make) {
            Some(Made::T(t)) => Some(t),
            _ => None,
        }
    }
}

/// A name in code.
pub(super) struct Var {
    id: &'static str,
    /// Its place among the variables of the running code when it was last
    /// there.
    own: Cell<u32>,
    /// The same for an outer scope.
    outer: Cell<u32>,
    /// How many scopes further out that was, if only functions and
    /// comprehensions lie between: which names those have never changes.
    out: Cell<u32>,
    /// The variables of a function, by address, that it is not among.
    foreign: Cell<usize>,
    /// The function or class of SymPy or Python it names where no variable
    /// has that name, after `from sympy import *` or without.
    known: [Cell<Option<&'static NsEntry>>; 2],
}

/// An expression.
pub(super) enum X {
    Const(Obj),
    Name(Var),
    /// (whether to try it with small numbers first)
    Binary(Kind, Cell<bool>, Box<(X, X, Seen)>),
    /// `x + a - b ..` with many operations ([`ast::chain`]).
    Chain(Box<X>, Vec<(Kind, X, Seen)>),
    Unary(Kind, Box<X>),
    /// `and` (true) or `or`.
    Logic(bool, Vec<X>),
    Compare(Box<X>, Vec<(Kind, X)>),
    If(Box<(X, X, X)>),
    Attribute(Box<(X, Seen)>, &'static str),
    Item(Box<(X, X)>),
    Slice(Box<[Option<X>; 3]>),
    Tuple(Vec<X>),
    List(Vec<X>),
    /// `*x` in a display or a call.
    Star(Box<X>),
    Call(Box<Call>),
    /// A comprehension or a generator expression.
    Each(Rc<Each>),
    Tree(N),
}

pub(super) struct Each {
    kind: Kind,
    /// The element, or the key and the value.
    gives: (X, Option<X>),
    loops: Vec<Loop>,
}

/// `for target in over if ..`
struct Loop {
    target: T,
    over: X,
    ifs: Vec<X>,
}

pub(super) struct Call {
    node: N,
    func: Called,
    args: Vec<X>,
    /// (`**x` has no name)
    keywords: Vec<(Option<&'static str>, X)>,
    /// Whether the arguments are as many as they look.
    plain: bool,
}

enum Called {
    Value(X),
    /// `x.name`
    Method(X, &'static str, Seen),
}

/// What a value is assigned to.
pub(super) enum T {
    Name(Var),
    Tuple(Vec<T>),
    Attribute(Box<(X, Seen)>, &'static str),
    /// (with the node of what holds the item)
    Item(Box<(X, X)>, N),
    /// `x[i][j]`
    Cell(Box<(X, X, X)>, N),
    Tree(N),
}

/// (shared with the generators that are in the middle of it)
type Block = Rc<[S]>;

/// A statement.
pub(super) enum S {
    Value(X),
    Let(Var, X),
    Assign(Vec<T>, X),
    /// `name op= x`
    Change(Var, Kind, X),
    /// `x.name op= y`
    ChangeAttribute(Box<(X, Seen, X)>, &'static str, Kind),
    /// `x[i] op= y`
    ChangeItem(Box<(X, X, X)>, Kind),
    If(X, Block, Block),
    While(X, Block, Block),
    For(T, X, Block, Block),
    Return(Option<X>),
    /// (only in what [`generator`] runs)
    Yield(Option<X>),
    Pass,
    Break,
    Continue,
    Tree(N),
}

// ---------------------------------------------------------------------------
// making them

fn list_of<A>(v: &V, one: impl Fn(&N) -> A) -> Vec<A> {
    v.list().iter().filter_map(V::node).map(one).collect()
}

impl Var {
    fn of(node: &ast::Node) -> Var {
        Var {
            id: id(node.at(0, "id").str().expect("Name.id")),
            own: Cell::new(0),
            outer: Cell::new(0),
            out: Cell::new(0),
            foreign: Cell::new(0),
            known: Default::default(),
        }
    }
}

impl X {
    fn of(n: &N) -> X {
        let node = n.borrow();
        let at = |i, name| X::of(node.node_at(i, name));
        let all = |i, name| list_of(node.at(i, name), X::of);
        match node.kind {
            Kind::Constant => match node.at(0, "value") {
                V::Const(c) => X::Const(eval::constant(c)),
                _ => unreachable!("Constant.value"),
            },
            Kind::Name => X::Name(Var::of(&node)),
            Kind::BinOp => {
                if let Some((first, rest)) = ast::chain(n) {
                    let step = |n: &N| {
                        let node = n.borrow();
                        let op = ast::kind(node.node_at(1, "op"));
                        (op, X::of(node.node_at(2, "right")), Seen::default())
                    };
                    let rest = rest.iter().map(step).collect();
                    return X::Chain(Box::new(X::of(&first)), rest);
                }
                let sides = (at(0, "left"), at(2, "right"), Seen::default());
                let simple = |x: &X| match x {
                    X::Const(o) => small(o).is_some(),
                    X::Name(_) | X::Attribute(..) | X::Item(_) => true,
                    X::Binary(_, simple, _) => simple.get(),
                    _ => false,
                };
                let both = simple(&sides.0) && simple(&sides.1);
                let op = ast::kind(node.node_at(1, "op"));
                X::Binary(op, Cell::new(both), Box::new(sides))
            }
            Kind::UnaryOp => X::Unary(ast::kind(node.node_at(0, "op")), Box::new(at(1, "operand"))),
            Kind::BoolOp => X::Logic(
                ast::kind(node.node_at(0, "op")) == Kind::And,
                all(1, "values"),
            ),
            Kind::Compare => {
                let ops = list_of(node.at(1, "ops"), ast::kind);
                let right = ops.into_iter().zip(all(2, "comparators"));
                X::Compare(Box::new(at(0, "left")), right.collect())
            }
            Kind::IfExp => X::If(Box::new((at(0, "test"), at(1, "body"), at(2, "orelse")))),
            Kind::Attribute => {
                let name = id(node.at(1, "attr").str().expect("Attribute.attr"));
                X::Attribute(Box::new((at(0, "value"), Seen::default())), name)
            }
            Kind::Subscript => X::Item(Box::new((at(0, "value"), at(1, "slice")))),
            Kind::Slice => X::Slice(Box::new(
                ["lower", "upper", "step"].map(|name| node.get(name).node().map(X::of)),
            )),
            Kind::Tuple => X::Tuple(all(0, "elts")),
            Kind::List => X::List(all(0, "elts")),
            Kind::Starred => X::Star(Box::new(at(0, "value"))),
            Kind::Call => {
                let func = node.node_at(0, "func").borrow();
                let func = match func.kind {
                    Kind::Attribute => Called::Method(
                        X::of(func.node_at(0, "value")),
                        id(func.at(1, "attr").str().expect("Attribute.attr")),
                        Seen::default(),
                    ),
                    _ => Called::Value(at(0, "func")),
                };
                let args = all(1, "args");
                let keywords = list_of(node.at(2, "keywords"), |k| {
                    let k = k.borrow();
                    (k.at(0, "arg").str().map(id), X::of(k.node_at(1, "value")))
                });
                X::Call(Box::new(Call {
                    node: n.clone(),
                    func,
                    plain: keywords.is_empty() && !args.iter().any(|a| matches!(a, X::Star(_))),
                    args,
                    keywords,
                }))
            }
            Kind::ListComp | Kind::SetComp | Kind::DictComp | Kind::GeneratorExp => {
                let gives = match node.kind {
                    Kind::DictComp => {
                        (X::of(&node.child("key")), Some(X::of(&node.child("value"))))
                    }
                    _ => (X::of(&node.child("elt")), None),
                };
                let loops = list_of(node.get("generators"), |g| {
                    let g = g.borrow();
                    Loop {
                        target: T::of(&g.child("target")),
                        over: X::of(&g.child("iter")),
                        ifs: list_of(g.get("ifs"), X::of),
                    }
                });
                X::Each(Rc::new(Each {
                    kind: node.kind,
                    gives,
                    loops,
                }))
            }
            _ => X::Tree(n.clone()),
        }
    }
}

impl T {
    fn of(n: &N) -> T {
        let node = n.borrow();
        match node.kind {
            Kind::Name => T::Name(Var::of(&node)),
            Kind::Tuple | Kind::List => {
                let all = node.at(0, "elts");
                let mut starred = all.list().iter().filter_map(V::node);
                if starred.any(|t| ast::kind(t) == Kind::Starred) {
                    return T::Tree(n.clone());
                }
                T::Tuple(list_of(all, T::of))
            }
            Kind::Attribute => T::Attribute(
                Box::new((X::of(node.node_at(0, "value")), Seen::default())),
                id(node.at(1, "attr").str().expect("Attribute.attr")),
            ),
            Kind::Subscript => {
                let value = node.node_at(0, "value");
                let index = X::of(node.node_at(1, "slice"));
                match X::of(value) {
                    X::Item(whole) => T::Cell(Box::new((whole.0, whole.1, index)), value.clone()),
                    x => T::Item(Box::new((x, index)), value.clone()),
                }
            }
            _ => T::Tree(n.clone()),
        }
    }
}

impl S {
    fn of(n: &N) -> S {
        let node = n.borrow();
        let at = |i, name| X::of(node.node_at(i, name));
        let block = |i, name| -> Block { list_of(node.at(i, name), S::of).into() };
        match node.kind {
            Kind::ExprStmt => {
                let value = node.node_at(0, "value").borrow();
                match value.kind {
                    Kind::Yield => S::Yield(value.at(0, "value").node().map(X::of)),
                    _ => S::Value(at(0, "value")),
                }
            }
            Kind::Assign => {
                let mut targets = list_of(node.at(0, "targets"), T::of);
                match targets.pop() {
                    Some(T::Name(v)) if targets.is_empty() => S::Let(v, at(1, "value")),
                    last => {
                        targets.extend(last);
                        S::Assign(targets, at(1, "value"))
                    }
                }
            }
            Kind::AugAssign => {
                let op = ast::kind(node.node_at(1, "op"));
                let v = at(2, "value");
                let target = node.node_at(0, "target").borrow();
                let of = |i, name| X::of(target.node_at(i, name));
                match target.kind {
                    Kind::Name => S::Change(Var::of(&target), op, v),
                    Kind::Attribute => S::ChangeAttribute(
                        Box::new((of(0, "value"), Seen::default(), v)),
                        id(target.at(1, "attr").str().expect("Attribute.attr")),
                        op,
                    ),
                    Kind::Subscript => {
                        S::ChangeItem(Box::new((of(0, "value"), of(1, "slice"), v)), op)
                    }
                    _ => S::Tree(n.clone()),
                }
            }
            Kind::If => S::If(at(0, "test"), block(1, "body"), block(2, "orelse")),
            Kind::While => S::While(at(0, "test"), block(1, "body"), block(2, "orelse")),
            Kind::For => S::For(
                T::of(node.node_at(0, "target")),
                at(1, "iter"),
                block(2, "body"),
                block(3, "orelse"),
            ),
            Kind::Return => S::Return(node.at(0, "value").node().map(X::of)),
            Kind::Pass | Kind::Global | Kind::Nonlocal => S::Pass,
            Kind::Break => S::Break,
            Kind::Continue => S::Continue,
            _ => S::Tree(n.clone()),
        }
    }
}

// ---------------------------------------------------------------------------
// names

impl Scope {
    /// Where the variable is among those of this very scope.
    #[inline]
    fn place(&self, id: &'static str, last: &Cell<u32>) -> Option<usize> {
        let names = self.names.borrow();
        let at = last.get() as usize;
        if let Some((n, _)) = names.list.get(at)
            && std::ptr::eq(*n, id)
        {
            return Some(at);
        }
        let at = match names.place(id) {
            Some(at) => at,
            None => {
                drop(names);
                if !self.define(id) {
                    return None;
                }
                self.names.borrow().place(id)?
            }
        };
        last.set(at as u32);
        Some(at)
    }

    /// [`Scope::lookup`].
    #[inline]
    fn value(&self, v: &Var) -> Obj {
        if let Some((n, o)) = self.names.borrow().list.get(v.own.get() as usize)
            && std::ptr::eq(*n, v.id)
        {
            return copy(o);
        }
        self.far_value(v)
    }

    /// Shows `f` the variable, if there is one that nothing is special about.
    #[inline]
    fn look(&self, v: &Var, f: &mut dyn FnMut(&Obj)) -> bool {
        if let Some((n, o)) = self.names.borrow().list.get(v.own.get() as usize)
            && std::ptr::eq(*n, v.id)
        {
            f(o);
            return true;
        }
        if !self.is_foreign(v)
            && let Some(i) = self.place(v.id, &v.own)
        {
            f(&self.names.borrow().list[i].1);
            return true;
        }
        match self.outer_place(v) {
            Some((s, Some(i))) => {
                f(&s.names.borrow().list[i].1);
                true
            }
            _ => false,
        }
    }

    fn far_value(&self, v: &Var) -> Obj {
        if !self.is_foreign(v)
            && let Some(i) = self.place(v.id, &v.own)
        {
            return copy(&self.names.borrow().list[i].1);
        }
        self.outer_value(v).unwrap_or_else(|| self.lookup(v.id))
    }

    /// Whether this is a function that has no variable `v`, as far as known.
    #[inline]
    fn is_foreign(&self, v: &Var) -> bool {
        v.foreign.get() == Rc::as_ptr(&self.locals) as usize
    }

    /// The value from outside, unless something is special about it.
    fn outer_value(&self, v: &Var) -> Option<Obj> {
        let s = match self.outer_place(v)? {
            (s, Some(i)) => return Some(s.names.borrow().list[i].1.clone()),
            (s, None) => s,
        };
        let known = &v.known[usize::from(s.star.get())];
        if let Some(e) = known.get() {
            return Some(Obj::Entry(e));
        }
        let star = s.star.get() && !matches!(v.id, "max" | "min");
        let of_sympy = star.then(|| namespace::default_global_obj(v.id)).flatten();
        let found = of_sympy.or_else(|| namespace::builtin(v.id).map(Obj::from_entry));
        if let Some(Obj::Entry(e)) = found {
            known.set(Some(e));
        }
        found
    }

    /// The outer scope that has the variable, and its place there; or the
    /// outermost one. `None` if something is special about it.
    fn outer_place(&self, v: &Var) -> Option<(&Scope, Option<usize>)> {
        let mut s = self;
        if v.out.get() > 0 {
            for _ in 0..v.out.get() {
                s = s.outer.as_deref().unwrap_or(s);
            }
            let at = v.outer.get() as usize;
            if let Some((n, _)) = s.names.borrow().list.get(at)
                && std::ptr::eq(*n, v.id)
            {
                return Some((s, Some(at)));
            }
            s = self;
        }
        let mut out = 0;
        let mut fixed = true;
        let mut inlined = self.kind == ScopeKind::Comprehension;
        loop {
            // (an error, or names that are kept elsewhere)
            let hides = s.kind == ScopeKind::Function && !s.is_foreign(v) && {
                let own = s.locals.iter().any(|l| std::ptr::eq(*l, v.id));
                if !own && std::ptr::eq(s, self) {
                    v.foreign.set(Rc::as_ptr(&s.locals) as usize);
                }
                own
            };
            if hides || s.names_of_eval.is_some() {
                return None;
            }
            let Some(outer) = s.outer.as_deref() else {
                return Some((s, None));
            };
            out += 1;
            fixed &= matches!(
                s.kind,
                ScopeKind::Function | ScopeKind::Comprehension | ScopeKind::Generator
            );
            s = outer;
            // (a class body's names are not seen from its functions)
            if s.kind != ScopeKind::Class
                && (inlined || s.kind != ScopeKind::Eval)
                && let Some(i) = s.place(v.id, &v.outer)
            {
                v.out.set(if fixed { out } else { 0 });
                return Some((s, Some(i)));
            }
            inlined &= s.kind == ScopeKind::Comprehension;
        }
    }
}

// ---------------------------------------------------------------------------
// running them

/// `x op y` of small numbers.
#[inline]
fn whole(op: Kind, x: i64, y: i64) -> Option<i64> {
    match op {
        Kind::Add => x.checked_add(y),
        Kind::Sub => x.checked_sub(y),
        Kind::Mult => x.checked_mul(y),
        Kind::FloorDiv if y > 0 => Some(x.div_euclid(y)),
        Kind::Mod if y > 0 => Some(x.rem_euclid(y)),
        _ => None,
    }
}

/// `x op y` for a comparison of small numbers.
#[inline]
fn compared(op: Kind, x: i64, y: i64) -> Option<bool> {
    Some(match op {
        Kind::Eq => x == y,
        Kind::NotEq => x != y,
        Kind::Lt => x < y,
        Kind::LtE => x <= y,
        Kind::Gt => x > y,
        Kind::GtE => x >= y,
        _ => return None,
    })
}

#[inline]
fn small(o: &Obj) -> Option<i64> {
    match o {
        Obj::Int(i) => i.as_i64(),
        _ => None,
    }
}

/// `o.clone()`
#[inline]
fn copy(o: &Obj) -> Obj {
    match small(o) {
        Some(i) => Obj::Int(Int::from(i)),
        None => o.clone(),
    }
}

/// Whether a dict finds `o` without running code.
fn plain_key(o: &Obj) -> bool {
    match o {
        Obj::Int(_) | Obj::Str(_) => true,
        Obj::Tuple(t) => t.iter().all(plain_key),
        _ => false,
    }
}

fn binary(op: Kind, a: &Obj, b: &Obj) -> Obj {
    if let (Some(x), Some(y)) = (small(a), small(b))
        && let Some(v) = whole(op, x, y)
    {
        return Obj::Int(Int::from(v));
    }
    if let (Obj::Float(x), Obj::Float(y)) = (a, b) {
        match op {
            Kind::Add => return Obj::Float(x + y),
            Kind::Sub => return Obj::Float(x - y),
            Kind::Mult => return Obj::Float(x * y),
            _ => {}
        }
    }
    eval::binop(op, a, b)
}

fn relation(op: Kind, a: &Obj, b: &Obj) -> Obj {
    if let (Some(x), Some(y)) = (small(a), small(b))
        && let Some(v) = compared(op, x, y)
    {
        return Obj::Bool(v);
    }
    if let (Kind::In | Kind::NotIn, Obj::Dict(d)) = (op, b)
        && plain_key(a)
    {
        return Obj::Bool(d.borrow().position(a).is_some() == (op == Kind::In));
    }
    eval::compare_op(op, a, b)
}

/// The functions of Python that are called most, for the arguments that no
/// part of SymPy looks at.
fn builtin(f: &NsEntry, args: &mut [Obj]) -> Option<Obj> {
    let name = f.target.strip_prefix("builtins.")?;
    match (name, &*args) {
        ("len", [o]) => {
            let n = match o {
                Obj::List(l) => l.borrow().len(),
                Obj::Tuple(t) => t.len(),
                Obj::Dict(d) => d.borrow().len(),
                Obj::Set(s) => s.len(),
                Obj::Str(s) => Obj::ascii_len(s)?,
                o => crate::parsing::numpy::len(o)?,
            };
            Some(Obj::Int(Int::from(n as i64)))
        }
        ("abs", [Obj::Float(x)]) => Some(Obj::Float(x.abs())),
        ("float", [Obj::Float(x)]) => Some(Obj::Float(*x)),
        ("abs" | "float", [o])
            if let Some(v) = crate::parsing::numpy::builtin_on_float(name, o) =>
        {
            Some(v)
        }
        // (the first one stays, unless the second one is less)
        ("min", [Obj::Float(x), Obj::Float(y)]) => Some(Obj::Float(if y < x { *y } else { *x })),
        ("max", [Obj::Float(x), Obj::Float(y)]) => Some(Obj::Float(if y > x { *y } else { *x })),
        ("abs", [o]) => Some(Obj::Int(Int::from(small(o)?.checked_abs()?))),
        ("range", [n]) => Some(Obj::PyRange(0, small(n)?, 1)),
        ("range", [a, b]) => Some(Obj::PyRange(small(a)?, small(b)?, 1)),
        ("sum", [o @ Obj::Iter(_)]) => {
            let items = crate::parsing::dispatch::iterate(o);
            if items.iter().all(crate::parsing::shortcuts::is_simple) {
                let start = Obj::Int(Int::from(0));
                return Some(crate::parsing::dispatch::sum(items, start));
            }
            // (they are gone from the iterator)
            args[0] = Obj::list(items);
            None
        }
        ("min", [a, b]) => Some(Obj::Int(Int::from(small(a)?.min(small(b)?)))),
        ("max", [a, b]) => Some(Obj::Int(Int::from(small(a)?.max(small(b)?)))),
        _ => None,
    }
}

/// The functions of Python's `math` that are called most.
const MATH: [&str; 16] = [
    "sqrt", "sin", "cos", "tan", "exp", "log", "floor", "ceil", "gcd", "fabs", "atan2", "atan",
    "pow", "hypot", "radians", "degrees",
];

/// Whether `o` is the module `math`, in which nobody set `name`.
fn is_math(o: &Obj, name: &str) -> bool {
    matches!(o, Obj::Inst(i) if i.find(name).is_none())
        && objects::module_name(o).as_deref() == Some("math")
}

/// `math.<name>(*args)` for numbers of Python.
fn math(name: &str, args: Vec<Obj>) -> Result<Obj, Vec<Obj>> {
    if !args
        .iter()
        .all(|a| matches!(a, Obj::Int(_) | Obj::Float(_)))
    {
        return Err(args);
    }
    crate::parsing::lambdify::math::call(name, Args::new(args, vec![])).map_err(|a| a.pos)
}

impl Code {
    /// The value of `x`, if it is a small number that can be had without
    /// running anything.
    #[inline]
    fn small(&self, x: &X) -> Option<i64> {
        match x {
            X::Const(o) => small(o),
            X::Name(v) => {
                if let Some((n, o)) = self.0.names.borrow().list.get(v.own.get() as usize)
                    && std::ptr::eq(*n, v.id)
                {
                    return small(o);
                }
                let mut found = None;
                self.0.look(v, &mut |o| found = small(o));
                found
            }
            X::Binary(op, simple, sides) if simple.get() => {
                let v = self.small_binary(*op, sides);
                // (these are other things, so it is not tried again)
                simple.set(v.is_some());
                v
            }
            X::Attribute(..) | X::Item(_) => {
                let mut v = None;
                self.look(x, &mut |o| v = small(o));
                v
            }
            _ => None,
        }
    }

    fn small_binary(&self, op: Kind, sides: &(X, X, Seen)) -> Option<i64> {
        whole(op, self.small(&sides.0)?, self.small(&sides.1)?)
    }

    /// Shows `f` the value of `x`, if it is there: a variable, an attribute
    /// that an object holds, or an item of a list.
    fn look(&self, x: &X, f: &mut dyn FnMut(&Obj)) -> bool {
        match x {
            X::Name(v) => self.0.look(v, f),
            X::Attribute(of, name) => {
                let mut found = false;
                self.look(&of.0, &mut |o| found = of.1.look(o, name, f));
                found
            }
            X::Item(parts) => {
                let Some(i) = self.small(&parts.1).and_then(|i| usize::try_from(i).ok()) else {
                    return false;
                };
                let mut found = false;
                self.look(&parts.0, &mut |o| {
                    if let Obj::List(l) = o
                        && let Some(v) = l.borrow().get(i)
                    {
                        f(v);
                        found = true;
                    }
                });
                found
            }
            _ => false,
        }
    }

    /// The value of `x`, if [`Self::look`] finds it.
    #[inline]
    fn seen(&self, x: &X) -> Option<Obj> {
        let mut v = None;
        self.look(x, &mut |o| v = Some(copy(o)));
        v
    }

    pub(super) fn value(&mut self, x: &X) -> Obj {
        match x {
            X::Const(o) => copy(o),
            X::Name(v) => self.0.value(v),
            X::Binary(op, _, sides) => {
                if let Some(v) = self.small(x) {
                    return Obj::Int(Int::from(v));
                }
                let (left, right, seen) = &**sides;
                let a = self.value(left);
                let b = self.value(right);
                if let Some(v) = seen.operator(*op, &a, &b) {
                    return v;
                }
                binary(*op, &a, &b)
            }
            X::Chain(first, rest) => {
                let first = self.value(first);
                rest.iter().fold(first, |a, (op, x, seen)| {
                    let b = self.value(x);
                    if let (Some(x), Some(y)) = (small(&a), small(&b))
                        && let Some(v) = whole(*op, x, y)
                    {
                        return Obj::Int(Int::from(v));
                    }
                    (seen.operator(*op, &a, &b)).unwrap_or_else(|| binary(*op, &a, &b))
                })
            }
            X::Unary(Kind::Not, x) => match self.value(x) {
                Obj::Bool(b) => Obj::Bool(!b),
                v => eval::unary(Kind::Not, &v),
            },
            X::Unary(op, x) => {
                let v = self.value(x);
                match small(&v) {
                    Some(i) if *op == Kind::USub && i != i64::MIN => Obj::Int(Int::from(-i)),
                    _ => eval::unary(*op, &v),
                }
            }
            X::Logic(and, all) => {
                let (last, first) = all.split_last().expect("a BoolOp has values");
                for x in first {
                    let v = self.value(x);
                    if v.truthy() != *and {
                        return v;
                    }
                }
                self.value(last)
            }
            X::Compare(left, rest) => self.compare(left, rest),
            X::If(parts) => {
                let (test, yes, no) = &**parts;
                let x = if self.test(test) { yes } else { no };
                self.value(x)
            }
            X::Attribute(of, name) => {
                if let Some(v) = self.seen(x) {
                    return v;
                }
                let o = self.value(&of.0);
                match of.1.attribute(&o, name) {
                    Some(v) => v,
                    None => eval::attribute(&o, name),
                }
            }
            X::Item(parts) => {
                if let Some(v) = self.seen(x) {
                    return v;
                }
                let o = self.value(&parts.0);
                if let (Obj::List(l), Some(i)) = (&o, self.small(&parts.1))
                    && let Some(v) = usize::try_from(i)
                        .ok()
                        .and_then(|i| l.borrow().get(i).cloned())
                {
                    return v;
                }
                let index = self.value(&parts.1);
                if let Obj::Dict(d) = &o
                    && plain_key(&index)
                    && let Some(v) = d.borrow().get_key(&index).cloned()
                {
                    return v;
                }
                eval::subscript(&o, &index)
            }
            X::Slice(parts) => {
                let mut end = |x: &Option<X>| x.as_ref().map_or(Obj::None, |x| self.value(x));
                let [a, b, c] = &**parts;
                Obj::Slice(Rc::new((end(a), end(b), end(c))))
            }
            X::Tuple(all) => Obj::tuple(self.values(all)),
            X::List(all) => Obj::list(self.values(all)),
            X::Call(c) => self.called(c),
            X::Each(e) => self.each(e),
            X::Star(_) => unreachable!("a starred expression alone"),
            X::Tree(n) => Evaluator { names: self }.eval(n),
        }
    }

    fn each(&mut self, e: &Rc<Each>) -> Obj {
        let kind = match e.kind {
            Kind::GeneratorExp => ScopeKind::Generator,
            _ => ScopeKind::Comprehension,
        };
        // (the first iterable is evaluated at once, outside)
        let first = self.value(&e.loops[0].over);
        let mut rounds = Rounds {
            code: Code(Scope::new(kind, Some(self.0.clone()), Rc::default())),
            each: e.clone(),
            running: vec![items(&first)],
        };
        let (gives, value) = &e.gives;
        match e.kind {
            Kind::GeneratorExp => Obj::Iter(Rc::new(PyIter::new(std::iter::from_fn(move || {
                let _frame = Frame::enter(false);
                let each = rounds.each.clone();
                rounds.go_on().then(|| rounds.code.value(&each.gives.0))
            })))),
            Kind::DictComp => {
                let value = value.as_ref().expect("a DictComp has values");
                let mut all = vec![];
                while rounds.go_on() {
                    let key = rounds.code.value(gives);
                    all.push((key, rounds.code.value(value)));
                }
                eval::new_dict(all)
            }
            _ => {
                let mut all = vec![];
                while rounds.go_on() {
                    all.push(rounds.code.value(gives));
                }
                match e.kind {
                    Kind::SetComp => eval::new_set(all),
                    _ => Obj::list(all),
                }
            }
        }
    }

    fn values(&mut self, all: &[X]) -> Vec<Obj> {
        let mut out = Vec::with_capacity(all.len());
        for x in all {
            match x {
                X::Star(x) => {
                    let v = self.value(x);
                    out.extend(crate::parsing::dispatch::iterate(&v));
                }
                x => out.push(self.value(x)),
            }
        }
        out
    }

    fn compare(&mut self, left: &X, rest: &[(Kind, X)]) -> Obj {
        if let [(op, right)] = rest {
            if let Some(b) = self.quick_compare(left, *op, right) {
                return Obj::Bool(b);
            }
            let a = self.value(left);
            let b = self.value(right);
            return relation(*op, &a, &b);
        }
        let (last, first) = rest.split_last().expect("a Compare has operators");
        let mut a = self.value(left);
        for (op, right) in first {
            let b = self.value(right);
            let r = relation(*op, &a, &b);
            if !r.truthy() {
                return r;
            }
            a = b;
        }
        let b = self.value(&last.1);
        relation(last.0, &a, &b)
    }

    #[inline]
    fn quick_compare(&self, left: &X, op: Kind, right: &X) -> Option<bool> {
        compared(op, self.small(left)?, self.small(right)?)
    }

    /// The truth of `x`.
    fn test(&mut self, x: &X) -> bool {
        match x {
            X::Compare(left, rest)
                if let [(op, right)] = &rest[..]
                    && let Some(b) = self.quick_compare(left, *op, right) =>
            {
                b
            }
            X::Logic(true, all) => all.iter().all(|x| self.test(x)),
            X::Logic(false, all) => all.iter().any(|x| self.test(x)),
            x => match self.value(x) {
                Obj::Bool(b) => b,
                v => match classes::plain_deque(&v) {
                    Some(l) => !l.borrow().is_empty(),
                    None => v.truthy(),
                },
            },
        }
    }

    fn given(&mut self, c: &Call) -> Given {
        let args = self.values(&c.args);
        let mut kwargs = Vec::new();
        for (name, x) in &c.keywords {
            let v = self.value(x);
            eval::add_keyword(&mut kwargs, *name, v);
        }
        (args, kwargs)
    }

    fn called(&mut self, c: &Call) -> Obj {
        let (of, func) = match &c.func {
            Called::Method(x, name, seen) => {
                let o = self.value(x);
                if let Obj::Inst(i) = &o
                    && i.is(objects::MODULE)
                    && i.find(name).is_none()
                    && let Some(f) = crate::parsing::numpy::of_module(&o, name)
                {
                    return self.of_numpy(c, &f);
                }
                if let Obj::Py(p) = &o
                    && crate::parsing::numpy::is_method(&o, name)
                {
                    let (pos, kw) = self.given(c);
                    let name = name.to_string();
                    return p.method(&name.clone(), Args { name, pos, kw });
                }
                if !c.plain
                    && let Some(f) = seen.method(&o, name)
                {
                    let (mut args, kwargs) = self.given(c);
                    args.insert(0, o);
                    return eval::call(&Obj::Lambda(f), args, kwargs);
                }
                // (a function that the object itself holds)
                if let Some(Obj::Lambda(f)) = classes::held(&o, name) {
                    if c.plain {
                        return self.run(&f, None, &c.args);
                    }
                    let (args, kwargs) = self.given(c);
                    return eval::call(&Obj::Lambda(f), args, kwargs);
                }
                if c.plain {
                    if let Obj::List(l) = &o
                        && let [x] = &c.args[..]
                        && *name == "append"
                    {
                        let v = self.value(x);
                        l.borrow_mut().push(v);
                        return Obj::None;
                    }
                    if let Obj::Dict(d) = &o
                        && let [x, or @ ..] = &c.args[..]
                        && or.len() < 2
                        && *name == "get"
                    {
                        let key = self.value(x);
                        let or = or.first().map_or(Obj::None, |x| self.value(x));
                        eval::check_hashable(&key);
                        let at = d.borrow().position(&key);
                        return at.map_or(or, |i| d.borrow()[i].1.clone());
                    }
                    if let Obj::Set(s) = &o
                        && let [x] = &c.args[..]
                        && *name == "add"
                    {
                        let x = self.value(x);
                        eval::check_hashable(&x);
                        s.add(x);
                        return Obj::None;
                    }
                    if MATH.contains(name) && is_math(&o, name) {
                        let args = self.values(&c.args);
                        return match math(name, args) {
                            Ok(v) => v,
                            Err(args) => {
                                self.whole_call(c, Some((o, name.to_string())), None, Some(args))
                            }
                        };
                    }
                    if methods::is_plain(&o, name) {
                        let args = Args {
                            name: name.to_string(),
                            pos: self.values(&c.args),
                            kw: vec![],
                        };
                        return match methods::method(&o, name, args) {
                            Ok(v) => v,
                            Err(_) => unreachable!("one of its methods"),
                        };
                    }
                    if let Some(l) = classes::plain_deque(&o)
                        && let Some(v) = self.deque(&l, name, &c.args)
                    {
                        return v;
                    }
                    if let Some(f) = seen.method(&o, name) {
                        return self.run(&f, Some(o), &c.args);
                    }
                }
                (Some((o, name.to_string())), None)
            }
            Called::Value(x) => {
                let f = self.value(x);
                match &f {
                    Obj::Lambda(f) if c.plain => return self.run(f, None, &c.args),
                    Obj::Lambda(_) => {
                        let (args, kwargs) = self.given(c);
                        return eval::call(&f, args, kwargs);
                    }
                    Obj::Entry(e) if c.plain && e.target.starts_with("builtins.") => {
                        let mut args = self.values(&c.args);
                        if let Some(v) = builtin(e, &mut args) {
                            return v;
                        }
                        return self.whole_call(c, None, Some(f), Some(args));
                    }
                    Obj::Entry(e)
                        if c.plain
                            && let Some(name) = e.target.strip_prefix("math.")
                            && MATH.contains(&name) =>
                    {
                        let args = self.values(&c.args);
                        return match math(name, args) {
                            Ok(v) => v,
                            Err(args) => self.whole_call(c, None, Some(f), Some(args)),
                        };
                    }
                    Obj::Entry(e)
                        if c.plain
                            && let Some(on) = crate::parsing::numpy::on_floats(e.target) =>
                    {
                        let args = self.values(&c.args);
                        return match crate::parsing::numpy::call_on_floats(on, &args) {
                            Some(v) => v,
                            None => self.whole_call(c, None, Some(f), Some(args)),
                        };
                    }
                    Obj::Run(p)
                        if c.plain
                            && let Some(class) = p.class()
                            && let Some(init) = classes::only_init(class) =>
                    {
                        let made = classes::empty(class);
                        self.run(&init, Some(made.clone()), &c.args);
                        return made;
                    }
                    _ => (None, Some(f)),
                }
            }
        };
        self.whole_call(c, of, func, None)
    }

    /// `numpy.name(*args)`, `f` the function.
    fn of_numpy(&mut self, c: &Call, f: &Obj) -> Obj {
        let (args, kwargs) = self.given(c);
        if let Obj::Entry(e) = f
            && c.plain
            && let Some(on) = crate::parsing::numpy::on_floats(e.target)
            && let Some(v) = crate::parsing::numpy::call_on_floats(on, &args)
        {
            return v;
        }
        eval::call(f, args, kwargs)
    }

    /// A method of a `deque` without `maxlen`.
    fn deque(&mut self, l: &RefCell<Vec<Obj>>, name: &str, args: &[X]) -> Option<Obj> {
        match (name, args) {
            ("append", [x]) => {
                let v = self.value(x);
                l.borrow_mut().push(v);
                Some(Obj::None)
            }
            ("pop", []) => l.borrow_mut().pop(),
            ("popleft", []) if !l.borrow().is_empty() => Some(l.borrow_mut().remove(0)),
            _ => None,
        }
    }

    /// The call as the evaluator does it, of arguments that may be there.
    fn whole_call(
        &mut self,
        c: &Call,
        of: Option<(Obj, String)>,
        func: Option<Obj>,
        mut args: Option<Vec<Obj>>,
    ) -> Obj {
        let node = c.node.borrow();
        Evaluator { names: self }.call_of(&node, of, func, &mut |code| match args.take() {
            Some(args) => (args, vec![]),
            None => code.given(c),
        })
    }

    /// `f(*args)`, or `f(me, *args)`, for a function of Python code.
    fn run(&mut self, f: &Rc<Function>, me: Option<Obj>, args: &[X]) -> Obj {
        let given = args.len() + usize::from(me.is_some());
        if f.plain_numbers.get() {
            let all = me.into_iter().chain(self.values(args)).collect();
            return eval::call(&Obj::Lambda(f.clone()), all, vec![]);
        }
        if !f.simple || given != f.params.names.len() {
            let mut all: Vec<Obj> = me.into_iter().collect();
            all.extend(self.values(args));
            return eval::call(&Obj::Lambda(f.clone()), all, vec![]);
        }
        let mut scope = Scope::unused();
        let mut list = scope.variables();
        list.reserve(f.locals.len());
        let mut names = f.locals.iter().copied();
        let mut name = || names.next().expect("as many as the arguments");
        list.extend(me.map(|me| (name(), me)));
        for x in args {
            let v = self.value(x);
            list.push((name(), v));
        }
        let numbers = !crate::parsing::numpy::on()
            && (f.has_captured() || list.iter().any(|(_, v)| numeric::is_numpy(v)));
        if numbers && f.numeric().is_some() {
            let all = list.into_iter().map(|(_, v)| v).collect();
            return eval::call(&Obj::Lambda(f.clone()), all, vec![]);
        }
        let frame = Frame::enter(f.library);
        scope.begin(f, list);
        if f.generator {
            return steps::generator(f, steps::body(f), scope.0);
        }
        let v = run(f, &scope);
        scope.done();
        frame.leave();
        v
    }

    /// Gives the variable a value.
    #[inline]
    fn set(&mut self, v: &Var, value: Obj) {
        {
            let mut names = self.0.names.borrow_mut();
            if let Some((n, o)) = names.list.get_mut(v.own.get() as usize)
                && std::ptr::eq(*n, v.id)
            {
                let old = std::mem::replace(o, value);
                // (what it held may look at the names when it goes)
                drop(names);
                drop(old);
                return;
            }
        }
        self.set_far(v, value);
    }

    fn set_far(&mut self, v: &Var, value: Obj) {
        match self.0.place(v.id, &v.own) {
            Some(i) => {
                let old = std::mem::replace(&mut self.0.names.borrow_mut().list[i].1, value);
                // (what it held may look at the names when it goes)
                drop(old);
            }
            None => self.assign_name(v.id, value),
        }
    }

    /// `name op= b` for a small number that the variable holds; false if it
    /// is something else.
    #[inline]
    fn change_small(&self, v: &Var, op: Kind, b: i64) -> bool {
        let Some(i) = self.0.place(v.id, &v.own) else {
            return false;
        };
        let o = &mut self.0.names.borrow_mut().list[i].1;
        match small(o).and_then(|a| whole(op, a, b)) {
            Some(r) => {
                *o = Obj::Int(Int::from(r));
                true
            }
            None => false,
        }
    }

    /// `t = v`
    pub(super) fn give(&mut self, t: &T, v: Obj) {
        match t {
            T::Name(name) => self.set(name, v),
            T::Tuple(all) => {
                if let Obj::Tuple(values) = &v
                    && values.len() == all.len()
                {
                    for (t, v) in all.iter().zip(values.iter()) {
                        self.give(t, v.clone());
                    }
                    return;
                }
                let values = super::unpacked(&v, all.len(), None);
                for (t, v) in all.iter().zip(values) {
                    self.give(t, v);
                }
            }
            T::Attribute(of, name) => {
                let o = self.value(&of.0);
                if let Err(v) = of.1.set(&o, name, v) {
                    classes::set_attribute(&o, name, v);
                }
            }
            T::Item(parts, node) => {
                let v = match self.replace(parts, v) {
                    Ok(_old) => return,
                    Err(v) => v,
                };
                let o = self.value(&parts.0);
                let index = self.value(&parts.1);
                self.put(o, &index, v, None, node);
            }
            T::Cell(parts, node) => {
                let whole = self.value(&parts.0);
                let row = self.value(&parts.1);
                let o = eval::subscript(&whole, &row);
                let row_of = domainmatrix::gives_rows(&whole).then_some((whole, row));
                let index = self.value(&parts.2);
                self.put(o, &index, v, row_of, node);
            }
            T::Tree(n) => self.assign(n, v),
        }
    }

    /// `x[i] = v` for a list that [`Self::look`] finds: what was there before.
    /// Or gives `v` back.
    #[inline]
    fn replace(&self, x: &(X, X), v: Obj) -> Result<Obj, Obj> {
        let Some(i) = self.small(&x.1).and_then(|i| usize::try_from(i).ok()) else {
            return Err(v);
        };
        let mut v = Err(v);
        self.look(&x.0, &mut |o| {
            if let Obj::List(l) = o
                && let Ok(mut l) = l.try_borrow_mut()
                && let Some(place) = l.get_mut(i)
                && let Err(new) = &mut v
            {
                v = Ok(std::mem::replace(place, std::mem::replace(new, Obj::None)));
            }
        });
        v
    }

    /// `o[index] = v`, where `o` may be a row that was made from a matrix.
    fn put(&mut self, o: Obj, index: &Obj, v: Obj, row_of: Option<(Obj, Obj)>, node: &N) {
        if let Obj::List(l) = &o
            && let Some(i) = small(index).and_then(|i| usize::try_from(i).ok())
            && row_of.is_none()
            && let Some(place) = l.borrow_mut().get_mut(i)
        {
            let old = std::mem::replace(place, v);
            drop(old);
            return;
        }
        if let Obj::Dict(d) = &o
            && row_of.is_none()
        {
            return methods::put(d, index, v);
        }
        if matches!(o, Obj::Elem(_)) {
            return self.set_term(node, o, index, Some(&v));
        }
        methods::set_item(&o, index, v);
        if let Some((whole, row)) = row_of {
            // (a row of these is made from the matrix when asked for)
            methods::set_item(&whole, &row, o);
        }
    }

    /// The rounds of a `for`; `Next` if it was not left early.
    fn go_through(&mut self, target: &T, over: impl Iterator<Item = Obj>, body: &[S]) -> Flow {
        for x in over {
            self.give(target, x);
            match self.all(body) {
                Flow::Next | Flow::Continue => {}
                end => return end,
            }
        }
        Flow::Next
    }

    pub(super) fn all(&mut self, body: &[S]) -> Flow {
        for s in body {
            match self.step(s) {
                Flow::Next => {}
                end => return end,
            }
        }
        Flow::Next
    }

    pub(super) fn step(&mut self, s: &S) -> Flow {
        rsympy_num::limit::tick();
        match s {
            S::Value(x) => drop(self.value(x)),
            S::Let(name, x) => {
                let v = self.value(x);
                self.set(name, v);
            }
            // (no tuple is made)
            S::Assign(targets, X::Tuple(from))
                if let [T::Tuple(to)] = &targets[..]
                    && let ([a, b], [x, y]) = (&to[..], &from[..])
                    && !matches!(x, X::Star(_))
                    && !matches!(y, X::Star(_)) =>
            {
                let (x, y) = (self.value(x), self.value(y));
                self.give(a, x);
                self.give(b, y);
            }
            S::Assign(targets, x) => {
                let v = self.value(x);
                let (last, first) = targets.split_last().expect("an Assign has targets");
                for t in first {
                    self.give(t, v.clone());
                }
                self.give(last, v);
            }
            S::Change(name, op, x) => {
                if let Some(b) = self.small(x)
                    && self.change_small(name, *op, b)
                {
                    return Flow::Next;
                }
                // (`x` may change it)
                let old = self.0.value(name);
                let v = self.value(x);
                let new = match (small(&old), small(&v)) {
                    (Some(a), Some(b)) if let Some(r) = whole(*op, a, b) => Obj::Int(Int::from(r)),
                    _ => augment(&old, *op, v),
                };
                self.set(name, new);
            }
            S::ChangeAttribute(parts, name, op) => {
                let (of, seen, x) = &**parts;
                let o = self.value(of);
                let old = match seen.attribute(&o, name) {
                    Some(v) => v,
                    None => eval::getattr(&o, name),
                };
                let v = self.value(x);
                classes::set_attribute(&o, name, augment(&old, *op, v));
            }
            S::ChangeItem(parts, op) => {
                let o = self.value(&parts.0);
                let i = self.value(&parts.1);
                let old = eval::subscript(&o, &i);
                let v = self.value(&parts.2);
                methods::set_item(&o, &i, augment(&old, *op, v));
            }
            S::If(test, yes, no) => {
                let body = if self.test(test) { yes } else { no };
                return self.all(body);
            }
            S::While(test, body, after) => {
                while self.test(test) {
                    match self.all(body) {
                        Flow::Break => return Flow::Next,
                        end @ (Flow::Return(_) | Flow::Raised(_)) => return end,
                        Flow::Next | Flow::Continue => {}
                    }
                }
                return self.all(after);
            }
            S::For(target, over, body, after) => {
                let over = self.value(over);
                let end = match over {
                    Obj::PyRange(a, b, c) => {
                        let numbers = crate::parsing::pyobj::py_range(a, b, c);
                        self.go_through(target, numbers.map(|i| Obj::Int(Int::from(i))), body)
                    }
                    over => self.go_through(target, items(&over), body),
                };
                return match end {
                    Flow::Next => self.all(after),
                    Flow::Break => Flow::Next,
                    end => end,
                };
            }
            S::Return(x) => {
                return Flow::Return(x.as_ref().map_or(Obj::None, |x| self.value(x)));
            }
            S::Pass => {}
            S::Yield(_) => unreachable!("a yield outside of a generator"),
            S::Break => return Flow::Break,
            S::Continue => return Flow::Continue,
            S::Tree(n) => return self.statement(n),
        }
        Flow::Next
    }
}

/// A comprehension that runs.
struct Rounds {
    /// (all rounds have one scope)
    code: Code,
    each: Rc<Each>,
    /// What the `for`s go through, down to the innermost that runs.
    running: Vec<Box<dyn Iterator<Item = Obj>>>,
}

impl Rounds {
    /// Sets the variables for the next round, unless there is none.
    fn go_on(&mut self) -> bool {
        while let Some(it) = self.running.last_mut() {
            let Some(x) = it.next() else {
                self.running.pop();
                continue;
            };
            let level = self.running.len();
            let l = &self.each.loops[level - 1];
            self.code.give(&l.target, x);
            if !l.ifs.iter().all(|x| self.code.test(x)) {
                continue;
            }
            match self.each.loops.get(level) {
                None => return true,
                Some(inner) => {
                    let over = self.code.value(&inner.over);
                    self.running.push(items(&over));
                }
            }
        }
        false
    }
}

// ---------------------------------------------------------------------------
// generators

/// The statements of a generator function whose only `yield`s are statements
/// of their own, inside of nothing but loops and `if`s.
pub(super) struct Simple(Block);

impl Simple {
    pub(super) fn of(body: &[N]) -> Option<Simple> {
        let simple = READY.get() != Ready::Never && body.iter().all(only_plain_yields);
        simple.then(|| Simple(body.iter().map(S::of).collect()))
    }
}

fn yields(n: &N) -> bool {
    let mut found = super::Found::default();
    found.node(n);
    found.yields
}

fn only_plain_yields(n: &N) -> bool {
    if !yields(n) {
        return true;
    }
    let node = n.borrow();
    let calm = |i, name| !yields(node.node_at(i, name));
    let block = |i, name| {
        let mut all = node.at(i, name).list().iter().filter_map(V::node);
        all.all(only_plain_yields)
    };
    match node.kind {
        Kind::ExprStmt => {
            let value = node.node_at(0, "value").borrow();
            value.kind == Kind::Yield && value.at(0, "value").node().is_none_or(|x| !yields(x))
        }
        Kind::If | Kind::While => calm(0, "test") && block(1, "body") && block(2, "orelse"),
        Kind::For => calm(1, "iter") && block(2, "body") && block(3, "orelse"),
        _ => false,
    }
}

/// The body of a function that is called again.
#[derive(Default)]
pub(super) struct Body {
    again: Cell<bool>,
    made: OnceCell<Block>,
}

impl Body {
    pub(super) fn get(&self, body: &[N]) -> Option<&[S]> {
        if self.made.get().is_none() && !is_time(false, &self.again) {
            return None;
        }
        let make = || body.iter().map(S::of).collect();
        Some(self.made.get_or_init(make))
    }
}

/// A place where a generator is.
enum At {
    /// The next statement of a block.
    Block(Block, usize),
    /// The loop that is this statement of a block, with what it goes through.
    For(Block, usize, Box<dyn Iterator<Item = Obj>>),
    While(Block, usize),
}

/// A generator that runs a [`Simple`] body.
pub(super) struct Running {
    code: Code,
    stack: Vec<At>,
    returned: Rc<RefCell<Obj>>,
}

impl Running {
    pub(super) fn new(code: Code, body: &Simple, returned: Rc<RefCell<Obj>>) -> Running {
        Running {
            code,
            stack: vec![At::Block(body.0.clone(), 0)],
            returned,
        }
    }

    /// Ends it, as an error does that comes to a `yield`: nothing here
    /// catches one.
    pub(super) fn end(&mut self) {
        self.stack.clear();
    }

    /// Runs up to the next `yield`; `None` at the end.
    pub(super) fn next(&mut self) -> Option<Obj> {
        let _frame = Frame::enter(false);
        // (an error leaves nothing on it)
        let mut stack = std::mem::take(&mut self.stack);
        let v = self.go_on(&mut stack);
        self.stack = stack;
        v
    }

    fn go_on(&mut self, stack: &mut Vec<At>) -> Option<Obj> {
        while let Some(top) = stack.last_mut() {
            let (block, i) = match top {
                At::Block(body, i) => {
                    if *i == body.len() {
                        stack.pop();
                        continue;
                    }
                    *i += 1;
                    (body.clone(), *i - 1)
                }
                At::For(block, i, over) => {
                    let S::For(target, _, body, after) = &block[*i] else {
                        unreachable!("it is a for");
                    };
                    let next = match over.next() {
                        Some(x) => {
                            self.code.give(target, x);
                            At::Block(body.clone(), 0)
                        }
                        None => {
                            let after = after.clone();
                            stack.pop();
                            At::Block(after, 0)
                        }
                    };
                    stack.push(next);
                    continue;
                }
                At::While(block, i) => {
                    rsympy_num::limit::tick();
                    let S::While(test, body, after) = &block[*i] else {
                        unreachable!("it is a while");
                    };
                    let next = if self.code.test(test) {
                        body.clone()
                    } else {
                        let after = after.clone();
                        stack.pop();
                        after
                    };
                    stack.push(At::Block(next, 0));
                    continue;
                }
            };
            let flow = match &block[i] {
                S::Yield(x) => {
                    return Some(x.as_ref().map_or(Obj::None, |x| self.code.value(x)));
                }
                S::If(test, yes, no) => {
                    let body = if self.code.test(test) { yes } else { no };
                    stack.push(At::Block(body.clone(), 0));
                    continue;
                }
                S::For(_, over, ..) => {
                    let over = self.code.value(over);
                    stack.push(At::For(block.clone(), i, items(&over)));
                    continue;
                }
                S::While(..) => {
                    stack.push(At::While(block.clone(), i));
                    continue;
                }
                s => self.code.step(s),
            };
            match flow.settled() {
                Flow::Next => {}
                Flow::Return(v) => {
                    *self.returned.borrow_mut() = v;
                    stack.clear();
                }
                // (up to the loop, and out of it if it ends)
                end => {
                    while let Some(At::Block(..)) = stack.last() {
                        stack.pop();
                    }
                    if matches!(end, Flow::Break) {
                        stack.pop();
                    }
                }
            }
        }
        None
    }
}
