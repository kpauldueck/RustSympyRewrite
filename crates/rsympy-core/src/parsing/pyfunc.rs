//! Python functions: a `lambda` in evaluated code, and the functions that
//! SymPy's own tests define and hand to it.
//!
//! [`PyLambda`] is such a function: its syntax tree, the names around it and
//! its default values. [`call`] runs it, with a [`Frame`] for its local
//! names. The expressions in it are the evaluator's ([`super::eval`]); this
//! module adds what only a function's body can have: statements, assigned
//! names, comprehensions, unpacking.
//!
//! What it does not run (classes, `with`, `match`, ...) raises `NotPortedYet`
//! when it is reached. A generator function runs to its end when it is
//! called, so one whose items have effects on each other is not modelled.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::error::{ErrorKind, SympyError, catch, not_ported, raise, reraise};

use super::ast::{Kind, N, V, kind};
use super::dispatch;
use super::eval::{self, Args, Evaluator, Names, call as call_obj, type_error, type_name};
use super::namespace::{self, Globals};
use super::parser::{parse_eval, parse_module};
use super::pyobj::{Obj, PyIter};

/// A Python function.
pub struct PyLambda {
    /// The source, for one that a test defines (`PyFunc_(1, source, ...)`).
    pub source: Option<Rc<str>>,
    pub name: String,
    params: Params,
    body: Body,
    /// What is assigned in the body.
    locals: HashSet<String>,
    globals: Rc<FunctionGlobals>,
    /// The functions around it.
    outer: Option<Rc<Frame>>,
    defaults: Vec<Obj>,
    kw_defaults: Vec<(String, Obj)>,
}

#[derive(Default)]
struct Params {
    /// Positional ones; the first `positional_only` have no keyword.
    names: Vec<String>,
    positional_only: usize,
    star: Option<String>,
    keyword_only: Vec<String>,
    star_star: Option<String>,
}

enum Body {
    /// Of a lambda.
    Expr(N),
    Block(Vec<N>),
}

/// What a function finds outside of itself.
pub enum FunctionGlobals {
    /// The `global_dict` of the code that the lambda is in.
    Code(Globals),
    /// The values of the names a recorded function uses.
    Names(RefCell<Vec<(String, Obj)>>),
}

/// The local names of a call.
pub struct Frame {
    values: RefCell<HashMap<String, Obj>>,
    /// The names that belong to this frame, with a value or without.
    names: HashSet<String>,
    outer: Option<Rc<Frame>>,
    globals: Rc<FunctionGlobals>,
    /// What `yield` gave.
    yielded: RefCell<Vec<Obj>>,
}

impl Frame {
    /// `LOAD_FAST`, `LOAD_DEREF` and `LOAD_GLOBAL`.
    pub(super) fn name(&self, id: &str) -> Obj {
        let mut frame = Some(self);
        while let Some(f) = frame {
            if f.names.contains(id) {
                return f.values.borrow().get(id).cloned().unwrap_or_else(|| {
                    // (NameError for the variable of a function around)
                    let kind = match std::ptr::eq(f, self) {
                        true => ErrorKind::UnboundLocalError,
                        false => ErrorKind::NameError,
                    };
                    raise(kind, format!("cannot access local variable '{id}'"))
                });
            }
            frame = f.outer.as_deref();
        }
        let global = match &*self.globals {
            FunctionGlobals::Code(Globals::Default(extra)) => (extra.get(id).cloned())
                .or_else(|| namespace::default_global_obj(id)),
            FunctionGlobals::Code(Globals::Custom(d)) => d.get(id).cloned(),
            FunctionGlobals::Names(v) => {
                (v.borrow().iter().find(|(k, _)| k == id)).map(|(_, v)| v.clone())
            }
        };
        if let Some(v) = global {
            return v;
        }
        match namespace::builtin(id) {
            Some(e) => Obj::from_entry(e),
            None => raise(ErrorKind::NameError, format!("name '{id}' is not defined")),
        }
    }

    fn set(&self, id: &str, v: Obj) {
        let mut frame = Some(self);
        while let Some(f) = frame {
            if f.names.contains(id) {
                f.values.borrow_mut().insert(id.to_string(), v);
                return;
            }
            // (`:=` in a comprehension, `nonlocal`)
            frame = f.outer.as_deref();
        }
        not_ported("a global statement in a Python function");
    }
}

// ---------------------------------------------------------------------------
// making functions

fn nodes(v: &V) -> Vec<N> {
    v.list().iter().filter_map(|n| n.node().cloned()).collect()
}

fn arg_name(n: &N) -> String {
    n.borrow().get("arg").str().expect("arg.arg").to_string()
}

fn params(args: &N) -> Params {
    let a = args.borrow();
    let names = |f: &str| nodes(a.get(f)).iter().map(arg_name).collect::<Vec<_>>();
    let mut all = names("posonlyargs");
    let positional_only = all.len();
    all.extend(names("args"));
    Params {
        names: all,
        positional_only,
        star: a.get("vararg").node().map(arg_name),
        keyword_only: names("kwonlyargs"),
        star_star: a.get("kwarg").node().map(arg_name),
    }
}

/// The names that a function's body assigns, without those of the functions
/// and comprehensions in it.
fn assigned(n: &N, out: &mut HashSet<String>, not: &mut HashSet<String>) {
    let node = n.borrow();
    let mut add = |v: &V| {
        if let Some(t) = v.str() {
            out.insert(t.to_string());
        }
    };
    match node.kind {
        Kind::Name if matches!(kind(&node.child("ctx")), Kind::Store | Kind::Del) => {
            add(node.get("id"));
        }
        Kind::FunctionDef | Kind::ClassDef => {
            add(node.get("name"));
            return;
        }
        Kind::Lambda => return,
        Kind::ListComp | Kind::SetComp | Kind::DictComp | Kind::GeneratorExp => {
            walrus(n, out);
            return;
        }
        Kind::ExceptHandler => add(node.get("name")),
        Kind::Import | Kind::ImportFrom => {
            for a in node.children("names") {
                let a = a.borrow();
                match a.get("asname").str() {
                    Some(t) => out.insert(t.to_string()),
                    None => {
                        let name = a.get("name").str().expect("alias.name");
                        out.insert(name.split('.').next().expect("one").to_string())
                    }
                };
            }
        }
        Kind::Global | Kind::Nonlocal => {
            not.extend(node.get("names").list().iter().filter_map(|v| v.str().map(str::to_string)));
        }
        _ => {}
    }
    for f in &node.fields {
        match f {
            V::Node(c) => assigned(c, out, not),
            V::List(v) => v.iter().filter_map(V::node).for_each(|c| assigned(c, out, not)),
            _ => {}
        }
    }
}

/// The targets of `:=` in a comprehension belong to the function around it.
fn walrus(n: &N, out: &mut HashSet<String>) {
    let node = n.borrow();
    if node.kind == Kind::NamedExpr
        && let Some(id) = node.child("target").borrow().get("id").str()
    {
        out.insert(id.to_string());
    }
    for f in &node.fields {
        match f {
            V::Node(c) => walrus(c, out),
            V::List(v) => v.iter().filter_map(V::node).for_each(|c| walrus(c, out)),
            _ => {}
        }
    }
}

fn is_generator(n: &N) -> bool {
    let node = n.borrow();
    match node.kind {
        Kind::Yield | Kind::YieldFrom => return true,
        Kind::FunctionDef | Kind::Lambda | Kind::ClassDef => return false,
        _ => {}
    }
    node.fields.iter().any(|f| match f {
        V::Node(c) => is_generator(c),
        V::List(v) => v.iter().filter_map(V::node).any(is_generator),
        _ => false,
    })
}

/// The function of a `Lambda` or `FunctionDef` node.
fn make(
    n: &N,
    globals: Rc<FunctionGlobals>,
    outer: Option<Rc<Frame>>,
    defaults: Vec<Obj>,
    kw_defaults: Vec<(String, Obj)>,
) -> PyLambda {
    let node = n.borrow();
    let params = params(&node.child("args"));
    let (name, body) = match node.kind {
        Kind::Lambda => ("<lambda>".to_string(), Body::Expr(node.child("body"))),
        _ => (
            node.get("name").str().expect("a name").to_string(),
            Body::Block(node.children("body")),
        ),
    };
    let (mut locals, mut not) = (HashSet::new(), HashSet::new());
    match &body {
        Body::Expr(e) => assigned(e, &mut locals, &mut not),
        Body::Block(v) => v.iter().for_each(|s| assigned(s, &mut locals, &mut not)),
    }
    locals.retain(|n| !not.contains(n));
    let all = params.names.iter().chain(&params.star).chain(&params.keyword_only);
    locals.extend(all.chain(&params.star_star).cloned());
    PyLambda {
        source: None,
        name,
        params,
        body,
        locals,
        globals,
        outer,
        defaults,
        kw_defaults,
    }
}

/// The default values in an `arguments` node, evaluated by `eval`.
fn defaults(args: &N, mut eval: impl FnMut(&N) -> Obj) -> (Vec<Obj>, Vec<(String, Obj)>) {
    let a = args.borrow();
    let positional = a.children("defaults").iter().map(&mut eval).collect();
    let names = a.children("kwonlyargs");
    let keyword = (names.iter().zip(a.get("kw_defaults").list()))
        .filter_map(|(n, v)| Some((arg_name(n), eval(v.node()?))))
        .collect();
    (positional, keyword)
}

/// A recorded function: `PyFunc_(n, source, names, defaults, kw_defaults)`.
/// Its names are filled in later, because it can be one of them.
pub fn from_source(source: &str, names: Vec<(String, Obj)>) -> PyLambda {
    let lambda = source.starts_with("lambda");
    let n = match lambda {
        true => parse_eval(source).borrow().child("body"),
        false => parse_module(source).borrow().children("body").swap_remove(0),
    };
    if !matches!(kind(&n), Kind::Lambda | Kind::FunctionDef) {
        not_ported(format!("a {} as a Python function", kind(&n).name()));
    }
    let globals = Rc::new(FunctionGlobals::Names(RefCell::new(names)));
    PyLambda {
        source: Some(source.into()),
        ..make(&n, globals, None, vec![], vec![])
    }
}

impl PyLambda {
    /// The names of a recorded function and their values.
    pub fn names(&self) -> Option<&RefCell<Vec<(String, Obj)>>> {
        match &*self.globals {
            FunctionGlobals::Names(v) if self.source.is_some() => Some(v),
            _ => None,
        }
    }

    pub fn with_defaults(self, defaults: Vec<Obj>, kw_defaults: Vec<(String, Obj)>) -> PyLambda {
        PyLambda { defaults, kw_defaults, ..self }
    }

    pub fn defaults(&self) -> (&[Obj], &[(String, Obj)]) {
        (&self.defaults, &self.kw_defaults)
    }

    /// The names of the positional parameters, and whether there is a
    /// `*args` (`inspect.signature`).
    pub fn positional(&self) -> (&[String], bool) {
        (&self.params.names, self.params.star.is_some())
    }

    fn bind(&self, args: Args) -> HashMap<String, Obj> {
        let p = &self.params;
        let fail = |what: String| -> ! { type_error(format!("{}() {what}", self.name)) };
        let mut out = HashMap::new();
        let mut pos = args.pos.into_iter();
        for n in &p.names {
            match pos.next() {
                Some(v) => out.insert(n.clone(), v),
                None => break,
            };
        }
        let rest: Vec<Obj> = pos.collect();
        match &p.star {
            Some(star) => {
                out.insert(star.clone(), Obj::tuple(rest));
            }
            None if !rest.is_empty() => fail("takes fewer positional arguments".into()),
            None => {}
        }
        let mut extra = Vec::new();
        for (k, v) in args.kw {
            let known = p.names[p.positional_only..].contains(&k) || p.keyword_only.contains(&k);
            if known {
                if out.contains_key(&k) {
                    fail(format!("got multiple values for argument '{k}'"));
                }
                out.insert(k, v);
            } else if p.star_star.is_some() {
                extra.push((Obj::str(&k), v));
            } else {
                fail(format!("got an unexpected keyword argument '{k}'"));
            }
        }
        if let Some(n) = &p.star_star {
            out.insert(n.clone(), Obj::Dict(Rc::new(RefCell::new(extra))));
        }
        let first = p.names.len() - self.defaults.len().min(p.names.len());
        for (i, n) in p.names.iter().enumerate() {
            if !out.contains_key(n) {
                match i.checked_sub(first) {
                    Some(d) => out.insert(n.clone(), self.defaults[d].clone()),
                    None => fail(format!("missing a required positional argument: '{n}'")),
                };
            }
        }
        for n in &p.keyword_only {
            if !out.contains_key(n) {
                match self.kw_defaults.iter().find(|(k, _)| k == n) {
                    Some((_, v)) => out.insert(n.clone(), v.clone()),
                    None => fail(format!("missing a required keyword-only argument: '{n}'")),
                };
            }
        }
        out
    }
}

/// How many calls may be open. (Python's limit is 1000 frames of any kind;
/// what this many need of the stack is not much.)
const DEPTH: usize = 200;

thread_local! {
    static OPEN: Cell<usize> = const { Cell::new(0) };
}

struct Open;

impl Drop for Open {
    fn drop(&mut self) {
        OPEN.with(|d| d.set(d.get() - 1));
    }
}

/// `f(*args, **kwargs)`.
pub(super) fn call(f: &PyLambda, args: Args) -> Obj {
    let frame = Rc::new(Frame {
        values: RefCell::new(f.bind(args)),
        names: f.locals.clone(),
        outer: f.outer.clone(),
        globals: f.globals.clone(),
        yielded: RefCell::default(),
    });
    OPEN.with(|d| d.set(d.get() + 1));
    let _open = Open;
    if OPEN.with(Cell::get) > DEPTH {
        not_ported("deep recursion of a Python function");
    }
    match &f.body {
        Body::Expr(e) => expression(&frame, e),
        Body::Block(body) => {
            let value = match block(&frame, body) {
                Flow::Return(v) => v,
                _ => Obj::None,
            };
            if body.iter().any(is_generator) {
                let v = frame.yielded.take();
                return Obj::Iter(Rc::new(PyIter::new(v.into_iter())));
            }
            value
        }
    }
}

/// The function of a `lambda` in `names`.
pub(super) fn lambda(ev: &mut Evaluator<'_>, n: &N) -> Obj {
    let args = n.borrow().child("args");
    let (pos, kw) = defaults(&args, |d| ev.eval(d));
    let (globals, outer) = match &ev.names {
        Names::Code(ns) => (Rc::new(FunctionGlobals::Code(ns.global.clone())), None),
        Names::Function(f) => (f.globals.clone(), Some(f.clone())),
    };
    Obj::Lambda(Rc::new(make(n, globals, outer, pos, kw)))
}

// ---------------------------------------------------------------------------
// statements

enum Flow {
    Next,
    Break,
    Continue,
    Return(Obj),
}

fn expression(frame: &Rc<Frame>, n: &N) -> Obj {
    let names = Names::Function(frame.clone());
    Evaluator { names }.eval(n)
}

fn block(frame: &Rc<Frame>, body: &[N]) -> Flow {
    for s in body {
        match statement(frame, s) {
            Flow::Next => {}
            flow => return flow,
        }
    }
    Flow::Next
}

thread_local! {
    /// The exceptions that `except` clauses handle now.
    static HANDLED: RefCell<Vec<SympyError>> = const { RefCell::new(Vec::new()) };
}

fn statement(frame: &Rc<Frame>, n: &N) -> Flow {
    let node = n.borrow();
    let value = |f: &str| node.get(f).node().map(|e| expression(frame, e));
    match node.kind {
        Kind::Return => return Flow::Return(value("value").unwrap_or(Obj::None)),
        Kind::Pass | Kind::Global | Kind::Nonlocal => {}
        Kind::Break => return Flow::Break,
        Kind::Continue => return Flow::Continue,
        Kind::ExprStmt => {
            value("value");
        }
        Kind::Assign => {
            let v = value("value").expect("a value");
            for t in node.children("targets") {
                assign(frame, &t, v.clone());
            }
        }
        Kind::AnnAssign => {
            if let Some(v) = value("value") {
                assign(frame, &node.child("target"), v);
            }
        }
        Kind::AugAssign => {
            let (target, by) = (node.child("target"), node.child("value"));
            aug_assign(frame, &target, kind(&node.child("op")), &by);
        }
        Kind::If => {
            let test = value("test").expect("a test").truthy();
            return block(frame, &node.children(if test { "body" } else { "orelse" }));
        }
        Kind::For | Kind::While => {
            let (body, target) = (node.children("body"), node.kind == Kind::For);
            let mut items = target.then(|| {
                let v = iterate(&value("iter").expect("an iterable"));
                v.into_iter()
            });
            let mut turns = 0usize;
            loop {
                match &mut items {
                    Some(items) => match items.next() {
                        Some(v) => assign(frame, &node.child("target"), v),
                        None => break,
                    },
                    None if !value("test").expect("a test").truthy() => break,
                    None => {}
                }
                turns += 1;
                if turns > 1 << 22 {
                    not_ported("a very long loop in a Python function");
                }
                match block(frame, &body) {
                    Flow::Break => return Flow::Next,
                    r @ Flow::Return(_) => return r,
                    _ => {}
                }
            }
            return block(frame, &node.children("orelse"));
        }
        Kind::Raise => {
            let Some(exc) = node.get("exc").node() else {
                match HANDLED.with(|h| h.borrow().last().cloned()) {
                    Some(e) => reraise(e),
                    None => raise(ErrorKind::RuntimeError, "No active exception to reraise"),
                }
            };
            let (class, message) = match kind(exc) {
                Kind::Call => {
                    let call = exc.borrow();
                    for a in call.children("args") {
                        expression(frame, &a);
                    }
                    (expression(frame, &call.child("func")), "raised by a test's function")
                }
                _ => (expression(frame, exc), ""),
            };
            raise(exception(&class), message);
        }
        Kind::Assert => {
            if !value("test").expect("a test").truthy() {
                raise(ErrorKind::AssertionError, "");
            }
        }
        Kind::Try => return try_statement(frame, n),
        Kind::FunctionDef => {
            if !node.children("decorator_list").is_empty() {
                not_ported("a decorated function in a Python function");
            }
            let (pos, kw) = defaults(&node.child("args"), |d| expression(frame, d));
            let f = make(n, frame.globals.clone(), Some(frame.clone()), pos, kw);
            let name = f.name.clone();
            frame.set(&name, Obj::Lambda(Rc::new(f)));
        }
        Kind::ImportFrom => {
            let module = match (node.get("module").str(), node.get("level")) {
                (Some(m), V::Int(0) | V::None) => m.to_string(),
                _ => not_ported("a relative import in a Python function"),
            };
            for a in node.children("names") {
                let a = a.borrow();
                let name = a.get("name").str().expect("alias.name");
                let v = match (module.as_str(), namespace::default_global_obj(name)) {
                    ("sympy", Some(v)) => v,
                    _ => {
                        let class = name.starts_with(|c: char| c.is_ascii_uppercase());
                        dispatch::object(&format!("{module}.{name}"), class)
                    }
                };
                frame.set(a.get("asname").str().unwrap_or(name), v);
            }
        }
        k => not_ported(format!("a {} statement in a Python function", k.name())),
    }
    Flow::Next
}

/// The kind of an exception class.
fn exception(class: &Obj) -> ErrorKind {
    let Obj::Entry(e) = class else {
        not_ported("raising a value")
    };
    let name = e.target.rsplit('.').next().expect("a name");
    ErrorKind::from_python_name(name)
        .unwrap_or_else(|| not_ported(format!("the exception {}", e.target)))
}

fn try_statement(frame: &Rc<Frame>, n: &N) -> Flow {
    let node = n.borrow();
    let run = |f: &str| block(frame, &node.children(f));
    let result = catch(|| run("body"));
    let result = match result {
        Ok(Flow::Next) => catch(|| run("orelse")),
        Err(e) if e.kind != ErrorKind::NotPortedYet => {
            match node.children("handlers").iter().find(|h| handles(frame, h, &e)) {
                None => Err(e),
                Some(h) => {
                    let h = h.borrow();
                    if let Some(name) = h.get("name").str() {
                        frame.set(name, dispatch::object("sympy.a caught exception", false));
                    }
                    HANDLED.with(|v| v.borrow_mut().push(e));
                    let r = catch(|| block(frame, &h.children("body")));
                    HANDLED.with(|v| v.borrow_mut().pop());
                    r
                }
            }
        }
        r => r,
    };
    match run("finalbody") {
        Flow::Next => result.unwrap_or_else(|e| reraise(e)),
        // (it wins over what happened before)
        flow => match result {
            Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
            _ => flow,
        },
    }
}

fn handles(frame: &Rc<Frame>, handler: &N, e: &SympyError) -> bool {
    let handler = handler.borrow();
    let Some(class) = handler.get("type").node() else {
        return true;
    };
    let classes = match expression(frame, class) {
        Obj::Tuple(t) => t.to_vec(),
        o => vec![o],
    };
    classes.iter().any(|c| match c {
        Obj::Entry(c) if matches!(c.target, "builtins.Exception" | "builtins.BaseException") => true,
        c => e.kind.is_subclass_of(exception(c)),
    })
}

fn assign(frame: &Rc<Frame>, target: &N, v: Obj) {
    let node = target.borrow();
    match node.kind {
        Kind::Name => frame.set(node.get("id").str().expect("Name.id"), v),
        Kind::Tuple | Kind::List => {
            let targets = node.children("elts");
            let mut v = iterate(&v);
            let star = targets.iter().position(|t| kind(t) == Kind::Starred);
            let enough = match star {
                Some(_) => v.len() + 1 >= targets.len(),
                None => v.len() == targets.len(),
            };
            if !enough {
                raise(ErrorKind::ValueError, "not as many values to unpack as expected");
            }
            if let Some(i) = star {
                let after = targets.len() - i - 1;
                let middle: Vec<Obj> = v.drain(i..v.len() - after).collect();
                v.insert(i, Obj::list(middle));
            }
            for (t, v) in targets.iter().zip(v) {
                assign(frame, t, v);
            }
        }
        Kind::Starred => assign(frame, &node.child("value"), v),
        Kind::Subscript => {
            let obj = expression(frame, &node.child("value"));
            let index = expression(frame, &node.child("slice"));
            set_item(&obj, &index, v);
        }
        k => not_ported(format!("assignment to a {} in a Python function", k.name())),
    }
}

fn aug_assign(frame: &Rc<Frame>, target: &N, op: Kind, value: &N) {
    let node = target.borrow();
    let change = |old: Obj, v: Obj| match (op, &old, &v) {
        // list.__iadd__
        (Kind::Add, Obj::List(l), _) => {
            let v = iterate(&v);
            l.borrow_mut().extend(v);
            old
        }
        (_, Obj::Set(_) | Obj::Dict(_), _) => not_ported("a set or dict changed in place"),
        _ => eval::binop(op, &old, &v),
    };
    match node.kind {
        Kind::Name => {
            let id = node.get("id").str().expect("Name.id");
            let old = frame.name(id);
            frame.set(id, change(old, expression(frame, value)));
        }
        Kind::Subscript => {
            let obj = expression(frame, &node.child("value"));
            let index = expression(frame, &node.child("slice"));
            let old = eval::subscript(&obj, &index);
            set_item(&obj, &index, change(old, expression(frame, value)));
        }
        k => not_ported(format!("an assignment to a {} in a Python function", k.name())),
    }
}

/// `obj[index] = v`.
fn set_item(obj: &Obj, index: &Obj, v: Obj) {
    match obj {
        Obj::List(l) => {
            let mut l = l.borrow_mut();
            let Some(i) = eval::index(index).and_then(|i| i.as_i64()) else {
                not_ported("setting a slice of a list");
            };
            let i = if i < 0 { i + l.len() as i64 } else { i };
            match usize::try_from(i).ok().filter(|i| *i < l.len()) {
                Some(i) => l[i] = v,
                None => raise(ErrorKind::IndexError, "list assignment index out of range"),
            }
        }
        Obj::Dict(d) => {
            eval::check_hashable(index);
            let mut d = d.borrow_mut();
            match d.iter_mut().find(|(k, _)| eval::py_eq(k, index)) {
                Some(slot) => slot.1 = v,
                None => d.push((index.clone(), v)),
            }
        }
        obj => {
            dispatch::set_subscript(obj, index, &v);
        }
    }
}

/// The items of `for x in o`.
fn iterate(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Set(v) | Obj::FrozenSet(v) if v.len() > 1 => {
            not_ported("the order of a set in a Python function")
        }
        Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Complex(..)
        | Obj::Lambda(_) => type_error(format!("'{}' object is not iterable", type_name(o))),
        o => dispatch::iterate(o),
    }
}

// ---------------------------------------------------------------------------
// the expressions that only a function can have here

/// The value of a node that the evaluator has no rule for.
pub(super) fn special(ev: &mut Evaluator<'_>, n: &N) -> Obj {
    let node = n.borrow();
    let Names::Function(frame) = &ev.names else {
        unreachable!("check() lets no {} through", node.kind.name())
    };
    let frame = frame.clone();
    match node.kind {
        Kind::NamedExpr => {
            let v = ev.eval(&node.child("value"));
            let target = node.child("target");
            let target = target.borrow();
            let id = target.get("id").str().expect("Name.id");
            // (a comprehension's own names are not assigned like this)
            frame.set(id, v.clone());
            v
        }
        Kind::ListComp | Kind::SetComp | Kind::GeneratorExp => {
            let mut out = Vec::new();
            comprehension(&frame, &node.children("generators"), &mut |f| {
                out.push(expression(f, &node.child("elt")));
            });
            match node.kind {
                Kind::ListComp => Obj::list(out),
                Kind::SetComp => eval::new_set(out),
                _ => Obj::Iter(Rc::new(PyIter::new(out.into_iter()))),
            }
        }
        Kind::DictComp => {
            let mut out = Vec::new();
            comprehension(&frame, &node.children("generators"), &mut |f| {
                let k = expression(f, &node.child("key"));
                out.push((k, expression(f, &node.child("value"))));
            });
            eval::new_dict(out)
        }
        Kind::Yield => {
            let v = node.get("value").node().map_or(Obj::None, |v| ev.eval(v));
            frame.yielded.borrow_mut().push(v);
            Obj::None
        }
        Kind::YieldFrom => {
            let v = iterate(&ev.eval(&node.child("value")));
            frame.yielded.borrow_mut().extend(v);
            Obj::None
        }
        Kind::JoinedStr => {
            let mut out = String::new();
            for part in node.children("values") {
                let p = part.borrow();
                let v = match p.kind {
                    Kind::FormattedValue => ev.eval(&p.child("value")),
                    _ => ev.eval(&part),
                };
                if p.kind == Kind::FormattedValue && p.get("format_spec").node().is_some() {
                    not_ported("a format in an f-string");
                }
                let how = match p.kind {
                    Kind::FormattedValue if matches!(p.get("conversion"), V::Int(114)) => "repr",
                    _ => "str",
                };
                let how = dispatch::object(&format!("builtins.{how}"), false);
                match call_obj(&how, vec![v], vec![]) {
                    Obj::Str(t) => out.push_str(&t),
                    _ => not_ported("the text of this object"),
                }
            }
            Obj::str(&out)
        }
        k => not_ported(format!("a {} expression in a Python function", k.name())),
    }
}

fn comprehension(frame: &Rc<Frame>, generators: &[N], each: &mut dyn FnMut(&Rc<Frame>)) {
    let (mut names, mut not) = (HashSet::new(), HashSet::new());
    for g in generators {
        assigned(&g.borrow().child("target"), &mut names, &mut not);
    }
    let inner = Rc::new(Frame {
        values: RefCell::default(),
        names,
        outer: Some(frame.clone()),
        globals: frame.globals.clone(),
        yielded: RefCell::default(),
    });
    let first = generators[0].borrow().child("iter");
    let first = iterate(&expression(frame, &first));
    level(&inner, generators, first, each);
}

fn level(frame: &Rc<Frame>, gens: &[N], items: Vec<Obj>, each: &mut dyn FnMut(&Rc<Frame>)) {
    let g = gens[0].borrow();
    for v in items {
        assign(frame, &g.child("target"), v);
        if !(g.children("ifs").iter()).all(|c| expression(frame, c).truthy()) {
            continue;
        }
        match gens.get(1) {
            Some(next) => {
                let items = iterate(&expression(frame, &next.borrow().child("iter")));
                level(frame, &gens[1..], items, each);
            }
            None => each(frame),
        }
    }
}

/// The arguments of a `Call` node, with `*args` and `**kwargs`.
pub(super) fn arguments(ev: &mut Evaluator<'_>, n: &N) -> (Vec<Obj>, Vec<(String, Obj)>) {
    let node = n.borrow();
    let mut pos = Vec::new();
    for a in node.children("args") {
        match kind(&a) {
            Kind::Starred => pos.extend(iterate(&ev.eval(&a.borrow().child("value")))),
            _ => pos.push(ev.eval(&a)),
        }
    }
    let mut kw: Vec<(String, Obj)> = Vec::new();
    for k in node.children("keywords") {
        let k = k.borrow();
        let v = ev.eval(&k.child("value"));
        let more = match k.get("arg").str() {
            Some(name) => vec![(name.to_string(), v)],
            None => match &v {
                Obj::Dict(d) => (d.borrow().iter())
                    .map(|(k, v)| match k {
                        Obj::Str(k) => (k.to_string(), v.clone()),
                        _ => type_error("keywords must be strings"),
                    })
                    .collect(),
                _ => not_ported("** with what is no dict"),
            },
        };
        for (name, v) in more {
            if kw.iter().any(|(k, _)| *k == name) {
                type_error(format!("got multiple values for keyword argument '{name}'"));
            }
            kw.push((name, v));
        }
    }
    (pos, kw)
}

/// The items of a list, tuple or set display, some of them `*items`.
pub(super) fn elements(ev: &mut Evaluator<'_>, elts: &[N]) -> Vec<Obj> {
    let mut out = Vec::new();
    for e in elts {
        match kind(e) {
            Kind::Starred => out.extend(iterate(&ev.eval(&e.borrow().child("value")))),
            _ => out.push(ev.eval(e)),
        }
    }
    out
}

/// `obj.name(*args)` for the methods of Python's own containers and strings
/// that functions use; `None` for the others.
pub(super) fn container_method(obj: &Obj, name: &str, args: &[Obj]) -> Option<Obj> {
    let int = |i: usize| Obj::Int((i as i64).into());
    let find = |v: &[Obj], x: &Obj| v.iter().position(|y| eval::py_eq(y, x));
    Some(match (obj, name, args) {
        (Obj::List(l), "append", [x]) => {
            l.borrow_mut().push(x.clone());
            Obj::None
        }
        (Obj::List(l), "extend", [x]) => {
            let v = iterate(x);
            l.borrow_mut().extend(v);
            Obj::None
        }
        (Obj::List(l), "insert", [i, x]) => {
            let mut l = l.borrow_mut();
            let n = l.len() as i64;
            let i = eval::index(i)?.as_i64()?;
            let i = if i < 0 { (i + n).max(0) } else { i.min(n) };
            l.insert(i as usize, x.clone());
            Obj::None
        }
        (Obj::List(l), "pop", [] | [_]) => {
            let mut l = l.borrow_mut();
            let n = l.len() as i64;
            let i = args.first().map_or(Some(-1), |i| eval::index(i)?.as_i64())?;
            let i = if i < 0 { i + n } else { i };
            if !(0..n).contains(&i) {
                raise(ErrorKind::IndexError, "pop index out of range");
            }
            l.remove(i as usize)
        }
        (Obj::List(l), "reverse", []) => {
            l.borrow_mut().reverse();
            Obj::None
        }
        (Obj::List(_) | Obj::Tuple(_), "index", [x]) => match find(&iterate(obj), x) {
            Some(i) => int(i),
            None => raise(ErrorKind::ValueError, "is not in list"),
        },
        (Obj::List(_) | Obj::Tuple(_), "count", [x]) => {
            int(iterate(obj).iter().filter(|y| eval::py_eq(y, x)).count())
        }
        (Obj::Dict(d), "keys", []) => Obj::list(d.borrow().iter().map(|p| p.0.clone()).collect()),
        (Obj::Dict(d), "values", []) => Obj::list(d.borrow().iter().map(|p| p.1.clone()).collect()),
        (Obj::Dict(d), "items", []) => {
            let pair = |(k, v): &(Obj, Obj)| Obj::tuple(vec![k.clone(), v.clone()]);
            Obj::list(d.borrow().iter().map(pair).collect())
        }
        (Obj::Dict(d), "get", [k] | [k, _]) => {
            let d = d.borrow();
            match d.iter().find(|(x, _)| eval::py_eq(x, k)) {
                Some((_, v)) => v.clone(),
                None => args.get(1).cloned().unwrap_or(Obj::None),
            }
        }
        (Obj::Str(s), "join", [v]) => {
            let parts: Vec<String> = iterate(v)
                .iter()
                .map(|x| match x {
                    Obj::Str(t) => t.to_string(),
                    x => type_error(format!("expected str instance, {} found", type_name(x))),
                })
                .collect();
            Obj::str(&parts.join(s))
        }
        (Obj::Str(s), "startswith", [Obj::Str(t)]) => Obj::Bool(s.starts_with(&**t)),
        (Obj::Str(s), "endswith", [Obj::Str(t)]) => Obj::Bool(s.ends_with(&**t)),
        (Obj::Str(s), "replace", [Obj::Str(a), Obj::Str(b)]) => Obj::str(&s.replace(&**a, b)),
        (Obj::Str(s), "upper", []) if s.is_ascii() => Obj::str(&s.to_uppercase()),
        (Obj::Str(s), "lower", []) if s.is_ascii() => Obj::str(&s.to_lowercase()),
        _ => return None,
    })
}
