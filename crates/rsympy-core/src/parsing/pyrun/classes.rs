//! Classes that Python code defines, and their objects.
//!
//! An object of such a class is an [`Instance`] whose class is the
//! [`PyClass`]. The interpreter answers for everything such an object does:
//! it looks a name up as Python does, through the classes that the code
//! defines, and what a SymPy base class would have to do is
//! `NotPortedYet`.

use rsympy_num::InOrder;
use std::cell::{Cell, OnceCell, RefCell, RefMut};
use std::collections::HashMap;
use std::hash::BuildHasherDefault;
use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::FxHasher;
use crate::generated::{CLASSES, ClassId as C, Tag};
use crate::parsing::ast::{self, Kind, N};
use crate::parsing::calls;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, type_error, type_name};
use crate::parsing::instance::{Instance, Member, ObjClass, class_row};
use crate::parsing::matobj;
use crate::parsing::namespace::NsKind;
use crate::parsing::protocol;
use crate::parsing::pyobj::{Obj, PyIter};
use crate::physics::vector::functions;
use crate::relational::CmpOp;

use super::predicates;
use super::{Code, Flow, Function, Native, PyObj, Scope, ScopeKind};
use super::{class_nodes, derived, library, matrices, metaclass, multidispatch, values};
use crate::parsing::printers;

/// A class made by a `class` statement.
pub struct PyClass {
    pub name: String,
    pub bases: Vec<Obj>,
    attributes: RefCell<Vec<(String, Obj)>>,
    /// The source and the names it was made with, for a class that
    /// [`class`] made.
    pub source: Option<(String, Vec<(String, Obj)>)>,
    /// The scope around the class statement.
    outer: Rc<Scope>,
    /// Whether its metaclass is `Singleton`, itself or by inheritance.
    singleton: bool,
    /// Its class, if that is one of Python code and not `type`.
    pub(super) meta: Option<Rc<PyClass>>,
    /// Whether its metaclass was given as `ABCMeta`.
    pub(super) abstract_: bool,
    path: OnceCell<&'static str>,
    /// Its `__mro__` behind itself.
    inherited: OnceCell<Vec<Obj>>,
    known: OnceCell<Known>,
    found: RefCell<Lookups>,
}

/// What an object of the class is made as.
struct Known {
    /// The class of the nodes for its objects.
    node: Option<C>,
    /// The printer of SymPy that the class derives from.
    printer: Option<&'static str>,
    /// Whether nothing but `object` is behind the classes of Python code.
    only_object: bool,
    /// Whether `ABC` or `ABCMeta` is behind it.
    may_be_abstract: bool,
}

/// What [`find`] found, and the [`CHANGES`] when it did.
#[derive(Default)]
struct Lookups {
    at: u64,
    names: HashMap<String, Found, BuildHasherDefault<FxHasher>>,
    /// The attributes that setting them only puts into the object.
    stored: Vec<String>,
    /// What [`only_init`] gives.
    init: Option<Option<Rc<super::Function>>>,
}

thread_local! {
    /// How often an attribute of any class was set or deleted.
    static CHANGES: Cell<u64> = const { Cell::new(0) };
    /// The classes that `S` got from Python code, each with its object once
    /// it is made.
    static SINGLETONS: RefCell<Vec<(Rc<PyClass>, Option<Obj>)>> = const { RefCell::new(Vec::new()) };
}

/// What an attribute was where it was last looked up, for one place in the
/// code: the class of the object, by address, and the [`CHANGES`] then.
#[derive(Default)]
pub(super) struct Seen {
    class: Cell<usize>,
    at: Cell<u64>,
    what: RefCell<Kept>,
    /// Its place among the attributes of the object.
    place: Cell<usize>,
}

#[derive(Default)]
enum Kept {
    /// The class has nothing of this name.
    Free,
    /// A function of the class.
    Method(Rc<super::Function>),
    /// Setting it only puts it into the object.
    Stored,
    #[default]
    Other,
}

impl Seen {
    fn knows(&self, c: &Rc<PyClass>) -> bool {
        self.class.get() == Rc::as_ptr(c) as usize && self.at.get() == CHANGES.get()
    }

    fn learn(&self, c: &Rc<PyClass>, what: Kept) {
        self.class.set(Rc::as_ptr(c) as usize);
        self.at.set(CHANGES.get());
        self.what.replace(what);
    }

    /// `o.name`, where an object of Python code's class holds it.
    pub(super) fn attribute(&self, o: &Obj, name: &str) -> Option<Obj> {
        let Obj::Inst(i) = o else { return None };
        let ObjClass::Python(class) = &i.class else {
            return None;
        };
        if !self.knows(class) {
            let free = !name.starts_with("__") && matches!(find(class, name, None), Found::Nothing);
            self.learn(class, if free { Kept::Free } else { Kept::Other });
        }
        match *self.what.borrow() {
            Kept::Free => i.find_near(name, &self.place),
            _ => None,
        }
    }

    /// Shows `f` what [`Self::attribute`] found before.
    #[inline]
    pub(super) fn look(&self, o: &Obj, name: &'static str, f: &mut dyn FnMut(&Obj)) -> bool {
        let Obj::Inst(i) = o else { return false };
        let ObjClass::Python(class) = &i.class else {
            return false;
        };
        self.knows(class)
            && matches!(*self.what.borrow(), Kept::Free)
            && i.look(name, self.place.get(), f)
    }

    /// `a op b` for two objects of one class of Python code that has a
    /// function for it.
    pub(super) fn operator(&self, op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
        let (Obj::Inst(x), Obj::Inst(y)) = (a, b) else {
            return None;
        };
        let (ObjClass::Python(class), ObjClass::Python(other)) = (&x.class, &y.class) else {
            return None;
        };
        if !Rc::ptr_eq(class, other) || op == Kind::Pow {
            return None;
        }
        if !self.knows(class) {
            let what = match find(class, special_names(op).0, None) {
                Found::Own(Obj::Lambda(f)) if class.known().only_object => Kept::Method(f),
                _ => Kept::Other,
            };
            self.learn(class, what);
        }
        let f = match &*self.what.borrow() {
            Kept::Method(f) => f.clone(),
            _ => return None,
        };
        let v = eval::call(&Obj::Lambda(f), vec![a.clone(), b.clone()], vec![]);
        if !matches!(&v, Obj::Entry(e) if e.target.contains("NotImplemented")) {
            return Some(v);
        }
        match special(b, special_names(op).1, vec![a.clone()]) {
            None => eval::unsupported(op, a, b),
            v => v,
        }
    }

    /// [`own_method`].
    pub(super) fn method(&self, o: &Obj, name: &str) -> Option<Rc<super::Function>> {
        let Obj::Inst(i) = o else { return None };
        let ObjClass::Python(class) = &i.class else {
            return None;
        };
        if !self.knows(class) {
            let what = match find(class, name, None) {
                Found::Own(Obj::Lambda(f)) if !name.starts_with("__") => Kept::Method(f),
                _ => Kept::Other,
            };
            self.learn(class, what);
        }
        match &*self.what.borrow() {
            Kept::Method(f) if i.find(name).is_none() => Some(f.clone()),
            _ => None,
        }
    }

    /// `o.name = v`, if that only puts it into the object; or gives `v` back.
    pub(super) fn set(&self, o: &Obj, name: &'static str, v: Obj) -> Result<(), Obj> {
        let Obj::Inst(i) = o else { return Err(v) };
        let ObjClass::Python(class) = &i.class else {
            return Err(v);
        };
        if !self.knows(class) {
            let known = class.found.borrow();
            if known.at != CHANGES.get() || !known.stored.iter().any(|n| n == name) {
                return Err(v);
            }
            drop(known);
            self.learn(class, Kept::Stored);
        }
        i.set_near(name, v, &self.place);
        Ok(())
    }
}

/// Forgets the singletons of Python code.
pub(super) fn reset() {
    SINGLETONS.take();
}

/// `S.name` for a class of Python code.
pub(crate) fn singleton(name: &str) -> Option<Obj> {
    let found =
        |s: &Vec<(Rc<PyClass>, _)>| s.iter().rfind(|c| c.0.name == name).map(|c| c.0.clone());
    let c = SINGLETONS.with_borrow(found)?;
    Some(new(&c, Args::new(vec![], vec![])))
}

impl PyClass {
    pub(super) fn new(
        name: &str,
        bases: Vec<Obj>,
        attributes: Vec<(String, Obj)>,
        outer: Option<Rc<Scope>>,
        meta: Option<Rc<PyClass>>,
        abstract_: bool,
    ) -> PyClass {
        // (it may have the address of one that is gone)
        CHANGES.set(CHANGES.get() + 1);
        let outer = outer.unwrap_or_else(|| Scope::module(vec![]));
        outer.catch();
        PyClass {
            name: name.to_string(),
            bases,
            attributes: RefCell::new(attributes),
            source: None,
            outer,
            singleton: false,
            meta,
            abstract_,
            path: OnceCell::new(),
            inherited: OnceCell::new(),
            known: OnceCell::new(),
            found: RefCell::default(),
        }
    }

    /// Its name with a module, for the tables of classes.
    pub(in crate::parsing) fn path(&self) -> &'static str {
        (self.path).get_or_init(|| crate::py::intern(&format!("test.{}", self.name)))
    }

    /// `cls.__name__`.
    pub(super) fn shown_name(&self) -> Rc<str> {
        match self.own("__name__") {
            Some(Obj::Str(s)) => s,
            _ => Rc::from(self.name.as_str()),
        }
    }

    /// Its dotted path if it is a class of SymPy that runs from its source.
    pub(crate) fn path_in_sympy(&self) -> Option<String> {
        match self.outer.own("__name__") {
            Some(Obj::Str(m)) if m.starts_with("sympy.") => Some(format!("{m}.{}", self.name)),
            _ => None,
        }
    }

    /// What the bodies of the methods look up outside of the class.
    pub fn later(&self) -> Vec<(String, Obj)> {
        let first = self.source.as_ref().map_or(&[][..], |s| &s.1);
        self.outer.define_all();
        let names = self.outer.names.borrow();
        names
            .list
            .iter()
            .filter(|(n, v)| {
                let own =
                    matches!(v, Obj::Run(p) if p.class().is_some_and(|c| std::ptr::eq(&**c, self)));
                !own && !first.iter().any(|(k, _)| **k == **n)
            })
            .map(|(n, v)| (n.to_string(), v.clone()))
            .collect()
    }

    /// `cls.__name__`, which may have been set.
    pub(super) fn current_name(&self) -> std::sync::Arc<str> {
        match self.own("__name__") {
            Some(Obj::Str(name)) => (&*name).into(),
            _ => self.name.as_str().into(),
        }
    }

    /// Adds names for the methods to look up.
    pub fn add_later(&self, names: Vec<(String, Obj)>) {
        for (k, v) in names {
            self.outer.set(&k, v);
        }
    }

    /// The attributes, to change them.
    fn change(&self) -> RefMut<'_, Vec<(String, Obj)>> {
        CHANGES.set(CHANGES.get() + 1);
        self.attributes.borrow_mut()
    }

    /// Its `__mro__` behind itself.
    pub(super) fn inherited(self: &Rc<Self>) -> &[Obj] {
        self.inherited.get_or_init(|| linearized(self).split_off(1))
    }

    fn known(self: &Rc<Self>) -> &Known {
        self.known.get_or_init(|| Known {
            node: super::nodes::class_of_nodes(self),
            only_object: derived::base(self).is_none_or(|b| b == "builtins.object"),
            printer: self.inherited().iter().find_map(|b| match b {
                Obj::Entry(e) if printers::is_printer(e.target) => Some(e.target),
                _ => None,
            }),
            may_be_abstract: self.abstract_
                || self.inherited().iter().any(|b| match b {
                    Obj::Entry(e) => e.target == "abc.ABC",
                    Obj::Run(p) => p.class().is_some_and(|c| c.abstract_),
                    _ => false,
                }),
        })
    }

    /// The class of the nodes for its objects, if they have any.
    pub(super) fn node_class(self: &Rc<Self>) -> Option<C> {
        self.known().node
    }

    pub fn attributes(&self) -> Vec<(String, Obj)> {
        self.attributes.borrow().clone()
    }

    pub(super) fn own(&self, name: &str) -> Option<Obj> {
        let attributes = self.attributes.borrow();
        attributes
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.clone())
    }

    /// The attribute, if this class or one that it derives from defines it in
    /// Python code.
    pub fn own_or_inherited(self: &Rc<Self>, name: &str) -> Option<Obj> {
        own_attribute(self, name)
    }

    /// Whether objects of the class are `Basic`.
    pub fn is_basic(&self) -> bool {
        self.bases.iter().any(|b| match b {
            Obj::Run(p) => p.class().is_some_and(|c| c.is_basic()),
            Obj::Entry(e) => {
                eval::basic_class(e).is_some()
                    || super::super::objects::is_basic(e.target)
                    || e.target.starts_with("sympy.core.operations.")
                    || matches!(
                        e.target,
                        "sympy.core.function.Function"
                            | "sympy.core.function.Application"
                            | "sympy.assumptions.assume.Predicate"
                            | predicates::RELATION
                    )
            }
            _ => false,
        })
    }
}

/// The class that `source` (one `class` statement) defines, made with
/// `names`. Its own name is added to what its methods see.
pub fn class(source: &str, names: Vec<(String, Obj)>) -> Rc<PyClass> {
    let scope = Scope::module(names.clone());
    let body = crate::parsing::parser::parse_module(source)
        .borrow()
        .children("body");
    let [def] = body.as_slice() else {
        not_ported("a Python class with this source");
    };
    if ast::kind(def) != Kind::ClassDef {
        not_ported("a Python class with this source");
    }
    let made = define(&mut Code(scope), def, Some((source.to_string(), names)));
    let Obj::Run(p) = &made else {
        unreachable!("define makes a class")
    };
    let c = p.class().expect("define makes a class").clone();
    c.outer.set(&c.name, made);
    c
}

/// `type(name, bases, attributes)`.
pub(crate) fn made(name: &str, bases: Vec<Obj>, attributes: Vec<(String, Obj)>) -> Obj {
    let made = PyClass::new(name, bases, attributes, None, None, false);
    Obj::Run(Rc::new(PyObj::Class(Rc::new(made))))
}

/// `Generic[T]` or `A[T]` with a generic class `A`, as one of the bases of a
/// class: the class, and its type variables.
fn generic_base(code: &mut Code, b: &N) -> Option<(Obj, Obj)> {
    let node = b.borrow();
    if node.kind != Kind::Subscript {
        return None;
    }
    let class = code.eval(&node.child("value"));
    let generic = match &class {
        Obj::Entry(e) => e.target == "typing.Generic",
        Obj::Run(p) => p.class().is_some_and(|c| c.own("__parameters__").is_some()),
        _ => false,
    };
    if !generic {
        return None;
    }
    let given = match code.eval(&node.child("slice")) {
        Obj::Tuple(t) => Obj::Tuple(t),
        one => Obj::tuple(vec![one]),
    };
    Some((class, given))
}

/// Runs a `class` statement.
pub(super) fn define(code: &mut Code, n: &N, source: Option<(String, Vec<(String, Obj)>)>) -> Obj {
    let node = n.borrow();
    let mut singleton = false;
    let (mut meta, mut abstract_) = (None, false);
    let mut maker = None;
    let mut keywords = Vec::new();
    for k in node.children("keywords") {
        let k = k.borrow();
        match (k.get("arg").str(), code.eval(&k.child("value"))) {
            (Some("metaclass"), Obj::Entry(e)) if e.target == "sympy.core.singleton.Singleton" => {
                singleton = true;
            }
            (Some("metaclass"), v @ Obj::Lambda(_)) => maker = Some(v),
            (Some("metaclass"), v) => (meta, abstract_) = metaclass::named(&v),
            (None, Obj::Dict(d)) => keywords.extend(d.borrow().iter().map(|(k, v)| match k {
                Obj::Str(k) => (k.to_string(), v.clone()),
                _ => type_error("keywords must be strings"),
            })),
            (None, _) => not_ported("a class with these keywords"),
            (Some(name), v) => keywords.push((name.to_string(), v)),
        }
    }
    let mut parameters = None;
    let mut bases = Vec::new();
    for b in node.children("bases") {
        if let Some((class, given)) = generic_base(code, &b) {
            if matches!(class, Obj::Entry(_)) {
                parameters = Some(given);
            } else {
                parameters.get_or_insert(given);
                bases.push(class);
            }
        } else {
            let b = code.eval(&b);
            if matches!(&b, Obj::Entry(e) if e.target == "collections.abc.MutableSet") {
                let methods = super::library::python_object("collections.abc.SetMethods");
                bases.push(methods.expect("it is written in Python"));
            }
            if matches!(&b, Obj::Entry(e) if e.target == "collections.abc.MutableMapping") {
                let methods = super::library::python_object("collections.abc.MappingMethods");
                bases.push(methods.expect("it is written in Python"));
                continue;
            }
            bases.push(match b {
                Obj::Entry(e) if e.target == "sympy.polys.polyutils.PicklableWithSlots" => {
                    super::library::python_object(e.target).expect("it is written in Python")
                }
                b => b,
            });
        }
    }
    let target = |b: &Obj, t: &str| matches!(b, Obj::Entry(e) if e.target == t);
    bases.retain(|b| !target(b, "typing.Protocol"));
    let of_fields = bases.iter().any(|b| target(b, "typing.NamedTuple"));
    bases.retain(|b| !target(b, "typing.NamedTuple"));
    for b in &bases {
        match b {
            Obj::Run(p) if p.class().is_some() => {
                singleton |= p.class().is_some_and(|c| c.singleton);
            }
            Obj::Entry(e) if e.kind == NsKind::Type => {}
            b => not_ported(format!("a class derived from {b:?}")),
        }
    }
    let scope = Scope::new(ScopeKind::Class, Some(code.0.clone()), Rc::default());
    match Code(scope.clone()).block(&node.children("body")).settled() {
        Flow::Next => {}
        _ => unreachable!("the compiler rejects return outside a function"),
    }
    if let Some(v) = parameters {
        scope.set("__parameters__", v);
    }
    let mut attributes = scope.names.borrow().owned();
    if of_fields {
        let name = node.get("name").str().expect("a name");
        bases.push(named_fields(name, &mut attributes));
    }
    if let Some(text) = super::docstring(&node.children("body"))
        && !attributes.iter().any(|(k, _)| k == "__doc__")
    {
        attributes.insert(0, ("__doc__".to_string(), Obj::str(&text)));
    }
    if let Some(maker) = maker {
        let names = attributes.into_iter().map(|(k, v)| (Obj::str(&k), v));
        let name = node.get("name").str().expect("a name");
        let args = vec![
            Obj::str(name),
            Obj::tuple(bases),
            Obj::dict(names.collect()),
        ];
        return eval::call(&maker, args, keywords);
    }
    if let Some(meta) = metaclass::winner(meta, &bases) {
        let name = node.get("name").str().expect("a name");
        return metaclass::define(&meta, name, bases, attributes, keywords, &code.0, |made| {
            *scope.class.borrow_mut() = Some(made.clone())
        });
    }
    CHANGES.set(CHANGES.get() + 1);
    code.0.catch();
    scope.catch();
    let made = Rc::new(PyClass {
        name: node.get("name").str().expect("a name").to_string(),
        bases,
        attributes: RefCell::new(attributes),
        source,
        outer: code.0.clone(),
        singleton,
        meta: None,
        abstract_,
        path: OnceCell::new(),
        inherited: OnceCell::new(),
        known: OnceCell::new(),
        found: RefCell::default(),
    });
    *scope.class.borrow_mut() = Some(made.clone());
    finish(&made, keywords)
}

/// `type(name, bases, attributes)`, as code calls it.
pub(super) fn dynamic(name: &str, bases: &[Obj], attributes: Vec<(String, Obj)>) -> Obj {
    let ours = |b: &Obj| matches!(b, Obj::Run(p) if p.class().is_some());
    let plain = |b: &Obj| matches!(b, Obj::Entry(e) if e.kind == NsKind::Type);
    if !bases.iter().all(|b| ours(b) || plain(b)) {
        not_ported("type() with these bases");
    }
    if let Some(meta) = metaclass::winner(None, bases) {
        let names = attributes.into_iter().map(|(k, v)| (Obj::str(&k), v));
        let names = Obj::dict(names.collect());
        let args = vec![Obj::str(name), Obj::tuple(bases.to_vec()), names];
        return metaclass::new_class(&object(&meta), args, vec![]);
    }
    let Obj::Run(p) = made(name, bases.to_vec(), attributes) else {
        unreachable!("it makes a class")
    };
    finish(p.class().expect("it makes a class"), vec![])
}

/// What follows once a class has its attributes.
pub(super) fn finish(made: &Rc<PyClass>, keywords: Vec<(String, Obj)>) -> Obj {
    let singleton = made.singleton;
    // FunctionClass.__init__
    let method = |f: &Obj| matches!(f, Obj::Run(p) if matches!(**p, PyObj::ClassMethod(_)));
    if made.own("eval").is_some_and(|f| !method(&f))
        && (mro(made).iter()).any(|b| {
            matches!(b, Obj::Entry(e)
                if e.target == "sympy.core.function.Function" || eval::application_class(b).is_some())
        })
    {
        type_error(
            "eval on Function subclasses should be a class method (defined with @classmethod)",
        );
    }
    if singleton {
        SINGLETONS.with_borrow_mut(|s| s.push((made.clone(), None)));
    }
    let line = mro(made); // (which can fail)
    // FunctionClass.__init__
    let of_function = |b: &Obj| match b {
        Obj::Entry(e) => {
            e.target == "sympy.core.function.Function"
                || eval::basic_class(e)
                    .is_some_and(|c| CLASSES[c as usize].tags >> Tag::Application as u8 & 1 == 1)
        }
        _ => false,
    };
    if line.iter().any(of_function)
        && let Some(f) = made.own("eval")
        && !matches!(&f, Obj::Run(p) if matches!(**p, PyObj::ClassMethod(_)))
    {
        type_error(
            "eval on Function subclasses should be a class method (defined with @classmethod)",
        );
    }
    if matrices::is_mixin(made) {
        crate::ctx::warn_deprecated();
    }
    if is_enum(made) {
        make_members(made);
    }
    let class = object(made);
    let own = made.attributes.borrow().clone();
    for (name, v) in own {
        if let Some(c) = class_of(&v)
            && let Found::Own(f) = find(&c, "__set_name__", None)
        {
            with_self(
                &f,
                &v,
                Args::new(vec![class.clone(), Obj::str(&name)], vec![]),
            );
        }
    }
    // (what the bases have for the classes derived from them)
    match find(made, "__init_subclass__", Some(made)) {
        Found::Own(f) => {
            let f = match &f {
                Obj::Run(p) if let PyObj::ClassMethod(f) = &**p => f.clone(),
                _ => f,
            };
            with_self(&f, &class, Args::new(vec![], keywords));
        }
        _ if keywords.is_empty() => {}
        _ => not_ported("a class with keywords that no base takes"),
    }
    class
}

/// The base of `class A(NamedTuple)`, which has the annotated names as its
/// fields.
fn named_fields(name: &str, attributes: &mut Vec<(String, Obj)>) -> Obj {
    let names = match attributes.iter().find(|(k, _)| k == "__annotations__") {
        Some((_, v)) => dispatch::iterate(v),
        None => vec![],
    };
    let mut defaults = Vec::new();
    for n in &names {
        let Obj::Str(n) = n else { continue };
        if let Some(i) = attributes.iter().position(|(k, _)| **k == **n) {
            defaults.push(attributes.remove(i).1);
        }
    }
    let make = library::python_object("collections.namedtuple").expect("it is written in Python");
    let given = vec![Obj::str(name), Obj::list(names)];
    eval::call(
        &make,
        given,
        vec![("defaults".to_string(), Obj::list(defaults))],
    )
}

/// Makes the values in the body of an `Enum` its members.
fn make_members(c: &Rc<PyClass>) {
    let class = object(c);
    let value = |v: &Obj| !matches!(v, Obj::Lambda(_) | Obj::Run(_) | Obj::Method(_));
    // enum.auto(): one more than the largest number before
    let mut last = Int::from(0);
    for (n, v) in c.change().iter_mut() {
        if n.starts_with('_') || !value(v) {
            continue;
        }
        if class_of(v).is_some_and(|c| &*c.name == "auto") {
            *v = Obj::Int(&last + &Int::from(1));
        }
        if let Obj::Int(i) = v
            && *i > last
        {
            last = i.clone();
        }
    }
    let attributes = c.attributes.borrow().clone();
    let mut members: Vec<(String, Obj)> = vec![];
    for (n, v) in &attributes {
        if n.starts_with('_') || !value(v) {
            continue;
        }
        // (a second name for a value is another name of its member)
        let same = |m: &&(String, Obj)| eval::py_eq(&eval::getattr(&m.1, "value"), v);
        let member = members.iter().find(same).map(|m| m.1.clone());
        let member = member.unwrap_or_else(|| {
            let attributes = vec![
                ("name", Obj::str(n)),
                ("value", v.clone()),
                ("_name_", Obj::str(n)),
                ("_value_", v.clone()),
            ];
            Obj::Inst(Instance::of(class.clone(), Obj::None, attributes))
        });
        members.push((n.clone(), member));
    }
    let mut attributes = c.change();
    for name in ["__repr__", "__str__"] {
        if attributes.iter().all(|(n, _)| n != name) {
            attributes.push((name.to_string(), library::enum_method(name)));
        }
    }
    for (name, member) in members {
        if let Some(slot) = attributes.iter_mut().find(|(n, _)| *n == name) {
            slot.1 = member;
        }
    }
}

fn is_enum(c: &Rc<PyClass>) -> bool {
    (c.bases.iter()).any(|b| matches!(b, Obj::Entry(e) if e.target == "enum.Enum"))
}

/// The members of an `Enum`, in the order of its body.
fn members(c: &Rc<PyClass>) -> Vec<Obj> {
    let attributes = c.attributes.borrow();
    let mut all: Vec<Obj> = vec![];
    for (_, v) in &*attributes {
        let member = class_of(v).is_some_and(|x| Rc::ptr_eq(&x, c));
        // (another name of the same member)
        if member && !all.iter().any(|m| eval::is_same_object(m, v)) {
            all.push(v.clone());
        }
    }
    all
}

/// The members of `o` if it is an `Enum` that Python code made.
pub(in crate::parsing) fn enum_members(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::Run(p) => p.class().filter(|c| is_enum(c)).map(members),
        _ => None,
    }
}

/// `str(c)` of a class whose metaclass is `type`.
pub(crate) fn class_text(c: &Rc<PyClass>) -> Option<String> {
    // (FunctionClass.__repr__)
    if printers::is_function_class(c) {
        return Some(c.name.clone());
    }
    // (a class inside a function has the function's name in its own; the
    // classes that this port keeps as Python code know their module)
    if c.outer.kind != super::ScopeKind::Module || c.source.is_some() {
        return None;
    }
    let module = c.outer.module_name()?;
    let plain = (c.bases.iter()).all(|b| match b {
        Obj::Entry(e) => {
            e.target.starts_with("builtins.")
                || e.target.starts_with("collections.abc.")
                || eval::basic_class(e).is_some()
        }
        Obj::Run(p) => p
            .class()
            .is_some_and(|c| c.name == "_local" || class_text(c).is_some()),
        _ => false,
    });
    plain.then(|| match &*module {
        "builtins" => format!("<class '{}'>", c.name),
        module => format!("<class '{module}.{}'>", c.name),
    })
}

/// `cls.__dict__`.
struct Names(Rc<PyClass>);

impl crate::parsing::ext::PyObject for Names {
    fn class(&self) -> &'static str {
        "builtins.mappingproxy"
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of the __dict__ of a class")
    }

    fn eq(&self, _: &Obj) -> bool {
        not_ported("comparing the __dict__ of a class")
    }

    fn truthy(&self) -> bool {
        true
    }

    fn contains(&self, item: &Obj) -> Option<bool> {
        let Obj::Str(name) = item else {
            return Some(false);
        };
        Some(match &**name {
            "__module__" | "__doc__" | "__firstlineno__" | "__static_attributes__" => true,
            // (only of a class whose bases have none)
            "__dict__" | "__weakref__" => not_ported(format!("{name} in a __dict__")),
            // (a class with `__eq__` and no `__hash__` has None for it)
            "__hash__" => self.0.own(name).or_else(|| self.0.own("__eq__")).is_some(),
            name => self.0.own(name).is_some(),
        })
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        match idx {
            Obj::Str(name) if let Some(v) = self.0.own(name) => v,
            Obj::Str(name) if &**name == "__hash__" && self.contains(idx) == Some(true) => {
                Obj::None
            }
            _ if self.contains(idx) == Some(true) => not_ported("this key of a __dict__"),
            _ => raise(ErrorKind::KeyError, super::methods::text(idx, "repr")),
        }
    }
}

/// `o.__dict__` of an object of Python code's class.
struct Attributes(Rc<Instance>);

impl Attributes {
    fn dict(&self) -> Obj {
        let all = self.0.attributes().into_iter();
        Obj::dict(all.map(|(k, v)| (Obj::str(&k), v)).collect())
    }

    /// Does `change` to a `dict` with the attributes, then to the object.
    fn changed(&self, change: impl FnOnce(&Obj) -> Obj) -> Obj {
        let dict = self.dict();
        let before = self.0.attributes();
        let answer = change(&dict);
        let Obj::Dict(d) = &dict else {
            unreachable!("it is one")
        };
        let after = d.borrow();
        for (name, _) in &before {
            if after.get_key(&Obj::str(name)).is_none() {
                self.0.delete(name);
            }
        }
        for (name, v) in after.iter() {
            match name {
                Obj::Str(name) => self.0.set(name, v.clone()),
                _ => not_ported("an attribute whose name is no str"),
            }
        }
        answer
    }
}

impl crate::parsing::ext::PyObject for Attributes {
    fn class(&self) -> &'static str {
        "builtins.dict"
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        crate::parsing::instance::encode(&self.dict())
    }

    fn builtin(&self) -> Option<Obj> {
        Some(self.dict())
    }

    fn repr(&self) -> Option<String> {
        Some(super::methods::text(&self.dict(), "repr"))
    }

    fn eq(&self, other: &Obj) -> bool {
        match other {
            Obj::Py(o) if let Some(o) = o.builtin() => eval::py_eq(&self.dict(), &o),
            o => eval::py_eq(&self.dict(), o),
        }
    }

    fn truthy(&self) -> bool {
        self.length() > 0
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        self.changed(|dict| dispatch::method(dict, name, args.pos, args.kw))
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        eval::subscript(&self.dict(), idx)
    }

    fn contains(&self, item: &Obj) -> Option<bool> {
        Some(eval::contains(&self.dict(), item))
    }

    fn set_item(&self, idx: &Obj, value: &Obj) {
        self.changed(|dict| {
            super::methods::set_item(dict, idx, value.clone());
            Obj::None
        });
    }

    fn delete_item(&self, idx: &Obj) {
        self.changed(|dict| {
            super::methods::delete_item(dict, idx);
            Obj::None
        });
    }

    fn length(&self) -> usize {
        self.0.attributes().len()
    }

    fn iterate(&self) -> Vec<Obj> {
        dispatch::iterate(&self.dict())
    }
}

/// The class object of a [`PyClass`].
pub fn object(c: &Rc<PyClass>) -> Obj {
    Obj::Run(Rc::new(PyObj::Class(c.clone())))
}

pub(super) fn same_class(a: &Obj, b: &Obj) -> bool {
    match (a, b) {
        (Obj::Run(a), Obj::Run(b)) => match (a.class(), b.class()) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => false,
        },
        (Obj::Entry(a), Obj::Entry(b)) => a.target == b.target,
        // (`type(o)` of an object made in Rust)
        (Obj::Entry(a), b @ Obj::Run(_)) | (b @ Obj::Run(_), Obj::Entry(a)) => {
            source_path(b).is_some_and(|b| a.target == b)
        }
        _ => false,
    }
}

/// `cls.__mro__`, where a class of SymPy or Python stands for all of its own
/// bases.
pub(crate) fn mro(c: &Rc<PyClass>) -> Vec<Obj> {
    let mut all = vec![object(c)];
    // (the class does not hold itself: it would never go)
    all.extend_from_slice(c.inherited());
    all
}

fn linearized(c: &Rc<PyClass>) -> Vec<Obj> {
    let line = |b: &Obj| match b {
        Obj::Run(p) => mro(p.class().expect("a base is a class")),
        b => vec![b.clone()],
    };
    let mut lines: Vec<Vec<Obj>> = c.bases.iter().map(line).collect();
    lines.push(c.bases.clone());
    let mut out = vec![object(c)];
    loop {
        lines.retain(|l| !l.is_empty());
        if lines.is_empty() {
            break;
        }
        let head = lines.iter().map(|l| l[0].clone()).find(|h| {
            lines
                .iter()
                .all(|l| !l[1..].iter().any(|x| same_class(x, h)))
        });
        let Some(head) = head else {
            type_error("Cannot create a consistent method resolution order (MRO)");
        };
        for l in &mut lines {
            if same_class(&l[0], &head) {
                l.remove(0);
            }
        }
        out.push(head);
    }
    // (a class that another one derives from comes after that one, which
    // stands for it)
    let info = |o: &Obj| match o {
        Obj::Entry(e) => eval::basic_class(e).map(|c| &crate::generated::CLASSES[c as usize]),
        _ => None,
    };
    let covered = |i: usize| {
        let Obj::Entry(e) = &out[i] else { return false };
        out[i + 1..]
            .iter()
            .any(|later| info(later).is_some_and(|c| c.mro().contains(e.target)))
    };
    let keep: Vec<bool> = (0..out.len()).map(|i| !covered(i)).collect();
    let mut keep = keep.into_iter();
    out.retain(|_| keep.next().expect("one for each"));
    out
}

/// The names of the classes in `cls.__mro__`, without `object`; `None` if
/// what comes from SymPy is more than one class, or one without a table.
pub(crate) fn mro_names(c: &Rc<PyClass>) -> Option<Vec<String>> {
    let line = mro(c);
    let (last, own) = line.split_last()?;
    let mut names = Vec::new();
    for x in own {
        let Obj::Run(p) = x else { return None };
        names.push(p.class()?.name.clone());
    }
    let Obj::Entry(e) = last else { return None };
    const ASSOC_OP: &[&str] = &[
        "sympy.core.operations.AssocOp",
        "sympy.core.basic.Basic",
        "sympy.printing.defaults.Printable",
        "sympy.core.evalf.EvalfMixin",
    ];
    let paths = match e.target {
        t if t == ASSOC_OP[0] => crate::names::Names::Plain(ASSOC_OP),
        t => crate::parsing::routes::class_mro(t)?,
    };
    let name = |p: &str| p.rsplit('.').next().expect("a name").to_string();
    names.extend(paths.iter().map(name));
    Some(names)
}

/// What a lookup finds.
#[derive(Clone)]
pub(super) enum Found {
    /// In a class that Python code defines.
    Own(Obj),
    /// In this class of SymPy or Python.
    Outside(Obj),
    Nothing,
}

/// The attributes of every Python object that code may ask for.
const OBJECT: &[&str] = &[
    "__new__",
    "__init__",
    "__eq__",
    "__ne__",
    "__hash__",
    "__repr__",
    "__str__",
    "__class__",
    "__doc__",
    "__dict__",
    "__module__",
    "__setattr__",
    "__getattribute__",
    "__delattr__",
    "__format__",
    "__lt__",
    "__le__",
    "__gt__",
    "__ge__",
    "__reduce__",
    "__reduce_ex__",
    "__sizeof__",
    "__dir__",
    "__init_subclass__",
    "__subclasshook__",
    "__getstate__",
    "__weakref__",
];

/// Whether `Add`, `Mul` or `Pow` is among the bases.
pub(super) fn derives_from_operation(c: &Rc<PyClass>) -> bool {
    c.inherited().iter().any(|b| match b {
        Obj::Entry(e) => matches!(eval::basic_class(e), Some(C::Add | C::Mul | C::Pow)),
        _ => false,
    })
}

/// Whether a class that is not Python code's has the attribute.
fn outside_has(class: &Obj, name: &str) -> bool {
    let Obj::Entry(e) = class else {
        return true;
    };
    if matrices::is_part(class) {
        return matrices::part_has(class, name) == Some(true);
    }
    if printers::is_class(class) {
        return printers::class_has(class, name) || OBJECT.contains(&name);
    }
    if OBJECT.contains(&name) {
        return true;
    }
    if metaclass::is_type(e.target) {
        return metaclass::type_has(name);
    }
    // (`name` and `value` are kept with each member)
    if matches!(e.target, "builtins.object" | "enum.Enum" | "abc.ABC")
        || values::EMPTY.contains(&e.target)
    {
        return false;
    }
    if let Some(has) = values::plain_has(e.target, name) {
        return has;
    }
    if e.target == NAMED_ARGS {
        return matches!(name, "_argnames" | "__getattr__");
    }
    if let Some(base) = protocol::base_class(class) {
        return base.lookup(name).is_some();
    }
    if super::is_exception(class) && !name.starts_with("__") {
        let plain = [
            "ValueError",
            "TypeError",
            "RuntimeError",
            "ArithmeticError",
            "ZeroDivisionError",
            "NotImplementedError",
            "LookupError",
            "IndexError",
            "KeyError",
            "AssertionError",
            "Exception",
            "BaseException",
        ];
        if plain
            .iter()
            .any(|n| e.target.strip_prefix("builtins.") == Some(n))
        {
            return matches!(name, "args" | "with_traceback" | "add_note");
        }
    }
    if e.target == predicates::RELATION {
        return predicates::RELATION_ADDS.contains(&name)
            || outside_has(&dispatch::object(predicates::PREDICATE, true), name);
    }
    // the classes without objects of their own: whether they derive from
    // Expr or only from Basic, and what they add to it
    let adds: Option<(bool, &[&str])> = match e.target {
        "sympy.core.expr.Expr" => Some((true, &[])),
        "sympy.core.function.Application" => Some((false, &["_nargs", "eval"])),
        "sympy.assumptions.assume.Predicate" => Some((
            false,
            &[
                "__and__",
                "__call__",
                "__invert__",
                "__lshift__",
                "__or__",
                "__rshift__",
                "__xor__",
                "_eval_refine",
                "as_set",
                "binary_symbols",
                "equals",
                "eval",
                "handler",
                "name",
                "register",
                "register_many",
                "to_nnf",
            ],
        )),
        "sympy.core.function.Function" => Some((
            true,
            &[
                "_eval_aseries",
                "_eval_derivative",
                "_eval_is_commutative",
                "_nargs",
                "_new_",
                "_should_evalf",
                "_singularities",
                "eval",
                "fdiff",
                "is_singular",
            ],
        )),
        "sympy.core.operations.AssocOp" | "sympy.core.operations.LatticeOp" => Some((
            false,
            &[
                "_args_type",
                "_eval_evalf",
                "_from_args",
                "_has_matcher",
                "_matches_commutative",
                "_new_rawargs",
                "flatten",
                "make_args",
            ],
        )),
        _ => None,
    };
    if let Some((expr, own)) = adds {
        let filter = name == "_new_args_filter" && e.target.ends_with("LatticeOp");
        // (what these three classes share is what Expr has, but for one)
        let of_expr = || {
            let share = [C::Symbol, C::Integral, C::Add];
            name != "_eval_derivative" && share.iter().all(|c| calls::class_has(*c, name))
        };
        let inherited = if expr {
            of_expr()
        } else {
            calls::class_has(C::Basic, name)
        };
        return own.contains(&name) || filter || inherited;
    }
    if e.target == NOT_ITERABLE {
        return false;
    }
    // (what it does for each thread is no matter for one)
    if e.target == "_thread._local" {
        return name == "__new__";
    }
    if e.target == "collections.abc.MutableSet" {
        return ["remove", "clear", "isdisjoint"].contains(&name);
    }
    if super::is_exception(&Obj::Entry(e)) {
        return ["args", "add_note", "with_traceback"].contains(&name);
    }
    match eval::basic_class(e) {
        Some(c) => calls::class_has(c, name),
        None if e.target == derived::HYPER_REP && name == "rewrite" => true,
        // (every attribute of Python's own classes is in the table)
        None if e.target == "builtins.str" => {
            crate::parsing::members::owner(e.target, name).is_some()
        }
        None => not_ported(format!(
            "the attribute {name} of a class derived from {}",
            e.name
        )),
    }
}

const NAMED_ARGS: &str = "sympy.stats.rv.NamedArgsMixin";

/// `NamedArgsMixin.__getattr__`: the args by the names in `_argnames`.
fn named_arg(c: &Rc<PyClass>, i: &Instance, name: &str) -> Option<Obj> {
    let Found::Own(names) = find(c, "_argnames", None) else {
        return None; // (the mixin has no names)
    };
    let names = dispatch::iterate(&names);
    let at = (names.iter()).position(|n| matches!(n, Obj::Str(n) if **n == *name))?;
    i.args().get(at).cloned()
}
/// A class with no members, which says that its objects do not count as
/// iterable.
const NOT_ITERABLE: &str = "sympy.utilities.iterables.NotIterable";

const COMPARISONS: [&str; 4] = ["__lt__", "__le__", "__gt__", "__ge__"];

/// Whether a class of SymPy or one that it inherits from defines the
/// attribute, other than `object`.
fn defines(class: &Obj, name: &str) -> bool {
    let Obj::Entry(e) = class else {
        return true;
    };
    if e.target == "abc.ABC" {
        return false;
    }
    match crate::parsing::members::is_known(e.target) {
        true => {
            crate::parsing::members::owner(e.target, name).is_some_and(|c| c != "builtins.object")
        }
        false => true,
    }
}

/// Looks `name` up in the class and its bases, or in those after `after`.
pub(super) fn find(c: &Rc<PyClass>, name: &str, after: Option<&Rc<PyClass>>) -> Found {
    if after.is_some() {
        return look_up(c, name, after);
    }
    let now = CHANGES.get();
    {
        let mut kept = c.found.borrow_mut();
        if kept.at != now {
            kept.names.clear();
            kept.stored.clear();
            kept.init = None;
            kept.at = now;
        } else if let Some(found) = kept.names.get(name) {
            return found.clone();
        }
    }
    let found = look_up(c, name, None);
    let mut kept = c.found.borrow_mut();
    kept.names.insert(name.to_string(), found.clone());
    found
}

fn look_up(c: &Rc<PyClass>, name: &str, after: Option<&Rc<PyClass>>) -> Found {
    let mro = mro(c);
    let start = after.map_or(0, |a| {
        let a = object(a);
        mro.iter()
            .position(|x| same_class(x, &a))
            .map_or(0, |i| i + 1)
    });
    for x in &mro[start..] {
        match x {
            Obj::Run(p) => {
                if let Some(v) = p.class().and_then(|c| c.own(name)) {
                    return Found::Own(v);
                }
            }
            x if COMPARISONS.contains(&name) && !defines(x, name) => {}
            x if outside_has(x, name) => return Found::Outside(x.clone()),
            _ => {}
        }
    }
    if OBJECT.contains(&name) {
        return Found::Outside(dispatch::object("builtins.object", true));
    }
    Found::Nothing
}

/// The class of an object that Python code defines, or of one.
pub(crate) fn class_of(o: &Obj) -> Option<Rc<PyClass>> {
    match o {
        Obj::Inst(i) => match &i.class {
            ObjClass::Python(c) => Some(c.clone()),
            _ => None,
        },
        Obj::Printer(p) => p.python.clone(),
        // (a class with a metaclass)
        Obj::Run(p) => p.class()?.meta.clone(),
        _ => None,
    }
}

/// Whether `o` is an object of a class derived from `Basic`.
pub(crate) fn is_basic_object(o: &Obj) -> bool {
    class_of(o).is_some_and(|c| c.is_basic())
}

/// The attribute `name` of the class, if Python code defines it.
pub(crate) fn own_attribute(c: &Rc<PyClass>, name: &str) -> Option<Obj> {
    if let Some(v) = c.own(name) {
        return Some(v);
    }
    let mut others = false;
    for x in c.inherited() {
        match x {
            Obj::Run(p) => {
                if let Some(v) = p.class().and_then(|c| c.own(name)) {
                    if others {
                        not_ported(format!("which class {name} comes from"));
                    }
                    return Some(v);
                }
            }
            Obj::Entry(e) if e.target == "builtins.object" => {}
            x => others |= defines(x, name),
        }
    }
    None
}

/// The function `name` of the class of `o`, if a class of Python code has it.
/// (What the class derives from outside of it does not count.)
pub(in crate::parsing) fn own_function(o: &Obj, name: &str) -> Option<Obj> {
    let c = class_of(o)?;
    c.own(name).or_else(|| {
        c.inherited().iter().find_map(|x| match x {
            Obj::Run(p) => p.class()?.own(name),
            _ => None,
        })
    })
}

/// A class attribute as `obj.name` gives it.
pub(super) fn bound(v: Obj, me: &Obj, class: &Obj) -> Obj {
    if let Some(v) = described(&v, me, class) {
        return v;
    }
    match &v {
        Obj::Lambda(_) => Obj::Run(Rc::new(PyObj::Bound(v, me.clone()))),
        Obj::Run(p) => match &**p {
            PyObj::Static(f) => f.clone(),
            PyObj::ClassMethod(f) => Obj::Run(Rc::new(PyObj::Bound(f.clone(), class.clone()))),
            PyObj::Property(f, _) => eval::call(f, vec![me.clone()], vec![]),
            PyObj::Native(_) | PyObj::Closure(_) => Obj::Run(Rc::new(PyObj::Bound(v, me.clone()))),
            _ => v,
        },
        _ => {
            multidispatch::get(&v, me, class);
            v
        }
    }
}

/// What the `__get__` of a class attribute gives, if its class has one.
fn described(v: &Obj, me: &Obj, class: &Obj) -> Option<Obj> {
    let Obj::Inst(_) = v else { return None };
    let get = own_attribute(&class_of(v)?, "__get__")?;
    Some(eval::call(
        &get,
        vec![v.clone(), me.clone(), class.clone()],
        vec![],
    ))
}

/// A class attribute as `cls.name` gives it.
pub(super) fn unbound(v: Obj, class: &Obj) -> Obj {
    if let Some(v) = described(&v, &Obj::None, class) {
        return v;
    }
    multidispatch::get(&v, &Obj::None, class);
    match &v {
        Obj::Run(p) => match &**p {
            PyObj::Static(f) => f.clone(),
            PyObj::ClassMethod(f) => Obj::Run(Rc::new(PyObj::Bound(f.clone(), class.clone()))),
            _ => v,
        },
        _ => {
            multidispatch::get(&v, &Obj::None, class);
            v
        }
    }
}

fn no_attribute(o: &Obj, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", type_name(o)),
    )
}

/// What an object of a class of Python code holds itself under this name, if
/// its class has nothing of the name.
pub(super) fn held(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Inst(i) = o else { return None };
    let ObjClass::Python(class) = &i.class else {
        return None;
    };
    let v = i.find(name).filter(|_| !name.starts_with("__"))?;
    matches!(find(class, name, None), Found::Nothing).then_some(v)
}

/// What [`attribute`] gives for the two most common cases, an attribute of
/// the object itself and a function of its class.
pub(in crate::parsing) fn plain_attribute(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Inst(i) = o else { return None };
    let ObjClass::Python(class) = &i.class else {
        return None;
    };
    if name.starts_with("__") {
        return None;
    }
    match (find(class, name, None), i.find(name)) {
        (Found::Nothing, Some(v)) => Some(v),
        (Found::Own(f @ Obj::Lambda(_)), None) => Some(bound(f, o, &object(class))),
        _ => None,
    }
}

/// The function that `o.name(...)` calls with `o` before the arguments, if
/// it is one of Python code's class.
pub(in crate::parsing) fn own_method(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Inst(i) = o else { return None };
    let ObjClass::Python(class) = &i.class else {
        return None;
    };
    if name.starts_with("__") || i.find(name).is_some() {
        return None;
    }
    // (computed natively)
    if crate::parsing::routes_galois::is_native(o, name) {
        return None;
    }
    match find(class, name, None) {
        Found::Own(f @ Obj::Lambda(_)) => Some(f),
        _ => None,
    }
}

/// `obj.name` for the interpreter's objects.
pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    if let Obj::Inst(i) = o
        && matches!(name, "args" | "__class__")
        && class_of(o).is_none()
        && super::is_exception(&i.class())
    {
        return Some(if name == "args" { i.base() } else { i.class() });
    }
    if !matches!(o, Obj::Run(_))
        && let Some(c) = class_of(o)
    {
        let set_on_object = || match o {
            Obj::Inst(i) => i.find(name),
            Obj::Printer(p) => printers::instance_attribute(p, name),
            _ => unreachable!("only those have a class"),
        };
        let class = object(&c);
        let found = find(&c, name, None);
        // (what comes before the attributes of the object itself)
        let is_property = match &found {
            Found::Own(Obj::Run(p)) => matches!(**p, PyObj::Property(..)),
            Found::Own(d @ Obj::Inst(_)) => {
                class_of(d).is_some_and(|c| matches!(find(&c, "__set__", None), Found::Own(_)))
            }
            _ => false,
        };
        if !is_property && let Some(v) = set_on_object() {
            return Some(v);
        }
        return Some(match found {
            _ if name == "__doc__" && !is_property => c.own(name).unwrap_or(Obj::None),
            Found::Own(v) => bound(v, o, &class),
            Found::Outside(b) if matrices::is_part(&b) => matrices::attribute(o, &b, name),
            Found::Outside(b) if name == "args" && super::is_exception(&b) => match o {
                Obj::Inst(i) => i.base(),
                _ => unreachable!("an exception is an instance"),
            },
            Found::Outside(_) if name == "__class__" => class,
            Found::Outside(b) if let (Some(base), Obj::Inst(i)) = (protocol::base_class(&b), o) => {
                match base.lookup(name) {
                    Some((_, Member::Method)) => {
                        let method = Obj::Method(Rc::new((b, name.to_string())));
                        Obj::Run(Rc::new(PyObj::Bound(method, o.clone())))
                    }
                    Some((_, Member::Static | Member::Class)) => {
                        not_ported(format!("{}.{name} of a class derived from it", base.name()))
                    }
                    _ => protocol::inherited(&base, i, name),
                }
            }
            Found::Outside(b) if printers::is_class(&b) => match o {
                Obj::Printer(p) => printers::base_attribute(p, name),
                _ => unreachable!("an object of a printer class"),
            },
            Found::Outside(_) if name == "args" && c.is_basic() => match o {
                Obj::Inst(i) => i.base(),
                _ => unreachable!("a Basic"),
            },
            Found::Outside(_) if name == "func" && c.is_basic() => class,
            // (a class all of whose bases are Python code)
            Found::Outside(Obj::Entry(b))
                if name == "__dict__"
                    && b.target == "builtins.object"
                    && let Obj::Inst(i) = o =>
            {
                if own_attribute(&c, "__slots__").is_some() {
                    not_ported("the __dict__ of an object with __slots__");
                }
                Obj::Py(Rc::new(Attributes(i.clone())))
            }
            Found::Outside(_)
                if predicates::is_predicate(&c)
                    && let Some(v) = predicates::attribute(&c, Some(o), name) =>
            {
                v
            }
            Found::Outside(b) if let Some(v) = values::attribute(o, &b, name) => v,
            Found::Outside(b) => match super::nodes::node(o) {
                Some(e) => eval::getattr(&Obj::Expr(e), name),
                None => not_ported(format!(
                    "the attribute {name} that a class derived from {} inherits",
                    type_name_of_class(&b)
                )),
            },
            Found::Nothing => match find(&c, "__getattr__", None) {
                Found::Own(f) => eval::call(&f, vec![o.clone(), Obj::str(name)], vec![]),
                Found::Outside(Obj::Entry(b))
                    if b.target == NAMED_ARGS
                        && let Obj::Inst(i) = o =>
                {
                    named_arg(&c, i, name).unwrap_or_else(|| no_attribute(o, name))
                }
                _ => no_attribute(o, name),
            },
        });
    }
    match o {
        Obj::Expr(e) => match (class_nodes::class(e)?, name) {
            (c, "__class__" | "func") => Some(object(&c)),
            _ => class_nodes::attribute(e, name),
        },
        Obj::Run(p) => Some(match &**p {
            PyObj::Property(get, [set, del]) => match name {
                "fget" => get.clone(),
                "fset" => set.clone(),
                "fdel" => del.clone(),
                "getter" | "setter" | "deleter" => Obj::Run(Rc::new(PyObj::Native(Native {
                    target: match name {
                        "getter" => "property.getter",
                        "setter" => "property.setter",
                        _ => "property.deleter",
                    },
                    captured: vec![get.clone(), set.clone(), del.clone()],
                }))),
                derived::ABSTRACT => Obj::Bool(is_abstract(o)),
                _ => not_ported(format!("the attribute {name} of a property")),
            },
            PyObj::Class(c) if let Some(v) = derived::class_property(c, name) => v,
            PyObj::Class(c) if let Some(v) = metaclass::attribute(c, name, true) => v,
            PyObj::Class(c) => match (name, find(c, name, None)) {
                ("__class__", Found::Outside(_)) => metaclass::class_of_class(c),
                // (every class has its own, which is None without a docstring)
                ("__doc__", _) => c.own(name).unwrap_or(Obj::None),
                ("__name__" | "__qualname__", _) if c.own(name).is_none() => Obj::str(&c.name),
                (_, Found::Own(v)) => unbound(v, o),
                ("__module__", _) if let Some(name) = c.outer.module_name() => Obj::Str(name),
                // `cls.__dict__.items()` without what Python adds, for the
                // decorators in `glue.rs`
                ("(own attributes)", _) => {
                    let own = c.attributes.borrow();
                    let pair = |(k, v): &(String, Obj)| Obj::tuple(vec![Obj::str(k), v.clone()]);
                    Obj::list(own.iter().map(pair).collect())
                }
                ("__mro__", _) => Obj::tuple(mro(c)),
                ("__bases__" | "__base__", _) if c.bases.len() < 2 || name == "__bases__" => {
                    let bases = match c.bases.is_empty() {
                        true => vec![dispatch::object("builtins.object", true)],
                        false => c.bases.clone(),
                    };
                    match name {
                        "__base__" => bases[0].clone(),
                        _ => Obj::tuple(bases),
                    }
                }
                ("__dict__", _) => Obj::Py(Rc::new(Names(c.clone()))),
                (_, Found::Outside(b)) if matrices::is_part(&b) => matrices::attribute(o, &b, name),
                (_, Found::Outside(_))
                    if predicates::is_predicate(c)
                        && let Some(v) = predicates::attribute(c, None, name) =>
                {
                    v
                }
                (_, Found::Outside(b)) if derived::has_class_method(c, name) => {
                    let method = Obj::Method(Rc::new((b, name.to_string())));
                    Obj::Run(Rc::new(PyObj::Bound(method, o.clone())))
                }
                (_, Found::Outside(b)) => match name {
                    "__new__" => eval::getattr(&b, name),
                    "_default_settings" if printers::is_class(&b) => eval::getattr(&b, name),
                    _ if let Some(v) = super::nodes::class_fact(c, name) => v,
                    _ => not_ported(format!(
                        "the attribute {name} that a class derived from {} inherits",
                        type_name_of_class(&b)
                    )),
                },
                (_, Found::Nothing) if let Some(v) = metaclass::attribute(c, name, false) => v,
                (_, Found::Nothing) => raise(
                    ErrorKind::AttributeError,
                    format!("type object '{}' has no attribute '{name}'", c.name),
                ),
            },
            PyObj::Super(after, me) => {
                let (class, is_class) = match me {
                    Obj::Run(p)
                        if let Some(c) = p.class()
                            && let Some(meta) = metaclass::of_super(c, after) =>
                    {
                        (Some(meta), false)
                    }
                    Obj::Run(p) if p.class().is_some() => (p.class().cloned(), true),
                    me => (class_of(me), false),
                };
                let Some(c) = class else {
                    not_ported("super() of this object");
                };
                match find(&c, name, Some(after)) {
                    Found::Outside(b) if name == "__new__" => eval::getattr(&b, name),
                    // (its own; object.__init_subclass__ does nothing)
                    Found::Own(f @ Obj::Lambda(_)) if name == "__init_subclass__" => {
                        Obj::Run(Rc::new(PyObj::Bound(f, me.clone())))
                    }
                    Found::Own(v) if is_class => unbound(v, me),
                    Found::Own(v) => bound(v, me, &object(&c)),
                    Found::Outside(b)
                        if matches!(name, "__init__" | "__init_subclass__")
                            || matches!(name, "__str__" | "__repr__")
                                && super::is_exception(&b)
                            || printers::is_class(&b) =>
                    {
                        let method = Obj::Method(Rc::new((b, name.to_string())));
                        Obj::Run(Rc::new(PyObj::Bound(method, me.clone())))
                    }
                    Found::Outside(b @ Obj::Entry(_)) if metaclass::is_metaclass(&c) => {
                        let method = Obj::Method(Rc::new((b, name.to_string())));
                        Obj::Run(Rc::new(PyObj::Bound(method, me.clone())))
                    }
                    Found::Outside(b) if values::value(me).is_some() => values::bound(me, &b, name),
                    Found::Outside(Obj::Entry(b)) if c.is_basic() && super::nodes::has_node(&c) => {
                        match super::members::is_property(b.target, name) {
                            true => super::nodes::inherited(me, name, |e| eval::getattr(e, name)),
                            false => {
                                Obj::Run(Rc::new(PyObj::Inherited(me.clone(), name.to_string())))
                            }
                        }
                    }
                    Found::Outside(b) => not_ported(format!(
                        "{}.{name} for an object of a class derived from it",
                        type_name_of_class(&b)
                    )),
                    Found::Nothing => raise(
                        ErrorKind::AttributeError,
                        format!("'super' object has no attribute '{name}'"),
                    ),
                }
            }
            PyObj::Closure(c) if matches!(name, "__name__" | "__qualname__") => {
                let own = c.name.rsplit('.').next().expect("a name");
                Obj::str(if name == "__name__" { own } else { &c.name })
            }
            _ => not_ported(format!("the attribute {name} of a {}", p.type_name())),
        }),
        Obj::Lambda(f) => Some(match name {
            "__name__" | "__qualname__" => f.attribute(name).unwrap_or_else(|| Obj::str(&f.name)),
            "__annotations__" => f.annotations(),
            "__defaults__" => match f.defaults.borrow().as_slice() {
                [] => Obj::None,
                all => Obj::tuple(all.to_vec()),
            },
            "__kwdefaults__" => match f.keyword_defaults.borrow().as_slice() {
                [] => Obj::None,
                all => Obj::dict(all.iter().map(|(k, v)| (Obj::str(k), v.clone())).collect()),
            },
            _ => {
                let attributes = f.attributes.borrow();
                match attributes.iter().find(|(k, _)| k == name) {
                    Some((_, v)) => v.clone(),
                    None if name == "__globals__" => f.globals(),
                    None if name == "__doc__" => f.docstring().map_or(Obj::None, |s| Obj::str(&s)),
                    None if name.starts_with("__") => {
                        not_ported(format!("the attribute {name} of a function"))
                    }
                    None => no_attribute(o, name),
                }
            }
        }),
        Obj::Entry(e) if e.kind == NsKind::Type && matches!(name, "__name__" | "__qualname__") => {
            match (e.target.strip_prefix("builtins."), name) {
                (Some(own), _) => Some(Obj::str(own)),
                (None, "__name__") if e.target.starts_with("sympy.") => {
                    e.target.rsplit('.').next().map(Obj::str)
                }
                _ => None,
            }
        }
        Obj::Entry(e)
            if name == "_constructor_postprocessor_mapping"
                && e.target == "sympy.core.basic.Basic" =>
        {
            Some(super::nodes::postprocessors())
        }
        // a function of SymPy's
        Obj::Entry(e)
            if e.kind == NsKind::Callable
                && name == "__name__"
                && e.target.starts_with("sympy.") =>
        {
            e.target.rsplit('.').next().map(Obj::str)
        }
        Obj::Entry(e) if e.target == "sympy.parsing.maxima.MaximaHelpers" => {
            crate::parsing::frontends::maxima::helper_object(name)
        }
        _ if name == "__class__"
            && let Some(class) = builtin_class(o) =>
        {
            Some(crate::parsing::dispatch::object(class, true))
        }
        // object.__new__, Basic.__new__
        Obj::Entry(e) if e.kind == NsKind::Type && name == "__new__" => {
            Some(Obj::Method(Rc::new((o.clone(), name.to_string()))))
        }
        o => super::methods::attribute(o, name),
    }
}

/// The class of Python's own that this is an object of.
fn builtin_class(o: &Obj) -> Option<&'static str> {
    Some(match o {
        Obj::List(_) => "builtins.list",
        Obj::Tuple(_) => "builtins.tuple",
        Obj::Set(_) => "builtins.set",
        Obj::FrozenSet(_) => "builtins.frozenset",
        Obj::Dict(_) => "builtins.dict",
        Obj::Str(_) => "builtins.str",
        _ => return None,
    })
}

fn type_name_of_class(c: &Obj) -> String {
    match c {
        Obj::Entry(e) => e.name.to_string(),
        c => type_name(c),
    }
}

/// `fget`, and `fset` and `fdel`, of the property that the class has.
fn property(c: &Rc<PyClass>, name: &str) -> Option<(Obj, [Obj; 2])> {
    match find(c, name, None) {
        Found::Own(Obj::Run(p)) => match &*p {
            PyObj::Property(get, others) => Some((get.clone(), others.clone())),
            _ => None,
        },
        _ => None,
    }
}

fn no_way(c: &Rc<PyClass>, name: &str, what: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("property '{name}' of '{}' object has no {what}", c.name),
    )
}

/// Whether a method or property has the mark of `abc.abstractmethod`.
fn is_abstract(v: &Obj) -> bool {
    match v {
        Obj::Lambda(f) => f.attribute(derived::ABSTRACT).is_some_and(|v| v.truthy()),
        Obj::Run(p) => match &**p {
            PyObj::Property(get, [set, del]) => [get, set, del].into_iter().any(is_abstract),
            PyObj::Static(f) | PyObj::ClassMethod(f) => is_abstract(f),
            _ => false,
        },
        _ => false,
    }
}

/// Raises for a class with abstract methods, if its metaclass is `ABCMeta`.
fn check_abstract(c: &Rc<PyClass>) {
    if !c.known().may_be_abstract {
        return;
    }
    let all = mro(c);
    let mut seen: Vec<String> = vec![];
    let mut missing: Vec<String> = vec![];
    for b in &all {
        let Obj::Run(p) = b else { continue };
        let Some(b) = p.class() else { continue };
        for (name, v) in &*b.attributes.borrow() {
            if seen.contains(name) {
                continue;
            }
            seen.push(name.clone());
            if is_abstract(v) {
                missing.push(format!("'{name}'"));
            }
        }
    }
    if !missing.is_empty() {
        missing.in_order();
        type_error(format!(
            "Can't instantiate abstract class {} without an implementation for abstract method{} {}",
            c.name,
            if missing.len() == 1 { "" } else { "s" },
            missing.join(", ")
        ));
    }
}

/// `del o.name`.
pub(in crate::parsing) fn delete_attribute(o: &Obj, name: &str) {
    match o {
        Obj::Inst(i) if let Some(c) = class_of(o) => {
            if let Found::Own(f) = find(&c, "__delattr__", None) {
                with_self(&f, o, Args::new(vec![Obj::str(name)], vec![]));
                return;
            }
            if let Some(p) = property(&c, name) {
                match &p.1[1] {
                    Obj::None => no_way(&c, name, "deleter"),
                    del => drop(eval::call(del, vec![o.clone()], vec![])),
                }
                return;
            }
            if i.find(name).is_none() {
                no_attribute(o, name);
            }
            i.delete(name);
        }
        Obj::Run(p) if let Some(c) = p.class() => {
            let mut attributes = c.change();
            match attributes.iter().position(|(k, _)| k == name) {
                Some(i) => drop(attributes.remove(i)),
                None => raise(
                    ErrorKind::AttributeError,
                    format!("type object '{}' has no attribute '{name}'", c.name),
                ),
            }
        }
        o => not_ported(format!("deleting an attribute of a {}", type_name(o))),
    }
}

/// Why an object with `__slots__` only can't have this attribute.
fn refuses(c: &Rc<PyClass>, name: &str) -> Option<String> {
    c.own("__slots__")?;
    let line = mro(c);
    for b in &line {
        let slots = match b {
            Obj::Run(p) => p.class()?.own("__slots__")?,
            Obj::Entry(e) if e.target == "builtins.object" => continue,
            _ => return None,
        };
        let names = match slots {
            Obj::Str(s) => vec![Obj::Str(s)],
            v => dispatch::iterate(&v),
        };
        let has = |n: &str| (names.iter()).any(|x| matches!(x, Obj::Str(s) if &**s == n));
        if has(name) || has("__dict__") {
            return None;
        }
    }
    Some(format!(
        "'{}' object has no attribute '{name}' and no __dict__ for setting new attributes",
        c.name
    ))
}

/// `object.__setattr__(o, name, v)`.
pub(super) fn set_plain(o: &Obj, name: &str, v: Obj) {
    let c = class_of(o).expect("an object of Python code's class");
    match (o, property(&c, name)) {
        (_, Some(p)) => match &p.1[0] {
            Obj::None => no_way(&c, name, "setter"),
            set => drop(eval::call(set, vec![o.clone(), v], vec![])),
        },
        (Obj::Inst(i), None) => i.set(name, v),
        _ => not_ported(format!("object.__setattr__ of a {}", type_name(o))),
    }
}

/// `o.name = v`.
pub(in crate::parsing) fn set_attribute(o: &Obj, name: &str, v: Obj) {
    match o {
        Obj::Printer(p) => printers::set_attribute(p, name, v),
        Obj::Inst(i) if let ObjClass::Python(c) = &i.class => {
            {
                let known = c.found.borrow();
                if known.at == CHANGES.get() && known.stored.iter().any(|n| n == name) {
                    drop(known);
                    i.set(name, v);
                    return;
                }
            }
            let c = c.clone();
            let plain = matches!(
                find(&c, "__setattr__", None),
                Found::Outside(e) if c.is_basic() || !defines(&e, "__setattr__")
            );
            if let Found::Own(f) = find(&c, "__setattr__", None) {
                with_self(&f, o, Args::new(vec![Obj::str(name), v], vec![]));
                return;
            }
            if let Some(p) = property(&c, name) {
                match &p.1[0] {
                    Obj::None => no_way(&c, name, "setter"),
                    set => drop(eval::call(set, vec![o.clone(), v], vec![])),
                }
                return;
            }
            // (a descriptor)
            if let Found::Own(d @ Obj::Inst(_)) = find(&c, name, None)
                && let Some(dc) = class_of(&d)
                && let Found::Own(set) = find(&dc, "__set__", None)
            {
                with_self(&set, &d, Args::new(vec![o.clone(), v], vec![]));
                return;
            }
            if let Found::Outside(b) = find(&c, name, None)
                && let Some(base) = protocol::base_class(&b)
                && protocol::set_inherited(&base, i, name, &v)
            {
                return;
            }
            if !plain {
                not_ported(format!(
                    "setting {name}, for which the class has its own code"
                ));
            }
            if let Some(message) = refuses(&c, name) {
                raise(ErrorKind::AttributeError, message);
            }
            // (what `args` gives)
            if name == "_args" && c.is_basic() && matches!(v, Obj::Tuple(_)) {
                return i.set_base(v);
            }
            if name != "_args" {
                c.found.borrow_mut().stored.push(name.to_string());
            }
            i.set(name, v);
        }
        Obj::Run(p) if p.class().is_some() => {
            let c = p.class().expect("checked");
            let mut attributes = c.change();
            match attributes.iter_mut().find(|(k, _)| k == name) {
                Some(slot) => slot.1 = v,
                None => attributes.push((name.to_string(), v)),
            }
        }
        Obj::Lambda(f) => set_function_attribute(f, name, v),
        o if name == "COMPLEX_ALLOWED"
            && crate::parsing::objects::module_name(o)
                .is_some_and(|m| &*m == "sympy.utilities.codegen") =>
        {
            crate::utilities::codegen::routine::allow_complex(v.truthy());
        }
        o if let Some(module) = crate::parsing::objects::module_name(o) => {
            not_ported(format!("setting {module}.{name}"));
        }
        o if crate::parsing::core::mpctx::set_attribute(o, name, &v) => {}
        o if crate::parsing::lambdify::mpmatrix::set_attribute(o, name, &v) => {}
        o if crate::parsing::core::stdlib::set_attribute(o, name, &v) => {}
        Obj::Entry(e) if e.target == "object:AssumptionKeys" => {
            predicates::set_q_attribute(name, v);
        }
        Obj::Inst(i) => crate::parsing::protocol::setattr(i, name, v),
        o if crate::parsing::objects::set_shared_attribute(o, name, &v) => {}
        Obj::Entry(e) if e.target.ends_with(".global_parameters") && name == "evaluate" => {
            crate::ctx::set_evaluate(v.truthy());
        }
        Obj::Entry(e) if e.target.ends_with(".global_parameters") && name == "distribute" => {
            crate::ctx::set_distribute(v.truthy());
        }
        Obj::Entry(e)
            if e.target == "sympy.matrices.utilities._dotprodsimp_state" && name == "state" =>
        {
            let state = (!matches!(v, Obj::None)).then(|| v.truthy());
            crate::matrices::simp::set_dotprodsimp_state(state);
        }
        Obj::Entry(e) if e.target == functions::DYNAMICSYMBOLS && name == "_t" => {
            functions::set_time(v);
        }
        Obj::Entry(e) if e.target == functions::DYNAMICSYMBOLS && name == "_str" => {
            functions::set_prime(v);
        }
        o if name == "data" && crate::tensor::data::set(o, &v) => {}
        // (`set_metric` with the metric that it has)
        Obj::Expr(e)
            if e.is_cls(C::TensorIndexType)
                && name == "_metric"
                && eval::getattr(o, "metric").as_expr() == v.as_expr() => {}
        // (it has slots)
        Obj::Expr(e) if e.is_cls(C::Basic) => raise(
            ErrorKind::AttributeError,
            format!("'Basic' object has no attribute '{name}'"),
        ),
        // (a property without a setter)
        Obj::Expr(_) if name.starts_with("is_") => raise(
            ErrorKind::AttributeError,
            format!(
                "property '{name}' of '{}' object has no setter",
                type_name(o)
            ),
        ),
        Obj::Matrix(m) => crate::parsing::matobj::give_attribute(m, name, v),
        o => not_ported(format!(
            "setting the attribute {name} of a {}",
            type_name(o)
        )),
    }
}

fn set_function_attribute(f: &Function, name: &str, v: Obj) {
    let mut attributes = f.attributes.borrow_mut();
    match attributes.iter_mut().find(|(k, _)| k == name) {
        Some(slot) => slot.1 = v,
        None => attributes.push((name.to_string(), v)),
    }
}

/// `obj.name(*args)`.
pub(super) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    if let Obj::Run(p) = o
        && let Some(c) = p.class()
        && matches!(find(c, name, None), Found::Outside(_))
        && let Some(v) = values::class_method(c, name, &args)
    {
        return Ok(v);
    }
    if class_of(o).is_some() || matches!(o, Obj::Run(_)) {
        let f = attribute(o, name).expect("it is one of ours");
        return Ok(eval::call(&f, args.pos, args.kw));
    }
    if let Obj::Entry(e) = o
        && e.kind == NsKind::Type
        && name == "__new__"
    {
        return new_outside(o, args);
    }
    if let Obj::Entry(e) = o
        && e.kind == NsKind::Type
        && let Some(me) = args.pos.first()
        && class_of(me).is_some()
        && let Some(v) = values::method(me, name, args.pos[1..].to_vec(), args.kw.clone())
    {
        return Ok(v);
    }
    if let Obj::Expr(e) = o
        && let Some(f) = class_nodes::attribute(e, name)
    {
        return Ok(eval::call(&f, args.pos, args.kw));
    }
    if let Some(v) = multidispatch::method(o, name, &args) {
        return Ok(v);
    }
    super::methods::method(o, name, args)
}

/// `Base.__new__(cls, *args)` for a class of SymPy or Python.
fn new_outside(base: &Obj, mut args: Args) -> Result<Obj, Args> {
    let Obj::Entry(e) = base else {
        return Err(args);
    };
    let class = match args.pos.first() {
        Some(Obj::Run(p)) if p.class().is_some() => args.pos[0].clone(),
        Some(Obj::Entry(c)) if e.target == "sympy.core.basic.Basic" && args.kw.is_empty() => {
            // Basic.__new__(Add, x, y): the node, as it is
            let exprs: Option<Vec<_>> =
                args.pos[1..].iter().map(|a| a.as_expr().cloned()).collect();
            return match (eval::basic_class(c), exprs) {
                (Some(C::Add | C::Mul | C::Pow | C::Tuple), Some(v)) => {
                    let c = eval::basic_class(c).expect("matched");
                    Ok(Obj::Expr(crate::construct::raw(c, v)))
                }
                _ => not_ported(format!("Basic.__new__ of {}", c.name)),
            };
        }
        _ => return Err(args),
    };
    args.pos.remove(0);
    if metaclass::is_type(e.target) {
        return Ok(metaclass::new_class(&class, args.pos, args.kw));
    }
    if let Some(v) = derived::new(e.target, &class, &mut args) {
        return Ok(v);
    }
    if let Some(v) = values::new(e.target, &class, &mut args) {
        return Ok(v);
    }
    let base = match e.target {
        // (object.__new__ takes arguments only for a class with its own
        // __init__; what it does then is the same)
        "builtins.object" | "abc.ABC" => Obj::None,
        "sympy.parsing.latex.lark.transformer.TransformToSymPyExpr"
            if args.pos.is_empty() && args.kw.is_empty() =>
        {
            Obj::None
        }
        _ if super::is_exception(base) => Obj::tuple(std::mem::take(&mut args.pos)),
        // (its own __init__ takes them)
        "collections.abc.MutableSet" | "_thread._local" => Obj::None,
        NOT_ITERABLE if args.pos.is_empty() && args.kw.is_empty() => Obj::None,
        // (object.__new__, as `find` finds no other in the table)
        "sympy.core.basic.Basic" | "sympy.core.expr.Expr" if args.kw.is_empty() => {
            Obj::tuple(std::mem::take(&mut args.pos))
        }
        "builtins.float" | "builtins.str" if args.kw.is_empty() && args.pos.len() == 1 => {
            eval::call(base, std::mem::take(&mut args.pos), vec![])
        }
        // (object.__new__: what the class keeps in slots is set later)
        _ if protocol::base_class(base).is_some() => Obj::None,
        t => not_ported(format!("{t}.__new__ for a class derived from it")),
    };
    Ok(Obj::Inst(Instance::of(class, base, vec![])))
}

/// `cls(*args)` and calls of the interpreter's other objects.
pub(super) fn call_object(f: &Obj, args: Args) -> Result<Obj, Args> {
    if !matches!(f, Obj::Run(_))
        && let Some(c) = class_of(f)
    {
        return Ok(match find(&c, "__call__", None) {
            Found::Own(g) => with_self(&g, f, args),
            Found::Outside(_) if predicates::is_predicate(&c) => {
                Obj::Expr(predicates::call(f, args))
            }
            Found::Outside(_)
                if let Some(v) =
                    values::method(f, "__call__", args.pos.clone(), args.kw.clone()) =>
            {
                v
            }
            Found::Outside(b) => not_ported(format!(
                "{}.__call__ for an object of a class derived from it",
                type_name_of_class(&b)
            )),
            Found::Nothing => type_error(format!("'{}' object is not callable", c.name)),
        });
    }
    let p = match f {
        Obj::Run(p) => p,
        // (a method of SymPy's class, which `attribute` has found)
        Obj::Method(m) if let Obj::Printer(p) = &m.0 => {
            return Ok(printers::method(p, &m.1, args));
        }
        Obj::Method(m) => return method(&m.0, &m.1, args),
        _ => return multidispatch::call_object(f, args),
    };
    Ok(match &**p {
        PyObj::Class(c) => match c.meta.as_ref().map(|m| find(m, "__call__", None)) {
            Some(Found::Own(g)) => with_self(&g, f, args),
            _ if metaclass::is_metaclass(c) => metaclass::call(c, args),
            _ => new(c, args),
        },
        PyObj::Inherited(me, name) => {
            let word = name.strip_prefix("__").and_then(|n| n.strip_suffix("__"));
            let (left, right) = match word {
                Some(w) => (
                    values::operator(w),
                    w.strip_prefix('r').and_then(values::operator),
                ),
                None => (None, None),
            };
            match (name.as_str(), left, right, args.pos.as_slice()) {
                ("__str__" | "__repr__", ..) => {
                    let text = derived::print("sympy.printing.str.StrPrinter", "_sympystr", me);
                    Obj::str(&text.unwrap_or_else(|| not_ported("super().__str__")))
                }
                (_, Some(op), _, [other]) => {
                    super::nodes::inherited(me, name, |e| eval::binop(op, e, other))
                }
                (_, _, Some(op), [other]) => {
                    super::nodes::inherited(me, name, |e| eval::binop(op, other, e))
                }
                _ => super::nodes::inherited(me, name, |e| {
                    dispatch::method(e, name, args.pos, args.kw)
                }),
            }
        }
        PyObj::Bound(g, me) => match g {
            // object.__init__ and the like
            Obj::Method(m) => match (&m.0, m.1.as_str()) {
                (b, name)
                    if class_of(me).is_some_and(|c| metaclass::is_metaclass(&c))
                        && name != "__init_subclass__" =>
                {
                    metaclass::method(b, name, me, args)
                }
                (class, "__init__") if super::is_exception(class) => {
                    if let Obj::Inst(i) = me {
                        i.set_base(Obj::tuple(args.pos));
                    }
                    Obj::None
                }
                (class, "__str__" | "__repr__")
                    if super::is_exception(class)
                        && let Obj::Inst(i) = me =>
                {
                    Obj::str(&exception_text(i, &m.1))
                }
                (Obj::Entry(e), "__init__")
                    if e.target == "builtins.object" || eval::basic_class(e).is_some() =>
                {
                    Obj::None
                }
                (Obj::Entry(e), "__init_subclass__")
                    if e.target == "builtins.object"
                        && args.pos.is_empty()
                        && args.kw.is_empty() =>
                {
                    Obj::None
                }
                (Obj::Entry(e), "__setattr__")
                    if e.target == "builtins.object" && class_of(me).is_some() =>
                {
                    let [Obj::Str(name), v] = args.pos.as_slice() else {
                        type_error("expected 2 arguments")
                    };
                    set_plain(me, name, v.clone());
                    Obj::None
                }
                (b, name) if matrices::is_part(b) => matrices::call(name, me, args),
                (b, name) if let (Some(base), Obj::Inst(i)) = (protocol::base_class(b), me) => {
                    protocol::call_inherited(&base, i, name, args)
                }
                (b, name) if printers::is_class(b) => match me {
                    Obj::Printer(p) => printers::method(p, name, args),
                    _ => not_ported(format!("{name} of a printer class")),
                },
                (_, name) if derived::class_method(me, name, &args).is_some() => {
                    derived::class_method(me, name, &args).expect("checked")
                }
                (_, name)
                    if let Some(v) =
                        values::method(me, name, args.pos.clone(), args.kw.clone()) =>
                {
                    v
                }
                _ => not_ported(format!("{:?}.{} of a derived class", m.0, m.1)),
            },
            g => with_self(g, me, args),
        },
        PyObj::Static(g) => eval::call(g, args.pos, args.kw),
        PyObj::Native(n) => derived::call_native(n, args),
        PyObj::Closure(f) => crate::parsing::strategies::call_closure(f, args),
        _ => type_error(format!("'{}' object is not callable", p.type_name())),
    })
}

/// `BaseException.__str__` and `__repr__`
fn exception_text(i: &Instance, name: &str) -> String {
    use super::methods::text;
    let args = i.args();
    match (name, args.as_slice()) {
        ("__str__", []) => String::new(),
        ("__str__", [one]) => {
            let key = |c: &Obj| matches!(c, Obj::Entry(e) if e.target == "builtins.KeyError");
            let of_key = match i.class() {
                Obj::Run(p) => p.class().is_some_and(|c| mro(c).iter().any(key)),
                c => key(&c),
            };
            text(one, if of_key { "repr" } else { "str" })
        }
        ("__str__", _) => text(&Obj::tuple(args), "str"),
        (_, [one]) => format!("{}({})", i.class_name(), text(one, "repr")),
        _ => format!("{}{}", i.class_name(), text(&Obj::tuple(args), "repr")),
    }
}

pub(super) fn with_self(f: &Obj, me: &Obj, mut args: Args) -> Obj {
    if let Some(v) = multidispatch::call_of(f, me, &args) {
        return v;
    }
    args.pos.insert(0, me.clone());
    eval::call(f, args.pos, args.kw)
}

/// `cls(*args)`: `__new__`, then `__init__`.
pub(super) fn new(c: &Rc<PyClass>, args: Args) -> Obj {
    // Color('b'): the member with this value
    if let [value] = args.pos.as_slice()
        && args.kw.is_empty()
        && is_enum(c)
        && own_attribute(c, "_missing_").is_none()
    {
        let mut members = members(c).into_iter();
        let found = members
            .find(|m| eval::py_eq(m, value) || eval::py_eq(&eval::getattr(m, "value"), value));
        return found.unwrap_or_else(|| {
            let value = super::methods::text(value, "repr");
            raise(
                ErrorKind::ValueError,
                format!("{value} is not a valid {}", c.name),
            )
        });
    }
    if !c.singleton {
        return new_object(c, args);
    }
    let same = |s: &(Rc<PyClass>, Option<Obj>)| Rc::ptr_eq(&s.0, c);
    let kept = SINGLETONS.with_borrow(|s| s.iter().find(|s| same(s)).and_then(|s| s.1.clone()));
    if let Some(o) = kept {
        return o;
    }
    let made = new_object(c, args);
    SINGLETONS.with_borrow_mut(|s| {
        if let Some(s) = s.iter_mut().find(|s| same(s)) {
            s.1 = Some(made.clone());
        }
    });
    made
}

/// The `__init__` of a class for whose objects nothing else runs.
pub(super) fn only_init(c: &Rc<PyClass>) -> Option<Rc<super::Function>> {
    {
        let kept = c.found.borrow();
        if kept.at == CHANGES.get()
            && let Some(init) = &kept.init
        {
            return init.clone();
        }
    }
    let known = c.known();
    let plain = known.only_object
        && known.printer.is_none()
        && !known.may_be_abstract
        && !c.singleton
        && c.meta.is_none()
        && !is_enum(c)
        && !metaclass::is_metaclass(c)
        && matches!(
            find(c, "__new__", None),
            Found::Outside(Obj::Entry(e)) if e.target == "builtins.object"
        );
    let init = match find(c, "__init__", None) {
        Found::Own(Obj::Lambda(f)) if plain => Some(f),
        _ => None,
    };
    c.found.borrow_mut().init = Some(init.clone());
    init
}

/// `object.__new__(class)`
pub(super) fn empty(class: &Rc<PyClass>) -> Obj {
    Obj::Inst(Instance::empty(class))
}

thread_local! {
    /// The address of the class `deque`, once it is made.
    static DEQUE: Cell<usize> = const { Cell::new(0) };
}

/// Notes the class `collections.deque`.
pub(super) fn note_deque(class: &Obj) {
    if let Obj::Run(p) = class
        && let Some(c) = p.class()
    {
        DEQUE.set(Rc::as_ptr(c) as usize);
    }
}

/// The items of a `deque` that may have any number of them.
pub(super) fn plain_deque(o: &Obj) -> Option<Rc<RefCell<Vec<Obj>>>> {
    let Obj::Inst(i) = o else { return None };
    match &i.class {
        ObjClass::Python(c) if Rc::as_ptr(c) as usize == DEQUE.get() => {}
        _ => return None,
    }
    match (i.base(), i.find("maxlen")) {
        (Obj::List(l), Some(Obj::None)) => Some(l),
        _ => None,
    }
}

fn new_object(c: &Rc<PyClass>, args: Args) -> Obj {
    check_abstract(c);
    let class = object(c);
    let init = find(c, "__init__", None);
    if let Some(target) = c.known().printer {
        let p = printers::new_derived(target, c);
        let me = Obj::Printer(p.clone());
        match init {
            Found::Own(f) => drop(with_self(&f, &me, args)),
            _ => drop(printers::method(&p, "__init__", args)),
        }
        return me;
    }
    let own_init = match &init {
        Found::Own(_) => true,
        Found::Outside(b) => matrices::is_part(b) || protocol::base_class(b).is_some(),
        Found::Nothing => false,
    };
    let made = match find(c, "__new__", None) {
        Found::Own(f) => {
            let mut pos = vec![class.clone()];
            pos.extend(args.pos.iter().cloned());
            let f = unbound(f, &class);
            eval::call(&f, pos, args.kw.clone())
        }
        Found::Outside(Obj::Entry(e))
            if own_init && c.known().only_object && e.target == "builtins.object" =>
        {
            Obj::Inst(Instance::of(class.clone(), Obj::None, vec![]))
        }
        Found::Outside(b) => {
            let object = matches!(&b, Obj::Entry(e) if e.target == "builtins.object");
            if object && !own_init && !(args.pos.is_empty() && args.kw.is_empty()) {
                type_error(format!("{}() takes no arguments", c.name));
            }
            let mut a = super::arguments("__new__", vec![class.clone()]);
            if !object {
                a.pos.extend(args.pos.iter().cloned());
                a.kw.extend(args.kw.iter().cloned());
            }
            match new_outside(&b, a) {
                Ok(v) => v,
                Err(_) => not_ported(format!("making a {}", c.name)),
            }
        }
        Found::Nothing => unreachable!("object has __new__"),
    };
    if !is_instance(&made, &class) {
        return made;
    }
    // (`__new__` can give an object of a class made from this one, whose own
    // `__init__` runs)
    let init = match class_of(&made) {
        Some(of) if !Rc::ptr_eq(&of, c) => find(&of, "__init__", None),
        _ => init,
    };
    match init {
        Found::Own(f) => drop(with_self(&f, &made, args)),
        Found::Outside(b) if matrices::is_part(&b) => drop(matrices::call("__init__", &made, args)),
        Found::Outside(b) if let Some(base) = protocol::base_class(&b) => {
            let Obj::Inst(i) = &made else {
                unreachable!("checked by is_instance")
            };
            protocol::call_inherited(&base, i, "__init__", args);
        }
        // (`list` and `dict`: the others are made by `__new__`)
        Found::Outside(_) => drop(values::method(&made, "__init__", args.pos, args.kw)),
        Found::Nothing => {}
    }
    made
}

/// `isinstance(o, class)` where one of the two is Python code's: `None` if
/// neither is.
pub(super) fn known_instance(o: &Obj, class: &Obj) -> Option<bool> {
    let ours = matches!(class, Obj::Run(p) if p.class().is_some());
    let node = || matches!(o, Obj::Expr(e) if class_nodes::class(e).is_some());
    if ours
        && let Some(m) = class_of(class)
        && let Found::Own(f) = find(&m, "__instancecheck__", None)
    {
        return Some(with_self(&f, class, Args::new(vec![o.clone()], vec![])).truthy());
    }
    let of_class = || {
        matches!(o, Obj::Run(p) if p.class().is_some())
            && matches!(class, Obj::Entry(e) if metaclass::is_type(e.target))
    };
    (ours || class_of(o).is_some() || node() || of_class()).then(|| is_instance(o, class))
}

pub(in crate::parsing) fn is_instance(o: &Obj, class: &Obj) -> bool {
    if let Obj::Expr(e) = o {
        return class_nodes::class(e).is_some_and(|c| is_subclass(&c, class));
    }
    if let (Obj::Run(p), Obj::Entry(want)) = (o, class)
        && let Some(c) = p.class().filter(|c| c.meta.is_none())
    {
        return match metaclass::class_of_class(c) {
            Obj::Entry(e) => e.target == want.target || want.target == "builtins.type",
            _ => false,
        };
    }
    match class_of(o) {
        Some(c) => is_subclass(&c, class),
        None => source_path(class).is_some_and(|path| {
            // (objects that SymPy's modules hold)
            if let Obj::Entry(e) = o {
                let name = e.target.strip_prefix("object:");
                return name.is_some() && name == path.rsplit('.').next();
            }
            let own = crate::parsing::members::path_of(o);
            own.is_some_and(|o| o == path || crate::parsing::members::inherits(&o, &path))
        }),
    }
}

/// The path of a class of SymPy that runs from its source, when Rust may have
/// objects of it too.
fn source_path(class: &Obj) -> Option<String> {
    let Obj::Run(p) = class else {
        return None;
    };
    let c = p.class()?;
    if c.outer.kind != super::ScopeKind::Module {
        return None;
    }
    let Some(Obj::Str(module)) = c.outer.own("__name__") else {
        return None;
    };
    (module.starts_with("sympy.")).then(|| format!("{module}.{}", c.name))
}

/// `issubclass(a, b)`.
pub(super) fn issubclass(a: &Obj, b: &Obj) -> bool {
    if let Some(m) = class_of(b)
        && let Found::Own(f) = find(&m, "__subclasscheck__", None)
    {
        return with_self(&f, b, Args::new(vec![a.clone()], vec![])).truthy();
    }
    if a.is_type() && matches!(b, Obj::Entry(e) if e.target == "builtins.object") {
        return true;
    }
    if let Obj::Run(p) = a
        && let Some(c) = p.class()
    {
        return is_subclass(c, b);
    }
    match (a, b) {
        (Obj::Entry(e), Obj::Run(p))
            if let Some(c) = p.class()
                && c.name == "PicklableWithSlots" =>
        {
            const PATH: &str = "sympy.polys.polyutils.PicklableWithSlots";
            let known = super::library::python_object(PATH);
            let own = matches!(&known, Some(Obj::Run(k)) if Rc::ptr_eq(k, p));
            own && crate::parsing::members::derives(e.target, PATH) == Some(true)
        }
        // (a class of SymPy that runs from its source)
        (Obj::Entry(e), Obj::Run(p)) if let Some(c) = p.class() => class_text(c)
            .and_then(|t| {
                let path = t.strip_prefix("<class '")?.strip_suffix("'>")?.to_string();
                crate::parsing::members::derives(e.target, &path)
            })
            .unwrap_or(false),
        (Obj::Entry(x), Obj::Entry(y)) if x.kind == NsKind::Type && y.kind == NsKind::Type => {
            if x.target == y.target || y.target == "builtins.object" {
                return true;
            }
            if let (Some(x), Some(_)) = (eval::basic_class(x), eval::basic_class(y)) {
                return crate::generated::CLASSES[x as usize]
                    .mro()
                    .contains(y.target);
            }
            match (x.target, y.target) {
                ("builtins.bool", "builtins.int") => true,
                (x, y) if x.starts_with("builtins.") && plain_type(y) => false,
                (x, "builtins.tuple" | "builtins.dict") if plain_type(x) => false,
                (x, y) if x.starts_with("sympy.") && plain_type(y) => false,
                (x, y) if plain_type(x) && y.starts_with("sympy.") => false,
                (x, y) => crate::parsing::members::derives(x, y)
                    .unwrap_or_else(|| not_ported(format!("whether {x} derives from {y}"))),
            }
        }
        _ => not_ported(format!("issubclass({}, {})", type_name(a), type_name(b))),
    }
}

/// Whether `target` is a type of Python that no class of SymPy derives from.
fn plain_type(target: &str) -> bool {
    target.strip_prefix("builtins.").is_some_and(|n| {
        matches!(
            n,
            "int"
                | "float"
                | "bool"
                | "str"
                | "list"
                | "bytes"
                | "complex"
                | "set"
                | "frozenset"
                | "type"
        )
    })
}

/// `len(type.mro(class))`.
pub(super) fn mro_length(class: &Obj) -> usize {
    match class {
        Obj::Run(p) if p.class().is_some() => {
            let v = mro(p.class().expect("checked"));
            let is_object = |c: &&Obj| matches!(c, Obj::Entry(e) if e.target == "builtins.object");
            let others: Vec<&Obj> = v
                .iter()
                .filter(|c| !is_object(c) && matches!(c, Obj::Entry(_)))
                .collect();
            let own = v.iter().filter(|c| matches!(c, Obj::Run(_))).count();
            match others.as_slice() {
                [] => own + 1,
                [other] => own + mro_length(other),
                _ => not_ported("the length of this mro"),
            }
        }
        Obj::Entry(e) if e.target == "builtins.object" => 1,
        Obj::Entry(e) if e.target == "builtins.bool" => 3,
        Obj::Entry(e) if plain_type(e.target) => 2,
        Obj::Entry(e) if let Some(n) = crate::parsing::members::mro_length(e.target) => n,
        _ => not_ported("the length of this mro"),
    }
}

fn is_subclass(c: &Rc<PyClass>, class: &Obj) -> bool {
    if matches!(class, Obj::Run(p) if p.class().is_some_and(|x| Rc::ptr_eq(x, c))) {
        return true;
    }
    mro(c).iter().any(|x| {
        if same_class(x, class) {
            return true;
        }
        let (Obj::Entry(x), Obj::Entry(want)) = (x, class) else {
            return false;
        };
        if want.target == "builtins.object" || x.target == want.target {
            return true;
        }
        if metaclass::is_type(x.target) {
            return want.target == "builtins.type";
        }
        match (eval::basic_class(x), eval::basic_class(want)) {
            (Some(x), Some(_)) => {
                let info = &crate::generated::CLASSES[x as usize];
                info.mro().contains(want.target)
            }
            _ if x.target.starts_with("builtins.") && want.target.starts_with("sympy.") => false,
            _ if want.target.starts_with("builtins.") => false,
            _ if !x.target.starts_with("sympy.") && want.target.starts_with("sympy.") => false,
            _ if matches!(x.target, "enum.Enum" | "abc.ABC") => x.target == want.target,
            _ if let (Some(x), Some(_)) = (class_row(x.target), class_row(want.target)) => {
                x.mro.contains(&want.target)
            }
            _ if let Some(d) = crate::parsing::members::derives(x.target, want.target) => d,
            _ => not_ported(format!("whether {} derives from {}", x.name, want.name)),
        }
    })
}

// ---------------------------------------------------------------------------
// special methods

/// Calls the special method `name` of `o`, if its class has it: `None` if
/// not, or if it returns `NotImplemented`.
pub(in crate::parsing) fn special(o: &Obj, name: &str, args: Vec<Obj>) -> Option<Obj> {
    let c = class_of(o)?;
    let v = match find(&c, name, None) {
        Found::Own(Obj::None) => return None,
        Found::Own(f @ Obj::Lambda(_)) => {
            let mut all = Vec::with_capacity(args.len() + 1);
            all.push(o.clone());
            all.extend(args);
            eval::call(&f, all, vec![])
        }
        Found::Own(f) => {
            let f = bound(f, o, &object(&c));
            eval::call(&f, args, vec![])
        }
        Found::Outside(Obj::Entry(e))
            if matches!(e.target, "builtins.object" | "enum.Enum")
                || metaclass::is_type(e.target) =>
        {
            return None;
        }
        Found::Outside(b) if matrices::is_part(&b) => {
            matrices::call(name, o, super::arguments(name, args))
        }
        Found::Outside(_) if let Some(v) = values::method(o, name, args.clone(), vec![]) => v,
        Found::Outside(b) if let (Some(base), Obj::Inst(i)) = (protocol::base_class(&b), o) => {
            // (what `object` has)
            if OBJECT.contains(&name) && base.lookup(name).is_none() {
                return None;
            }
            let mut a = super::arguments(name, args);
            a.name = name.to_string();
            let v = protocol::call_inherited(&base, i, name, a);
            if protocol::is_not_implemented(&v) {
                return None;
            }
            v
        }
        Found::Outside(b) if let Some(v) = derived::special(o, &b, name, &args) => v?,
        // BaseException.__repr__
        Found::Outside(b) if name == "__repr__" && super::is_exception(&b) => {
            let shown = match eval::getattr(o, "args") {
                Obj::Tuple(t) => (t.iter())
                    .map(|v| super::methods::text(v, "repr"))
                    .collect(),
                _ => vec![],
            };
            Obj::str(&format!("{}({})", c.name, shown.join(", ")))
        }
        Found::Outside(b) => not_ported(format!(
            "{}.{name} for an object of a class derived from it",
            type_name_of_class(&b)
        )),
        Found::Nothing => return None,
    };
    let refused = matches!(&v, Obj::Entry(e) if e.target.contains("NotImplemented"));
    (!refused).then_some(v)
}

/// `add` of `__add__`.
pub(super) fn operator_name(op: Kind) -> &'static str {
    match op {
        Kind::Add => "add",
        Kind::Sub => "sub",
        Kind::Mult => "mul",
        Kind::MatMult => "matmul",
        Kind::Div => "truediv",
        Kind::Mod => "mod",
        Kind::Pow => "pow",
        Kind::FloorDiv => "floordiv",
        Kind::LShift => "lshift",
        Kind::RShift => "rshift",
        Kind::BitOr => "or",
        Kind::BitXor => "xor",
        Kind::BitAnd => "and",
        _ => unreachable!("not a binary operator"),
    }
}

/// The methods that `a op b` asks `a` and `b` for.
pub(super) fn special_names(op: Kind) -> (&'static str, &'static str) {
    match op {
        Kind::Add => ("__add__", "__radd__"),
        Kind::Sub => ("__sub__", "__rsub__"),
        Kind::Mult => ("__mul__", "__rmul__"),
        Kind::MatMult => ("__matmul__", "__rmatmul__"),
        Kind::Div => ("__truediv__", "__rtruediv__"),
        Kind::Mod => ("__mod__", "__rmod__"),
        Kind::Pow => ("__pow__", "__rpow__"),
        Kind::FloorDiv => ("__floordiv__", "__rfloordiv__"),
        Kind::LShift => ("__lshift__", "__rlshift__"),
        Kind::RShift => ("__rshift__", "__rrshift__"),
        Kind::BitOr => ("__or__", "__ror__"),
        Kind::BitXor => ("__xor__", "__rxor__"),
        Kind::BitAnd => ("__and__", "__rand__"),
        _ => unreachable!("not a binary operator"),
    }
}

/// `a op b` where one is an object of Python code's class.
pub(in crate::parsing) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if class_of(a).is_none() && class_of(b).is_none() {
        // (nodes of objects whose classes have operators of their own)
        let own = |o: &Obj, side: &str| match o {
            Obj::Expr(e) if e.python().is_some() => {
                let name = format!("__{side}{}__", operator_name(op));
                super::nodes::has_own(e, &name)
                    .then(|| super::nodes::object(e))
                    .flatten()
            }
            _ => None,
        };
        let (x, y) = (own(a, ""), own(b, "r"));
        if x.is_none() && y.is_none() {
            return None;
        }
        return binop(op, x.as_ref().unwrap_or(a), y.as_ref().unwrap_or(b));
    }
    if op == Kind::Pow
        && let Some(v) = derived::power_operand(a, b)
    {
        return Some(v);
    }
    if let Some(a) = numpy_item(a, b) {
        return binop(op, &a, b);
    }
    if crate::parsing::numpy::item_of(a).is_some()
        && let Some(c) = class_of(b)
        && !matches!(find(&c, "__array__", None), Found::Nothing)
        && matches!(find(&c, "__array_ufunc__", None), Found::Nothing)
        && matches!(find(&c, "__array_priority__", None), Found::Nothing)
    {
        return crate::parsing::numpy::array::binop_as_arrays(op, a, b);
    }
    let (left, right) = special_names(op);
    if values::goes_first(a, b, right)
        && let Some(v) = special(b, right, vec![a.clone()])
    {
        return Some(v);
    }
    if class_of(a).is_some() {
        if let Some(v) = special(a, left, vec![b.clone()]) {
            return Some(v);
        }
    } else if let Some(b) = binop_operand(op, a, b) {
        return Some(eval::binop(op, a, &b));
    }
    if class_of(b).is_some() {
        if let Some(v) = special(b, right, vec![a.clone()]) {
            return Some(v);
        }
    } else if let Some(a) = binop_operand(op, b, a) {
        return Some(eval::binop(op, &a, b));
    }
    eval::unsupported(op, a, b)
}

/// What `sympify(o, strict)` starts from for an object of Python code's
/// class: what its `_sympy_` returns, or the number it converts to. `None`
/// if there is neither.
pub(in crate::parsing) fn converted(o: &Obj) -> Option<Obj> {
    let c = class_of(o)?;
    values::check_sympify(&c);
    if c.is_basic() {
        return match super::nodes::node(o) {
            Some(e) => Some(Obj::Expr(e)),
            None => not_ported(format!("a {} in an expression", c.name)),
        };
    }
    let refuses =
        |x: &Obj| matches!(x, Obj::Entry(e) if e.target == "sympy.core.sympify.CantSympify");
    if mro(&c).iter().any(refuses) {
        raise(ErrorKind::SympifyError, format!("a {}", c.name));
    }
    let has = |n: &str| !matches!(find(&c, n, None), Found::Nothing);
    if ["__sympy__", "flat", "shape", "__array__", "dtype"]
        .into_iter()
        .any(has)
    {
        not_ported(format!("sympify of a {}", c.name));
    }
    if has("_sympy_") {
        return special(o, "_sympy_", vec![]);
    }
    if let Some(v) = crate::parsing::modules::converter_for(&mro(&c)) {
        return Some(eval::call(&v, vec![o.clone()], vec![]));
    }
    // (the converters of `dict`, `tuple`, `set` and `frozenset`)
    if let Obj::Inst(i) = o
        && let base @ (Obj::Dict(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::FrozenSet(_)) = i.base()
    {
        return Some(base);
    }
    // (the converters of `Fraction` and `Decimal`)
    if super::library::standard_number(o).is_some() {
        return Some(Obj::Expr(eval::sympify_expr(o)));
    }
    ["__float__", "__index__", "__int__"]
        .into_iter()
        .find(|n| has(n))
        .and_then(|n| special(o, n, vec![]))
}

/// [`foreign_operand`] for an arithmetic operator.
fn binop_operand(op: Kind, o: &Obj, other: &Obj) -> Option<Obj> {
    if let Obj::Expr(e) = o
        && eval::is_plain(e)
        && let Ok(v) = derived::operand(op, other, o)
    {
        return v;
    }
    foreign_operand(o, other)
}

/// Whether the class derives from `Expr`.
fn is_expr(c: &Rc<PyClass>) -> bool {
    const EXPR: &str = "sympy.core.expr.Expr";
    mro(c).iter().any(|x| match x {
        Obj::Entry(e) => {
            e.target == EXPR
                || crate::parsing::routes::class_mro(e.target).is_none_or(|m| m.contains(EXPR))
        }
        _ => false,
    })
}

/// What the reflected operator of `b` gets for `a`, if that is one of numpy's
/// numbers: its operators put both into arrays, `b` as the one item of its own.
fn numpy_item(a: &Obj, b: &Obj) -> Option<Obj> {
    let c = class_of(b)?;
    let item = crate::parsing::numpy::item_of(a)?;
    let array = [
        "__len__",
        "__array__",
        "__array_ufunc__",
        "__array_priority__",
        "__array_interface__",
        "__array_struct__",
        "__buffer__",
        "__getattr__",
    ];
    let has = |n: &&str| !matches!(find(&c, n, None), Found::Nothing);
    (values::value(b).is_none() && !c.is_basic() && !array.iter().any(has)).then_some(item)
}

/// The number or SymPy object that `o`'s own operators make of `other`;
/// `None` if they return `NotImplemented`.
fn foreign_operand(o: &Obj, other: &Obj) -> Option<Obj> {
    let c = class_of(other).expect("one of the two is ours");
    if let Some(v) = values::value(other)
        && !matches!(o, Obj::Expr(e) if eval::is_plain(e))
        && (c.is_basic() || !matches!(o, Obj::Expr(_)))
        // (a number has no operator for these, so the reflected one is asked)
        && !(matches!(o, Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::Complex(..))
            && matches!(v, Obj::Tuple(_) | Obj::List(_) | Obj::Dict(_)))
    {
        return Some(v);
    }
    let refuses = match o {
        // (its `_op_priority` is below that of a matrix, whose reflected
        // operator is asked)
        Obj::Expr(e) if eval::is_plain(e) && matrices::is_matrix(other) => true,
        // (Basic itself has no operators, and its `==` knows only Basic)
        Obj::Expr(e) if e.is_cls(C::Basic) && !c.is_basic() => true,
        // (they take only what is an Expr)
        Obj::Expr(e) if eval::is_plain(e) && c.is_basic() && !is_expr(&c) => true,
        Obj::Expr(e) if eval::is_plain(e) && !c.is_basic() => {
            if !matches!(find(&c, "_op_priority", None), Found::Nothing) {
                not_ported(format!("an operator of a {} on a {}", type_name(o), c.name));
            }
            // (the operators of an Expr take only another)
            let not_expr = |v: &Obj| {
                e.is_a(Tag::Expr)
                    && match v {
                        Obj::Expr(v) => !v.is_a(Tag::Expr),
                        Obj::Dict(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::FrozenSet(_) => true,
                        _ => false,
                    }
            };
            return converted(other).filter(|v| !not_expr(v));
        }
        Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::Complex(..) | Obj::None => true,
        Obj::Str(_) | Obj::Tuple(_) | Obj::List(_) => {
            matches!(find(&c, "__index__", None), Found::Nothing)
        }
        // (they take what has one of these)
        o if matches!(type_name(o).as_ref(), "mpf" | "mpc") => ["_mpf_", "_mpc_", "_mpmath_"]
            .iter()
            .all(|n| matches!(find(&c, n, None), Found::Nothing)),
        _ => false,
    };
    if !refuses {
        not_ported(format!("an operator of a {} on a {}", type_name(o), c.name));
    }
    None
}

/// `divmod(a, b)` where one is an object of Python code's class.
pub(super) fn divmod(a: &Obj, b: &Obj) -> Option<Obj> {
    if class_of(a).is_none() && class_of(b).is_none() {
        return None;
    }
    if class_of(a).is_some() {
        if let Some(v) = special(a, "__divmod__", vec![b.clone()]) {
            return Some(v);
        }
    } else if foreign_operand(a, b).is_some() {
        not_ported(format!(
            "divmod of a {} and a {}",
            type_name(a),
            type_name(b)
        ));
    }
    if class_of(b).is_some() {
        if let Some(v) = special(b, "__rdivmod__", vec![a.clone()]) {
            return Some(v);
        }
    } else if foreign_operand(b, a).is_some() {
        not_ported(format!(
            "divmod of a {} and a {}",
            type_name(a),
            type_name(b)
        ));
    }
    type_error(format!(
        "unsupported operand type(s) for divmod(): '{}' and '{}'",
        type_name(a),
        type_name(b)
    ))
}

/// `o.__index__()`, for the objects of Python code's classes.
pub(super) fn index(o: &Obj) -> Option<Obj> {
    special(o, "__index__", vec![])
}

pub(super) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    class_of(a)?;
    let name = match op {
        Kind::USub => "__neg__",
        Kind::UAdd => "__pos__",
        Kind::Invert => "__invert__",
        _ => return None,
    };
    Some(special(a, name, vec![]).unwrap_or_else(|| {
        type_error(format!(
            "bad operand type for unary operator: '{}'",
            type_name(a)
        ))
    }))
}

/// [`foreign_operand`] for `==`.
fn compared(o: &Obj, other: &Obj) -> Option<Obj> {
    match matobj::matrix(o) {
        // (what is no matrix then is unequal, as for `NotImplemented`)
        Some(_) => converted(other).filter(|v| matobj::matrix(v).is_some()),
        None => foreign_operand(o, other),
    }
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let same = |a: &Obj, b: &Obj| match (a, b) {
        (Obj::Lambda(x), Obj::Lambda(y)) => Some(Rc::ptr_eq(x, y)),
        (Obj::Run(x), Obj::Run(y)) if x.class().is_some() && y.class().is_some() => {
            Some(same_class(a, b))
        }
        (Obj::Lambda(_), Obj::Run(_)) | (Obj::Run(_), Obj::Lambda(_)) => Some(false),
        (Obj::Lambda(_), Obj::Entry(_)) | (Obj::Entry(_), Obj::Lambda(_)) => Some(false),
        (Obj::Run(p), Obj::Entry(_)) | (Obj::Entry(_), Obj::Run(p)) if p.class().is_some() => {
            Some(false)
        }
        _ => None,
    };
    if class_of(a).is_none() && class_of(b).is_none() {
        return same(a, b);
    }
    if let Some(a) = numpy_item(a, b) {
        return eq(&a, b);
    }
    if let Some(v) = matrices::eq_reflected(a, b) {
        return Some(v);
    }
    if let Some(v) = eq_unaware(a, b).or_else(|| eq_unaware(b, a)) {
        return Some(v);
    }
    if values::goes_first(a, b, "__eq__")
        && let Some(v) = special(b, "__eq__", vec![a.clone()])
    {
        return Some(v.truthy());
    }
    if class_of(a).is_some() {
        if let Some(v) = special(a, "__eq__", vec![b.clone()]) {
            return Some(v.truthy());
        }
    } else if let Some(b) = compared(a, b) {
        return Some(eval::py_eq(a, &b));
    }
    if class_of(b).is_some() {
        if let Some(v) = special(b, "__eq__", vec![a.clone()]) {
            return Some(v.truthy());
        }
    } else if let Some(a) = compared(b, a) {
        return Some(eval::py_eq(&a, b));
    }
    Some(matches!((a, b), (Obj::Inst(x), Obj::Inst(y)) if Rc::ptr_eq(x, y)) || same_class(a, b))
}

/// `a == b` or `a != b` where the class of `a` says what that gives, which
/// need not be a bool.
pub(in crate::parsing) fn equality(name: &str, a: &Obj, b: &Obj) -> Option<Obj> {
    let c = class_of(a)?;
    c.own_or_inherited(name)?;
    special(a, name, vec![b.clone()])
}

/// `a == b` for a `Basic` (or a class) and an object that knows nothing of
/// SymPy: both sides return `NotImplemented`.
fn eq_unaware(a: &Obj, b: &Obj) -> Option<bool> {
    let c = class_of(b)?;
    let of_sympy = match a {
        Obj::Expr(e) => e.as_mat().is_none(),
        Obj::Entry(_) => true,
        _ => false,
    };
    let unaware = [
        "__eq__",
        "_sympy_",
        "__sympy__",
        "__float__",
        "__int__",
        "__index__",
        "__iter__",
        "__getitem__",
        "flat",
        "shape",
        "__array__",
        "dtype",
        "__getattr__",
    ];
    let has = |n: &&str| match find(&c, n, None) {
        Found::Nothing => false,
        Found::Outside(Obj::Entry(e)) => e.target != "builtins.object",
        _ => true,
    };
    (of_sympy && !c.is_basic() && !unaware.iter().any(has)).then_some(false)
}

/// `a < b` and the others.
pub(in crate::parsing) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    if class_of(a).is_none() && class_of(b).is_none() {
        return None;
    }
    if let Some(a) = numpy_item(a, b) {
        return order(op, &a, b);
    }
    if let Some(v) = super::nodes::order(op, a, b) {
        return Some(v);
    }
    let name = |op: CmpOp| match op {
        CmpOp::Lt => "__lt__",
        CmpOp::Le => "__le__",
        CmpOp::Gt => "__gt__",
        CmpOp::Ge => "__ge__",
    };
    if class_of(a).is_some() {
        if let Some(v) = special(a, name(op), vec![b.clone()]) {
            return Some(v);
        }
    } else if let Some(b) = foreign_operand(a, b) {
        return Some(eval::order(op, a, &b));
    }
    if class_of(b).is_some() {
        if let Some(v) = special(b, name(op.reflected()), vec![a.clone()]) {
            return Some(v);
        }
    } else if let Some(a) = foreign_operand(b, a) {
        return Some(eval::order(op.reflected(), b, &a));
    }
    type_error(format!(
        "'{}' not supported between instances of '{}' and '{}'",
        op.symbol(),
        type_name(a),
        type_name(b)
    ))
}

pub(super) fn subscript(o: &Obj, index: &Obj) -> Option<Obj> {
    if let (Some(all), Obj::Str(name)) = (enum_members(o), index) {
        let Obj::Run(p) = o else {
            unreachable!("it is a class")
        };
        let named = p.class().and_then(|c| c.own(name));
        return Some(match named {
            Some(m) if all.iter().any(|x| eval::is_same_object(x, &m)) => m,
            _ => raise(ErrorKind::KeyError, super::methods::text(index, "repr")),
        });
    }
    class_of(o)?;
    Some(
        special(o, "__getitem__", vec![index.clone()]).unwrap_or_else(|| {
            type_error(format!("'{}' object is not subscriptable", type_name(o)))
        }),
    )
}

pub(super) fn contains(o: &Obj, item: &Obj) -> Option<bool> {
    if let Some(all) = enum_members(o) {
        return Some((all.iter()).any(|m| {
            eval::is_same_object(m, item)
                || class_of(item).is_none() && eval::py_eq(&eval::getattr(m, "value"), item)
        }));
    }
    class_of(o)?;
    if let Some(v) = special(o, "__contains__", vec![item.clone()]) {
        return Some(v.truthy());
    }
    Some(dispatch::iterate(o).iter().any(|x| eval::py_eq(x, item)))
}

/// `iter(o)` where `o` or what its `__iter__` gives is Python code's object,
/// as an iterator of the interpreter.
pub(super) fn iterator(o: &Obj) -> Option<Rc<PyIter>> {
    class_of(o)?;
    let v = special(o, "__iter__", vec![])?;
    Some(match (&v, class_of(&v)) {
        (Obj::Iter(it), _) => it.clone(),
        (_, None) => Rc::new(PyIter::new(super::items(&v))),
        (_, Some(c)) => {
            if own_attribute(&c, "__next__").is_none() {
                type_error(format!(
                    "iter() returned non-iterator of type '{}'",
                    type_name(&v)
                ));
            }
            Rc::new(PyIter::new(std::iter::from_fn(move || next(&v))))
        }
    })
}

/// `next(o)` of Python code's object, or None after the last item.
pub(super) fn next(o: &Obj) -> Option<Obj> {
    crate::error::catch_kind(ErrorKind::StopIteration, || {
        special(o, "__next__", vec![])
            .unwrap_or_else(|| type_error(format!("'{}' object is not an iterator", type_name(o))))
    })
}

pub(super) fn iterate(o: &Obj) -> Option<Vec<Obj>> {
    if let Some(all) = enum_members(o) {
        return Some(all);
    }
    if let Some(it) = iterator(o) {
        return Some(dispatch::iterate(&Obj::Iter(it)));
    }
    class_of(o)?;
    let mut out = Vec::new();
    while let Some(item) = crate::error::catch_kind(ErrorKind::IndexError, || {
        special(o, "__getitem__", vec![Obj::Int((out.len() as i64).into())])
            .unwrap_or_else(|| type_error(format!("'{}' object is not iterable", type_name(o))))
    }) {
        out.push(item);
    }
    Some(out)
}

/// `iterable(o)`: what its `_iterable` says, or whether `iter(o)` works and
/// it is no `str`, `dict` or `NotIterable`.
pub(super) fn iterable(o: &Obj) -> Option<bool> {
    let c = class_of(o)?;
    let has = |n: &str| !matches!(find(&c, n, None), Found::Nothing);
    if has("_iterable") {
        return Some(match eval::getattr(o, "_iterable") {
            Obj::Bool(b) => b,
            _ => not_ported("iterable() of an object whose _iterable is no bool"),
        });
    }
    let excluded = [
        "builtins.str",
        "builtins.dict",
        "sympy.utilities.iterables.NotIterable",
    ];
    let is = |p: &&str| is_subclass(&c, &dispatch::object(p, true));
    Some((has("__iter__") || has("__getitem__")) && !excluded.iter().any(is))
}

/// `bool(o)`.
pub(in crate::parsing) fn truthy(o: &Obj) -> Option<bool> {
    class_of(o)?;
    if let Some(v) = special(o, "__bool__", vec![]) {
        return Some(v.truthy());
    }
    Some(special(o, "__len__", vec![]).is_none_or(|n| n.truthy()))
}

/// Whether `format(o, '')` is `str(o)`.
pub(super) fn plain_format(o: &Obj) -> bool {
    class_of(o).is_some_and(|c| !matches!(find(&c, "__format__", None), Found::Own(_)))
}

/// `o.args` of an object of a class that Python code derived from `Basic`.
pub(in crate::parsing) fn basic_args(o: &Obj) -> Option<Vec<Obj>> {
    let c = class_of(o)?;
    (matches!(o, Obj::Inst(_)) && c.is_basic()).then(|| match eval::getattr(o, "args") {
        Obj::Tuple(t) => t.to_vec(),
        _ => not_ported("args that are no tuple"),
    })
}

/// Whether the class of an object of Python code has None for `__hash__`,
/// as it does if it defines `__eq__` only.
pub(in crate::parsing) fn unhashable(o: &Obj) -> bool {
    let Some(c) = class_of(o) else { return false };
    for b in mro(&c) {
        let Obj::Run(p) = &b else { return false };
        let Some(b) = p.class() else { return false };
        match b.own("__hash__") {
            Some(v) => return matches!(v, Obj::None),
            None if b.own("__eq__").is_some() => return true,
            None => {}
        }
    }
    false
}

/// `str(o)` and `repr(o)`, `len(o)`, `int(o)`, ...
pub(crate) fn builtin(name: &str, o: &Obj) -> Option<Obj> {
    let c = class_of(o)?;
    if name == "hash" && unhashable(o) {
        type_error(format!("unhashable type: '{}'", type_name(o)));
    }
    // (the containers' `__str__` is that of `object`: `repr(self)`)
    let own_repr = || matches!(find(&c, "__repr__", None), Found::Own(_));
    let containers = ["list", "tuple", "dict", "set", "frozenset"];
    let methods: &[&str] = match name {
        "str"
            if let Found::Outside(Obj::Entry(e)) = find(&c, "__str__", None)
                && let Some(b) = e.target.strip_prefix("builtins.")
                && containers.contains(&b)
                && own_repr() =>
        {
            &["__repr__"]
        }
        "str" => &["__str__", "__repr__"],
        "repr" => &["__repr__"],
        "len" => &["__len__"],
        "int" => &["__int__", "__index__"],
        "float" => &["__float__", "__index__"],
        "abs" => &["__abs__"],
        "hash" => &["__hash__"],
        _ => return None,
    };
    if let Some(v) = methods.iter().find_map(|m| special(o, m, vec![])) {
        return Some(v);
    }
    if matches!(o, Obj::Run(_)) && matches!(name, "str" | "repr" | "hash") {
        return None;
    }
    match name {
        "str" | "repr" | "hash" => {
            not_ported(format!("{name}() of a {}, which shows its address", c.name))
        }
        _ => type_error(format!("{name}() of a {}", c.name)),
    }
}

/// Whether an object of Python code's class can be indexed and iterated.
pub(in crate::parsing) fn is_sequence(o: &Obj) -> bool {
    let has = |c: &Rc<PyClass>, n: &str| !matches!(find(c, n, None), Found::Nothing);
    class_of(o).is_some_and(|c| !c.is_basic() && has(&c, "__getitem__") && has(&c, "__iter__"))
}
