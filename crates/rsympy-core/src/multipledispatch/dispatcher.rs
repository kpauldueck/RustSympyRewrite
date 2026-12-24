//! `sympy.multipledispatch.dispatcher`.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::combinatorics::pyset::{PyHash, PySet};
use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::parsing::eval::type_error;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrepr::strip;
use crate::py::PyDict;

use super::classes::{Class, next_hash};
use super::conflict::{Ambiguities, Signature, ambiguities, ordering, super_signature};
use super::utils::{Item, expand_tuples};

/// An item of a signature as it is given: a class, or (`Err`) the `str()` of
/// anything else.
pub type Type = Result<Class, String>;

/// `**kwargs`.
pub type Keywords = [(String, Obj)];

// ---------------------------------------------------------------------------
// the functions that are dispatched to

/// A parameter of a Python function.
#[derive(Clone)]
pub struct Param {
    pub name: String,
    /// Positional-only or positional-or-keyword.
    pub positional: bool,
    pub annotation: Option<Item<Type>>,
}

/// What `inspect` says of a function.
#[derive(Clone, Default)]
pub struct Info {
    pub params: Vec<Param>,
    /// `func.__doc__`.
    pub doc: Option<String>,
    /// `inspect.getsourcefile(func)` and `inspect.getsource(func)`.
    pub source: Option<(String, String)>,
}

/// What calling a function does.
pub enum Body {
    #[allow(clippy::type_complexity)]
    Run(Box<dyn Fn(&[Obj], &Keywords) -> Obj>),
    /// `RaiseNotImplementedError(dispatcher)`, by the dispatcher's name.
    Ambiguous(String),
}

/// A function to register: its name, what `inspect` says of it (if that is
/// known), and what it does.
pub struct Function {
    pub name: String,
    pub info: Option<Info>,
    pub body: Body,
    /// The object it was made from.
    pub(crate) object: Option<Obj>,
}

/// A function object; two are the same if they are one object.
pub type Func = Rc<Function>;

impl Function {
    pub fn new(name: &str, info: Info, body: impl Fn(&[Obj], &Keywords) -> Obj + 'static) -> Func {
        Rc::new(Function {
            name: name.to_string(),
            info: Some(info),
            body: Body::Run(Box::new(body)),
            object: None,
        })
    }

    fn info(&self) -> &Info {
        match &self.info {
            Some(i) => i,
            None => not_ported(format!("inspecting the function {}", self.name)),
        }
    }

    /// `func(*args, **kwargs)`, for arguments of these types.
    pub(crate) fn call(&self, types: &[Class], args: &[Obj], kwargs: &Keywords) -> Obj {
        match &self.body {
            Body::Run(f) => f(args, kwargs),
            Body::Ambiguous(name) => raise(
                ErrorKind::NotImplementedError,
                format!("Ambiguous signature for {name}: <{}>", str_signature(types)),
            ),
        }
    }
}

// ---------------------------------------------------------------------------
// warnings

/// The class of a warning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Warning {
    /// `sympy.multipledispatch.conflict.AmbiguityWarning`.
    Ambiguity,
    /// `DeprecationWarning`.
    Deprecation,
}

thread_local! {
    static CAUGHT: RefCell<Option<Vec<(Warning, String)>>> = const { RefCell::new(None) };
}

/// `warnings.warn(text, category)`.
fn warn(category: Warning, text: String) {
    CAUGHT.with_borrow_mut(|c| {
        if let Some(c) = c {
            c.push((category, text));
        }
    });
}

/// `with warnings.catch_warnings(record=True)`: `f()` and the warnings it
/// gave. (Outside of this they are dropped.)
pub fn catch_warnings<T>(f: impl FnOnce() -> T) -> (T, Vec<(Warning, String)>) {
    let before = CAUGHT.with(|c| c.replace(Some(Vec::new())));
    let answer = catch(f);
    let caught = CAUGHT.with(|c| c.replace(before)).unwrap_or_default();
    (answer.unwrap_or_else(|e| reraise(e)), caught)
}

// ---------------------------------------------------------------------------
// functions for on_ambiguity

/// What `add` calls with the ambiguities it makes.
pub type OnAmbiguity = Rc<dyn Fn(&Dispatcher, &Ambiguities)>;

/// `ambiguity_warn`, the default.
pub fn ambiguity_warn() -> OnAmbiguity {
    Rc::new(|dispatcher, ambiguities| {
        warn(
            Warning::Ambiguity,
            warning_text(dispatcher.name(), ambiguities),
        );
    })
}

/// `ambiguity_register_error_ignore_dup`: registers a function that raises
/// for the super signatures, except for those of one class repeated.
pub fn ambiguity_register_error_ignore_dup() -> OnAmbiguity {
    Rc::new(|dispatcher, ambiguities| {
        for amb in ambiguities.iter() {
            let signature = super_signature(&[amb.0.clone(), amb.1.clone()]);
            if !signature.is_empty() && signature.iter().all(|c| *c == signature[0]) {
                continue;
            }
            dispatcher.add(
                &signature
                    .into_iter()
                    .map(|c| Item::One(Ok(c)))
                    .collect::<Vec<_>>(),
                &raise_not_implemented_error(dispatcher.name(), None),
                &ambiguity_register_error_ignore_dup(),
            );
        }
    })
}

/// `RaiseNotImplementedError(dispatcher)`, made from `object`.
pub(crate) fn raise_not_implemented_error(name: &str, object: Option<Obj>) -> Func {
    Rc::new(Function {
        name: "RaiseNotImplementedError".to_string(),
        info: Some(Info {
            doc: Some("Raise ``NotImplementedError`` when called.".to_string()),
            ..Info::default()
        }),
        body: Body::Ambiguous(name.to_string()),
        object,
    })
}

// ---------------------------------------------------------------------------
// halting

thread_local! {
    static RESOLVE: Cell<bool> = const { Cell::new(true) };
    static UNRESOLVED: RefCell<PySet<Dispatcher>> = RefCell::default();
}

/// `halt_ordering()`: new functions do not order the signatures any more.
pub fn halt_ordering() {
    RESOLVE.set(false);
}

/// `restart_ordering(on_ambiguity)`: they do again, and the dispatchers that
/// were changed meanwhile catch up.
pub fn restart_ordering(on_ambiguity: &OnAmbiguity) {
    RESOLVE.set(true);
    while let Some(dispatcher) = UNRESOLVED.with_borrow_mut(PySet::pop) {
        dispatcher.reorder(on_ambiguity);
    }
}

/// A new process.
pub(crate) fn reset() {
    RESOLVE.set(true);
    UNRESOLVED.set(PySet::new());
}

// ---------------------------------------------------------------------------
// the dispatcher

/// The object a `MethodDispatcher` was last looked up on, and its class.
type Bound = Option<(Obj, Obj)>;

struct Data {
    name: String,
    /// `None` after unpickling, which leaves the slot empty.
    doc: Option<Option<String>>,
    funcs: RefCell<PyDict<Signature, Func>>,
    ordering: RefCell<Vec<Signature>>,
    cache: RefCell<PyDict<Signature, Func>>,
    /// Of a `MethodDispatcher`.
    method: Option<RefCell<Bound>>,
    hash: Cell<i64>,
}

/// `MethodDispatcher.__doc__`.
const METHOD_DOC: &str = "Dispatch methods based on type signature

See Also:
    Dispatcher
";

/// `Dispatcher` and `MethodDispatcher`. A clone is the same object.
#[derive(Clone)]
pub struct Dispatcher(Rc<Data>);

impl PartialEq for Dispatcher {
    fn eq(&self, other: &Dispatcher) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Dispatcher {}

impl PyHash for Dispatcher {
    fn py_hash(&self) -> u64 {
        self.0.hash.get() as u64
    }
}

/// `str(dispatcher)`.
impl std::fmt::Display for Dispatcher {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "<dispatched {}>", self.name())
    }
}

impl Dispatcher {
    /// `Dispatcher(name, doc)`.
    pub fn new(name: &str, doc: Option<&str>) -> Dispatcher {
        Dispatcher::make(name, Some(doc.map(str::to_string)), None)
    }

    /// `MethodDispatcher(name, doc)`.
    pub fn new_method(name: &str, doc: Option<&str>) -> Dispatcher {
        let doc = Some(doc.map(str::to_string));
        Dispatcher::make(name, doc, Some(RefCell::default()))
    }

    fn make(name: &str, doc: Option<Option<String>>, method: Option<RefCell<Bound>>) -> Dispatcher {
        Dispatcher(Rc::new(Data {
            name: name.to_string(),
            doc,
            funcs: RefCell::default(),
            ordering: RefCell::default(),
            cache: RefCell::default(),
            method,
            hash: Cell::new(next_hash()),
        }))
    }

    /// The object with this state, as its attributes say.
    pub(crate) fn from_parts(
        name: &str,
        doc: Option<&str>,
        is_method: bool,
        funcs: PyDict<Signature, Func>,
        ordering: Vec<Signature>,
        cache: PyDict<Signature, Func>,
    ) -> Dispatcher {
        let d = match is_method {
            true => Dispatcher::new_method(name, doc),
            false => Dispatcher::new(name, doc),
        };
        *d.0.funcs.borrow_mut() = funcs;
        *d.0.ordering.borrow_mut() = ordering;
        *d.0.cache.borrow_mut() = cache;
        d
    }

    /// Gives the object another `hash()`: Python's is its address, and the
    /// set of dispatchers that `restart_ordering` empties goes by it.
    pub fn set_hash(&self, hash: i64) {
        self.0.hash.set(hash);
    }

    pub fn name(&self) -> &str {
        &self.0.name
    }

    /// Whether it is a `MethodDispatcher`.
    pub fn is_method(&self) -> bool {
        self.0.method.is_some()
    }

    /// `self.funcs`.
    pub fn funcs(&self) -> PyDict<Signature, Func> {
        self.0.funcs.borrow().clone()
    }

    /// `self.ordering`.
    pub fn ordering(&self) -> Vec<Signature> {
        self.0.ordering.borrow().clone()
    }

    pub(crate) fn cache(&self) -> PyDict<Signature, Func> {
        self.0.cache.borrow().clone()
    }

    /// `self.register(*types, on_ambiguity=...)(func)`.
    pub fn register(&self, types: &[Item<Type>], func: &Func, on_ambiguity: &OnAmbiguity) -> Func {
        self.add(types, func, on_ambiguity);
        func.clone()
    }

    /// `get_func_annotations(func)`: those of its positional parameters, if
    /// all have one. (`None` and `()` are the same to `add`.) For a method,
    /// `self` is not looked at.
    fn get_func_annotations(&self, func: &Func) -> Vec<Item<Type>> {
        let params = &func.info().params;
        let annotations = (params.iter().skip(self.is_method().into()))
            .filter(|p| p.positional)
            .map(|p| p.annotation.clone());
        annotations.collect::<Option<_>>().unwrap_or_default()
    }

    /// `self.add(signature, func, on_ambiguity)`.
    pub fn add(&self, signature: &[Item<Type>], func: &Func, on_ambiguity: &OnAmbiguity) {
        // Handle annotations
        let annotations;
        let mut signature = signature;
        if signature.is_empty() {
            annotations = self.get_func_annotations(func);
            signature = &annotations;
        }

        // Handle union types
        if signature.iter().any(|t| matches!(t, Item::Tuple(_))) {
            for typs in expand_tuples(signature) {
                self.add(&typs, func, on_ambiguity);
            }
            return;
        }

        let types = signature.iter().map(|t| match t {
            Item::One(t) => t,
            Item::Tuple(_) => unreachable!("expanded"),
        });
        for typ in types.clone() {
            if let Err(typ) = typ {
                let str_sig: Vec<&str> = types
                    .map(|c| match c {
                        Ok(c) => c.name(),
                        Err(c) => c,
                    })
                    .collect();
                type_error(format!(
                    "Tried to dispatch on non-type: {typ}\nIn signature: <{}>\nIn function: {}",
                    str_sig.join(", "),
                    self.name()
                ));
            }
        }
        let signature: Signature = types.flatten().cloned().collect();

        self.0.funcs.borrow_mut().insert(signature, func.clone());
        self.reorder(on_ambiguity);
        // (not reached if on_ambiguity raised)
        self.0.cache.borrow_mut().clear();
    }

    /// `self.reorder(on_ambiguity)`.
    pub fn reorder(&self, on_ambiguity: &OnAmbiguity) {
        if RESOLVE.get() {
            let signatures: Vec<Signature> = self.0.funcs.borrow().keys().cloned().collect();
            let order = ordering(&signatures);
            *self.0.ordering.borrow_mut() = order;
            let amb = ambiguities(&signatures);
            if !amb.is_empty() {
                on_ambiguity(self, &amb);
            }
        } else {
            UNRESOLVED.with_borrow_mut(|u| u.add(self.clone()));
        }
    }

    /// `self(*args, **kwargs)`.
    pub fn call(&self, args: &[Obj], kwargs: &Keywords) -> Obj {
        let types: Signature = args.iter().map(Class::type_of).collect();
        self.call_typed(&types, args, kwargs)
    }

    /// The same for arguments whose types are given.
    pub fn call_typed(&self, types: &Signature, args: &[Obj], kwargs: &Keywords) -> Obj {
        let not_found = || -> ! {
            raise(
                ErrorKind::NotImplementedError,
                format!(
                    "Could not find signature for {}: <{}>",
                    self.name(),
                    str_signature(types)
                ),
            )
        };
        if let Some(bound) = &self.0.method {
            let func = self.dispatch(types).unwrap_or_else(|| not_found());
            let Some((obj, _)) = bound.borrow().clone() else {
                raise(
                    ErrorKind::AttributeError,
                    "'MethodDispatcher' object has no attribute 'obj'",
                );
            };
            let types = match &func.body {
                Body::Run(_) => vec![],
                Body::Ambiguous(_) => [&[Class::type_of(&obj)], &types[..]].concat(),
            };
            let with_self = [&[obj], args].concat();
            return func.call(&types, &with_self, kwargs);
        }
        let cached = self.0.cache.borrow().get(types).cloned();
        let func = cached.unwrap_or_else(|| {
            let func = self.dispatch(types).unwrap_or_else(|| not_found());
            let mut cache = self.0.cache.borrow_mut();
            cache.insert(types.clone(), func.clone());
            func
        });
        let attempt = |func: &Func| match catch(|| func.call(types, args, kwargs)) {
            Err(e) if e.kind == ErrorKind::MDNotImplementedError => None,
            r => Some(r.unwrap_or_else(|e| reraise(e))),
        };
        if let Some(v) = attempt(&func) {
            return v;
        }
        let mut at = 0;
        if self.dispatch_next(types, &mut at).is_none() {
            // (next(funcs), to burn the first)
            raise(ErrorKind::StopIteration, "");
        }
        while let Some(func) = self.dispatch_next(types, &mut at) {
            if let Some(v) = attempt(&func) {
                return v;
            }
        }
        raise(
            ErrorKind::NotImplementedError,
            format!(
                "Matching functions for {}: <{}> found, but none completed successfully",
                self.name(),
                str_signature(types)
            ),
        )
    }

    /// `self.dispatch(*types)`: the function for these types.
    pub fn dispatch(&self, types: &Signature) -> Option<Func> {
        if let Some(func) = self.0.funcs.borrow().get(types) {
            return Some(func.clone());
        }
        self.dispatch_next(types, &mut 0)
    }

    /// `list(self.dispatch_iter(*types))`.
    pub fn dispatch_iter(&self, types: &Signature) -> Vec<Func> {
        let mut at = 0;
        std::iter::from_fn(|| self.dispatch_next(types, &mut at)).collect()
    }

    /// `next(self.dispatch_iter(*types))`, from place `at` of the ordering.
    fn dispatch_next(&self, types: &Signature, at: &mut usize) -> Option<Func> {
        loop {
            let signature = self.0.ordering.borrow().get(*at).cloned()?;
            *at += 1;
            if super::conflict::supercedes(types, &signature) {
                return match self.0.funcs.borrow().get(&signature) {
                    Some(func) => Some(func.clone()),
                    None => raise(ErrorKind::KeyError, str_signature(&signature)),
                };
            }
        }
    }

    /// `self.resolve(types)`, deprecated.
    pub fn resolve(&self, types: &Signature) -> Option<Func> {
        warn(
            Warning::Deprecation,
            "resolve() is deprecated, use dispatch(*types)".to_string(),
        );
        self.dispatch(types)
    }

    /// `self.__getstate__()`: the name and the functions.
    pub fn getstate(&self) -> (String, PyDict<Signature, Func>) {
        (self.name().to_string(), self.funcs())
    }

    /// `self.__setstate__(state)` of a new object of the class. The doc is
    /// lost, and reading it raises.
    pub fn from_state(state: (String, PyDict<Signature, Func>), is_method: bool) -> Dispatcher {
        let method = is_method.then(RefCell::default);
        let d = Dispatcher::make(&state.0, None, method);
        let signatures: Vec<Signature> = state.1.keys().cloned().collect();
        *d.0.ordering.borrow_mut() = ordering(&signatures);
        *d.0.funcs.borrow_mut() = state.1;
        d
    }

    /// `self.__doc__`. (That of a `MethodDispatcher` is its class's, which
    /// hides the property of `Dispatcher`.)
    pub fn doc(&self) -> String {
        if self.is_method() {
            return METHOD_DOC.to_string();
        }
        let mut docs = vec![format!("Multiply dispatched method: {}", self.name())];
        match &self.0.doc {
            None => raise(ErrorKind::AttributeError, "doc"),
            Some(Some(doc)) if !doc.is_empty() => docs.push(doc.clone()),
            Some(_) => {}
        }
        let mut other = Vec::new();
        for sig in self.ordering().iter().rev() {
            let func = self.0.funcs.borrow().get(sig).cloned();
            let func = func.unwrap_or_else(|| raise(ErrorKind::KeyError, str_signature(sig)));
            match &func.info().doc {
                Some(doc) if !doc.is_empty() => {
                    let s = format!("Inputs: <{}>\n", str_signature(sig));
                    let line = "-".repeat(s.chars().count());
                    docs.push(format!("{s}{line}\n{}", strip(doc)));
                }
                _ => other.push(str_signature(sig)),
            }
        }
        if !other.is_empty() {
            docs.push(format!("Other signatures:\n    {}", other.join("\n    ")));
        }
        docs.join("\n\n")
    }

    /// `self._help(*args)`: the docstring of the function for these types
    /// (that of `None` if there is none). `help` prints it.
    pub fn help(&self, types: &Signature) -> Option<String> {
        match self.dispatch(types) {
            Some(func) => func.info().doc.clone(),
            None => Some("The type of the None singleton.".to_string()),
        }
    }

    /// `self._source(*args)`: the source text of the function for these
    /// types. `source` prints it.
    pub fn source(&self, types: &Signature) -> String {
        let Some(func) = self.dispatch(types) else {
            type_error("No function found");
        };
        match &func.info().source {
            Some((file, text)) => format!("File: {file}\n\n{text}"),
            None => not_ported(format!("the source text of {}", func.name)),
        }
    }

    /// `MethodDispatcher.__get__(instance, owner)`: remembers the instance in
    /// the one dispatcher that all of them share.
    pub fn get(&self, instance: Obj, owner: Obj) -> Dispatcher {
        if let Some(bound) = &self.0.method {
            *bound.borrow_mut() = Some((instance, owner));
        }
        self.clone()
    }
}

/// `str_signature(sig)`.
pub fn str_signature(sig: &[Class]) -> String {
    sig.iter().map(Class::name).collect::<Vec<_>>().join(", ")
}

/// `warning_text(name, amb)`: the text for ambiguity warnings.
pub fn warning_text(name: &str, amb: &Ambiguities) -> String {
    let mut text = format!("\nAmbiguities exist in dispatched function {name}\n\n");
    text += "The following signatures may result in ambiguous behavior:\n";
    for (a, b) in amb.iter() {
        text += &format!("\t[{}], [{}]\n", str_signature(a), str_signature(b));
    }
    text += "\n\nConsider making the following additions:\n\n";
    let additions: Vec<String> = (amb.iter())
        .map(|(a, b)| {
            let sig = super_signature(&[a.clone(), b.clone()]);
            format!("@dispatch({})\ndef {name}(...)", str_signature(&sig))
        })
        .collect();
    text + &additions.join("\n\n")
}
