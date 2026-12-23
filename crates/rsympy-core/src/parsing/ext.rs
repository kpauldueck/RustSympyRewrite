//! What crates built on this one add to the names of [`super::routes`]:
//! functions by module path, and objects of Python classes that are no
//! `Basic` (such as `DiophantineSolutionSet`).
//!
//! A domain crate calls [`register`] once, from its `install()`; the facade
//! crate's `rsympy::install()` calls them all.

use std::sync::RwLock;

use crate::error::not_ported;

use super::eval::Args;
use super::pyobj::Obj;

/// `f(target, args)` calls the function or class whose `module.qualname` is
/// `target`, or hands the arguments back when it does not know it.
pub type FunctionRoute = fn(&str, Args) -> Result<Obj, Args>;

static ROUTES: RwLock<Vec<FunctionRoute>> = RwLock::new(Vec::new());

/// Adds a crate's functions. Adding the same route again does nothing.
pub fn register(route: FunctionRoute) {
    let mut routes = ROUTES.write().expect("no panic while it is held");
    if !routes.iter().any(|r| std::ptr::fn_addr_eq(*r, route)) {
        routes.push(route);
    }
}

/// Calls the function a crate registered as `target`, or hands the
/// arguments back.
pub fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    // (a route may call other routes, so the lock is not held meanwhile)
    let routes = ROUTES.read().expect("no panic while it is held").clone();
    for route in routes {
        args = match route(target, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
    }
    Err(args)
}

/// Reads an object back from `(class, text)`, the form in which
/// `oracle/suite/codec.py` writes it (`{"obj": [class, text]}`); None for
/// a class the crate does not have.
pub type ObjectReader = fn(&str, &str) -> Option<Obj>;

static READERS: RwLock<Vec<ObjectReader>> = RwLock::new(Vec::new());

/// Adds a crate's classes.
pub fn register_reader(reader: ObjectReader) {
    let mut readers = READERS.write().expect("no panic while it is held");
    if !readers.iter().any(|r| std::ptr::fn_addr_eq(*r, reader)) {
        readers.push(reader);
    }
}

/// The object that `text` describes, if a crate has its class.
pub fn read_object(class: &str, text: &str) -> Option<Obj> {
    let readers = READERS.read().expect("no panic while it is held").clone();
    readers.iter().find_map(|r| r(class, text))
}

/// An object of a Python class that is no `Basic`.
pub trait PyObject {
    /// `module.qualname` of its class.
    fn class(&self) -> &'static str;

    fn as_any(&self) -> &dyn std::any::Any;

    /// The text that `oracle/suite/codec.py` writes for it; the first
    /// `New_` in it has the number 1.
    fn text(&self) -> String;

    /// `a == b` in Python.
    fn eq(&self, other: &Obj) -> bool;

    /// `bool(obj)`.
    fn truthy(&self) -> bool {
        not_ported(format!("bool() of a {}", self.class()))
    }

    /// `obj.name`, if that is a value; a method gives None.
    fn attribute(&self, name: &str) -> Option<Obj> {
        let _ = name;
        None
    }

    /// `obj.name(*args, **kwargs)`.
    fn method(&self, name: &str, args: Args) -> Obj {
        let _ = args;
        not_ported(format!("the method {name} of a {}", self.class()))
    }

    /// `obj[idx]`.
    fn subscript(&self, idx: &Obj) -> Obj {
        let _ = idx;
        not_ported(format!("indexing a {}", self.class()))
    }

    /// `list(obj)`.
    fn iterate(&self) -> Vec<Obj> {
        not_ported(format!("iterating a {}", self.class()))
    }
}
