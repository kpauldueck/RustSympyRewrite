//! `parse_expr`'s `local_dict` and `global_dict`.
//!
//! The default `global_dict` (`from sympy import *` plus the builtin
//! functions and `max`/`min`) and the `builtins` module are tables read
//! off live SymPy (`generated_namespace.rs`); a caller's dicts hold
//! [`Obj`]s.

use std::sync::Arc;

use crate::error::{ErrorKind, raise};
use crate::expr::UndefData;
use crate::py::PyDict;

use super::generated_namespace::{BUILTINS, DEFAULT_GLOBALS};
use super::pyobj::Obj;

/// What kind of object a namespace entry is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NsKind {
    /// A `Basic` instance.
    Basic,
    /// `Q`, the `AssumptionKeys` instance.
    AssumptionKeys,
    /// A class.
    Type,
    /// Any other callable (a function).
    Callable,
    /// Anything else (modules, dicts, ...).
    Other,
}

/// `bool(obj)`: true, false, or raises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Truth {
    T,
    F,
    N,
}

/// An object of SymPy's default namespace or of `builtins`, as the
/// parser sees it.
#[derive(Debug)]
pub struct NsEntry {
    pub name: &'static str,
    pub kind: NsKind,
    /// `isinstance(obj, (AssumptionKeys, Basic, type)) or callable(obj)`.
    pub defined: bool,
    /// `callable(obj)`.
    pub callable: bool,
    /// `isinstance(obj, Symbol)`.
    pub is_symbol: bool,
    /// `bool(obj)`.
    pub truthy: Truth,
    /// Which object it is: `module.qualname` for classes and functions,
    /// `basic:<encoding>` for a Basic instance rsympy models,
    /// `unmodelled:<class>` or `object:<type>` otherwise.
    pub target: &'static str,
}

impl NsEntry {
    pub(crate) const fn new(
        name: &'static str,
        kind: NsKind,
        flags: &'static str,
        truthy: Truth,
        target: &'static str,
    ) -> NsEntry {
        let f = flags.as_bytes();
        let mut defined = false;
        let mut callable = false;
        let mut is_symbol = false;
        let mut i = 0;
        while i < f.len() {
            match f[i] {
                b'd' => defined = true,
                b'c' => callable = true,
                b's' => is_symbol = true,
                _ => panic!("unknown namespace flag"),
            }
            i += 1;
        }
        NsEntry {
            name,
            kind,
            defined,
            callable,
            is_symbol,
            truthy,
            target,
        }
    }
}

fn find(table: &'static [NsEntry], name: &str) -> Option<&'static NsEntry> {
    table
        .binary_search_by(|e| e.name.cmp(name))
        .ok()
        .map(|i| &table[i])
}

/// An entry of the default `global_dict`.
pub(crate) fn default_globals() -> &'static [NsEntry] {
    DEFAULT_GLOBALS
}

/// The entry for a name of `from sympy import *`.
pub fn default_global(name: &str) -> Option<&'static NsEntry> {
    find(DEFAULT_GLOBALS, name)
}

/// An entry of the `builtins` module.
pub fn builtin(name: &str) -> Option<&'static NsEntry> {
    find(BUILTINS, name)
}

/// `vars(builtins)`.
pub(crate) fn builtins() -> &'static [NsEntry] {
    BUILTINS
}

/// The default namespace's object called `name`, as an [`Obj`].
pub fn default_global_obj(name: &str) -> Option<Obj> {
    default_global(name).map(Obj::from_entry)
}

/// A `global_dict`.
#[derive(Clone)]
pub enum Globals {
    /// The default one: the generated table, plus anything stored into it
    /// since (`eval` adds `__builtins__` to a dict that lacks it).
    Default(PyDict<String, Obj>),
    /// A caller's dict.
    Custom(PyDict<String, Obj>),
}

/// The dicts `parse_expr` works with.
#[derive(Clone)]
pub struct Namespace {
    /// `local_dict`, without its `null` entry.
    pub local: PyDict<String, Obj>,
    /// `local_dict[null]`: the names `auto_symbol` defined.
    pub null_names: Option<Vec<String>>,
    pub global: Globals,
}

impl Namespace {
    /// Empty `local_dict` and the default `global_dict`.
    pub fn new() -> Namespace {
        Namespace {
            local: PyDict::new(),
            null_names: None,
            global: Globals::Default(PyDict::new()),
        }
    }

    /// `name in local_dict`.
    pub fn local_contains(&self, name: &str) -> bool {
        self.local.contains_key(name)
    }

    /// `local_dict.get(name)`.
    pub fn local_get(&self, name: &str) -> Option<Obj> {
        self.local.get(name).cloned()
    }

    /// `local_dict[name] = value`.
    pub fn local_set(&mut self, name: &str, value: Obj) {
        self.local.insert(name.to_string(), value);
    }

    /// `name in global_dict`.
    pub fn global_contains(&self, name: &str) -> bool {
        match &self.global {
            Globals::Default(extra) => extra.contains_key(name) || default_global(name).is_some(),
            Globals::Custom(d) => d.contains_key(name),
        }
    }

    /// `global_dict.get(name)`.
    pub fn global_get(&self, name: &str) -> Option<Obj> {
        match &self.global {
            Globals::Default(extra) => match extra.get(name) {
                Some(v) => Some(v.clone()),
                None => default_global_obj(name),
            },
            Globals::Custom(d) => d.get(name).cloned(),
        }
    }

    /// `local_dict.setdefault(null, set()).add(name)`.
    pub fn add_null_name(&mut self, name: &str) {
        let names = self.null_names.get_or_insert_with(Vec::new);
        if !names.iter().any(|n| n == name) {
            names.push(name.to_string());
        }
    }

    /// `for i in local_dict.pop(null, ()): local_dict[i] = null`.
    pub fn restore_null_names(&mut self) {
        if let Some(names) = self.null_names.take() {
            for n in names {
                self.local.insert(n, Obj::str(""));
            }
        }
    }
}

impl Default for Namespace {
    fn default() -> Self {
        Namespace::new()
    }
}

/// `Function(name)` (no assumptions).
pub fn function_class(name: &str) -> Arc<UndefData> {
    crate::functions::undefined_function(name, &[])
}

/// Raises `KeyError` the way `dict[key]` does.
pub fn key_error(name: &str) -> ! {
    raise(ErrorKind::KeyError, format!("'{name}'"))
}
