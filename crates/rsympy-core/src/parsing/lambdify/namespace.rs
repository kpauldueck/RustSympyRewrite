//! `lambdify._import` and `_get_namespace`: the names that the generated
//! code finds. Python fills one dict from several; here they are asked in
//! turn, since the code uses few of the names.

use super::super::namespace::{NsKind, builtin, default_global_obj};
use super::super::pyobj::Obj;
use super::super::{dispatch, numpy, scipy};
use super::generated_namespaces::{
    CMATH, MATH, MISSING, MODULE_CMATH, MODULE_MATH, MODULE_MPMATH, MPMATH, Names, SYMPY,
};
use crate::error::{ErrorKind, not_ported, raise};

/// One of the dicts.
#[derive(Clone)]
pub(super) enum Layer {
    /// A dict of the user, or the implementations found in the expression.
    Dict(Vec<(String, Obj)>),
    /// `MODULES[name][0]`, or the `__dict__` of a module.
    Table(Names),
    /// `sympy.__dict__`.
    Sympy,
    /// `NUMPY`.
    Numpy,
    /// `SCIPY`.
    Scipy,
    /// The `__dict__` of numpy, scipy or of a module in it.
    NumpyModule(String),
}

impl Layer {
    pub fn get(&self, name: &str) -> Option<Obj> {
        match self {
            Layer::Dict(d) => {
                let found = d.iter().rev().find(|(k, _)| k == name);
                found.map(|(_, v)| v.clone())
            }
            Layer::Table(names) => find(names, name),
            Layer::Sympy => default_global_obj(name),
            Layer::Numpy => numpy::lambdify_name(name),
            Layer::Scipy => scipy::lambdify_name(name),
            Layer::NumpyModule(module) => numpy::member(module, name),
        }
    }
}

fn find(names: Names, name: &str) -> Option<Obj> {
    let i = names.binary_search_by(|(k, _)| (*k).cmp(name)).ok()?;
    Some(value(names[i].1))
}

/// The object that `gen_tables_lambdify.py` describes so.
fn value(what: &str) -> Obj {
    let Some((kind, text)) = what.split_once(':') else {
        if let Some(name) = what.strip_prefix("builtins.") {
            return Obj::from_entry(builtin(name).expect("a builtin"));
        }
        return dispatch::object(what, false);
    };
    let float = |t: &str| -> f64 { t.parse().expect("a float") };
    match kind {
        "float" => Obj::Float(float(text)),
        "complex" => {
            let (re, im) = text.split_once(',').expect("two numbers");
            Obj::Complex(float(re), float(im))
        }
        "class" => dispatch::object(text, true),
        "module" => dispatch::object(text, false),
        "global" => default_global_obj(text).expect("a name of SymPy"),
        "mpf" | "mpc" => {
            let v: Vec<i64> = text
                .split(' ')
                .map(|t| t.parse().expect("an int"))
                .collect();
            super::mp::raw(&v)
        }
        "object" if text == "mpmath.ctx_mp.MPContext" => super::super::core::mpctx::context(),
        _ => not_ported(format!("the object {text} in lambdified code")),
    }
}

/// The module that an object is, by its name.
pub(super) fn module(o: &Obj) -> Option<&'static str> {
    match o {
        Obj::Entry(e) if is_module(e.target) => Some(e.target),
        _ => None,
    }
}

/// Whether [`dispatch::object`] was given the name of a module.
pub(crate) fn is_module(target: &str) -> bool {
    matches!(target, "math" | "cmath" | "mpmath" | "sympy" | "builtins")
}

/// `module.name`.
pub(super) fn module_attribute(module: &str, name: &str) -> Option<Obj> {
    match module {
        "math" => find(MODULE_MATH, name),
        "cmath" => find(MODULE_CMATH, name),
        "mpmath" => find(MODULE_MPMATH, name),
        "sympy" => default_global_obj(name),
        "builtins" => builtin(name).map(Obj::from_entry),
        _ => None,
    }
}

/// `_import(module)` and `MODULES[module][0]`.
pub(super) fn import(module: &str) -> Layer {
    if module == "numpy" && numpy::on() {
        return Layer::Numpy;
    }
    if module == "scipy" && scipy::on() {
        return Layer::Scipy;
    }
    Layer::Table(match module {
        "math" => MATH,
        "cmath" => CMATH,
        "mpmath" => MPMATH,
        "sympy" => SYMPY,
        m if MISSING.contains(&m) => raise(
            ErrorKind::ImportError,
            format!("Cannot import '{m}' with 'import {m}' command"),
        ),
        m => raise(
            ErrorKind::NameError,
            format!("'{m}' module cannot be used for lambdification"),
        ),
    })
}

/// `_get_namespace(m)`.
pub(super) fn get_namespace(m: &Obj) -> Layer {
    match m {
        Obj::Str(m) => import(m),
        Obj::Dict(d) => Layer::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| match k {
                    Obj::Str(k) => (k.to_string(), v.clone()),
                    // (never looked up)
                    _ => (String::new(), v.clone()),
                })
                .collect(),
        ),
        Obj::Entry(e) => match e.target {
            "math" => Layer::Table(MODULE_MATH),
            "cmath" => Layer::Table(MODULE_CMATH),
            "mpmath" => Layer::Table(MODULE_MPMATH),
            "sympy" => Layer::Sympy,
            t if e.kind != NsKind::Other => {
                not_ported(format!("lambdify with {t} among the modules"))
            }
            t => not_ported(format!("lambdify with the module {t}")),
        },
        o if let Some(name) = crate::parsing::objects::module_name(o) => match &*name {
            "math" => Layer::Table(MODULE_MATH),
            "cmath" => Layer::Table(MODULE_CMATH),
            "mpmath" => Layer::Table(MODULE_MPMATH),
            "sympy" => Layer::Sympy,
            name if numpy::is_module(name) => Layer::NumpyModule(name.to_string()),
            name => not_ported(format!("lambdify with the module {name}")),
        },
        Obj::None
        | Obj::Bool(_)
        | Obj::Int(_)
        | Obj::Float(_)
        | Obj::Complex(..)
        | Obj::Tuple(_)
        | Obj::List(_)
        | Obj::Set(_) => raise(
            ErrorKind::TypeError,
            "Argument must be either a string, dict or module",
        ),
        o => not_ported(format!("lambdify with the module {o:?}")),
    }
}
