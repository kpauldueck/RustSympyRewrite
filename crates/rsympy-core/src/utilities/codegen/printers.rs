//! The code printers as the objects that a `CodeGen` holds.
//!
//! SymPy's `CodeGen` changes the `_settings` of its printer while it prints
//! (and does not change them back if that raises), and an `FCodePrinter`
//! keeps the names it has given in `mangled_symbols`. So the printer is an
//! [`Inst`] with these attributes, and a [`CodePrinter`] is made of them for
//! each call and leaves behind what it changed.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::calls::call_method;
use crate::parsing::code_printers::NEEDS;
use crate::parsing::eval::{Args, py_eq, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::{dict_get, dict_set};
use crate::parsing::routes_printing::{doprint_with, py_from_obj};
use crate::parsing::{Obj, dispatch};
use crate::printing::codeprinter::{CodePrinter, TYPE_SETTINGS};
use crate::printing::setting_from_py;

use super::generated_printers::PRINTERS;
use super::{needed, sympified};

/// What a new printer of a class has (`generated_printers.rs`).
pub(super) struct PrinterState {
    pub path: &'static str,
    /// Its attributes, in order.
    pub names: &'static [&'static str],
    /// The values of some, as a dict in the recorder's form.
    pub own: &'static str,
    /// Of those that hold objects of `sympy.codegen`.
    pub types: &'static str,
}

fn state(path: &str) -> &'static PrinterState {
    let found = PRINTERS.iter().find(|p| p.path == path);
    found.unwrap_or_else(|| not_ported(format!("a CodeGen with the printer {path}")))
}

/// Whether this is the class of a printer that a `CodeGen` can have.
pub(crate) fn is_printer(path: &str) -> bool {
    PRINTERS.iter().any(|p| p.path == path)
}

pub(crate) fn ours(i: &Inst) -> bool {
    is_printer(i.path())
}

/// The dict that a text of the table describes.
fn read(text: &str) -> Vec<(Obj, Obj)> {
    let o = crate::testing::parse_object(text);
    o.as_dict().borrow().clone()
}

fn find(pairs: &[(Obj, Obj)], name: &str) -> Option<Obj> {
    let found = pairs
        .iter()
        .find(|(k, _)| matches!(k, Obj::Str(k) if &**k == name));
    found.map(|(_, v)| v.clone())
}

fn set(items: Vec<Obj>) -> Obj {
    Obj::Set(Rc::new(items))
}

/// `cls(settings)`, for the class called `path`.
pub(crate) fn new(path: &str, settings: &[(String, Obj)]) -> Rc<Inst> {
    let state = state(path);
    let own = read(state.own);
    let types = read(state.types);
    let setting = |name: &str| {
        let found = settings.iter().find(|(k, _)| k == name);
        found.map(|(_, v)| v.clone())
    };
    let o = Inst::bare(state.path);
    for name in state.names {
        let value = match *name {
            "_settings" => {
                // (`__init__` takes those of the types out)
                let kept = settings.iter().filter(|(k, _)| find(&types, k).is_none());
                Obj::dict(kept.map(|(k, v)| (Obj::str(k), v.clone())).collect())
            }
            "module_uses" => {
                let factory = dispatch::object("builtins.set", true);
                let attributes = vec![("default_factory", factory)];
                let base = Obj::dict(vec![]);
                Obj::Inst(Inst::new("collections.defaultdict", base, attributes))
            }
            "_dereference" => match setting("dereference") {
                Some(v) => set(dispatch::iterate(&v)),
                None => set(vec![]),
            },
            "known_functions" => {
                let known = find(&own, name).expect("in the table");
                if let Some(Obj::Dict(user)) = setting("user_functions") {
                    for (k, v) in user.borrow().iter() {
                        dict_set(known.as_dict(), k, v.clone());
                    }
                }
                known
            }
            "math_macros" if let Some(v) = setting(name) => v,
            name => {
                let v = find(&own, name).or_else(|| find(&types, name));
                let v = v.expect("in the table");
                if let Some(Obj::Dict(given)) = setting(name) {
                    for (k, x) in given.borrow().iter() {
                        dict_set(v.as_dict(), k, x.clone());
                    }
                }
                v
            }
        };
        o.set(name, value);
    }
    o
}

/// `cls()`.
pub(super) fn default(path: &str) -> Rc<Inst> {
    let class = path.rsplit('.').next().expect("a name");
    let p = CodePrinter::new(class, vec![]);
    let settings: Vec<(String, Obj)> = p
        .settings()
        .iter()
        .map(|(k, v)| (k.clone(), py_from_obj(v)))
        .collect();
    new(path, &settings)
}

/// Where a printer whose class derives from ours is kept: it prints, with
/// the `_settings` of the object that has it.
const DERIVED: &str = "<derived>";

/// What `doprint` sets.
fn printed(i: &Inst) {
    i.set("_not_supported", set(vec![]));
    i.set("_number_symbols", set(vec![]));
}

/// The printer that a user gives.
pub(super) fn from_given(printer: Obj) -> Obj {
    match printer {
        Obj::Printer(p) => {
            let o = new(p.class, &p.settings());
            keep_names(&o, &p.mangled.borrow());
            for kind in NEEDS {
                if let Some(needs) = p.own_attribute(kind).filter(|_| o.find(kind).is_some()) {
                    o.set(kind, needs);
                }
            }
            if p.printed.get() {
                printed(&o);
            }
            if p.python.is_some() {
                *p.settings.borrow_mut() = o.attr("_settings");
                o.set(DERIVED, Obj::Printer(p));
            }
            Obj::Inst(o)
        }
        Obj::Inst(i) if ours(&i) => Obj::Inst(i),
        o => not_ported(format!(
            "a CodeGen with a printer of the class {}",
            crate::parsing::eval::type_name(&o)
        )),
    }
}

/// `printer._settings[name]`.
pub(super) fn setting(printer: &Inst, name: &str) -> Obj {
    let settings = printer.attr("_settings");
    let v = dict_get(settings.as_dict(), &Obj::str(name));
    v.unwrap_or_else(|| raise(ErrorKind::KeyError, format!("'{name}'")))
}

/// `CodeGen._printer_method_with_settings`: runs `f` with other settings,
/// which stay if it raises.
pub(super) fn with_settings<T>(
    printer: &Inst,
    settings: &[(&str, Obj)],
    f: impl FnOnce() -> T,
) -> T {
    let ori: Vec<Obj> = settings.iter().map(|(k, _)| setting(printer, k)).collect();
    let all = printer.attr("_settings");
    for (k, v) in settings {
        dict_set(all.as_dict(), &Obj::str(k), v.clone());
    }
    let result = f();
    for ((k, _), v) in settings.iter().zip(ori) {
        dict_set(all.as_dict(), &Obj::str(k), v);
    }
    result
}

/// The functions that are not those of a new printer: given by the user, or
/// put into `known_functions` later.
fn user_functions(i: &Inst) -> Obj {
    let table = find(&read(state(i.path()).own), "known_functions").expect("in the table");
    let known = i.attr("known_functions");
    let known = known.as_dict().borrow();
    let at_first = table.as_dict().borrow();
    let is_known = |k: &Obj| known.iter().any(|(x, _)| py_eq(x, k));
    if !at_first.iter().all(|(k, _)| is_known(k)) {
        not_ported("a printer whose known_functions were taken away");
    }
    let given = dict_get(i.attr("_settings").as_dict(), &Obj::str("user_functions"));
    let given = given.map_or_else(Vec::new, |d| d.as_dict().borrow().clone());
    let mut user = Vec::new();
    for (k, v) in known.iter() {
        let default = at_first.iter().find(|(x, _)| py_eq(x, k));
        let same = match (default, v) {
            (None, _) => false,
            (Some((_, Obj::Str(x))), Obj::Str(y)) => x == y,
            (Some((_, Obj::List(_))), Obj::List(_)) => {
                // (the lists of conditions: a user's is among the settings)
                !given.iter().any(|(x, _)| py_eq(x, k))
            }
            _ => false,
        };
        if !same {
            user.push((k.clone(), v.clone()));
        }
    }
    Obj::dict(user)
}

/// The printer with the settings and names that the object has now.
fn code_printer(i: &Inst) -> Rc<CodePrinter> {
    if !ours(i) {
        not_ported(format!("printing with a {}", i.path()));
    }
    let user = user_functions(i);
    let settings = i.attr("_settings");
    let settings = settings.as_dict().borrow();
    let settings = settings.iter().map(|(k, v)| {
        let Obj::Str(k) = k else {
            not_ported("a setting whose name is no str")
        };
        let v = if &**k == "user_functions" { &user } else { v };
        (k.to_string(), setting_from_py(k, v))
    });
    let mut settings: Vec<_> = settings.collect();
    if i.class_name() == "RustCodePrinter" {
        // (this one looks at the attribute)
        let names = i.attr("_dereference");
        let names = Obj::list(dispatch::iterate(&names));
        settings.retain(|(k, _)| k != "dereference");
        let names = setting_from_py("dereference", &names);
        settings.push(("dereference".to_string(), names));
    }
    for name in TYPE_SETTINGS.iter().chain(&["math_macros"]) {
        if let Some(v) = i.find(name) {
            settings.push((name.to_string(), setting_from_py(name, &v)));
        }
    }
    let p = CodePrinter::new(&i.class_name(), settings);
    if let Some(mangled) = i.find("mangled_symbols") {
        let pair = |(k, v): &(Obj, Obj)| (sympified(k), sympified(v));
        *p.mangled_symbols.borrow_mut() = mangled.as_dict().borrow().iter().map(pair).collect();
    }
    p
}

/// Puts the names that a printer has given into the object's attributes,
/// which have the first of them already.
fn keep_names(i: &Inst, mangled: &[(Expr, Expr)]) {
    if let (Some(symbols), Some(used)) = (i.find("mangled_symbols"), i.find("used_name")) {
        let known = symbols.as_dict().borrow().len();
        for (k, v) in &mangled[known..] {
            let name = v.name().expect("a Symbol").to_lowercase();
            used.as_list().borrow_mut().push(Obj::str(&name));
            let (k, v) = (Obj::Expr(k.clone()), Obj::Expr(v.clone()));
            symbols.as_dict().borrow_mut().push((k, v));
        }
    }
}

/// Runs a method of the printer, and keeps what it changed.
fn run<T>(i: &Inst, f: impl FnOnce(&CodePrinter) -> T) -> T {
    let p = code_printer(i);
    let result = f(&p);
    keep_names(i, &p.mangled_symbols.borrow());
    for (kind, value) in &p.registered.borrow().needs {
        if let Some(Obj::Set(v)) = i.find(kind) {
            let mut v = v.to_vec();
            super::routine::add_all(&mut v, [Obj::str(value)]);
            i.set(kind, set(v));
        }
    }
    result
}

/// `printer.doprint(expr, assign_to=assign_to)`.
pub(crate) fn doprint(printer: &Inst, expr: &Obj, assign_to: &Obj) -> Obj {
    if super::HashName::of(expr).is_some() {
        super::HashName::hidden();
    }
    if let Some(derived) = printer.find(DERIVED) {
        if super::HashName::of(assign_to).is_some() {
            super::HashName::hidden();
        }
        let args = Args::new(vec![expr.clone(), assign_to.clone()], vec![]);
        return call_method(&derived, "doprint", args);
    }
    let result = run(printer, |p| match assign_to {
        o if super::HashName::of(o).is_some() => super::HashName::hidden(),
        to => doprint_with(p, expr, to),
    });
    printed(printer);
    result
}

/// `printer.indent_code(code)` for a string.
pub(super) fn indent_code(printer: &Inst, code: &str) -> String {
    run(printer, |p| p.indent_code(code))
}

/// `JuliaCodePrinter({'human': False, 'strict': False}).indent_code(code)`.
pub(super) fn indent_julia(code: &str) -> String {
    CodePrinter::new("JuliaCodePrinter", vec![]).indent_code(code)
}

/// `printer.name(*args)` of the evaluator.
pub(crate) fn method(printer: &Rc<Inst>, name: &str, args: &mut Args) -> Option<Obj> {
    match name {
        "doprint" => {
            let [expr, assign_to] = args.bind(["expr", "assign_to"], 1);
            let assign_to = assign_to.unwrap_or(Obj::None);
            Some(doprint(printer, &needed(expr), &assign_to))
        }
        "indent_code" => {
            let [code] = args.bind(["code"], 1);
            match needed(code) {
                Obj::Str(code) => Some(Obj::str(&indent_code(printer, &code))),
                Obj::List(_) => None,
                _ => type_error("indent_code of no str"),
            }
        }
        "_print" => {
            let [expr] = args.bind(["expr"], 1);
            match needed(expr) {
                Obj::Expr(e) => Some(Obj::str(&run(printer, |p| p.bare_print(&e)))),
                o => not_ported(format!("_print of {o:?}")),
            }
        }
        _ => None,
    }
}

/// An attribute that the class has.
pub(crate) fn attribute(printer: &Inst, name: &str) -> Option<Obj> {
    (name == "language").then(|| Obj::str(code_printer(printer).language()))
}
