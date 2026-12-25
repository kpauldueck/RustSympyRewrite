//! `sympy.printing.python`: `python()`, whose `PythonPrinter` has the
//! methods of `ReprPrinter` and those of `StrPrinter` behind them.

use std::cell::RefCell;
use std::rc::Rc;

use super::repr::{ReprPrinter, ReprSettings};
use super::str::{Derived, StrPrinter, StrSettings};
use super::{Obj, obj_from_py, str_of};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::generated_codeprinters::{PYTHON_PRINTER_METHODS, SYMPY_ATTRIBUTES};
use crate::generated_printing::PRINT_INFO;
use crate::names::print_names;
use crate::parsing::Obj as Py;
use crate::parsing::dispatch;
use crate::parsing::eval::py_eq;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyrepr::iskeyword;

/// A `PythonPrinter`: the expression as Python code.
struct PythonPrinter {
    str: StrPrinter,
    repr: ReprPrinter,
    symbols: RefCell<Vec<String>>,
    functions: RefCell<Vec<String>>,
}

fn add(names: &RefCell<Vec<String>>, name: &str) {
    let mut names = names.borrow_mut();
    if !names.iter().any(|n| n == name) {
        names.push(name.to_string());
    }
}

impl Derived for PythonPrinter {
    fn dispatch(&self, e: &Expr) -> String {
        if let Some(text) = crate::vector::sympyrepr(&self.repr, e) {
            return text;
        }
        if e.has_hooks()
            && let Some(text) = crate::parsing::areas::sympyrepr(&self.repr, e)
        {
            return text;
        }
        if matches!(e.cls(), C::Adjoint | C::Dagger) && e.class_name() == "Dagger" {
            // the `_sympyrepr` that sympy.physics.quantum.dagger gives adjoint
            return format!("Dagger({})", self.repr.print(e.arg(0)));
        }
        let own = PRINT_INFO[e.cls() as usize].repr_print();
        if own.ends_with("._sympyrepr") {
            return self.repr.method(own, e);
        }
        let methods = PYTHON_PRINTER_METHODS;
        let found = print_names(e.cls()).iter().find_map(|n| {
            let i = methods.binary_search_by(|m| m.0.cmp(n)).ok()?;
            Some(methods[i].1)
        });
        match found.map(|f| f.split_once('.').expect("Class.method")) {
            // ReprPrinter.emptyPrinter
            None => self.repr.method("emptyPrinter", e),
            Some(("PythonPrinter", "_print_Symbol")) => {
                add(&self.symbols, &str_of(e));
                self.str.method("_print_Symbol", e)
            }
            Some(("PythonPrinter", _)) => {
                let name = e.class_name();
                if SYMPY_ATTRIBUTES.binary_search(&name).is_err() {
                    add(&self.functions, name);
                }
                self.str.method("_print_Function", e)
            }
            Some(("StrPrinter", "_print_Pow")) => {
                let text = self.str.method("_print_Pow", e);
                let exp = e.arg(1);
                if exp.is_Rational() && !exp.is_Integer() {
                    // the parenthesized exp should be '(Rational(a, b))' so
                    // strip parens, but just check to be sure.
                    let exp = self.repr.print(exp);
                    if let Some(base) = text.strip_suffix(&format!("**({exp})")) {
                        return format!("{base}**{exp}");
                    }
                }
                text
            }
            Some(("StrPrinter", "_print_Quantity" | "_print_Dimension")) => {
                crate::parsing::areas::sympystr(&self.str, e).expect("a class of units")
            }
            Some(("StrPrinter", m)) => self.str.method(m, e),
            Some((_, m)) => self.repr.method(m, e),
        }
    }

    fn print_py(&self, o: &Obj) -> String {
        match o {
            Obj::Expr(e) => self.dispatch(e),
            // (these have a method in StrPrinter, and none in ReprPrinter)
            Obj::Other(Py::Inst(i))
                if matches!(i.class.name(), "Partition" | "FreeGroupElement") =>
            {
                o.py_str()
            }
            // StrPrinter._print_PermutationGroup
            Obj::Other(o @ Py::Inst(i)) if i.class.name() == "PermutationGroup" => {
                let args = dispatch::iterate(&dispatch::attribute(o, "args"));
                let args = args
                    .iter()
                    .map(|a| format!("    {}", self.print_py(&obj_from_py(a))));
                let args: Vec<String> = args.collect();
                format!("PermutationGroup([\n{}])", args.join(",\n"))
            }
            // StrPrinter._print_int, ReprPrinter._print_str, ...
            o => self.repr.print_builtin(o),
        }
    }
}

/// `PythonPrinter`, an object that holds its settings.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.printing.python.PythonPrinter",
    method: |_, name, obj, args| {
        Some(match name {
            "__init__" => {
                let [settings] = args.bind(["settings"], 0);
                match settings {
                    None | Some(Py::None) => {}
                    Some(Py::Dict(d)) if d.borrow().is_empty() => {}
                    Some(_) => not_ported("a PythonPrinter with settings"),
                }
                let settings = [("order", Py::None), ("perm_cyclic", Py::Bool(true))];
                let settings = settings.map(|(k, v)| (Py::str(k), v)).to_vec();
                obj.set("_str", dispatch::object("builtins.str", true));
                obj.set("_settings", Py::dict(settings));
                obj.set("_context", Py::dict(vec![]));
                obj.set("_print_level", Py::Int(0.into()));
                obj.set("symbols", Py::list(vec![]));
                obj.set("functions", Py::list(vec![]));
                Py::None
            }
            "doprint" | "_print" => {
                let [e] = args.bind(["expr"], 1);
                let p = printer(None, true);
                let text = p.print_py(&obj_from_py(&e.expect("required")));
                for (name, new) in [("symbols", &p.symbols), ("functions", &p.functions)] {
                    let mut all = dispatch::iterate(&obj.get(name));
                    for s in new.borrow().iter().map(|s| Py::str(s)) {
                        if !all.iter().any(|o| py_eq(o, &s)) {
                            all.push(s);
                        }
                    }
                    obj.set(name, Py::list(all));
                }
                Py::str(&text)
            }
            _ => return None,
        })
    },
    ..ObjectArea::NONE
};

/// `python(expr)`: Python interpretation of the expression (can be passed
/// to the exec() function without any modifications).
pub fn python(o: &Obj, order: Option<String>, perm_cyclic: bool) -> String {
    let p = printer(order, perm_cyclic);
    let mut expr = p.print_py(o);
    let (symbols, functions) = (p.symbols.borrow(), p.functions.borrow());
    let mut result = String::new();
    // Returning found symbols and functions
    let mut renamed: Vec<(Expr, Expr)> = Vec::new();
    let mut renamed_functions = Vec::new();
    // Escape names that are reserved Python keywords
    let escape = |name: &str| {
        let mut name = format!("{name}_");
        while symbols.contains(&name) || functions.contains(&name) {
            name.push('_');
        }
        name
    };
    for name in symbols.iter() {
        let mut new = name.clone();
        let mut value = None;
        // Remove curly braces from subscripted variables
        if name.contains('{') {
            new = name.replace(['{', '}'], "");
            // (subs sympifies it)
            value = Some(new.clone());
        }
        let value = if iskeyword(&new) {
            new = escape(&new);
            Some(crate::symbol::symbol(&new))
        } else {
            value.map(|v| crate::parsing::sympify_text(&v))
        };
        if let Some(v) = value {
            renamed.push((crate::symbol::symbol(name), v));
        }
        result += &format!("{new} = Symbol('{name}')\n");
    }
    for name in functions.iter() {
        let mut new = name.clone();
        if iskeyword(name) {
            new = escape(name);
            renamed_functions.push((name.clone(), new.clone()));
        }
        result += &format!("{new} = Function('{name}')\n");
    }
    if !renamed.is_empty() || !renamed_functions.is_empty() {
        let Obj::Expr(e) = o else {
            raise(ErrorKind::AttributeError, "no attribute 'subs'")
        };
        let mut e = e.clone();
        if !renamed.is_empty() {
            e = crate::basic::subs(&e, crate::basic::SubsArgs::Unordered(renamed), false);
        }
        for (old, new) in renamed_functions {
            e = rename_function(&e, &old, &new);
        }
        expr = str_of(&e);
    }
    result + "e = " + &expr
}

/// `PythonPrinter(settings)`.
fn printer(order: Option<String>, perm_cyclic: bool) -> Rc<PythonPrinter> {
    Rc::new_cyclic(|me: &std::rc::Weak<PythonPrinter>| {
        let settings = StrSettings {
            order: order.clone(),
            ..StrSettings::default()
        };
        PythonPrinter {
            str: StrPrinter::of_derived(settings, me.clone()),
            repr: ReprPrinter::of_derived(ReprSettings { order, perm_cyclic }, me.clone()),
            symbols: RefCell::default(),
            functions: RefCell::default(),
        }
    })
}

/// `e.subs(Function(old), Function(new))`.
fn rename_function(e: &Expr, old: &str, new: &str) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    let args: Vec<Expr> = e
        .args()
        .iter()
        .map(|a| rename_function(a, old, new))
        .collect();
    if e.is_cls(C::AppliedUndef) && e.class_name() == old {
        let f = crate::functions::undefined_function(new, &[]);
        return crate::functions::call_undefined(&f, args);
    }
    match args.iter().zip(e.args()).all(|(a, b)| a == b) {
        true => e.clone(),
        false => e.func(args),
    }
}
