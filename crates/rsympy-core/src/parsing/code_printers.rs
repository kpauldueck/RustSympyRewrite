//! The code printers of `sympy.printing` as objects: what
//! `PythonCodePrinter()` and the others give for their attributes, and their
//! methods.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::printing::codeprinter::CodePrinter;
use crate::printing::{obj_from_py, setting_from_py};

use super::code_printer_members;
use super::dispatch;
use super::eval::{Args, type_name};
use super::pyobj::{Obj, PrinterObj};
use super::routes_printing::doprint_with;

/// The text `s` in an object.
fn is_text(o: &Obj, s: &str) -> bool {
    matches!(o, Obj::Str(t) if **t == *s)
}

impl PrinterObj {
    /// The class's own name.
    pub(crate) fn code_name(&self) -> &'static str {
        self.class.rsplit('.').next().expect("a name")
    }

    /// The items of `module_imports`: each module with a set of names.
    pub fn module_imports(&self) -> Rc<RefCell<crate::parsing::pydict::PyDict>> {
        let Obj::Inst(i) = &self.modules else {
            unreachable!("a defaultdict")
        };
        match i.base() {
            Obj::Dict(d) => d,
            _ => unreachable!("a defaultdict"),
        }
    }

    /// The printer that does the work, with what this one has kept.
    pub(crate) fn code_printer(&self) -> Rc<CodePrinter> {
        let settings = self.settings();
        let settings = settings.iter();
        let settings = settings.map(|(k, v)| (k.clone(), setting_from_py(k, v)));
        let p = CodePrinter::new(self.code_name(), settings.collect());
        p.reserve(&self.reserved.borrow());
        if !self.printed.get() {
            p.never_printed();
        }
        p
    }

    /// Runs the part of `doprint` that asks an object's own method.
    pub(super) fn within_doprint<T>(&self, print: impl FnOnce() -> T) -> T {
        self.printed.set(true);
        let outer = self.inside.replace(true);
        let result = catch(print);
        self.inside.set(outer);
        result.unwrap_or_else(|e| reraise(e))
    }

    /// `self.module_imports[module].add(name)` for what `p` has registered,
    /// and the same for `headers`, `libraries` and `macros`.
    pub(super) fn keep_modules(&self, p: &CodePrinter) {
        let dict = self.module_imports();
        let mut dict = dict.borrow_mut();
        for (module, names) in p.modules() {
            let i = match dict.iter().position(|(m, _)| is_text(m, &module)) {
                Some(i) => i,
                None => {
                    dict.push((Obj::str(&module), Obj::Set(Rc::default())));
                    dict.len() - 1
                }
            };
            let Obj::Set(old) = &dict[i].1 else {
                not_ported("module_imports with something else than sets")
            };
            let mut new = old.to_vec();
            for name in names {
                if !new.iter().any(|n| is_text(n, &name)) {
                    new.push(Obj::str(&name));
                }
            }
            dict[i].1 = Obj::Set(Rc::new(new));
        }
        for kind in NEEDS {
            let needs = p.needs(kind);
            if !needs.is_empty() {
                let mut all = match super::printers::instance_attribute(self, kind) {
                    Some(o) => dispatch::iterate(&o),
                    None => vec![],
                };
                for name in needs {
                    if !all.iter().any(|n| is_text(n, &name)) {
                        all.push(Obj::str(&name));
                    }
                }
                self.set(kind, Obj::Set(Rc::new(all)));
            }
        }
    }

    fn setting(&self, name: &str) -> Option<Obj> {
        self.settings()
            .into_iter()
            .find(|x| x.0 == name)
            .map(|x| x.1)
    }
}

/// The attributes of the C printers that say what the code needs.
pub(crate) const NEEDS: [&str; 3] = ["headers", "libraries", "macros"];

fn no_attribute(p: &PrinterObj, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", p.name()),
    )
}

/// Whether `name` is a method that [`method`] knows.
fn has_method(p: &PrinterObj, name: &str) -> bool {
    if matches!(
        name,
        "doprint" | "_print" | "stringify" | "parenthesize" | "emptyPrinter"
    ) {
        return true;
    }
    if !CodePrinter::exists(p.code_name()) {
        return false;
    }
    let code = p.code_printer();
    match name.strip_prefix("_print_") {
        Some("seq") => !code.module().is_empty() || code.takes_any(),
        Some(x) => code.has_print_method(x),
        None => match name {
            "_get_comment" => code.language_name().is_some(),
            "_module_format" | "_hprint_Pow" => code.is_python(),
            _ => code_printer_members::has_method(&code, name),
        },
    }
}

/// `printer.name`.
pub(super) fn attribute(p: &Rc<PrinterObj>, name: &str) -> Obj {
    if has_method(p, name) {
        return Obj::Method(Rc::new((Obj::Printer(p.clone()), name.to_string())));
    }
    if !CodePrinter::exists(p.code_name()) {
        not_ported(format!("the attribute {name} of a {}", p.name()));
    }
    let code = p.code_printer();
    if let Some(v) = code_printer_members::attribute(p, &code, name) {
        return v;
    }
    match name {
        // (`CodePrinter._print_Heaviside = None`)
        "_print_Heaviside" => return Obj::None,
        _ if name.starts_with("_print_") => no_attribute(p, name),
        "language" => {
            return match code.language_name() {
                Some(l) => Obj::str(l),
                None => no_attribute(p, name),
            };
        }
        "printmethod" => return Obj::str(code.printmethod()),
        "reserved_words" => {
            let own = p.reserved.borrow();
            let words = code.reserved_words().iter().copied();
            let words = words.chain(own.iter().map(String::as_str));
            return Obj::Set(Rc::new(words.map(Obj::str).collect()));
        }
        "order" => {
            return match p.setting(name) {
                Some(v) => v,
                None => raise(ErrorKind::AttributeError, "No order defined."),
            };
        }
        "_module" if !code.module().is_empty() => return Obj::str(code.module()),
        "_module" if code.is_python() => no_attribute(p, name),
        "standard" if code.is_python() => return Obj::str("python3"),
        "module_imports" if code.is_python() => return p.modules.clone(),
        "module_imports" => no_attribute(p, name),
        _ => {}
    }
    not_ported(format!("the attribute {name} of a {}", p.name()))
}

/// `hasattr(printer, name)`.
pub(super) fn has(p: &Rc<PrinterObj>, name: &str) -> bool {
    match catch(|| attribute(p, name)) {
        Ok(_) => true,
        Err(e) if e.kind == ErrorKind::AttributeError => false,
        Err(e) => reraise(e),
    }
}

/// `printer.name(*args)`.
pub(super) fn method(printer: &Obj, name: &str, args: Args) -> Obj {
    let Obj::Printer(p) = printer else {
        unreachable!("a method of a printer")
    };
    if !CodePrinter::exists(p.code_name()) {
        not_ported(format!("{}.{name}", p.name()));
    }
    if let Some(o) = args.pos.first()
        && super::pyrun::is_basic_object(o)
    {
        return super::pyrun::print_object(printer, name, &args)
            .unwrap_or_else(|| not_ported(format!("{}.{name} of this object", p.name())));
    }
    let code = p.code_printer();
    let result = catch(|| code.with_mangled(&p.mangled, || call(&code, name, args)));
    // (what was registered before an error stays)
    p.keep_modules(&code);
    if name == "doprint" {
        p.printed.set(true);
    } else if p.inside.get() && code.has_registered() {
        not_ported("what an object's own print method registers for doprint");
    }
    result.unwrap_or_else(|e| reraise(e))
}

fn call(p: &CodePrinter, name: &str, args: Args) -> Obj {
    let mut args = match code_printer_members::call(p, name, args) {
        Ok(v) => return v,
        Err(args) => args,
    };
    match name {
        "doprint" => {
            let [expr, assign_to] = args.bind(["expr", "assign_to"], 1);
            let assign_to = assign_to.unwrap_or(Obj::None);
            doprint_with(p, &expr.expect("required"), &assign_to)
        }
        "_print" => {
            let [expr] = args.bind(["expr"], 1);
            match expr.expect("required") {
                Obj::Expr(e) => Obj::str(&p.print_any(&crate::printing::Obj::Expr(e))),
                o => not_ported(format!("_print of a {}", type_name(&o))),
            }
        }
        "_module_format" => {
            let [fqn, register] = args.bind(["fqn", "register"], 1);
            match fqn.expect("required") {
                Obj::Str(fqn) => {
                    let register = register.is_none_or(|r| r.truthy());
                    Obj::str(&p.format_module(&fqn, register))
                }
                o => not_ported(format!("_module_format of a {}", type_name(&o))),
            }
        }
        "_hprint_Pow" => {
            let [expr, rational, sqrt] = args.bind(["expr", "rational", "sqrt"], 1);
            let rational = rational.is_some_and(|r| r.truthy());
            match (expr, sqrt) {
                (Some(Obj::Expr(e)), None) => {
                    let e = crate::printing::power_of(&e);
                    Obj::str(&p.print_python_Pow(&e, rational, "math.sqrt"))
                }
                (Some(Obj::Expr(e)), Some(Obj::Str(sqrt))) => {
                    let e = crate::printing::power_of(&e);
                    Obj::str(&p.print_python_Pow(&e, rational, &sqrt))
                }
                _ => not_ported("_hprint_Pow of these arguments"),
            }
        }
        "_get_comment" => {
            let [text] = args.bind(["text"], 1);
            match text.expect("required") {
                Obj::Str(s) => Obj::str(&p.comment_line(&s)),
                o => not_ported(format!("_get_comment of a {}", type_name(&o))),
            }
        }
        "_print_seq" => {
            let [seq] = args.bind(["seq"], 1);
            let items = dispatch::iterate(&seq.expect("required"));
            let items = items.iter().map(|x| p.print_any(&obj_from_py(x)));
            let items = items.collect::<Vec<_>>().join(", ");
            match p.takes_any() {
                // NumExprPrinter._print_seq
                true => Obj::str(&items),
                false => Obj::str(&format!("({items},)")),
            }
        }
        "_print_Pow" if p.is_python() => {
            let [expr, rational] = args.bind(["expr", "rational"], 1);
            match expr.expect("required") {
                Obj::Expr(e) if rational.is_some_and(|r| r.truthy()) => {
                    Obj::str(&p.print_rational_pow(&e))
                }
                Obj::Expr(e) => Obj::str(&p.call_method("Pow", &e)),
                o => not_ported(format!("_print_Pow of a {}", type_name(&o))),
            }
        }
        name => {
            let method = name.strip_prefix("_print_").expect("a _print_ method");
            let [expr] = args.bind(["expr"], 1);
            match expr.expect("required") {
                Obj::Expr(e) => Obj::str(&p.call_method(method, &e)),
                o => not_ported(format!("{name} of a {}", type_name(&o))),
            }
        }
    }
}
