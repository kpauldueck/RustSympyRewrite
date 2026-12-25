//! The attributes and methods of the printers for C, C++, Fortran, GLSL,
//! JavaScript, R and Rust as objects, beyond what
//! [`super::code_printers`] has for every code printer.

use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::printing::codeprinter::CodePrinter;
use crate::printing::obj_from_py;

use super::dispatch;
use super::eval::{Args, type_error, type_name};
use super::printers;
use super::pyobj::{Obj, PrinterObj};

/// Every attribute that an object of any class derived from `CodePrinter`
/// has, but for the `_print_...` methods and `__...__`.
const NAMES: &[&str] = &[
    "_add",
    "_arrayify",
    "_as_ordered_terms",
    "_can_print",
    "_cast_to_float",
    "_collect_functions",
    "_compare_pretty",
    "_context",
    "_declare_number_const",
    "_default_settings",
    "_dereference",
    "_doprint_loops",
    "_einsum",
    "_expand_fold_binary_op",
    "_expand_reduce_binary_op",
    "_format_code",
    "_get_comment",
    "_get_einsum_string",
    "_get_expression_indices",
    "_get_func_suffix",
    "_get_initial_settings",
    "_get_letter_generator_for_einsum",
    "_get_literal_suffix",
    "_get_loop_opening_ending",
    "_get_math_macro_suffix",
    "_get_matrix",
    "_get_statement",
    "_global_settings",
    "_handle_UnevaluatedExpr",
    "_head",
    "_helper_minimum_maximum",
    "_hprint_Pow",
    "_indent_codestring",
    "_kc",
    "_kf",
    "_lead",
    "_module",
    "_module_format",
    "_nested_binary_math_func",
    "_not_supported",
    "_ns",
    "_number_symbols",
    "_numexpr_functions",
    "_one_or_two_reversed_args",
    "_ones",
    "_operators",
    "_pad_leading_columns",
    "_prec_funcs",
    "_print",
    "_print_level",
    "_rate_index_position",
    "_relationals",
    "_rewrite_known_functions",
    "_rewriteable_functions",
    "_settings",
    "_sort_optimized",
    "_str",
    "_transpose",
    "_traverse_matrix_indices",
    "_wrap_fortran",
    "_zeros",
    "blacklisted",
    "doprint",
    "dtype",
    "emptyPrinter",
    "function_overrides",
    "headers",
    "indent_code",
    "known_constants",
    "known_functions",
    "language",
    "libraries",
    "macros",
    "mangled_symbols",
    "mapping",
    "math_macros",
    "module",
    "module_imports",
    "module_uses",
    "modules",
    "order",
    "parenthesize",
    "printmethod",
    "requires_grad",
    "reserved_words",
    "set_global_settings",
    "standard",
    "stringify",
    "tab",
    "tensorflow_version",
    "torch_version",
    "type_aliases",
    "type_func_suffixes",
    "type_headers",
    "type_literal_suffixes",
    "type_macros",
    "type_mappings",
    "type_math_macro_suffixes",
    "type_modules",
    "used_name",
];

/// Whether `name` is an attribute of some code printer.
fn is_known(name: &str) -> bool {
    name.starts_with("_print_") || name.starts_with("__") || NAMES.contains(&name)
}

/// Whether this is one of the printers of this file.
fn is_ours(p: &CodePrinter) -> bool {
    matches!(
        p.language_name(),
        Some("C" | "C++" | "Fortran" | "GLSL" | "JavaScript" | "R" | "Rust")
    )
}

/// Whether [`call`] knows the method `name` of `p`.
pub(super) fn has_method(p: &CodePrinter, name: &str) -> bool {
    let fortran = p.language_name() == Some("Fortran");
    if name == "indent_code" && matches!(p.language_name(), Some("Julia" | "Octave")) {
        return true;
    }
    is_ours(p)
        && match name {
            "_can_print"
            | "_declare_number_const"
            | "_format_code"
            | "_get_statement"
            | "_rate_index_position"
            | "indent_code" => true,
            "_pad_leading_columns" | "_wrap_fortran" => fortran,
            _ => false,
        }
}

/// `printer.name` for what is no method; `None` for a name that is not
/// known here.
pub(super) fn attribute(p: &PrinterObj, code: &CodePrinter, name: &str) -> Option<Obj> {
    // (what printing has put in the sets since then is not known)
    if !SETS.contains(&name)
        && let Some((_, v)) = p.attributes.borrow().iter().find(|(k, _)| k == name)
    {
        return Some(v.clone());
    }
    let missing = || -> ! {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", p.name()),
        )
    };
    if !is_known(name) {
        missing()
    }
    if !is_ours(code) {
        return None;
    }
    let language = code.language_name();
    let of_c = matches!(language, Some("C" | "C++"));
    let table = |pairs: &[(&str, &str)]| {
        let pair = |(k, v): &(&str, &str)| (Obj::str(k), Obj::str(v));
        Some(Obj::dict(pairs.iter().map(pair).collect()))
    };
    match name {
        "_default_settings" => printers::class_attribute(p.class, name),
        "_operators" => table(code.operators()),
        "_relationals" if language == Some("Fortran") => table(&[("!=", "/=")]),
        "_relationals" => table(&[]),
        "standard" if of_c => Some(Obj::str(code.standard())),
        "_ns" if of_c => Some(Obj::str(&code.namespace())),
        "standard" | "_ns" | "headers" | "libraries" | "macros" | "math_macros" if !of_c => {
            missing()
        }
        "headers" | "libraries" | "macros" => Some(Obj::Set(Rc::default())),
        "_lead" if language == Some("Fortran") => {
            let pairs = code.lead().map(|(k, v)| (Obj::str(k), Obj::str(v)));
            Some(Obj::dict(pairs.to_vec()))
        }
        "_lead" | "_wrap_fortran" | "_pad_leading_columns" | "used_name" | "mangled_symbols"
            if language != Some("Fortran") =>
        {
            missing()
        }
        _ => None,
    }
}

/// The sets that `doprint` makes, or whoever calls `_print` without it.
const SETS: [&str; 2] = ["_not_supported", "_number_symbols"];

/// `printer.name = v`, for a name that no printer asks for.
pub(super) fn set_attribute(p: &PrinterObj, name: &str, v: Obj) {
    if SETS.contains(&name) && matches!(&v, Obj::Set(s) if s.is_empty()) {
        p.set(name, v);
        let attributes = p.attributes.borrow();
        if SETS.iter().all(|n| attributes.iter().any(|(k, _)| k == n)) {
            p.printed.set(true);
        }
        return;
    }
    if is_known(name) {
        not_ported(format!("setting the attribute {name} of a {}", p.name()));
    }
    p.set(name, v);
}

impl PrinterObj {
    /// `self.name` for what was set on the object.
    pub(crate) fn own_attribute(&self, name: &str) -> Option<Obj> {
        super::printers::instance_attribute(self, name)
    }

    /// Keeps `name` as an attribute of the object.
    pub fn set(&self, name: &str, v: Obj) {
        let mut attributes = self.attributes.borrow_mut();
        match attributes.iter_mut().find(|(k, _)| k == name) {
            Some(slot) => slot.1 = v,
            None => attributes.push((name.to_string(), v)),
        }
    }
}

fn text(o: Option<Obj>, method: &str) -> Rc<str> {
    match o.expect("required") {
        Obj::Str(s) => s,
        o => not_ported(format!("{method} of a {}", type_name(&o))),
    }
}

fn lines(o: &Obj, method: &str) -> Vec<String> {
    let line = |o: Obj| match o {
        Obj::Str(s) => s.to_string(),
        o => not_ported(format!("{method} with a line that is a {}", type_name(&o))),
    };
    dispatch::iterate(o).into_iter().map(line).collect()
}

fn list(v: Vec<String>) -> Obj {
    Obj::list(v.iter().map(|s| Obj::str(s)).collect())
}

/// `printer.name(*args)`, or the arguments back for a method that is not
/// here.
pub(super) fn call(p: &CodePrinter, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !is_ours(p) && name != "indent_code" {
        return Err(args);
    }
    let expr = |o: Option<Obj>| -> Expr {
        match o.expect("required") {
            Obj::Expr(e) => e,
            o => not_ported(format!("{name} of a {}", type_name(&o))),
        }
    };
    Ok(match name {
        "_print"
            if matches!(
                args.pos.as_slice(),
                [Obj::Int(_)
                    | Obj::Float(_)
                    | Obj::Str(_)
                    | Obj::Bool(_)
                    | Obj::None
                    | Obj::List(_)
                    | Obj::Tuple(_)]
            ) && args.kw.is_empty() =>
        {
            Obj::str(&p.print_any(&obj_from_py(&args.pos[0])))
        }
        "_print_int" if matches!(args.pos.as_slice(), [Obj::Int(_)]) && args.kw.is_empty() => {
            Obj::str(&p.print_any(&obj_from_py(&args.pos[0])))
        }
        "_print_math_func" => {
            let [e, nest, known] = args.bind(["expr", "nest", "known"], 1);
            let known = match known {
                None | Some(Obj::None) => None,
                Some(Obj::Str(s)) => Some(s),
                Some(o) => not_ported(format!("known as a {}", type_name(&o))),
            };
            let nest = nest.is_some_and(|n| n.truthy());
            Obj::str(&p.math_func(&expr(e), nest, known.as_deref()))
        }
        "_can_print" => {
            let [name] = args.bind(["name"], 1);
            Obj::Bool(p.can_print(&text(name, "_can_print")))
        }
        "_get_statement" => {
            let [code] = args.bind(["codestring"], 1);
            Obj::str(&p.statement(text(code, "_get_statement").to_string()))
        }
        "_rate_index_position" => {
            let [i] = args.bind(["p"], 1);
            let by = match p.language_name() {
                Some("Fortran") => -5,
                _ => 5,
            };
            match i.expect("required") {
                Obj::Int(i) => Obj::Int(i * Int::from(by)),
                o => not_ported(format!("{name} of a {}", type_name(&o))),
            }
        }
        "_declare_number_const" => {
            let [name, value] = args.bind(["name", "value"], 2);
            Obj::str(&p.declare_number_const(&expr(name), &expr(value)))
        }
        "indent_code" => {
            let [code] = args.bind(["code"], 1);
            match code.expect("required") {
                Obj::Str(s) => Obj::str(&p.indent_code(&s)),
                o => list(p.indent_lines(lines(&o, name))),
            }
        }
        "_format_code" | "_wrap_fortran" | "_pad_leading_columns" => {
            let [l] = args.bind(["lines"], 1);
            let l = l.expect("required");
            if let Obj::None = l {
                type_error("'NoneType' object is not iterable");
            }
            let l = lines(&l, name);
            list(match name {
                "_format_code" => p.format_code(l),
                "_wrap_fortran" => p.wrap_fortran(l),
                _ => p.pad_leading_columns(l),
            })
        }
        _ => return Err(args),
    })
}
