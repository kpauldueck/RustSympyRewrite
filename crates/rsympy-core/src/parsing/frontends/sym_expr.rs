//! `sympy.parsing.sym_expr.SymPyExpression`, as it is without LFortran and
//! clang: there is no source code that it can read.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, call, type_name};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.parsing.sym_expr.",
    method,
    ..ObjectArea::NONE
};

/// What reading source code in this language comes to: an error.
fn read(mode: &Obj) -> ! {
    let Obj::Str(mode) = mode else {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'lower'", type_name(mode)),
        )
    };
    let error = |msg| raise(ErrorKind::ImportError, msg);
    match mode.to_lowercase().as_str() {
        "f" => error("LFortran is not installed, cannot parse Fortran code"),
        "c" => error("Clang is not installed, cannot parse C code"),
        _ => raise(
            ErrorKind::NotImplementedError,
            "Parser for specified language is not implemented",
        ),
    }
}

/// `[printer(iter) for iter in self._expr]`, which the object keeps.
fn convert(obj: &Rc<Inst>, attribute: &str, printer: &str) -> Obj {
    let printer = dispatch::object(printer, false);
    let out = Obj::list(vec![]);
    obj.set(attribute, out.clone());
    let Obj::List(lines) = &out else {
        unreachable!("a list")
    };
    for e in dispatch::iterate(&obj.attr("_expr")) {
        let line = call(&printer, vec![e], vec![]);
        lines.borrow_mut().push(line);
    }
    out
}

fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if owner != "sympy.parsing.sym_expr.SymPyExpression" {
        return None;
    }
    if name == "__init__" {
        let [source_code, mode] = args.bind(["source_code", "mode"], 0);
        let given = |o: &Option<Obj>| o.as_ref().is_some_and(Obj::truthy);
        match (given(&mode), given(&source_code)) {
            (false, false) => obj.set("_expr", Obj::list(vec![])),
            (true, true) => read(&mode.expect("given")),
            (true, false) => raise(ErrorKind::ValueError, "Source code not present"),
            (false, true) => raise(
                ErrorKind::ValueError,
                "Please specify a mode for conversion",
            ),
        }
        return Some(Obj::None);
    }
    if name == "convert_to_expr" {
        let [_, mode] = args.bind(["src_code", "mode"], 2);
        read(&mode.expect("required"));
    }
    args.bind([], 0);
    Some(match name {
        "convert_to_python" => convert(obj, "_pycode", "sympy.printing.pycode.pycode"),
        "convert_to_c" => convert(obj, "_ccode", "sympy.printing.codeprinter.ccode"),
        "convert_to_fortran" => convert(obj, "_fcode", "sympy.printing.codeprinter.fcode"),
        "return_expr" => obj.attr("_expr"),
        _ => not_ported(format!("SymPyExpression.{name}")),
    })
}
