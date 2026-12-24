//! `sympy.utilities.codegen`: whole C, Fortran, Julia, Octave and Rust
//! routines (and their headers) from expressions.
//!
//! The classes are Python objects with state, so they are
//! [`Inst`](crate::parsing::instance::Inst)ances here, with the attributes
//! that SymPy's have:
//!
//! - [`routine`]: `DataType`, `Variable`, the arguments, `Result`, `Routine`;
//! - [`generators`]: `CodeGen` and its subclasses;
//! - [`printers`]: the printer that a `CodeGen` holds, which remembers names
//!   and settings from one expression to the next.
//!
//! [`OBJECTS`] connects them to the evaluator.

mod generated_printers;
pub mod generators;
pub mod printers;
pub mod routine;

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch::iterate;
use crate::parsing::eval::{Args, sympify_expr, type_error};
use crate::parsing::instance::{Inst, Member};
use crate::parsing::protocol::ObjectArea;
use crate::parsing::{Obj, dispatch};
use crate::printing::str_of;

use routine::HashName;

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.utilities.codegen.",
    method,
    property: routine::property,
    function,
    ..ObjectArea::NONE
};

fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let owner = owner.rsplit('.').next()?;
    match owner.ends_with("CodeGen") {
        true => generators::method(owner, name, obj, args),
        false => routine::method(owner, name, obj, args),
    }
}

fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path.strip_prefix(OBJECTS.prefix)? {
        "get_default_datatype" => {
            let [expr, complex] = args.bind(["expr", "complex_allowed"], 1);
            let complex = given(complex).is_some_and(|c| c.truthy());
            Obj::Inst(routine::get_default_datatype(&needed(expr), complex))
        }
        "get_code_generator" => {
            let [language, project, standard, printer] =
                args.bind(["language", "project", "standard", "printer"], 1);
            let project = project.unwrap_or(Obj::None);
            Obj::Inst(generators::get_code_generator(
                &needed(language),
                project,
                given(standard),
                printer,
            ))
        }
        "codegen" => codegen(args),
        "make_routine" => {
            let names = [
                "name",
                "expr",
                "argument_sequence",
                "global_vars",
                "language",
            ];
            let [name, expr, sequence, globals, language] = args.bind(names, 2);
            let language = language.unwrap_or_else(|| Obj::str("F95"));
            Obj::Inst(make_routine(
                needed(name),
                &needed(expr),
                given(sequence).as_ref(),
                given(globals).as_ref(),
                &language,
            ))
        }
        _ => return None,
    })
}

/// `make_routine(name, expr, argument_sequence, global_vars, language)`.
pub fn make_routine(
    name: Obj,
    expr: &Obj,
    sequence: Option<&Obj>,
    globals: Option<&Obj>,
    language: &Obj,
) -> Rc<Inst> {
    let code_gen = generators::get_code_generator(language, Obj::None, None, None);
    generators::routine(&code_gen, name, expr, sequence, globals)
}

/// `codegen(name_expr, language, prefix, project, ...)`.
fn codegen(args: &mut Args) -> Obj {
    let names = [
        "name_expr",
        "language",
        "prefix",
        "project",
        "to_files",
        "header",
        "empty",
        "argument_sequence",
        "global_vars",
        "standard",
        "code_gen",
        "printer",
    ];
    let [
        name_expr,
        language,
        prefix,
        project,
        to_files,
        header,
        empty,
        sequence,
        globals,
        standard,
        code_gen,
        printer,
    ] = args.bind(names, 1);
    // Initialize the code generator.
    let code_gen = match (given(language), given(code_gen)) {
        (None, None) => raise(ErrorKind::ValueError, "Need either language or code_gen"),
        (None, Some(Obj::Inst(g))) => g,
        (None, Some(_)) => not_ported("codegen with this code_gen"),
        (Some(_), Some(_)) => raise(
            ErrorKind::ValueError,
            "You cannot specify both language and code_gen.",
        ),
        (Some(language), None) => {
            let project = project.unwrap_or_else(|| Obj::str("project"));
            generators::get_code_generator(&language, project, given(standard), printer)
        }
    };
    let name_expr = needed(name_expr);
    let mut name_expr = indexable(&name_expr);
    let first = |v: &[Obj]| {
        let none = || raise(ErrorKind::IndexError, "list index out of range");
        v.first().cloned().unwrap_or_else(none)
    };
    if matches!(first(&name_expr), Obj::Str(_)) {
        // single tuple is given, turn it into a singleton list with a tuple.
        name_expr = vec![Obj::tuple(name_expr)];
    }
    let prefix = given(prefix).unwrap_or_else(|| first(&indexable(&first(&name_expr))));
    // Construct Routines appropriate for this code_gen from (name, expr) pairs.
    let (sequence, globals) = (given(sequence), given(globals));
    let routines = name_expr.iter().map(|pair| {
        let [name, expr] = &iterate(pair)[..] else {
            raise(ErrorKind::ValueError, "not two values to unpack")
        };
        Obj::Inst(generators::routine(
            &code_gen,
            name.clone(),
            expr,
            sequence.as_ref(),
            globals.as_ref(),
        ))
    });
    let routines = routines.collect::<Vec<_>>();
    let flag = |o: Option<Obj>, default: bool| o.map_or(default, |o| o.truthy());
    if flag(to_files, false) {
        not_ported("codegen that writes files");
    }
    let layout = generators::Layout {
        header: flag(header, true),
        empty: flag(empty, true),
    };
    generators::file_list(&generators::write(&code_gen, &routines, &prefix, layout))
}

// ---------------------------------------------------------------------------
// Python values

/// An argument that is not `None`.
pub(super) fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

pub(super) fn needed(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

/// The items of an object that is indexed too.
fn indexable(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::List(_) | Obj::Tuple(_) | Obj::Expr(_) => iterate(o),
        Obj::Str(_) => not_ported("a str in place of a tuple"),
        _ => type_error("the object is not subscriptable"),
    }
}

/// `str(o)`.
pub(super) fn text_of(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        // (`str(matrix)` is not what the printer makes of it)
        Obj::Expr(e) if e.as_mat().is_none() => str_of(e),
        o if HashName::of(o).is_some() => HashName::hidden(),
        o => match dispatch::call(
            &dispatch::object("builtins.str", true),
            vec![o.clone()],
            vec![],
        ) {
            Obj::Str(s) => s.to_string(),
            _ => type_error("__str__ returned non-string"),
        },
    }
}

/// `repr(o)`.
pub(super) fn repr_of(o: &Obj) -> String {
    match o {
        Obj::Expr(e) => str_of(e),
        Obj::None => "None".to_string(),
        Obj::Bool(true) => "True".to_string(),
        Obj::Bool(false) => "False".to_string(),
        o if HashName::of(o).is_some() => HashName::hidden(),
        Obj::Tuple(v) => {
            let items: Vec<String> = v.iter().map(repr_of).collect();
            match &items[..] {
                [one] => format!("({one},)"),
                _ => format!("({})", items.join(", ")),
            }
        }
        Obj::List(v) => {
            let items: Vec<String> = v.borrow().iter().map(repr_of).collect();
            format!("[{}]", items.join(", "))
        }
        Obj::Dict(v) => {
            let pair = |(k, v): &(Obj, Obj)| format!("{}: {}", repr_of(k), repr_of(v));
            let items: Vec<String> = v.borrow().iter().map(pair).collect();
            format!("{{{}}}", items.join(", "))
        }
        Obj::Set(v) => match &v[..] {
            [] => "set()".to_string(),
            [one] => format!("{{{}}}", repr_of(one)),
            _ => not_ported("the text of a set: Python's set order"),
        },
        o => match dispatch::call(
            &dispatch::object("builtins.repr", false),
            vec![o.clone()],
            vec![],
        ) {
            Obj::Str(s) => s.to_string(),
            _ => type_error("__repr__ returned non-string"),
        },
    }
}

/// `"%s" % o`: a tuple is taken for all the values.
pub(super) fn formatted(o: &Obj) -> String {
    match o {
        Obj::Tuple(v) => match &v[..] {
            [one] => text_of(one),
            _ => type_error("not all arguments converted during string formatting"),
        },
        o => text_of(o),
    }
}

/// `"".join(v)`'s check of an item.
pub(super) fn string(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        _ => type_error("expected a str"),
    }
}

/// An attribute of an object that a member of `objects` reads.
pub(super) fn is_a(o: &Obj, class: &str) -> bool {
    matches!(o, Obj::Inst(i) if i.is_instance(class))
}

/// The items of an attribute that is a list.
pub(super) fn items(i: &Inst, name: &str) -> Vec<Obj> {
    match i.attr(name) {
        Obj::Set(v) | Obj::FrozenSet(v) => v.to_vec(),
        o => iterate(&o),
    }
}

/// `e.shape` of a matrix, or of an array.
pub(super) fn shape_of(o: &Obj) -> Vec<Obj> {
    if let Obj::Expr(e) = o
        && crate::matrices::expressions::is_matrix(e)
    {
        let (rows, cols) = crate::matrices::expressions::shape(e);
        return vec![Obj::Expr(rows), Obj::Expr(cols)];
    }
    iterate(&o.attr("shape"))
}

/// Whether it is a `MatrixBase` or a `MatrixExpr`.
pub(super) fn is_matrix(o: &Obj) -> bool {
    match o {
        Obj::Matrix(_) => true,
        Obj::Expr(e) => crate::matrices::expressions::is_matrix(e),
        _ => false,
    }
}

/// `o + n` for a dimension.
pub(super) fn plus(o: &Obj, n: i64) -> Obj {
    dispatch::binary("+", o, &Obj::Int(n.into()))
}

/// The attribute of the class (`code_extension`).
pub(super) fn class_text(i: &Inst, name: &str) -> &'static str {
    match i.class.lookup(name) {
        Some((_, Member::Str(s))) => s,
        _ => i.no_attribute(name),
    }
}

/// `sympify(o)`, also of a matrix.
pub(super) fn sympified(o: &Obj) -> crate::expr::Expr {
    sympify_expr(o)
}
