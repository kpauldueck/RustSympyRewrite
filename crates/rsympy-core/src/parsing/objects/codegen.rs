//! `codegen` and `make_routine` of `sympy.utilities.codegen`, and the
//! `Routine` with its arguments and results.

use std::rc::Rc;

use super::{dict, required};
use crate::codegen::routine::{
    Argument, ArgumentKind, CodeGen, DataType, Dimensions, Expressions, Routine,
};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::dispatch::iterate;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;

pub(super) const ROUTINE: &str = "sympy.utilities.codegen.Routine";
pub(super) const INPUT_ARGUMENT: &str = "sympy.utilities.codegen.InputArgument";
pub(super) const OUTPUT_ARGUMENT: &str = "sympy.utilities.codegen.OutputArgument";
pub(super) const INOUT_ARGUMENT: &str = "sympy.utilities.codegen.InOutArgument";
pub(super) const RESULT: &str = "sympy.utilities.codegen.Result";

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn string(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        o => not_ported(format!("a name that is a {}", super::type_name(o))),
    }
}

fn exprs(o: Obj) -> Vec<Expr> {
    iterate(&o).iter().map(sympify_expr).collect()
}

/// `is_sequence(expr)` with its items.
fn expressions(o: &Obj) -> Expressions {
    match o {
        Obj::List(_) | Obj::Tuple(_) => Expressions::Sequence(exprs(o.clone())),
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::Tuple) => {
            Expressions::Sequence(e.args().to_vec())
        }
        o => Expressions::One(sympify_expr(o)),
    }
}

/// `for name, expr in name_expr`, or the one pair that it is.
fn named(name_expr: &Obj) -> Vec<(String, Expressions)> {
    let pair = |o: &Obj| match &iterate(o)[..] {
        [name, e] => (string(name), expressions(e)),
        _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
    };
    let items = iterate(name_expr);
    match items.first() {
        Some(Obj::Str(_)) => vec![pair(name_expr)],
        Some(_) => items.iter().map(pair).collect(),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    }
}

pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "codegen" => {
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
            ] = args.bind(
                [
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
                ],
                1,
            );
            let (language, code_gen) = (given(language), given(code_gen));
            let language = match (language, code_gen) {
                (None, None) => raise(ErrorKind::ValueError, "Need either language or code_gen"),
                (Some(_), Some(_)) => raise(
                    ErrorKind::ValueError,
                    "You cannot specify both language and code_gen.",
                ),
                (None, Some(_)) => not_ported("codegen with a given code_gen"),
                (Some(l), None) => string(&l),
            };
            if given(printer).is_some() {
                not_ported("codegen with a given printer");
            }
            let project = project.map_or("project".to_string(), |p| string(&p));
            let standard = given(standard).map(|s| string(&s));
            let generator = CodeGen::new(&language, &project, standard.as_deref());
            let name_expr = named(&required(name_expr));
            if to_files.is_some_and(|o| o.truthy()) {
                not_ported("codegen that writes files");
            }
            let files = crate::codegen::routine::codegen(
                name_expr,
                &generator,
                given(prefix).map(|p| string(&p)).as_deref(),
                header.is_none_or(|o| o.truthy()),
                empty.is_none_or(|o| o.truthy()),
                given(sequence).map(exprs),
                given(globals).map(exprs).unwrap_or_default(),
            );
            let file =
                |(name, text): (String, String)| Obj::tuple(vec![Obj::str(&name), Obj::str(&text)]);
            Obj::list(files.into_iter().map(file).collect())
        }
        "make_routine" => {
            let [name, expr, sequence, globals, language] = args.bind(
                [
                    "name",
                    "expr",
                    "argument_sequence",
                    "global_vars",
                    "language",
                ],
                2,
            );
            let language = language.map_or("F95".to_string(), |l| string(&l));
            let routine = CodeGen::new(&language, "project", None).routine(
                &string(&required(name)),
                expressions(&required(expr)),
                given(sequence).map(exprs),
                given(globals).map(exprs).unwrap_or_default(),
            );
            from_routine(&routine)
        }
        _ => return Err(args),
    })
}

/// `_datatype`.
fn datatype(t: DataType) -> Obj {
    let names = t.names();
    dict(names.map(|(k, v)| (Obj::str(k), Obj::str(v))).to_vec())
}

fn dimensions(d: &Dimensions) -> Obj {
    let pair = |(from, to): &(Expr, Expr)| {
        Obj::tuple(vec![Obj::Expr(from.clone()), Obj::Expr(to.clone())])
    };
    let pairs = d.pairs().iter().map(pair).collect();
    match d {
        Dimensions::None => Obj::None,
        Dimensions::Tuple(_) => Obj::tuple(pairs),
        Dimensions::List(_) => Obj::list(pairs),
    }
}

fn from_argument(a: &Argument) -> Obj {
    let class = match a.kind {
        ArgumentKind::Input => INPUT_ARGUMENT,
        ArgumentKind::Output => OUTPUT_ARGUMENT,
        ArgumentKind::InOut => INOUT_ARGUMENT,
    };
    let mut attributes = vec![
        ("_name", Obj::Expr(a.name.clone())),
        ("_datatype", datatype(a.datatype)),
        ("dimensions", dimensions(&a.dimensions)),
        ("precision", Obj::None),
    ];
    if let Some((expr, result_var)) = &a.output {
        attributes.push(("expr", Obj::Expr(expr.clone())));
        attributes.push(("result_var", Obj::Expr(result_var.clone())));
    }
    Obj::Inst(Instance::new(class, Obj::None, attributes))
}

fn from_routine(r: &Routine) -> Obj {
    let set = |v: &[Expr]| Obj::Set(Rc::new(v.iter().cloned().map(Obj::Expr).collect()));
    let results = r.results.iter().map(|x| {
        let (Some(name), Some(var)) = (&x.name, &x.result_var) else {
            not_ported("a Result named by the hash of its expression")
        };
        let attributes = vec![
            ("_name", Obj::Expr(name.clone())),
            ("_datatype", datatype(x.datatype)),
            ("dimensions", Obj::None),
            ("precision", Obj::None),
            ("expr", Obj::Expr(x.expr.clone())),
            ("result_var", Obj::Expr(var.clone())),
        ];
        Obj::Inst(Instance::new(RESULT, Obj::None, attributes))
    });
    let attributes = vec![
        ("name", Obj::str(&r.name)),
        (
            "arguments",
            Obj::list(r.arguments.iter().map(from_argument).collect()),
        ),
        ("results", Obj::list(results.collect())),
        ("local_vars", set(&r.local_vars)),
        ("global_vars", set(&r.global_vars)),
    ];
    Obj::Inst(Instance::new(ROUTINE, Obj::None, attributes))
}

/// `i.name` where it is a property.
pub(super) fn property(i: &Instance, name: &str) -> Option<Obj> {
    let has_name = [INPUT_ARGUMENT, OUTPUT_ARGUMENT, INOUT_ARGUMENT, RESULT]
        .iter()
        .any(|c| i.is(c));
    match name {
        "name" if has_name => Some(i.get("_name")),
        "variables" | "result_variables" if i.is(ROUTINE) => not_ported(format!("Routine.{name}")),
        _ => None,
    }
}
