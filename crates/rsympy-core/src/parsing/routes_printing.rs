//! Routes to `sympy.printing`: the pretty printer and the code printers
//! (see [`super::routes`]).

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::printing::codeprinter::{CodePrinter, Statement};
use crate::printing::obj_from_py;
use crate::printing::pretty::{PrettySettings, pretty};
use crate::printing::str::FullPrec;

use super::eval::{Args, index, sympify, sympify_expr};
use super::pyobj::Obj;
use super::routes::printed;

/// `Printer.__init__`'s check of its settings.
fn unknown_setting(k: &str) -> ! {
    raise(ErrorKind::TypeError, format!("Unknown setting '{k}'."))
}

fn pretty_settings(args: &mut Args) -> PrettySettings {
    let mut st = PrettySettings::default();
    for (k, v) in std::mem::take(&mut args.kw) {
        let text = || match &v {
            Obj::Str(t) => t.to_string(),
            _ => not_ported(format!("pretty with this {k}")),
        };
        match k.as_str() {
            "order" => st.order = (!matches!(v, Obj::None)).then(text),
            "full_prec" => {
                st.full_prec = match &v {
                    Obj::Str(t) if &**t == "auto" => FullPrec::Auto,
                    v if v.truthy() => FullPrec::True,
                    _ => FullPrec::False,
                }
            }
            "use_unicode" => st.use_unicode = Some(v.truthy()),
            "wrap_line" => {
                // `is False`
                st.wrap_line = !matches!(v, Obj::Bool(false));
            }
            "num_columns" => {
                st.num_columns = match &v {
                    Obj::None => None,
                    v => match index(v).and_then(|i| i.as_i64()) {
                        Some(n) => Some(n),
                        None => not_ported("pretty with this num_columns"),
                    },
                }
            }
            "use_unicode_sqrt_char" => st.use_unicode_sqrt_char = v.truthy(),
            "root_notation" => st.root_notation = v.truthy(),
            "mat_symbol_style" => st.mat_symbol_style = text(),
            "imaginary_unit" => {
                if !matches!(v, Obj::Str(_)) {
                    raise(ErrorKind::TypeError, "'imaginary_unit' must a string");
                }
                st.imaginary_unit = text();
            }
            "perm_cyclic" => st.perm_cyclic = v.truthy(),
            k => unknown_setting(k),
        }
    }
    st
}

/// The functions `f(expr, assign_to=None, **settings)` and the printers they
/// make.
const CODE_FUNCTIONS: &[(&str, &str)] = &[
    ("sympy.printing.codeprinter.fcode", "FCodePrinter"),
    ("sympy.printing.codeprinter.rust_code", "RustCodePrinter"),
    ("sympy.printing.julia.julia_code", "JuliaCodePrinter"),
    ("sympy.printing.octave.octave_code", "OctaveCodePrinter"),
    ("sympy.printing.maple.maple_code", "MapleCodePrinter"),
    ("sympy.printing.jscode.jscode", "JavascriptCodePrinter"),
    ("sympy.printing.rcode.rcode", "RCodePrinter"),
    ("sympy.printing.glsl.glsl_code", "GLSLPrinter"),
];

/// The functions `f(expr, **settings)`.
const EXPR_FUNCTIONS: &[(&str, &str)] = &[
    ("sympy.printing.pycode.pycode", "PythonCodePrinter"),
    ("sympy.printing.lambdarepr.lambdarepr", "LambdaPrinter"),
    (
        "sympy.printing.mathematica.mathematica_code",
        "MCodePrinter",
    ),
    (
        "sympy.printing.tensorflow.tensorflow_code",
        "TensorflowPrinter",
    ),
];

/// `ccode(expr, assign_to=None, standard='c99', **settings)` and `cxxcode`:
/// the printer for a standard.
fn c_printer(standard: &str) -> &'static str {
    match standard.to_lowercase().as_str() {
        "c89" => "C89CodePrinter",
        "c99" => "C99CodePrinter",
        "c11" => "C11CodePrinter",
        "c++98" => "CXX98CodePrinter",
        "c++11" => "CXX11CodePrinter",
        "c++17" => "CXX17CodePrinter",
        s => raise(ErrorKind::KeyError, format!("'{s}'")),
    }
}

/// `<class>(settings).doprint(expr, assign_to)`.
pub fn doprint(class: &str, expr: &Obj, assign_to: &Obj, settings: Vec<(String, Obj)>) -> Obj {
    let settings = settings
        .iter()
        .map(|(k, v)| (k.clone(), obj_from_py(v)))
        .collect();
    let p = CodePrinter::new(class, settings);
    py_from_obj(&match assign_to {
        Obj::None => p.doprint(&sympify_expr(expr)),
        Obj::List(_) | Obj::Tuple(_) => p.doprint_block(&code_block(expr, assign_to)),
        to => p.doprint_assign(&sympify_expr(expr), &target(expr, to)),
    })
}

/// The assignments of the items of `expr` to those of the list (or tuple)
/// `assign_to`.
fn code_block(expr: &Obj, assign_to: &Obj) -> Vec<Statement> {
    let to = match assign_to {
        Obj::List(v) => Some(v.borrow().clone()),
        to => items(to),
    };
    if matches!(expr, Obj::Expr(e) if !e.is_a(Tag::Set) && !e.is_cls(C::Dict) && !e.is_cls(C::Tuple))
    {
        raise(ErrorKind::TypeError, "object has no len()");
    }
    let (Some(e), Some(to)) = (items(expr), to) else {
        not_ported("assigning the items of this object")
    };
    if e.len() != to.len() {
        raise(
            ErrorKind::ValueError,
            format!(
                "Failed to assign an expression of length {} to {} variables",
                e.len(),
                to.len()
            ),
        );
    }
    let assign = |(e, to): (&Obj, &Obj)| match to {
        Obj::List(_) | Obj::Tuple(_) => Statement::Block(code_block(e, to)),
        to => Statement::Assign(target(e, to), sympify_expr(e)),
    };
    e.iter().zip(&to).map(assign).collect()
}

/// The items of a list, tuple or Tuple.
fn items(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        // _convert_python_lists: List(*items), which sympifies them
        Obj::List(v) => Some(v.borrow().iter().map(sympify).collect()),
        Obj::Tuple(v) => Some(v.to_vec()),
        Obj::Expr(e) if e.is_cls(C::Tuple) => {
            Some(e.args().iter().cloned().map(Obj::Expr).collect())
        }
        _ => None,
    }
}

/// What `_handle_assign_to` assigns `expr` to.
fn target(expr: &Obj, assign_to: &Obj) -> Expr {
    match assign_to {
        Obj::Str(s) => {
            // `if expr.is_Matrix:`
            if !matches!(expr, Obj::Expr(_)) {
                raise(ErrorKind::AttributeError, "no attribute 'is_Matrix'");
            }
            crate::symbol::symbol(s)
        }
        Obj::Expr(e) => e.clone(),
        o => raise(
            ErrorKind::TypeError,
            format!("cannot assign to object of type {o:?}"),
        ),
    }
}

/// What `doprint` returns, for the evaluator.
fn py_from_obj(o: &crate::printing::Obj) -> Obj {
    use crate::printing::Obj as P;
    match o {
        P::Expr(e) => Obj::Expr(e.clone()),
        P::Str(s) => Obj::str(s),
        P::Tuple(v) => Obj::tuple(v.iter().map(py_from_obj).collect()),
        P::Set(v) => Obj::Set(std::rc::Rc::new(v.iter().map(py_from_obj).collect())),
        o => unreachable!("{o:?} is not printed"),
    }
}

/// Calls the function of a code printer called `target`.
fn call_code_function(target: &str, args: Args) -> Result<Obj, Args> {
    let find = |table: &[(&str, &'static str)]| table.iter().find(|f| f.0 == target).map(|f| f.1);
    let c = match target {
        "sympy.printing.codeprinter.ccode" => Some("c99"),
        "sympy.printing.codeprinter.cxxcode" => Some("c++11"),
        _ => None,
    };
    let (class, names): (_, &[&str]) = if c.is_some() {
        ("", &["expr", "assign_to", "standard"])
    } else if let Some(class) = find(CODE_FUNCTIONS) {
        (class, &["expr", "assign_to"])
    } else if let Some(class) = find(EXPR_FUNCTIONS) {
        (class, &["expr"])
    } else {
        return Err(args);
    };
    if args.pos.len() > names.len() {
        raise(
            ErrorKind::TypeError,
            format!("{}() takes {} positional arguments", args.name, names.len()),
        );
    }
    let mut given: Vec<Option<Obj>> = args.pos.into_iter().map(Some).collect();
    given.resize(names.len(), None);
    let mut settings = Vec::new();
    for (k, v) in args.kw {
        match names.iter().position(|n| *n == k) {
            Some(i) if given[i].is_none() => given[i] = Some(v),
            Some(_) => raise(ErrorKind::TypeError, format!("multiple values for '{k}'")),
            None => settings.push((k, v)),
        }
    }
    let mut given = given.into_iter();
    let Some(expr) = given.next().flatten() else {
        raise(ErrorKind::TypeError, "missing the argument 'expr'")
    };
    let assign_to = given.next().flatten().unwrap_or(Obj::None);
    let class = match (c, given.next().flatten()) {
        (None, _) => class,
        (Some(standard), None) => c_printer(standard),
        (Some(_), Some(Obj::Str(s))) => c_printer(&s),
        (Some(_), Some(_)) => raise(ErrorKind::AttributeError, "no attribute 'lower'"),
    };
    let expr = match expr {
        Obj::Expr(e) if target == "sympy.printing.codeprinter.rust_code" => {
            let given = settings.iter().map(|(k, v)| (k.clone(), obj_from_py(v)));
            Obj::Expr(CodePrinter::new(class, given.collect()).prepare_rust(&e))
        }
        expr => expr,
    };
    Ok(doprint(class, &expr, &assign_to, settings))
}

/// Calls the printing function called `target`; gives the arguments back if
/// there is no route for it.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.pretty" | "sympy.printing.pretty.pretty.pretty" => {
            let st = pretty_settings(&mut args);
            Obj::str(&pretty(&printed(&args), st))
        }
        _ => return call_code_function(target, args),
    })
}
