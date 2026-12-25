//! Routes to `sympy.printing`: the pretty printer and the code printers
//! (see [`super::routes`]).

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::matrices::expressions as mex;
use crate::printing::code_lists::no_replace;
use crate::printing::codeprinter::{CodePrinter, Statement};
use crate::printing::dot;
use crate::printing::mathml::{mathml, pretty_mathml};
use crate::printing::pretty::{PrettySettings, pretty};
use crate::printing::python_printer::python;
use crate::printing::smtlib;
use crate::printing::str::FullPrec;
use crate::printing::{Obj as P, obj_from_py, setting_from_py};

use super::eval::{Args, index, sympify, sympify_expr, type_error};
use super::pyobj::{Obj, PrinterObj};
use super::routes::printed;
use super::{dispatch, printers};

/// `Printer.__init__`'s check of its settings.
fn unknown_setting(k: &str) -> ! {
    raise(ErrorKind::TypeError, format!("Unknown setting '{k}'."))
}

pub(crate) fn pretty_settings(args: &mut Args) -> PrettySettings {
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
            "use_unicode" => st.use_unicode = (!matches!(v, Obj::None)).then(|| v.truthy()),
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
        .map(|(k, v)| (k.clone(), setting_from_py(k, v)))
        .collect();
    doprint_with(&CodePrinter::new(class, settings), expr, assign_to)
}

/// `p.doprint(expr, assign_to)`.
pub(crate) fn doprint_with(p: &CodePrinter, expr: &Obj, assign_to: &Obj) -> Obj {
    if matches!(expr, Obj::List(_) | Obj::Tuple(_))
        && !matches!(assign_to, Obj::List(_) | Obj::Tuple(_))
        && let list @ (P::List(_) | P::Tuple(_)) = code_list(expr)
    {
        let lhs = match assign_to {
            Obj::None => return py_from_obj(&p.doprint_list(&list)),
            // (a List is no matrix)
            Obj::Str(s) => crate::symbol::symbol(s),
            to => target(expr, to),
        };
        if mex::is_matrix(&lhs) {
            raise(ErrorKind::ValueError, "Cannot assign a scalar to a matrix.");
        }
        return py_from_obj(&p.doprint_list_assign(&list, &lhs));
    }
    if matches!((expr, assign_to), (Obj::None, Obj::None)) {
        match p.takes_any() {
            true => return py_from_obj(&p.doprint_printed("None".into())),
            false => no_replace(),
        }
    }
    if let Some(text) = object_text(p, expr, assign_to) {
        return py_from_obj(&match assign_to {
            Obj::None => p.doprint_printed(text),
            to => {
                p.doprint_printed_assign(&text, &target(&Obj::Expr(crate::numbers::s::one()), to))
            }
        });
    }
    py_from_obj(&match assign_to {
        Obj::None => p.doprint(&sympify_expr(expr)),
        Obj::List(_) | Obj::Tuple(_) => p.doprint_block(&code_block(expr, assign_to)),
        to => {
            let to = target(expr, to);
            p.doprint_assign(&sympify_expr(expr), &to)
        }
    })
}

/// What `p` prints for an object that is no expression here, if this
/// answers it.
fn object_text(p: &CodePrinter, expr: &Obj, assign_to: &Obj) -> Option<String> {
    let class = match expr {
        Obj::Entry(e) if super::eval::basic_class(e).is_some() => {
            match assign_to {
                // expr.replace(re, ...)
                Obj::None if p.takes_any() => {
                    raise(ErrorKind::TypeError, "'property' object is not iterable")
                }
                Obj::None => raise(
                    ErrorKind::TypeError,
                    "Basic.replace() missing 1 required positional argument: 'value'",
                ),
                // Assignment(assign_to, expr)
                Obj::Str(_) => raise(ErrorKind::SympifyError, "a class"),
                _ => return None,
            }
        }
        Obj::Inst(i) => i.class.name().to_string(),
        Obj::Kind(_) | Obj::Elem(_) => String::new(),
        // (one that can be changed)
        Obj::Array(_) | Obj::Domain(_) | Obj::Ring(_) | Obj::Field(_) if p.takes_any() => {
            String::new()
        }
        _ => return None,
    };
    let text = || crate::printing::str::sstr_obj(&obj_from_py(expr), Default::default());
    match (&*class, assign_to) {
        ("PermutationGroup" | "Partition", _) if p.prints_mpi() => None,
        ("PermutationGroup" | "Partition", Obj::None | Obj::Str(_)) => Some(text()),
        ("IntegerPartition", Obj::None | Obj::Str(_)) if p.is_strict() => raise(
            ErrorKind::PrintMethodNotImplementedError,
            "Unsupported: <class 'sympy.combinatorics.partitions.IntegerPartition'>",
        ),
        ("IntegerPartition", _) => not_ported("an IntegerPartition as code"),
        // NumExprEvaluate(expr) takes any object
        (_, Obj::None) if p.takes_any() => match &*class {
            "Vector" => not_ported("NumExprPrinter with a Vector"),
            "Dyadic" => raise(ErrorKind::TypeError, "A Dyadic must be supplied"),
            _ => Some(text()),
        },
        _ => None,
    }
}

/// `target(settings)` for the class of a code printer.
pub(super) fn new_printer(target: &str, mut args: Args) -> Obj {
    let [settings] = args.bind(["settings"], 0);
    let class = target.rsplit('.').next().expect("a name");
    let settings: Vec<(String, Obj)> = match settings {
        Some(Obj::None) if !CodePrinter::takes_none(class) => raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'get'",
        ),
        None | Some(Obj::None) => vec![],
        Some(Obj::Dict(d)) => {
            let pair = |(k, v): &(Obj, Obj)| match k {
                Obj::Str(k) => (k.to_string(), v.clone()),
                k => not_ported(format!("the setting {k:?}")),
            };
            d.borrow().iter().map(pair).collect()
        }
        Some(o) => not_ported(format!("the settings {o:?}")),
    };
    let given = settings
        .iter()
        .map(|(k, v)| (k.clone(), setting_from_py(k, v)));
    let p = CodePrinter::new(class, given.collect());
    let all = p.settings().iter().map(|(k, v)| {
        let as_given = settings.iter().find(|(name, _)| name == k);
        // (`strict` is the only one that the constructor changes)
        let v = match as_given {
            Some((_, v)) if k != "strict" => v.clone(),
            _ => py_from_obj(v),
        };
        (k.clone(), v)
    });
    let mut all: Vec<(String, Obj)> = all.collect();
    // (the constructor takes `math_macros` and the like out of `_settings`)
    for (k, v) in settings {
        if !all.iter().any(|(name, _)| *name == k) {
            all.push((k, v));
        }
    }
    object(target, all)
}

/// A printer of the class `target` with these settings.
fn object(target: &str, settings: Vec<(String, Obj)>) -> Obj {
    let Obj::Entry(entry) = super::dispatch::object(target, true) else {
        unreachable!("a class outside the namespace")
    };
    let p = PrinterObj::new(entry.target, None);
    p.set_settings(settings);
    Obj::Printer(p)
}

/// A C or C++ printer as an object, for the user's functions.
pub(crate) fn printer_object(p: &CodePrinter) -> Obj {
    let (class, given) = p.given();
    let module = if class.starts_with("CXX") { "cxx" } else { "c" };
    let settings = given
        .iter()
        .map(|(k, v)| (k.clone(), py_from_obj(v)))
        .collect();
    object(&format!("sympy.printing.{module}.{class}"), settings)
}

/// `sympify(_convert_python_lists(o))`: a list as [`P::List`], a tuple with
/// one in it as [`P::Tuple`].
fn code_list(o: &Obj) -> P {
    match o {
        Obj::None => P::None,
        Obj::List(v) => P::List(v.borrow().iter().map(code_list).collect()),
        Obj::Tuple(v) => {
            let v: Vec<P> = v.iter().map(code_list).collect();
            match v.iter().any(|x| !matches!(x, P::Expr(_))) {
                true => P::Tuple(v),
                false => P::Expr(sympify_expr(o)),
            }
        }
        o => P::Expr(sympify_expr(o)),
    }
}

/// The assignments of the items of `expr` to those of the list (or tuple)
/// `assign_to`.
fn code_block(expr: &Obj, assign_to: &Obj) -> Vec<Statement> {
    let to = match assign_to {
        Obj::List(v) => Some(v.borrow().clone()),
        to => items(to),
    };
    if matches!(expr, Obj::Expr(e) if !e.is_a(Tag::Set) && !e.is_cls(C::Dict) && !e.is_cls(C::Tuple) && e.as_mat().is_none())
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
        o if let Some(m) = super::matobj::matrix(o) => {
            Some(m.flat().iter().cloned().map(Obj::Expr).collect())
        }
        _ => None,
    }
}

/// `tree(node, assumptions)`, also for an object that is no node here.
fn tree(o: &Obj, assumptions: bool) -> String {
    if let Obj::Expr(_) = o {
        return dot::tree(&obj_from_py(o), assumptions);
    }
    if let Obj::Entry(class) = o
        && super::members::owner(class.target, "args").is_some()
    {
        raise(ErrorKind::TypeError, "'property' object is not iterable");
    }
    if matches!(o, Obj::Kind(_)) || matches!(o, Obj::Inst(i) if i.class.name() == "Cycle") {
        raise(ErrorKind::AttributeError, "no attribute 'args'");
    }
    let args = super::dispatch::iterate(&super::dispatch::attribute(o, "args"));
    let subtrees: Vec<String> = args.iter().map(|a| tree(a, assumptions)).collect();
    if assumptions {
        not_ported("tree with assumptions: the facts found so far");
    }
    let text = super::dispatch::object("builtins.str", true);
    let Obj::Str(text) = super::dispatch::call(&text, vec![o.clone()], vec![]) else {
        unreachable!("str() gives a string")
    };
    format!("{}: {text}\n", super::eval::type_name(o)) + &dot::pprint_nodes(&subtrees)
}

/// What `_handle_assign_to` assigns `expr` to.
pub(crate) fn target(expr: &Obj, assign_to: &Obj) -> Expr {
    match assign_to {
        Obj::Str(s) => {
            // `if expr.is_Matrix:`
            if let Some(m) = super::matobj::matrix(expr) {
                let n = |n: usize| Expr::integer(n as i64);
                return mex::others::matrix_symbol(
                    &crate::symbol::str(s),
                    &n(m.rows()),
                    &n(m.cols()),
                );
            }
            match expr {
                Obj::Expr(e) if mex::is_matrix(e) => {
                    let (r, c) = mex::shape(e);
                    return mex::others::matrix_symbol(&crate::symbol::str(s), &r, &c);
                }
                Obj::Expr(_) => {}
                _ => raise(ErrorKind::AttributeError, "no attribute 'is_Matrix'"),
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

/// What `doprint` returns (or a setting), for the evaluator.
pub(crate) fn py_from_obj(o: &P) -> Obj {
    match o {
        P::Expr(e) => Obj::Expr(e.clone()),
        P::Str(s) => Obj::str(s),
        P::Tuple(v) => Obj::tuple(v.iter().map(py_from_obj).collect()),
        P::None => Obj::None,
        P::Bool(b) => Obj::Bool(*b),
        P::Int(i) => Obj::Int(i.clone()),
        P::Float(x) => Obj::Float(*x),
        P::List(v) => Obj::list(v.iter().map(py_from_obj).collect()),
        P::Dict(d) => Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(
            d.iter()
                .map(|(k, v)| (py_from_obj(k), py_from_obj(v)))
                .collect(),
        ))),
        P::Set(v) => Obj::Set(std::rc::Rc::new(v.iter().map(py_from_obj).collect())),
        P::FrozenSet(v) => Obj::FrozenSet(std::rc::Rc::new(v.iter().map(py_from_obj).collect())),
        P::Matrix(m) => super::matobj::wrap((**m).clone()),
        P::UndefFunction(u) => Obj::UndefFunction(u.clone()),
        P::Other(o) => o.clone(),
        P::Class(c) => {
            let path = crate::generated::CLASSES[*c as usize].mro[0];
            super::dispatch::object(path, true)
        }
    }
}

/// `ccode(o)`, `pycode(o)`, ... for an object of a Python-made class, if it
/// has a method for that printer.
pub(super) fn print_by_function(target: &str, args: &Args) -> Option<Obj> {
    let (class, given) = code_function(target, args.clone()).ok()?;
    let Obj::None = given.assign_to else {
        return None;
    };
    super::pyrun::doprint(class, given.settings, &given.expr)
}

/// The arguments of a function of a code printer.
struct Given {
    expr: Obj,
    assign_to: Obj,
    settings: Vec<(String, Obj)>,
}

/// Calls the function of a code printer called `target`.
fn call_code_function(target: &str, args: Args) -> Result<Obj, Args> {
    let (class, given) = code_function(target, args)?;
    let settings = given.settings;
    let expr = match given.expr {
        Obj::Expr(e) if class == "RustCodePrinter" => {
            let settings = settings.iter();
            let settings = settings.map(|(k, v)| (k.clone(), setting_from_py(k, v)));
            Obj::Expr(CodePrinter::new(class, settings.collect()).prepare_rust(&e))
        }
        expr => expr,
    };
    Ok(doprint(class, &expr, &given.assign_to, settings))
}

/// The class of the printer of the function called `target`, and what its
/// arguments mean; the arguments back if there is no such function.
fn code_function(target: &str, args: Args) -> Result<(&'static str, Given), Args> {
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
    let given = Given {
        expr,
        assign_to,
        settings,
    };
    Ok((class, given))
}

/// `smtlib_code(...)`.
fn call_smtlib(mut args: Args) -> Obj {
    let names = [
        "expr",
        "auto_assert",
        "auto_declare",
        "precision",
        "symbol_table",
        "known_types",
        "known_constants",
        "known_functions",
        "prefix_expressions",
        "suffix_expressions",
        "log_warn",
    ];
    let [
        e,
        auto_assert,
        auto_declare,
        precision,
        symbol_table,
        known_types,
        known_constants,
        known_functions,
        prefix,
        suffix,
        log_warn,
    ] = args.bind(names, 1);
    let strict = |o: &Obj| match o {
        // sympify(_, strict=True, evaluate=False, convert_xor=False)
        o if super::pyrun::is_basic_object(o) => o.clone(),
        Obj::Expr(_) => o.clone(),
        o => Obj::Expr(super::eval::sympify_strict(o)),
    };
    let exprs = match e.expect("required") {
        Obj::List(v) => v.borrow().iter().map(strict).collect(),
        o => vec![strict(&o)],
    };
    let precision = precision.filter(|p| p.truthy()).map(|p| {
        let p = index(&p).and_then(|p| p.as_i64());
        p.unwrap_or_else(|| not_ported("this precision"))
    });
    let list = |o: Option<Obj>| match o.filter(|o| o.truthy()) {
        Some(Obj::List(v)) => v.borrow().clone(),
        Some(Obj::Tuple(v)) => v.to_vec(),
        None => vec![],
        Some(o) => not_ported(format!("smtlib_code with the expressions {o:?}")),
    };
    let options = smtlib::Options {
        auto_assert: auto_assert.is_none_or(|x| x.truthy()),
        auto_declare: auto_declare.is_none_or(|x| x.truthy()),
        precision,
        symbol_table,
        known_types,
        known_constants,
        known_functions,
        prefix: list(prefix),
        suffix: list(suffix),
        log_warn,
    };
    Obj::str(&smtlib::smtlib_code(&exprs, &options))
}

/// The function whose answer `target` prints, for `pprint` and its like.
fn printed_by(target: &str) -> Option<&'static str> {
    if !target.starts_with("sympy.printing.") && target.matches('.').count() != 1 {
        return None;
    }
    Some(match target.rsplit('.').next()? {
        "pretty_print" | "pprint" => "sympy.pretty",
        "print_latex" => "sympy.latex",
        "print_ccode" => "sympy.printing.codeprinter.ccode",
        "print_fcode" => "sympy.printing.codeprinter.fcode",
        "print_glsl" => "sympy.printing.glsl.glsl_code",
        "print_jscode" => "sympy.printing.jscode.jscode",
        "print_julia_code" => "sympy.printing.julia.julia_code",
        "print_maple_code" => "sympy.printing.maple.maple_code",
        "print_octave_code" => "sympy.printing.octave.octave_code",
        "print_python" => "sympy.python",
        "print_rcode" => "sympy.printing.rcode.rcode",
        "print_rust_code" => "sympy.printing.codeprinter.rust_code",
        "print_tree" => "sympy.printing.tree.tree",
        _ => return None,
    })
}

/// The arguments of `mathml(expr, printer='content', **settings)`, and
/// whether the printer is the presentation one; the settings stay.
fn mathml_arguments(args: &mut Args) -> (Obj, bool) {
    if args.pos.len() > 2 {
        type_error(format!("{}() takes from 1 to 2 arguments", args.name));
    }
    let mut pos = std::mem::take(&mut args.pos).into_iter();
    let mut argument = |name: &str| match (pos.next(), args.take(name)) {
        (Some(_), Some(_)) => type_error(format!("multiple values for argument '{name}'")),
        (p, k) => p.or(k),
    };
    let expr = argument("expr").unwrap_or_else(|| type_error("missing the argument 'expr'"));
    let printer = argument("printer");
    let presentation = matches!(printer, Some(Obj::Str(s)) if &*s == "presentation");
    (expr, presentation)
}

fn settings_of(kw: Vec<(String, Obj)>) -> Vec<(Obj, Obj)> {
    kw.into_iter().map(|(k, v)| (Obj::str(&k), v)).collect()
}

/// Calls the printing function called `target`; gives the arguments back if
/// there is no route for it.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = printed_by(target) {
        // print(name(expr, **settings))
        let text = dispatch::call(&dispatch::object(name, false), args.pos, args.kw);
        let Obj::Str(text) = text else {
            unreachable!("a printing function gives a string")
        };
        super::pyrun::print(&format!("{text}\n"));
        return Ok(Obj::None);
    }
    Ok(match target {
        // (Python 3.13's pager takes no bytes: SymPy's own mistake)
        "sympy.printing.pretty.pretty.pager_print" => {
            let mut args = args;
            if !args.kw.iter().any(|(k, _)| k == "num_columns") {
                args.kw
                    .push(("num_columns".into(), Obj::Int(500_000.into())));
            }
            let pretty = super::dispatch::object("sympy.printing.pretty.pretty.pretty", false);
            super::dispatch::call(&pretty, args.pos, args.kw);
            raise(
                ErrorKind::AttributeError,
                "'bytes' object has no attribute 'encode'",
            )
        }
        "sympy.pretty" | "sympy.printing.pretty.pretty.pretty" => {
            super::printers::add_globals("PrettyPrinter", &mut args);
            let st = pretty_settings(&mut args);
            Obj::str(&pretty(&printed(&args), st))
        }
        "sympy.mathml" | "sympy.printing.mathml.mathml" => {
            let (expr, presentation) = mathml_arguments(&mut args);
            let settings = settings_of(args.kw);
            Obj::str(&mathml(&expr, presentation, &settings))
        }
        "sympy.print_mathml" | "sympy.printing.mathml.print_mathml" => {
            let (expr, presentation) = mathml_arguments(&mut args);
            let settings = settings_of(args.kw);
            let text = pretty_mathml(&sympify(&expr), presentation, &settings);
            super::pyrun::print(&(text + "\n"));
            Obj::None
        }
        "sympy.printing.c.get_math_macros" => {
            let macros = crate::printing::c::math_macros().into_iter();
            Obj::dict(
                macros
                    .map(|(e, name)| (Obj::Expr(e), Obj::str(&name)))
                    .collect(),
            )
        }
        "sympy.printing.mathml.MathMLPrinter" => {
            let path = "sympy.printing.mathml.MathMLContentPrinter";
            return super::protocol::call_class(path, args);
        }
        "sympy.printing.python.python" | "sympy.python" => {
            let (mut order, mut perm_cyclic) = (None, true);
            for (k, v) in std::mem::take(&mut args.kw) {
                match (k.as_str(), &v) {
                    ("order", Obj::None) => order = None,
                    ("order", Obj::Str(s)) => order = Some(s.to_string()),
                    ("order", _) => not_ported("python with this order"),
                    ("perm_cyclic", v) => perm_cyclic = v.truthy(),
                    (k, _) => unknown_setting(k),
                }
            }
            Obj::str(&python(&printed(&args), order, perm_cyclic))
        }
        "sympy.printing.pytorch.torch_code" => {
            let [e, grad, dtype, to] =
                args.bind(["expr", "requires_grad", "dtype", "assign_to"], 1);
            let settings = [("requires_grad", grad), ("dtype", dtype)];
            let settings = settings
                .into_iter()
                .filter_map(|(k, v)| Some((k.to_string(), v?)))
                .collect();
            let to = to.unwrap_or(Obj::None);
            doprint("TorchPrinter", &e.expect("required"), &to, settings)
        }
        "sympy.printing.tree.pprint_nodes" => {
            let [subtrees] = args.bind(["subtrees"], 1);
            let text = |o: &Obj| match o {
                Obj::Str(s) => s.to_string(),
                _ => not_ported("pprint_nodes of other than strings"),
            };
            let subtrees = subtrees.expect("required");
            if !subtrees.truthy() {
                return Ok(Obj::str(""));
            }
            let subtrees = dispatch::iterate(&subtrees);
            Obj::str(&dot::pprint_nodes(
                &subtrees.iter().map(text).collect::<Vec<_>>(),
            ))
        }
        "sympy.printing.tree.print_node" => {
            let [e, assumptions] = args.bind(["node", "assumptions"], 1);
            let e = obj_from_py(&e.expect("required"));
            Obj::str(&dot::print_node(&e, assumptions.is_none_or(|a| a.truthy())))
        }
        "sympy.printing.tree.tree" => {
            let [e, assumptions] = args.bind(["node", "assumptions"], 1);
            let (e, assumptions) = (e.expect("required"), assumptions.is_none_or(|a| a.truthy()));
            Obj::str(&tree(&e, assumptions))
        }
        _ if printers::is_printer(target) => printers::new(target, args),
        "sympy.smtlib_code" | "sympy.printing.smtlib.smtlib_code" => call_smtlib(args),
        _ => return call_code_function(target, args),
    })
}
