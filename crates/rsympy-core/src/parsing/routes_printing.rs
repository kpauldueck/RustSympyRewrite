//! Routes to `sympy.printing`: the pretty printer and the code printers
//! (see [`super::routes`]).

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::matrices::expressions as mex;
use crate::printing::codeprinter::{CodePrinter, Statement};
use crate::printing::dot::{self, LabelFunc};
use crate::printing::latex::{LatexPrinter, LatexSettings};
use crate::printing::mathml::mathml;
use crate::printing::obj_from_py;
use crate::printing::pretty::{PrettySettings, pretty};
use crate::printing::python_printer::python;
use crate::printing::smtlib::smtlib_code;
use crate::printing::str::FullPrec;

use super::eval::{Args, index, sympify, sympify_expr};
use super::pyobj::{Obj, PrinterObj};
use super::routes::printed;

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
    doprint_with(&CodePrinter::new(class, settings), expr, assign_to)
}

fn doprint_with(p: &CodePrinter, expr: &Obj, assign_to: &Obj) -> Obj {
    py_from_obj(&match assign_to {
        Obj::None => p.doprint(&sympify_expr(expr)),
        Obj::List(_) | Obj::Tuple(_) => p.doprint_block(&code_block(expr, assign_to)),
        to => p.doprint_assign(&sympify_expr(expr), &target(expr, to)),
    })
}

/// `target(settings)` for the class of a code printer.
fn new_printer(target: &str, mut args: Args) -> Obj {
    let [settings] = args.bind(["settings"], 0);
    let class = target.rsplit('.').next().expect("a name");
    let is_latex = class == "LatexPrinter";
    let settings: Vec<(String, Obj)> = match settings {
        Some(Obj::None) if !is_latex && !CodePrinter::takes_none(class) => raise(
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
    let Obj::Entry(entry) = super::dispatch::object(target, true) else {
        unreachable!("a class outside the namespace")
    };
    let object = |settings| {
        Obj::Printer(Rc::new(PrinterObj {
            class: entry.target,
            settings,
            mangled: RefCell::default(),
        }))
    };
    if is_latex {
        latex_printer(&settings); // (it checks them)
        let mut all: Vec<(String, Obj)> = latex_defaults();
        for (k, v) in settings {
            all.iter_mut()
                .find(|(name, _)| *name == k)
                .expect("checked")
                .1 = v;
        }
        return object(all);
    }
    let given = settings.iter().map(|(k, v)| (k.clone(), obj_from_py(v)));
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
    object(all.collect())
}

/// `LatexPrinter._default_settings`.
fn latex_defaults() -> Vec<(String, Obj)> {
    let st = LatexSettings::default();
    let text = |s: &str| Obj::str(s);
    let opt = |s: &Option<String>| s.as_deref().map_or(Obj::None, Obj::str);
    let defaults = [
        ("full_prec", Obj::Bool(false)),
        ("fold_frac_powers", Obj::Bool(st.fold_frac_powers)),
        ("fold_func_brackets", Obj::Bool(st.fold_func_brackets)),
        ("fold_short_frac", Obj::None),
        ("inv_trig_style", text(&st.inv_trig_style)),
        ("itex", Obj::Bool(st.itex)),
        ("ln_notation", Obj::Bool(st.ln_notation)),
        ("long_frac_ratio", Obj::None),
        ("mat_delim", text(&st.mat_delim)),
        ("mat_str", opt(&st.mat_str)),
        ("mode", text(&st.mode)),
        ("mul_symbol", opt(&st.mul_symbol)),
        ("order", opt(&st.order)),
        ("symbol_names", Obj::dict(vec![])),
        ("root_notation", Obj::Bool(st.root_notation)),
        ("mat_symbol_style", text(&st.mat_symbol_style)),
        ("imaginary_unit", opt(&st.imaginary_unit)),
        ("gothic_re_im", Obj::Bool(st.gothic_re_im)),
        ("decimal_separator", text(&st.decimal_separator)),
        ("perm_cyclic", Obj::Bool(st.perm_cyclic)),
        ("parenthesize_super", Obj::Bool(st.parenthesize_super)),
        ("min", Obj::None),
        ("max", Obj::None),
        ("diff_operator", opt(&st.diff_operator)),
        ("adjoint_style", text(&st.adjoint_style)),
        (
            "disable_split_super_sub",
            Obj::Bool(st.disable_split_super_sub),
        ),
    ];
    defaults.map(|(k, v)| (k.to_string(), v)).into()
}

/// `LatexPrinter(settings)`.
fn latex_printer(settings: &[(String, Obj)]) -> LatexPrinter {
    let mut args = Args {
        name: "LatexPrinter".to_string(),
        pos: vec![],
        kw: settings.to_vec(),
    };
    LatexPrinter::new(super::routes::latex_settings(&mut args))
}

/// `printer.doprint(expr, assign_to=None)` and `printer._print(expr)`.
pub(super) fn printer_method(printer: &Obj, name: &str, mut args: Args) -> Obj {
    let Obj::Printer(p) = printer else {
        unreachable!("a method of a printer")
    };
    let class = p.class.rsplit('.').next().expect("a name");
    if class == "LatexPrinter" {
        if name != "doprint" {
            not_ported(format!("LatexPrinter.{name}"));
        }
        let [expr] = args.bind(["expr"], 1);
        let expr = obj_from_py(&expr.expect("required"));
        return Obj::str(&latex_printer(&p.settings).doprint_obj(&expr));
    }
    let settings = p.settings.iter().map(|(k, v)| (k.clone(), obj_from_py(v)));
    let printer = CodePrinter::new(class, settings.collect());
    printer.with_mangled(&p.mangled, || {
        if name == "doprint" {
            let [expr, assign_to] = args.bind(["expr", "assign_to"], 1);
            let assign_to = assign_to.unwrap_or(Obj::None);
            return doprint_with(&printer, &expr.expect("required"), &assign_to);
        }
        let [expr] = args.bind(["expr"], 1);
        match expr.expect("required") {
            Obj::Expr(e) => Obj::str(&printer.bare_print(&e)),
            o => not_ported(format!("_print of {o:?}")),
        }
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
fn py_from_obj(o: &crate::printing::Obj) -> Obj {
    use crate::printing::Obj as P;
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

/// The expression of a function of `sympy.printing.dot`.
fn dot_expr(o: Option<&Obj>) -> Expr {
    match o {
        Some(Obj::Expr(e)) => e.clone(),
        Some(o) => not_ported(format!("a graph of {o:?}")),
        None => raise(ErrorKind::TypeError, "missing the argument 'expr'"),
    }
}

/// `labelfunc`: `str` or `srepr`.
fn label_function(f: Option<Obj>) -> LabelFunc {
    match f {
        None => LabelFunc::Str,
        Some(Obj::Entry(e)) if e.target == "builtins.str" => LabelFunc::Str,
        Some(Obj::Entry(e)) if matches!(e.target, "sympy.srepr" | "sympy.printing.repr.srepr") => {
            LabelFunc::Srepr
        }
        Some(f) => not_ported(format!("labelfunc={f:?}")),
    }
}

/// A `pos` of `sympy.printing.dot`: a tuple of ints.
fn position(pos: Option<Obj>) -> Vec<i64> {
    let get = |o: &Obj| match o {
        Obj::Int(i) => i.as_i64().expect("a position"),
        o => not_ported(format!("{o:?} in a position")),
    };
    match pos {
        None => vec![],
        Some(Obj::Tuple(v)) => v.iter().map(get).collect(),
        Some(o) => not_ported(format!("the position {o:?}")),
    }
}

/// `smtlib_code(...)`.
fn smtlib(mut args: Args) -> Obj {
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
        table,
        types,
        constants,
        functions,
        prefix,
        suffix,
        warn,
    ] = args.bind(names, 1);
    for (o, name) in [table, types, constants, functions, warn]
        .iter()
        .zip([4, 5, 6, 7, 10])
    {
        if o.as_ref().is_some_and(|o| o.truthy()) {
            not_ported(format!("smtlib_code with {}", names[name]));
        }
    }
    let strict = |o: &Obj| match o {
        // sympify(_, strict=True, evaluate=False, convert_xor=False)
        Obj::Expr(e) => e.clone(),
        o => super::eval::sympify_strict(o),
    };
    let exprs = match e.expect("required") {
        Obj::List(v) => v.borrow().iter().map(strict).collect(),
        o => vec![strict(&o)],
    };
    let precision = precision.filter(|p| p.truthy()).map(|p| {
        let p = index(&p).and_then(|p| p.as_i64());
        p.unwrap_or_else(|| not_ported("this precision"))
    });
    let list = |o: Option<Obj>| match o {
        Some(Obj::List(v)) => v.borrow().iter().map(obj_from_py).collect(),
        Some(Obj::None) | None => vec![],
        Some(o) => not_ported(format!("smtlib_code with the expressions {o:?}")),
    };
    Obj::str(&smtlib_code(
        &exprs,
        auto_assert.is_none_or(|x| x.truthy()),
        auto_declare.is_none_or(|x| x.truthy()),
        precision,
        &list(prefix),
        &list(suffix),
    ))
}

/// Calls the printing function called `target`; gives the arguments back if
/// there is no route for it.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.pretty" | "sympy.printing.pretty.pretty.pretty" => {
            let st = pretty_settings(&mut args);
            Obj::str(&pretty(&printed(&args), st))
        }
        "sympy.mathml" | "sympy.printing.mathml.mathml" => {
            let mut settings = Vec::new();
            let mut printer = args.pos.get(1).cloned();
            for (k, v) in std::mem::take(&mut args.kw) {
                match k.as_str() {
                    "printer" => printer = Some(v),
                    _ => settings.push((k, obj_from_py(&v))),
                }
            }
            args.pos.truncate(1);
            let presentation = matches!(printer, Some(Obj::Str(s)) if &*s == "presentation");
            Obj::str(&mathml(&printed(&args), presentation, settings))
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
        "sympy.dotprint" | "sympy.printing.dot.dotprint" => {
            let mut take = |name: &str| {
                let i = args.kw.iter().position(|(k, _)| k == name)?;
                Some(args.kw.remove(i).1)
            };
            let given = ["styles", "atom", "maxdepth", "repeat", "labelfunc"].map(&mut take);
            let kwargs = std::mem::take(&mut args.kw);
            let mut kwargs: Vec<_> = kwargs
                .iter()
                .map(|(k, v)| (k.clone(), obj_from_py(v)))
                .collect();
            if args.pos.len() > 1 {
                not_ported("dotprint with positional options");
            }
            let [styles, atom, maxdepth, repeat, labelfunc] = given;
            if styles.is_some() || atom.is_some() {
                not_ported("dotprint with styles or atom");
            }
            let maxdepth = maxdepth.filter(|d| !matches!(d, Obj::None)).map(|d| {
                let d = index(&d).and_then(|i| i.as_i64());
                d.unwrap_or_else(|| not_ported("this maxdepth"))
            });
            Obj::str(&dot::dotprint(
                &dot_expr(args.pos.first()),
                maxdepth,
                repeat.is_none_or(|r| r.truthy()),
                label_function(labelfunc),
                std::mem::take(&mut kwargs),
            ))
        }
        "sympy.printing.dot.dotnode" => {
            let [e, styles, labelfunc, pos, repeat] =
                args.bind(["expr", "styles", "labelfunc", "pos", "repeat"], 1);
            if styles.is_some() {
                not_ported("dotnode with styles");
            }
            let repeat = repeat.is_none_or(|r| r.truthy());
            let e = dot_expr(e.as_ref());
            Obj::str(&dot::dotnode(
                &e,
                label_function(labelfunc),
                &position(pos),
                repeat,
            ))
        }
        "sympy.printing.dot.dotedges" => {
            let [e, atom, pos, repeat] = args.bind(["expr", "atom", "pos", "repeat"], 1);
            if atom.is_some() {
                not_ported("dotedges with atom");
            }
            let repeat = repeat.is_none_or(|r| r.truthy());
            let edges = dot::dotedges(&dot_expr(e.as_ref()), &position(pos), repeat);
            Obj::list(edges.iter().map(|s| Obj::str(s)).collect())
        }
        "sympy.printing.dot.purestr" => {
            let [e, with_args] = args.bind(["x", "with_args"], 1);
            let (s, v) = dot::purestr(&dot_expr(e.as_ref()));
            match with_args.is_some_and(|w| w.truthy()) {
                true => Obj::tuple(vec![
                    Obj::str(&s),
                    Obj::tuple(v.iter().map(|s| Obj::str(s)).collect()),
                ]),
                false => Obj::str(&s),
            }
        }
        "sympy.printing.tree.tree" => {
            let [e, assumptions] = args.bind(["node", "assumptions"], 1);
            let e = obj_from_py(&e.expect("required"));
            Obj::str(&dot::tree(&e, assumptions.is_none_or(|a| a.truthy())))
        }
        _ if target.starts_with("sympy.printing.")
            && target.rsplit('.').next().is_some_and(|class| {
                CodePrinter::exists(class) || target == "sympy.printing.latex.LatexPrinter"
            }) =>
        {
            new_printer(target, args)
        }
        "sympy.smtlib_code" | "sympy.printing.smtlib.smtlib_code" => smtlib(args),
        _ => return call_code_function(target, args),
    })
}
