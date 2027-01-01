//! `sympy.utilities.lambdify`: SymPy expressions as Python functions.
//!
//! [`evaluator`] writes the source, [`namespace`] knows what its names mean,
//! and [`super::pyrun`] runs it. The modules that the code calls are here
//! too: [`math`], [`cmath`] and [`mp`] (mpmath). NumPy, SciPy, CuPy, JAX,
//! NumExpr, TensorFlow and PyTorch are not there, as in the oracle, and give
//! the same `ImportError`.

mod cmath;
mod evaluator;
mod generated_namespaces;
pub(super) mod math;
mod mp;
pub(super) mod mpmatrix;
mod namespace;

use std::rc::Rc;

use super::areas::Area;
use super::dispatch;
use super::eval::{self, Args, type_name};
use super::instance::Instance;
use super::namespace::NsKind;
use super::pyobj::Obj;
use super::pyrun::{self, PyObj};
use super::utilities::textwrap;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::application::{undefined_function, with_imp};
use crate::functions::imp::Imp;
use crate::generated::{ClassId as C, Tag};
use crate::printing::Obj as Setting;
use crate::printing::codeprinter::CodePrinter;
use evaluator::{EvaluatorPrinter, flatten, is_deferred, iterable};
use namespace::Layer;

pub(super) use cmath::pow as complex_pow;
pub(super) use math::float_of_str;
pub(super) use mp::constant;
pub(crate) use namespace::is_module;

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute: |o, name| {
        if let Some(v) = mpmatrix::attribute(o, name) {
            return Some(v);
        }
        if let Obj::Entry(e) = o
            && name == "__name__"
            && e.kind == NsKind::Callable
            && let Some(f) = e.target.strip_prefix("mpmath.")
        {
            return Some(Obj::str(f.rsplit('.').next().expect("a name")));
        }
        let module = namespace::module(o)?;
        namespace::module_attribute(module, name)
    },
    iterate: mpmatrix::iterate,
    len: mpmatrix::len,
    subscript: mpmatrix::subscript,
    set_subscript: mpmatrix::set_subscript,
    eq: mpmatrix::eq,
    ..Area::NONE
};

const EVALUATOR: &str = "sympy.utilities.lambdify._EvaluatorPrinter";
const TENSORFLOW: &str = "sympy.utilities.lambdify._TensorflowEvaluatorPrinter";

/// `mpmath.name`.
pub(crate) fn mpmath_attribute(name: &str) -> Option<Obj> {
    namespace::module_attribute("mpmath", name)
}

/// `mpmath.name(*args)`.
pub(crate) fn mpmath_function(name: &str, args: Args) -> Result<Obj, Args> {
    mp::call(name, args)
}

/// `mpmath.mp.convert(o)`.
pub(crate) fn mp_convert(o: &Obj) -> Obj {
    super::core::mpnum::from_value(&mp::converted(o))
}

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some((module, name)) = target.split_once('.') {
        match module {
            "math" => return math::call(name, args),
            "cmath" => return cmath::call(name, args),
            "mpmath" => return mp::call(name, args),
            _ => {}
        }
    }
    if target == EVALUATOR || target == TENSORFLOW {
        return Ok(evaluator_printer(target, args));
    }
    let f = match target {
        "sympy.utilities.lambdify.lambdify" => lambdify,
        "sympy.utilities.lambdify.lambdastr" => lambdastr_call,
        "sympy.utilities.lambdify.implemented_function" => implemented_function,
        "sympy.utilities.lambdify._imp_namespace" => imp_namespace_call,
        "sympy.utilities.lambdify._too_large_for_docstring" => |mut args: Args| {
            let [expr, limit] = args.bind(["expr", "limit"], 2);
            let expr = expr.expect("required");
            Obj::Bool(too_large_for_docstring(&expr, &limit.expect("required")))
        },
        "inspect.getsource" => match args.pos.as_slice() {
            [Obj::Lambda(f)] if f.source.is_some() => {
                return Ok(Obj::str(f.source.as_ref().expect("just seen")));
            }
            _ => return Err(args),
        },
        _ => return Err(args),
    };
    Ok(f(args))
}

fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let mut args = match mpmatrix::method(o, name, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    if let Obj::Inst(i) = o
        && (i.is(EVALUATOR) || i.is(TENSORFLOW))
        && name == "doprint"
    {
        let cses = args.take("cses").map_or(vec![], |v| assignments(&v));
        let [funcname, a, expr] = args.bind(["funcname", "args", "expr"], 3);
        let Some(Obj::Str(funcname)) = funcname else {
            not_ported("this name of a function")
        };
        let printer = Printer::new(&i.get("printer"));
        let p = EvaluatorPrinter::new(&printer, i.get("_dummify").truthy(), i.is(TENSORFLOW));
        let (a, expr) = (a.expect("required"), expr.expect("required"));
        return Ok(Obj::str(&p.doprint(&funcname, &a, &expr, cses)));
    }
    match namespace::module(o) {
        Some(module) => match namespace::module_attribute(module, name) {
            Some(f) => Ok(eval::call(&f, args.pos, args.kw)),
            None => raise(
                ErrorKind::AttributeError,
                format!("module '{module}' has no attribute '{name}'"),
            ),
        },
        None => Err(args),
    }
}

/// `_EvaluatorPrinter(printer=None, dummify=False)`.
fn evaluator_printer(target: &str, mut args: Args) -> Obj {
    let [printer, dummify] = args.bind(["printer", "dummify"], 0);
    let attributes = vec![
        ("printer", printer.unwrap_or(Obj::None)),
        ("_dummify", dummify.unwrap_or(Obj::Bool(false))),
    ];
    Obj::Inst(Instance::new(target, Obj::None, attributes))
}

// ---------------------------------------------------------------------------
// printers

/// What prints the expression: `_exprrepr`.
pub(super) enum Printer {
    /// `printer.doprint` of a printer of SymPy's.
    Code(Rc<CodePrinter>),
    /// A function.
    Function(Obj),
    /// `printer.doprint` of another object.
    Object(Obj),
}

impl Printer {
    /// The printer that `_EvaluatorPrinter(printer)` uses.
    fn new(printer: &Obj) -> Printer {
        let object = |o: Obj| match &o {
            Obj::Printer(p) if p.python.is_none() && CodePrinter::exists(p.code_name()) => {
                Printer::Code(p.code_printer())
            }
            _ => Printer::Object(o),
        };
        match printer {
            Obj::None => Printer::Code(CodePrinter::new("LambdaPrinter", vec![])),
            Obj::Lambda(_) => Printer::Function(printer.clone()),
            Obj::Entry(e) if e.kind == NsKind::Callable => Printer::Function(printer.clone()),
            // inspect.isclass(printer)
            Obj::Entry(e) if e.kind == NsKind::Type => object(eval::call(printer, vec![], vec![])),
            Obj::Run(c) if matches!(&**c, PyObj::Class(_)) => {
                object(eval::call(printer, vec![], vec![]))
            }
            o => object(o.clone()),
        }
    }

    /// `self._exprrepr(e)`.
    pub fn exprrepr(&self, e: &Obj) -> String {
        let text = match self {
            Printer::Code(_) if matches!(e, Obj::None) => raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'replace'",
            ),
            Printer::Code(p) => match p.doprint(&eval::sympify_expr(e)) {
                Setting::Str(s) => return s,
                _ => not_ported("lambdify with a printer whose human is False"),
            },
            Printer::Function(f) => eval::call(f, vec![e.clone()], vec![]),
            Printer::Object(o) => dispatch::method(o, "doprint", vec![e.clone()], vec![]),
        };
        match text {
            Obj::Str(s) => s.to_string(),
            o => not_ported(format!("a printer that gives a {}", type_name(&o))),
        }
    }
}

// ---------------------------------------------------------------------------
// implemented functions

/// `_imp_namespace(expr, namespace)`.
fn imp_namespace(expr: &Obj, namespace: &mut Vec<(String, Obj, Imp)>) {
    match expr {
        Obj::Dict(d) => {
            for (k, v) in d.borrow().iter() {
                imp_namespace(k, namespace);
                imp_namespace(v, namespace);
            }
        }
        Obj::Expr(e) => imp_namespace_expr(e, namespace),
        // (is_sequence)
        o if !matches!(o, Obj::Set(_)) && iterable(o) => {
            for a in dispatch::iterate(o) {
                imp_namespace(&a, namespace);
            }
        }
        _ => {}
    }
}

fn imp_namespace_expr(e: &Expr, namespace: &mut Vec<(String, Obj, Imp)>) {
    if let Some(u) = e.undef_data()
        && let Some(imp) = u.imp
    {
        match namespace.iter().find(|(k, ..)| **k == *u.name) {
            // (functions compare by identity)
            Some((_, f, i)) if *i != imp && !eval::py_eq(f, &imp.get()) => raise(
                ErrorKind::ValueError,
                format!(
                    "We found more than one implementation with name \"{}\"",
                    u.name
                ),
            ),
            Some(_) => {}
            None => namespace.push((u.name.to_string(), imp.get(), imp)),
        }
    }
    for a in e.args() {
        imp_namespace_expr(a, namespace);
    }
}

fn imp_namespace_call(mut args: Args) -> Obj {
    let [expr] = args.bind(["expr"], 1);
    let mut found = vec![];
    imp_namespace(&expr.expect("required"), &mut found);
    Obj::dict(
        found
            .into_iter()
            .map(|(k, v, _)| (Obj::str(&k), v))
            .collect(),
    )
}

/// `implemented_function(symfunc, implementation)`.
fn implemented_function(mut args: Args) -> Obj {
    let [symfunc, implementation] = args.bind(["symfunc", "implementation"], 2);
    let imp = Imp::new(implementation.expect("required"));
    Obj::UndefFunction(match symfunc.expect("required") {
        Obj::UndefFunction(f) => {
            if f.imp.is_some() {
                raise(
                    ErrorKind::TypeError,
                    "UndefinedFunction() got multiple values for keyword argument '_imp_'",
                );
            }
            with_imp(&f, imp)
        }
        Obj::Str(name) => with_imp(&undefined_function(&name, &[], None), imp),
        _ => raise(
            ErrorKind::ValueError,
            "symfunc should be either a string or an UndefinedFunction instance.",
        ),
    })
}

// ---------------------------------------------------------------------------
// lambdify

/// `_module_present(modname, modlist)`.
fn module_present(modname: &str, modlist: &[Obj]) -> bool {
    modlist.iter().any(|m| match m {
        Obj::Str(m) => &**m == modname,
        m => {
            namespace::module(m) == Some(modname)
                || super::objects::module_name(m).is_some_and(|m| &*m == modname)
        }
    })
}

/// The `(name, value)` pairs that `cse` gave.
fn assignments(cses: &Obj) -> Vec<(Obj, Obj)> {
    dispatch::iterate(cses)
        .iter()
        .map(|p| match dispatch::iterate(p).as_slice() {
            [k, v] => (k.clone(), v.clone()),
            _ => not_ported("cses that are no pairs"),
        })
        .collect()
}

/// `postorder_traversal(expr)` gives more than `limit` nodes.
fn too_large_for_docstring(expr: &Obj, limit: &Obj) -> bool {
    fn nodes(e: &Expr, left: &mut i64) {
        for a in e.args() {
            if *left < 0 {
                return;
            }
            nodes(a, left);
        }
        *left -= 1;
    }
    fn objects(o: &Obj, left: &mut i64) {
        match o {
            Obj::Expr(e) => return nodes(e, left),
            o if iterable(o) => {
                for a in dispatch::iterate(o) {
                    objects(&a, left);
                }
            }
            _ => {}
        }
        *left -= 1;
    }
    if matches!(limit, Obj::None) {
        return false;
    }
    let Some(mut left) = eval::index(limit).and_then(|i| i.as_i64()) else {
        not_ported("this docstring_limit")
    };
    left = left.max(0);
    objects(expr, &mut left);
    left < 0
}

/// `expr.atoms(Symbol)`, for what has it.
fn symbols(expr: &Obj) -> Vec<Expr> {
    let of = |e: &Expr| -> Vec<Expr> {
        let all = e.preorder().into_iter();
        all.filter(|a| a.is_a(Tag::Symbol)).collect()
    };
    match expr {
        Obj::Expr(e) => of(e),
        Obj::Matrix(m) => m.borrow().flat().iter().flat_map(of).collect(),
        _ => vec![],
    }
}

/// `lambdify(args, expr, modules=None, printer=None, use_imps=True,
/// dummify=False, cse=False, docstring_limit=1000)`.
fn lambdify(mut args: Args) -> Obj {
    let [
        args,
        expr,
        modules,
        printer,
        use_imps,
        dummify,
        cse,
        docstring_limit,
    ] = args.bind(
        [
            "args",
            "expr",
            "modules",
            "printer",
            "use_imps",
            "dummify",
            "cse",
            "docstring_limit",
        ],
        2,
    );
    let (args, expr) = (args.expect("required"), expr.expect("required"));
    // (`d.values()` is iterated over like a list)
    let args = match &*type_name(&args) {
        "dict_values" | "dict_keys" => Obj::list(dispatch::iterate(&args)),
        _ => args,
    };
    let modules = match modules {
        None | Some(Obj::None) => {
            let names: &[&str] = if super::scipy::on() {
                // Use either numpy (more functions) or scipy
                &["numpy", "scipy"]
            } else if super::numpy::on() {
                &["numpy"]
            } else {
                // (neither SciPy nor NumPy is there)
                &["math", "mpmath", "sympy"]
            };
            Obj::list(names.iter().map(|n| Obj::str(n)).collect())
        }
        Some(m) => m,
    };
    let mut namespaces: Vec<Obj> = vec![];
    // First find any function implementations
    if use_imps.is_none_or(|v| v.truthy()) {
        let mut found = vec![];
        imp_namespace(&expr, &mut found);
        let found = found.into_iter().map(|(k, v, _)| (Obj::str(&k), v));
        namespaces.push(Obj::dict(found.collect()));
    }
    match &modules {
        Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::FrozenSet(_) => {
            let modules = dispatch::iterate(&modules);
            if module_present("numexpr", &modules) && modules.len() > 1 {
                raise(
                    ErrorKind::TypeError,
                    "numexpr must be the only item in 'modules'",
                );
            }
            namespaces.extend(modules);
        }
        m => namespaces.push(m.clone()),
    }
    // (the last is imported first)
    let mut layers: Vec<Layer> = namespaces
        .iter()
        .rev()
        .map(namespace::get_namespace)
        .collect();
    layers.reverse();
    let symbols: Vec<(String, Obj)> = symbols(&expr)
        .into_iter()
        .map(|s| (crate::printing::str::sstr(&s), Obj::Expr(s)))
        .collect();
    layers.insert(0, Layer::Dict(symbols));
    let find = |name: &str| layers.iter().find_map(|l| l.get(name));

    let given = printer.filter(|p| !matches!(p, Obj::None));
    let printer = match &given {
        Some(p) => Printer::new(p),
        None => Printer::Code(default_printer(&namespaces)),
    };
    if let Obj::Set(v) = &args {
        crate::ctx::warn_deprecated();
        if v.len() > 1 {
            crate::error::needs_set_order(
                "lambdify with a set of arguments, whose order depends on hashes",
            );
        }
    }
    // Get the names of the args, for creating a docstring
    let iterable_args = match &args {
        Obj::Expr(e) if e.is_a(Tag::Expr) => Obj::tuple(vec![args.clone()]),
        _ => args.clone(),
    };
    let names: Vec<String> = dispatch::iterate(&iterable_args)
        .iter()
        .enumerate()
        .map(|(n, var)| arg_name(var, n))
        .collect();

    // Create the function definition code
    let funcprinter = EvaluatorPrinter::new(
        &printer,
        dummify.is_some_and(|v| v.truthy()),
        module_present("tensorflow", &namespaces),
    );
    let made = match cse {
        None | Some(Obj::None) => None,
        // cse == True
        Some(Obj::Lambda(f)) => Some(pyrun::call(&f, vec![expr.clone()], vec![])),
        Some(v) if eval::py_eq(&v, &Obj::Bool(true)) => {
            let f = dispatch::object("sympy.simplify.cse_main.cse", false);
            let list = ("list".to_string(), Obj::Bool(false));
            Some(eval::call(&f, vec![expr.clone()], vec![list]))
        }
        Some(f) if f.callable() => Some(eval::call(&f, vec![expr.clone()], vec![])),
        Some(_) => None,
    };
    let (cses, new_expr) = match made {
        None => (vec![], expr.clone()),
        Some(made) => match dispatch::iterate(&made).as_slice() {
            [cses, e] => (assignments(cses), e.clone()),
            _ => raise(ErrorKind::ValueError, "not two values to unpack"),
        },
    };
    let funcstr = funcprinter.doprint("_lambdifygenerated", &iterable_args, &new_expr, cses);

    // Collect the module imports from the code printers.
    let mut imported: Vec<(String, Obj)> = vec![];
    let mut imp_mod_lines: Vec<String> = vec![];
    // (a class has no `module_imports`)
    let has_imports = matches!(given, None | Some(Obj::Printer(_)));
    if let Printer::Code(p) = &printer
        && has_imports
    {
        for (module, name) in p.module_imports() {
            if find(&name).is_some() || imported.iter().any(|(k, _)| *k == name) {
                continue;
            }
            let v = module_member(&module, &name);
            imp_mod_lines.push(format!("from {module} import {name}"));
            imported.push((name, v));
        }
    }

    let func = pyrun::function(&funcstr, vec![]);
    let mut captured = vec![];
    for name in func.open_names() {
        let v = match &*name {
            "builtins" => dispatch::object("builtins", false),
            // (the builtin one)
            "range" => continue,
            _ => {
                let known = find(&name).or_else(|| {
                    let found = imported.iter().find(|(k, _)| *k == name);
                    found.map(|(_, v)| v.clone())
                });
                match known {
                    Some(v) => v,
                    None => continue,
                }
            }
        };
        // (the builtin of this name)
        if !matches!(&v, Obj::Entry(e) if e.target.strip_prefix("builtins.") == Some(&name)) {
            captured.push((name, v));
        }
    }
    func.capture(captured);
    func.of_numbers();

    // Apply the docstring
    let sig = format!("func({})", names.join(", "));
    let sig = textwrap::fill_indented(&sig, 70, 8);
    let limit = docstring_limit.unwrap_or(Obj::Int(1000.into()));
    let (expr_str, src_str) = if too_large_for_docstring(&expr, &limit) {
        (
            "EXPRESSION REDACTED DUE TO LENGTH, (see lambdify's `docstring_limit`)".to_string(),
            "SOURCE CODE REDACTED DUE TO LENGTH, (see lambdify's `docstring_limit`)",
        )
    } else {
        let mut text = pyrun::text(&expr, "str");
        if text.chars().count() > 78 {
            let wrapped = textwrap::fill(&text, 75);
            text = format!("{}...", wrapped.split('\n').next().expect("a line"));
        }
        (text, &*funcstr)
    };
    let doc = format!(
        "Created with lambdify. Signature:\n\n{sig}\n\nExpression:\n\n{expr_str}\n\n\
         Source code:\n\n{src_str}\n\nImported modules:\n\n{}",
        imp_mod_lines.join("\n")
    );
    func.set_attribute("__doc__", Obj::str(&doc));
    super::core::stdlib::note_lambdified(&func);
    Obj::Lambda(func)
}

/// `from module import name`.
fn module_member(module: &str, name: &str) -> Obj {
    let found = if super::numpy::is_module(module) {
        super::numpy::member(module, name)
    } else if module == "functools" {
        Some(super::import_from(module, name))
    } else if is_module(module) {
        namespace::module_attribute(module, name)
    } else {
        let target = format!("{module}.{name}");
        match crate::testing::class_by_path(&target) {
            Some(_) => Some(dispatch::object(&target, true)),
            None => not_ported(format!("from {module} import {name}")),
        }
    };
    found.unwrap_or_else(|| {
        raise(
            ErrorKind::ImportError,
            format!("cannot import name '{name}' from '{module}'"),
        )
    })
}

/// The name of an argument in the docstring. (A list or another object that
/// the caller has in a variable is named after it in Python; here the caller
/// is no Python code.)
fn arg_name(var: &Obj, n: usize) -> String {
    let named = match var {
        Obj::Expr(e) if e.is_a(Tag::Symbol) => return e.name().expect("a name").to_string(),
        Obj::Str(_)
        | Obj::List(_)
        | Obj::Tuple(_)
        | Obj::Dict(_)
        | Obj::Int(_)
        | Obj::Matrix(_) => false,
        var => super::members::hasattr(var, "name")
            .unwrap_or_else(|| not_ported(format!("lambdify with a {} argument", type_name(var)))),
    };
    if named {
        pyrun::text(&eval::getattr(var, "name"), "str")
    } else {
        format!("arg_{n}")
    }
}

/// The printer for these modules.
fn default_printer(namespaces: &[Obj]) -> Rc<CodePrinter> {
    const PRINTERS: [(&str, &str); 10] = [
        ("mpmath", "MpmathPrinter"),
        ("scipy", "SciPyPrinter"),
        ("numpy", "NumPyPrinter"),
        ("cupy", "CuPyPrinter"),
        ("jax", "JaxPrinter"),
        ("numexpr", "NumExprPrinter"),
        ("tensorflow", "TensorflowPrinter"),
        ("torch", "TorchPrinter"),
        ("sympy", "SymPyPrinter"),
        ("cmath", "CmathPrinter"),
    ];
    let class = PRINTERS
        .iter()
        .find(|(m, _)| module_present(m, namespaces))
        .map_or("PythonCodePrinter", |(_, p)| *p);
    let mut functions: Vec<(Setting, Setting)> = vec![];
    for m in namespaces.iter().rev() {
        let Obj::Dict(d) = m else { continue };
        for (k, _) in d.borrow().iter() {
            let Obj::Str(k) = k else {
                not_ported("lambdify with a dict whose keys are no strings")
            };
            let k = Setting::Str(k.to_string());
            functions
                .retain(|(f, _)| !matches!((f, &k), (Setting::Str(a), Setting::Str(b)) if a == b));
            functions.push((k.clone(), k));
        }
    }
    let settings = vec![
        ("fully_qualified_modules", Setting::Bool(false)),
        ("inline", Setting::Bool(true)),
        ("allow_unknown_functions", Setting::Bool(true)),
        ("user_functions", Setting::Dict(functions)),
    ];
    let settings = settings.into_iter().map(|(k, v)| (k.to_string(), v));
    CodePrinter::new(class, settings.collect())
}

// ---------------------------------------------------------------------------
// lambdastr

fn lambdastr_call(mut args: Args) -> Obj {
    let [a, expr, printer, dummify] = args.bind(["args", "expr", "printer", "dummify"], 2);
    let printer = Printer::new(&printer.unwrap_or(Obj::None));
    let dummify = dummify
        .filter(|d| !matches!(d, Obj::None))
        .map(|d| d.truthy());
    let (a, expr) = (a.expect("required"), expr.expect("required"));
    Obj::str(&lambdastr(&a, &expr, &printer, dummify))
}

/// `iterable(l, exclude=(str, DeferredVector, NotIterable))`.
fn isiter(l: &Obj) -> bool {
    match l {
        Obj::Dict(_) => not_ported("lambdastr with a dict among the arguments"),
        l => iterable(l) && !is_deferred(l),
    }
}

/// `lambdastr(args, expr, printer=None, dummify=None)`.
fn lambdastr(args: &Obj, expr: &Obj, printer: &Printer, dummify: Option<bool>) -> String {
    let str = |o: &Obj| pyrun::text(o, "str");
    let items = isiter(args).then(|| dispatch::iterate(args));
    let dummify = dummify.unwrap_or_else(|| {
        let has = |a: &Obj| match a {
            Obj::Expr(e) => e
                .preorder()
                .into_iter()
                .any(|e| evaluator::is_function(&Obj::Expr(e))),
            _ => false,
        };
        items
            .as_ref()
            .map_or_else(|| has(args), |v| v.iter().any(has))
    });
    if let Some(items) = &items
        && items.iter().any(isiter)
    {
        fn flat_indexes(v: &[Obj], at: &str, out: &mut Vec<String>) {
            for (n, el) in v.iter().enumerate() {
                let at = format!("{at}[{n}]");
                if isiter(el) {
                    flat_indexes(&dispatch::iterate(el), &at, out);
                } else {
                    out.push(at);
                }
            }
        }
        let dum_args: Vec<String> = (0..items.len())
            .map(|i| crate::symbol::dummy(Some(&i.to_string()), &[]))
            .map(|d| str(&Obj::Expr(d)))
            .collect();
        let mut indexed_args = vec![];
        for (el, d) in items.iter().zip(&dum_args) {
            if isiter(el) {
                flat_indexes(&dispatch::iterate(el), d, &mut indexed_args);
            } else {
                indexed_args.push(d.clone());
            }
        }
        let lstr = lambdastr(&Obj::list(flatten(items)), expr, printer, Some(dummify));
        return format!(
            "lambda {}: ({lstr})({})",
            dum_args.join(","),
            indexed_args.join(",")
        );
    }
    let mut dummies = crate::py::PyDict::new();
    let args = if dummify {
        sub_args(args, &mut dummies)
    } else {
        match &items {
            Some(v) => v.iter().map(str).collect::<Vec<_>>().join(","),
            None => str(args),
        }
    };
    let expr = match expr {
        Obj::Str(_) => expr.clone(),
        e if dummify => sub_expr(e, &dummies),
        e => e.clone(),
    };
    let expr = evaluator::recursive_to_string(printer, &expr);
    format!("lambda {args}: ({expr})")
}

fn sub_args(args: &Obj, dummies: &mut crate::py::PyDict<Expr, Expr>) -> String {
    match args {
        Obj::Str(s) => s.to_string(),
        a if is_deferred(a) => pyrun::text(a, "str"),
        a if iterable(a) => {
            let all = dispatch::iterate(a);
            let all: Vec<String> = all.iter().map(|a| sub_args(a, dummies)).collect();
            all.join(",")
        }
        Obj::Expr(e) if e.is_a(Tag::Symbol) || evaluator::is_function(args) => {
            let d = crate::symbol::dummy(None, &[]);
            dummies.insert(e.clone(), d.clone());
            pyrun::text(&Obj::Expr(d), "str")
        }
        a => pyrun::text(a, "str"),
    }
}

fn sub_expr(expr: &Obj, dummies: &crate::py::PyDict<Expr, Expr>) -> Obj {
    match eval::sympify(expr) {
        Obj::Expr(e) => Obj::Expr(e.xreplace(dummies)),
        Obj::List(v) => Obj::list(v.borrow().iter().map(|a| sub_expr(a, dummies)).collect()),
        o => o,
    }
}

/// `isinstance(e, Lambda)`.
pub(crate) fn as_lambda(o: &Obj) -> Option<&Expr> {
    match o {
        Obj::Expr(e) if e.is_cls(C::Lambda) => Some(e),
        _ => None,
    }
}
