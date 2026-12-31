//! `sympy.utilities.autowrap`: the text of the files that make generated
//! code callable from Python.
//!
//! SymPy writes these files, runs a compiler and imports what it made. Here
//! are the files ([`files`] has all that a wrapper writes); whatever goes on
//! from there raises `NotPortedYet`.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::dispatch::{self, iterate};
use crate::parsing::eval::{Args, py_eq, type_error};
use crate::parsing::instance::{Inst, Member};
use crate::parsing::protocol::{ObjectArea, dict_set};
use crate::parsing::{Obj, pyrepr, pyrun};
use crate::printing::str::sstr;

use super::codegen::generators::{self, Layout, write_to};
use super::codegen::routine::{
    INOUT_ARGUMENT, INPUT_ARGUMENT, OUTPUT_ARGUMENT, RESULT, RESULT_BASE, get_datatype,
    result_variables,
};
use super::codegen::{
    class_text, given, is_a, items, make_routine, needed, plus, printers, repr_of, string,
    sympified, text_of,
};

/// `_ufunc_top`.
const UFUNC_TOP: &str = r##"#include "Python.h"
#include "math.h"
#include "numpy/ndarraytypes.h"
#include "numpy/ufuncobject.h"
#include "numpy/halffloat.h"
#include ${include_file}

static PyMethodDef ${module}Methods[] = {
        {NULL, NULL, 0, NULL}
};"##;

/// `_ufunc_outcalls`.
const UFUNC_OUTCALLS: &str = r##"*((double *)out${outnum}) = ${funcname}(${call_args});"##;

/// `_ufunc_body`.
const UFUNC_BODY: &str = r##"#ifdef NPY_1_19_API_VERSION
static void ${funcname}_ufunc(char **args, const npy_intp *dimensions, const npy_intp* steps, void* data)
#else
static void ${funcname}_ufunc(char **args, npy_intp *dimensions, npy_intp* steps, void* data)
#endif
{
    npy_intp i;
    npy_intp n = dimensions[0];
    ${declare_args}
    ${declare_steps}
    for (i = 0; i < n; i++) {
        ${outcalls}
        ${step_increments}
    }
}
PyUFuncGenericFunction ${funcname}_funcs[1] = {&${funcname}_ufunc};
static char ${funcname}_types[${n_types}] = ${types}
static void *${funcname}_data[1] = {NULL};"##;

/// `_ufunc_bottom`.
const UFUNC_BOTTOM: &str = r##"#if PY_VERSION_HEX >= 0x03000000
static struct PyModuleDef moduledef = {
    PyModuleDef_HEAD_INIT,
    "${module}",
    NULL,
    -1,
    ${module}Methods,
    NULL,
    NULL,
    NULL,
    NULL
};

PyMODINIT_FUNC PyInit_${module}(void)
{
    PyObject *m, *d;
    ${function_creation}
    m = PyModule_Create(&moduledef);
    if (!m) {
        return NULL;
    }
    import_array();
    import_umath();
    d = PyModule_GetDict(m);
    ${ufunc_init}
    return m;
}
#else
PyMODINIT_FUNC init${module}(void)
{
    PyObject *m, *d;
    ${function_creation}
    m = Py_InitModule("${module}", ${module}Methods);
    if (m == NULL) {
        return;
    }
    import_array();
    import_umath();
    d = PyModule_GetDict(m);
    ${ufunc_init}
}
#endif"##;

/// `_ufunc_init_form`.
static UFUNC_INIT_FORM: &str = r##"ufunc${ind} = PyUFunc_FromFuncAndData(${funcname}_funcs, ${funcname}_data, ${funcname}_types, 1, ${n_in}, ${n_out},
            PyUFunc_None, "${module}", ${docstring}, 0);
    PyDict_SetItemString(d, "${funcname}", ufunc${ind});
    Py_DECREF(ufunc${ind});"##;

/// `_ufunc_setup`.
static UFUNC_SETUP: &str = r##"from setuptools.extension import Extension
from setuptools import setup

from numpy import get_include

if __name__ == "__main__":
    setup(ext_modules=[
        Extension('${module}',
                  sources=['${module}.c', '${filename}.c'],
                  include_dirs=[get_include()])])
"##;

/// `Template(t).substitute(**values)`.
fn substitute(t: &str, values: &[(&str, &str)]) -> String {
    let mut out = String::new();
    let mut rest = t;
    while let Some((before, after)) = rest.split_once("${") {
        let (name, after) = after.split_once('}').expect("a template of SymPy");
        out.push_str(before);
        out.push_str(values.iter().find(|v| v.0 == name).expect("its value").1);
        rest = after;
    }
    out + rest
}

/// `t.format(**values)`.
fn format(t: &str, values: &[(&str, &str)]) -> String {
    let mut out = String::new();
    let mut rest = t;
    while let Some((before, after)) = rest.split_once('{') {
        let (name, after) = after.split_once('}').expect("a template of SymPy");
        out.push_str(before);
        out.push_str(values.iter().find(|v| v.0 == name).expect("its value").1);
        rest = after;
    }
    out + rest
}

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.utilities.autowrap.",
    method,
    property,
    function,
    ..ObjectArea::NONE
};

fn path(class: &str) -> String {
    format!("{}{class}", OBJECTS.prefix)
}

/// The keywords for `setuptools.Extension`.
const EXTENSION_KEYS: [&str; 5] = [
    "include_dirs",
    "library_dirs",
    "libraries",
    "extra_compile_args",
    "extra_link_args",
];

// ---------------------------------------------------------------------------
// wrappers

/// `self.name` where the class has a str.
fn attribute(w: &Inst, name: &str) -> String {
    match w.find(name) {
        Some(o) => text_of(&o),
        None => class_text(w, name).to_string(),
    }
}

/// `CodeWrapper._module_counter`.
fn module_counter(w: &Inst) -> i64 {
    match w.class.lookup("_module_counter") {
        Some((_, Member::Int(i))) => i,
        _ => w.no_attribute("_module_counter"),
    }
}

/// `self.filename`.
fn filename(w: &Inst) -> String {
    format!("{}_{}", attribute(w, "_filename"), module_counter(w))
}

/// `self.module_name`.
fn module_name(w: &Inst) -> String {
    let base = attribute(w, "_module_basename");
    format!("{base}_{}", module_counter(w))
}

fn generator(w: &Inst) -> Rc<Inst> {
    match w.attr("generator") {
        Obj::Inst(g) => g,
        o => not_ported(format!("a CodeWrapper of {o:?}")),
    }
}

fn is(w: &Inst, class: &str) -> bool {
    w.is_instance(&path(class))
}

/// `__init__` of all of them.
fn init(owner: &str, w: &Inst, args: &mut Args) {
    match owner {
        "CythonCodeWrapper" => {
            for key in EXTENSION_KEYS {
                let list = args.take(key).unwrap_or_else(|| Obj::list(vec![]));
                if key == "extra_compile_args" {
                    let Obj::List(v) = &list else {
                        raise(ErrorKind::AttributeError, "no attribute 'append'")
                    };
                    v.borrow_mut()
                        .push(Obj::str(&attribute(w, "std_compile_flag")));
                }
                w.set(&format!("_{key}"), list);
            }
            let options = args.take("cythonize_options");
            let options = options.unwrap_or_else(|| {
                let level = Obj::dict(vec![(Obj::str("language_level"), Obj::str("3"))]);
                Obj::dict(vec![(Obj::str("compiler_directives"), level)])
            });
            w.set("_cythonize_options", options);
            w.set("_need_numpy", Obj::Bool(false));
        }
        "F2PyCodeWrapper" | "UfuncifyCodeWrapper" => {
            // (with a warning)
            for key in EXTENSION_KEYS {
                args.take(key);
            }
        }
        _ => {}
    }
    let names = ["generator", "filepath", "flags", "verbose"];
    let [generator, filepath, flags, verbose] = args.bind(names, 1);
    w.set("generator", needed(generator));
    w.set("filepath", filepath.unwrap_or(Obj::None));
    w.set("flags", flags.unwrap_or_else(|| Obj::list(vec![])));
    let verbose = verbose.is_some_and(|v| v.truthy());
    w.set("quiet", Obj::Bool(!verbose));
}

/// `cls(generator, tempdir, flags, verbose, **kwargs)`.
fn wrapper(class: &str, pos: Vec<Obj>, kw: Vec<(String, Obj)>) -> Rc<Inst> {
    let w = Inst::bare(&path(class));
    let mut args = Args {
        name: class.to_string(),
        pos,
        kw,
    };
    init(class, &w, &mut args);
    w
}

fn text_or_tuple(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        _ => not_ported("a CodeWrapper whose printer has human=False"),
    }
}

/// `self._string_var(var)`.
fn string_var(w: &Inst, var: &Obj) -> String {
    let Obj::Inst(printer) = generator(w).attr("printer") else {
        raise(ErrorKind::AttributeError, "no attribute 'doprint'")
    };
    text_or_tuple(&printers::doprint(&printer, var, &Obj::None))
}

/// `arg.get_datatype('c')`.
fn c_type(arg: &Obj) -> String {
    match arg {
        Obj::Inst(_) => text_of(&get_datatype(arg, "c")),
        _ => raise(ErrorKind::AttributeError, "no attribute 'get_datatype'"),
    }
}

/// `CythonCodeWrapper._prototype_arg`.
fn prototype_arg(w: &Inst, arg: &Obj) -> String {
    let t = c_type(arg);
    let dimensions = arg.attr("dimensions");
    if !dimensions.truthy() {
        return format!("{t} {}", string_var(w, &arg.attr("name")));
    }
    w.set("_need_numpy", Obj::Bool(true));
    let ndim = iterate(&dimensions).len();
    let mtype = match &*t {
        "double" => "np.double_t",
        "int" => "np.int_t",
        t => raise(ErrorKind::KeyError, pyrepr::str_repr(t)),
    };
    let name = string_var(w, &arg.attr("name"));
    format!("np.ndarray[{mtype}, ndim={ndim}] {name}")
}

/// `upper + 1` of a dimension.
fn length(dim: &Obj) -> Obj {
    plus(&iterate(dim)[1], 1)
}

/// `CythonCodeWrapper._declare_arg`.
fn declare_arg(w: &Inst, arg: &Obj) -> String {
    let proto = prototype_arg(w, arg);
    let dimensions = arg.attr("dimensions");
    if !dimensions.truthy() {
        return format!("{proto} = 0");
    }
    let shape = iterate(&dimensions);
    let shape: Vec<String> = shape.iter().map(|d| string_var(w, &length(d))).collect();
    format!("{proto} = np.empty(({}))", shape.join(","))
}

/// `CythonCodeWrapper._call_arg`.
fn call_arg(w: &Inst, arg: &Obj) -> String {
    let name = || string_var(w, &arg.attr("name"));
    if arg.attr("dimensions").truthy() {
        format!("<{}*> {}.data", c_type(arg), name())
    } else if is_a(arg, RESULT_BASE) {
        format!("&{}", name())
    } else {
        name()
    }
}

/// What `CythonCodeWrapper._partition_args` returns.
struct Partition {
    returns: Vec<Obj>,
    args: Vec<Obj>,
    locals: Vec<Obj>,
    /// A dict: from arguments that are dimensions to the array and the place.
    inferred: Obj,
}

fn partition_args(args: &[Obj]) -> Partition {
    let (mut returns, mut py_args, mut locals) = (vec![], vec![], vec![]);
    let inferred = Obj::dict(vec![]);
    let holds = |x: &Obj| inferred.as_dict().borrow().iter().any(|p| py_eq(&p.0, x));
    for arg in args {
        if is_a(arg, OUTPUT_ARGUMENT) {
            returns.push(arg.clone());
            locals.push(arg.clone());
        } else {
            if is_a(arg, INOUT_ARGUMENT) {
                returns.push(arg.clone());
            }
            py_args.push(arg.clone());
        }
        // Find arguments that are array dimensions. These can be inferred
        // locally in the Cython code.
        if !is_a(arg, INPUT_ARGUMENT) && !is_a(arg, INOUT_ARGUMENT) {
            continue;
        }
        let dimensions = arg.attr("dimensions");
        if !dimensions.truthy() {
            continue;
        }
        for (i, d) in iterate(&dimensions).iter().map(length).enumerate() {
            if matches!(&d, Obj::Expr(e) if e.is_a(Tag::Symbol)) {
                let place = Obj::tuple(vec![arg.attr("name"), Obj::Int(i.into())]);
                dict_set(inferred.as_dict(), &d, place);
            }
        }
    }
    for arg in args {
        let name = arg.attr("name");
        let mut pairs = inferred.as_dict().borrow_mut();
        if let Some(at) = pairs.iter().position(|p| py_eq(&p.0, &name)) {
            let (_, place) = pairs.remove(at);
            pairs.push((arg.clone(), place));
        }
    }
    // Filter inferred arguments from py_args
    py_args.retain(|a| !holds(a));
    Partition {
        returns,
        args: py_args,
        locals,
        inferred,
    }
}

fn joined(v: impl Iterator<Item = String>) -> String {
    v.collect::<Vec<_>>().join(", ")
}

/// `CythonCodeWrapper.dump_pyx(routines, f, prefix)`: what it writes.
fn dump_pyx(w: &Inst, routines: &[Rc<Inst>], prefix: &str) -> String {
    let (mut headers, mut functions) = (Vec::new(), Vec::new());
    for r in routines {
        // C Function Header Import
        let prototype = generators::prototype(&generator(w), r);
        let values = [("header_file", prefix), ("prototype", &prototype)];
        headers.push(format(&attribute(w, "pyx_header"), &values));

        // Partition the C function arguments into categories
        let arguments = items(r, "arguments");
        let parts = partition_args(&arguments);
        // Function prototype
        let name = text_of(&r.attr("name"));
        let arg_string = joined(parts.args.iter().map(|a| prototype_arg(w, a)));

        // Local Declarations
        let mut declarations = String::new();
        for (arg, place) in parts.inferred.as_dict().borrow().iter() {
            let proto = prototype_arg(w, arg);
            let place: Vec<String> = iterate(place).iter().map(|v| string_var(w, v)).collect();
            let [array, i] = &place[..] else {
                unreachable!("a pair")
            };
            declarations.push_str(&format!("    cdef {proto} = {array}.shape[{i}]\n"));
        }
        for a in &parts.locals {
            declarations.push_str(&format!("    cdef {}\n", declare_arg(w, a)));
        }

        // Function Body
        let args_c = joined(arguments.iter().map(|a| call_arg(w, a)));
        let returns = joined(parts.returns.iter().map(|r| string_var(w, &r.attr("name"))));
        let call = format!("{name}({args_c})");
        let body = match (items(r, "results").is_empty(), returns.is_empty()) {
            (true, _) => format!("    {call}\n    return {returns}"),
            (false, true) => format!("    return {call}"),
            (false, false) => format!("    return {call}, {returns}"),
        };
        let values = [
            ("name", &*name),
            ("arg_string", &arg_string),
            ("declarations", &declarations),
            ("body", &body),
        ];
        functions.push(format(&attribute(w, "pyx_func"), &values));
    }
    // Only import numpy if required
    let imports = match w.attr("_need_numpy").truthy() {
        true => attribute(w, "pyx_imports"),
        false => String::new(),
    };
    imports + &headers.join("\n") + &functions.join("\n")
}

/// The `setup.py` of `CythonCodeWrapper._prepare_files`.
fn cython_setup(w: &Inst, pyx: &str, code: &str) -> String {
    let include_dirs = w.attr("_include_dirs");
    let np_import = if w.attr("_need_numpy").truthy() {
        let Obj::List(v) = &include_dirs else {
            raise(ErrorKind::AttributeError, "no attribute 'append'")
        };
        v.borrow_mut().push(Obj::str("np.get_include()"));
        "import numpy as np\n"
    } else {
        ""
    };
    let sources = Obj::list(vec![Obj::str(pyx), Obj::str(code)]);
    let ext_args = format!(
        "{}, {}",
        pyrepr::str_repr(&module_name(w)),
        repr_of(&sources)
    );
    // (`str(o)`, which for a list is its repr)
    let text = |name: &str| match w.attr(name) {
        Obj::Str(s) => s.to_string(),
        o => repr_of(&o),
    };
    let includes = text("_include_dirs").replace("'np.get_include()'", "np.get_include()");
    let values = [
        ("ext_args", &*ext_args),
        ("np_import", np_import),
        ("include_dirs", &includes),
        ("library_dirs", &text("_library_dirs")),
        ("libraries", &text("_libraries")),
        ("extra_compile_args", &text("_extra_compile_args")),
        ("extra_link_args", &text("_extra_link_args")),
        ("cythonize_options", &text("_cythonize_options")),
    ];
    format(&attribute(w, "setup_template"), &values)
}

/// `UfuncifyCodeWrapper._partition_args`.
fn ufunc_partition(args: &[Obj]) -> (Vec<Obj>, Vec<Obj>) {
    let (mut py_in, mut py_out) = (Vec::new(), Vec::new());
    for arg in args {
        if is_a(arg, OUTPUT_ARGUMENT) {
            py_out.push(arg.clone());
        } else if is_a(arg, INOUT_ARGUMENT) {
            raise(
                ErrorKind::ValueError,
                "Ufuncify doesn't support InOutArguments",
            );
        } else {
            py_in.push(arg.clone());
        }
    }
    (py_in, py_out)
}

/// `UfuncifyCodeWrapper.dump_c(routines, f, prefix, funcname)`.
fn dump_c(w: &Inst, routines: &[Rc<Inst>], prefix: &str, funcname: Option<String>) -> String {
    let name_of = |r: &Rc<Inst>| text_of(&r.attr("name"));
    let name = match (funcname, routines) {
        (Some(name), _) => name,
        (None, [one]) => name_of(one),
        (None, _) => raise(
            ErrorKind::ValueError,
            "funcname must be specified for multiple output routines",
        ),
    };
    let module = module_name(w);
    let include_file = format!("\"{prefix}.h\"");
    let top = [("include_file", &*include_file), ("module", &module)];
    let top = substitute(UFUNC_TOP, &top);

    // Here we assume all routines accept the same arguments
    let Some(first) = routines.first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    let n_in = ufunc_partition(&items(first, "arguments")).0.len();
    let n_out = routines.len();
    let n_types = n_in + n_out;
    // `in0`, ..., `out0`, ...
    let each = |f: &dyn Fn(&str, usize) -> String, separator: &str| {
        let names = (0..n_in).map(|i| (format!("in{i}"), i));
        let names = names.chain((0..n_out).map(|i| (format!("out{i}"), i + n_in)));
        let lines: Vec<String> = names.map(|(x, at)| f(&x, at)).collect();
        lines.join(separator)
    };
    let declare_args = each(&|x, at| format!("char *{x} = args[{at}];"), "\n    ");
    let declare_steps = each(
        &|x, at| format!("npy_intp {x}_step = steps[{at}];"),
        "\n    ",
    );
    let step_increments = each(&|x, _| format!("{x} += {x}_step;"), "\n        ");
    let call_args = joined((0..n_in).map(|i| format!("*(double *)in{i}")));
    let types = format!("{{{}}};", vec!["NPY_DOUBLE"; n_types].join(", "));
    let init = [
        ("module", &*module),
        ("funcname", &name),
        ("docstring", "\"Created in SymPy with Ufuncify\""),
        ("n_in", &n_in.to_string()),
        ("n_out", &n_out.to_string()),
        ("ind", "0"),
    ];
    let ufunc_init = substitute(UFUNC_INIT_FORM, &init);
    let outcall = |(i, r): (usize, &Rc<Inst>)| {
        let values = [
            ("outnum", &*i.to_string()),
            ("call_args", &call_args),
            ("funcname", &name_of(r)),
        ];
        substitute(UFUNC_OUTCALLS, &values)
    };
    let outcalls: Vec<String> = routines.iter().enumerate().map(outcall).collect();
    let body = [
        ("funcname", &*name),
        ("declare_args", &declare_args),
        ("declare_steps", &declare_steps),
        ("step_increments", &step_increments),
        ("n_types", &n_types.to_string()),
        ("types", &types),
        ("outcalls", &outcalls.join("\n        ")),
    ];
    let body = substitute(UFUNC_BODY, &body);
    let bottom = [
        ("module", &*module),
        ("ufunc_init", &ufunc_init),
        ("function_creation", "PyObject *ufunc0;"),
    ];
    let bottom = substitute(UFUNC_BOTTOM, &bottom);
    [top, body, bottom].join("\n\n")
}

/// `UfuncifyCodeWrapper.dump_setup(f)`.
fn dump_setup(w: &Inst) -> String {
    let values = [("module", &*module_name(w)), ("filename", &filename(w))];
    substitute(UFUNC_SETUP, &values)
}

/// The module that `DummyWrapper._generate_code` writes.
fn dummy_module(r: &Rc<Inst>) -> String {
    let results = result_variables(r);
    let printed = joined(results.iter().map(|x| text_of(&x.attr("expr"))));
    // convert OutputArguments to return value like f2py
    let mut args = items(r, "arguments");
    args.retain(|x| !is_a(x, OUTPUT_ARGUMENT));
    let args = joined(args.iter().map(|a| text_of(&a.attr("name"))));
    let returned = |x: &Obj| match is_a(x, RESULT) {
        true => "nameless".to_string(),
        false => text_of(&x.attr("result_var")),
    };
    let returns = joined(results.iter().map(returned));
    let name = text_of(&r.attr("name"));
    format!(
        "# dummy module for testing of SymPy\ndef {name}():\n    return \
         \"{printed}\"\n{name}.args = \"{args}\"\n{name}.returns = \"{returns}\"\n"
    )
}

/// The files (their names and texts) that `wrap_code(routine, helpers)`
/// writes before it runs a compiler: the `_generate_code` and
/// `_prepare_files` of a wrapper. `funcname` is the name that
/// `UfuncifyCodeWrapper` makes of Python's `id`s.
pub fn files(
    w: &Rc<Inst>,
    routines: &[Rc<Inst>],
    helpers: &[Rc<Inst>],
    funcname: &str,
) -> Vec<(String, String)> {
    let (module, prefix) = (module_name(w), filename(w));
    if is(w, "DummyWrapper") {
        return vec![(format!("{module}.py"), dummy_module(&routines[0]))];
    }
    let ufunc = is(w, "UfuncifyCodeWrapper");
    let verbose = w.attr("filepath").truthy();
    let layout = Layout {
        header: verbose,
        empty: verbose,
    };
    let (first, last) = if ufunc {
        (routines, helpers)
    } else {
        (helpers, routines)
    };
    let all: Vec<Obj> = first.iter().chain(last).cloned().map(Obj::Inst).collect();
    let g = generator(w);
    let mut files = generators::write(&g, &all, &Obj::str(&prefix), layout);
    if ufunc {
        let text = dump_c(w, routines, &prefix, Some(funcname.to_string()));
        files.push((format!("{module}.c"), text));
        files.push(("setup.py".to_string(), dump_setup(w)));
    } else if is(w, "CythonCodeWrapper") {
        let pyx = format!("{module}.pyx");
        let code = format!("{prefix}.{}", class_text(&g, "code_extension"));
        files.push((pyx.clone(), dump_pyx(w, routines, &prefix)));
        files.push(("setup.py".to_string(), cython_setup(w, &pyx, &code)));
    }
    files
}

// ---------------------------------------------------------------------------
// functions

/// `_lang_lookup[backend.upper()]`.
fn languages(backend: &Obj) -> &'static [&'static str] {
    match upper(backend).as_str() {
        "CYTHON" | "NUMPY" => &["C99", "C89", "C"],
        "F2PY" | "DUMMY" => &["F95"],
        _ => raise(
            ErrorKind::ValueError,
            format!("Unrecognized backend: {}", text_of(backend)),
        ),
    }
}

fn upper(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_uppercase(),
        _ => raise(ErrorKind::AttributeError, "no attribute 'upper'"),
    }
}

/// `_validate_backend_language(backend, language)`.
fn validate(backend: &Obj, language: &Obj) {
    if !languages(backend).contains(&&*upper(language)) {
        raise(
            ErrorKind::ValueError,
            format!(
                "Backend {} and language {} are incompatible",
                text_of(backend),
                text_of(language)
            ),
        );
    }
}

/// The language that is given, or that of the backend.
fn language_for(backend: &Obj, language: Option<Obj>) -> Obj {
    match language.filter(Obj::truthy) {
        Some(language) => {
            validate(backend, &language);
            language
        }
        None => Obj::str(languages(backend)[0]),
    }
}

/// `sympy.utilities.iterables.iterable(o)`.
fn iterable(o: &Obj) -> bool {
    let f = dispatch::object("sympy.utilities.iterables.iterable", false);
    dispatch::call(&f, vec![o.clone()], vec![]).truthy()
}

/// `for name, expr, args in helpers`.
fn helper(o: &Obj) -> [Obj; 3] {
    match iterate(o).try_into() {
        Ok(v) => v,
        Err(_) => raise(ErrorKind::ValueError, "not three values to unpack"),
    }
}

/// `autowrap(expr, language, backend, ...)`, up to where it runs a compiler.
fn autowrap(args: &mut Args) -> Obj {
    let names = [
        "expr", "language", "backend", "tempdir", "args", "flags", "verbose", "helpers", "code_gen",
    ];
    let mut options = Vec::new();
    for key in EXTENSION_KEYS.iter().chain(&["cythonize_options"]) {
        options.extend(args.take(key).map(|v| (key.to_string(), v)));
    }
    let [
        expr,
        language,
        backend,
        tempdir,
        sequence,
        flags,
        verbose,
        helpers,
        code_gen,
    ] = args.bind(names, 1);
    let backend = backend.unwrap_or_else(|| Obj::str("f2py"));
    let language = language_for(&backend, language);
    let helpers = match given(helpers) {
        None => vec![],
        // two cases 1) helpers is an iterable of 3-tuples and 2) helpers is a
        // 3-tuple
        Some(o) if iterable(&o) => {
            let v = iterate(&o);
            match v.first() {
                None => vec![],
                Some(first) if iterable(first) => v,
                Some(_) => vec![o],
            }
        }
        Some(o) if o.truthy() => vec![o],
        Some(_) => vec![],
    };
    let sequence = given(sequence).map(|a| match iterable(&a) && !matches!(a, Obj::Set(_)) {
        true => Obj::list(iterate(&a)),
        false => a,
    });
    let code_gen = match given(code_gen) {
        None => generators::get_code_generator(&language, Obj::str("autowrap"), None, None),
        Some(Obj::Inst(g)) => g,
        Some(_) => not_ported("autowrap with this code_gen"),
    };
    let class = match upper(&backend).as_str() {
        "F2PY" => "F2PyCodeWrapper",
        "CYTHON" => "CythonCodeWrapper",
        "DUMMY" => "DummyWrapper",
        name => raise(ErrorKind::KeyError, pyrepr::str_repr(name)),
    };
    let flags = given(flags)
        .filter(Obj::truthy)
        .unwrap_or_else(|| Obj::tuple(vec![]));
    let pos = vec![
        Obj::Inst(code_gen.clone()),
        tempdir.unwrap_or(Obj::None),
        flags,
        verbose.unwrap_or(Obj::Bool(false)),
    ];
    let w = wrapper(class, pos, options);

    let helpers: Vec<[Obj; 3]> = helpers.iter().map(helper).collect();
    let helps = helpers
        .iter()
        .map(|[name, e, a]| generators::routine(&code_gen, name.clone(), e, Some(a), None));
    let helps: Vec<Rc<Inst>> = helps.collect();
    let mut expr = needed(expr);
    if !helpers.is_empty() && !matches!(expr, Obj::Expr(_)) {
        not_ported("autowrap of no single expression, with helpers");
    }
    for [name, e, a] in &helpers {
        let part = sympified(e);
        if sympified(&expr).has(&part) {
            let f = dispatch::object("sympy.core.function.UndefinedFunction", true);
            let f = dispatch::call(&f, vec![name.clone()], vec![]);
            let call = dispatch::call(&f, iterate(a), vec![]);
            expr = dispatch::method(&expr, "subs", vec![e.clone(), call], vec![]);
        }
    }
    let name = Obj::str("autofunc");
    let made = generators::try_routine(&code_gen, name.clone(), &expr, sequence.as_ref(), None);
    let routine = made.unwrap_or_else(|missing| {
        // if all missing arguments are for pure output, we simply attach them
        // at the end and try again, because the wrappers will silently convert
        // them to return values anyway.
        if !missing.iter().all(|m| m.is_instance(OUTPUT_ARGUMENT)) {
            generators::missing_arguments(&missing);
        }
        let mut args = match &sequence {
            Some(Obj::List(v)) => v.borrow().clone(),
            _ => type_error("unsupported operand type(s) for +"),
        };
        args.extend(missing.iter().map(|m| m.attr("_name")));
        generators::routine(&code_gen, name, &expr, Some(&Obj::list(args)), None)
    });
    let made = files(&w, std::slice::from_ref(&routine), &helps, "");
    if class == "DummyWrapper" {
        let dir = w.attr("filepath");
        if dir.truthy() {
            // os.mkdir(workdir)
            crate::ctx::need_files();
            if let Err(e) = std::fs::create_dir(text_of(&dir))
                && e.kind() != std::io::ErrorKind::AlreadyExists
            {
                not_ported(format!("a directory for autowrap: {e}"));
            }
        }
        // getattr(__import__(self.module_name), routine.name)
        let module = made[0].1.trim_end().replace('\n', "\n    ");
        let name = text_of(&routine.attr("name"));
        let source = format!("def module():\n    {module}\n    return {name}\n");
        let module = Obj::Lambda(pyrun::function(&source, vec![]));
        return dispatch::call(&module, vec![], vec![]);
    }
    compiled(&routine, &helps)
}

/// Whether C and Python's `math` give the same last digit: no gamma function
/// (Python has its own), cube root (`cbrt`), constant (`M_PI`, which strict
/// C99 does not know) or integer beyond C's.
fn same_in_c(expr: &Obj) -> bool {
    let Obj::Expr(expr) = expr else { return false };
    let third = |e: &Expr| matches!(sstr(e).as_str(), "1/3" | "-1/3");
    expr.preorder().iter().all(|e| match e.class_name() {
        "gamma" | "loggamma" | "factorial" | "Pi" | "Exp1" | "GoldenRatio"
        | "TribonacciConstant" | "EulerGamma" | "Catalan" => false,
        "log" => !e.args()[0].is_number(),
        "Pow" => !third(&e.args()[1]),
        "Integer" => sstr(e).len() < 10,
        _ => true,
    })
}

/// The function that a compiler would make of a routine from doubles to one
/// double: the same expression, with Python's floats and C's functions. Any
/// other routine raises `NotPortedYet`.
fn compiled(routine: &Rc<Inst>, helpers: &[Rc<Inst>]) -> Obj {
    let doubles = |r: &Rc<Inst>| -> Option<(Vec<Obj>, Obj)> {
        let double = |o: &Obj| {
            let Obj::Inst(i) = o else { return false };
            !i.attr("dimensions").truthy()
                && matches!(text_of(&get_datatype(o, "c")).as_str(), "double")
        };
        let (arguments, results) = (items(r, "arguments"), items(r, "results"));
        let [result] = results.as_slice() else {
            return None;
        };
        let fits = double(result)
            && items(r, "local_vars").is_empty()
            && (arguments.iter()).all(|a| is_a(a, INPUT_ARGUMENT) && double(a));
        let name = |a: &Obj| match a {
            Obj::Inst(i) => i.attr("_name"),
            _ => unreachable!("an argument"),
        };
        let Obj::Inst(result) = result else {
            return None;
        };
        fits.then(|| (arguments.iter().map(name).collect(), result.attr("expr")))
    };
    let lambdify = dispatch::object("sympy.utilities.lambdify.lambdify", false);
    let math = Obj::str("math");
    let number = |r: &Rc<Inst>, modules: Obj| {
        let (arguments, expr) = doubles(r).unwrap_or_else(|| {
            not_ported("autowrap of other than one double from doubles: SymPy needs a compiler")
        });
        if !same_in_c(&expr) {
            not_ported("autowrap of an expression that C computes otherwise than Python");
        }
        let n = arguments.len();
        let f = dispatch::call(
            &lambdify,
            vec![Obj::list(arguments), expr],
            vec![("modules".to_string(), modules)],
        );
        // (where Python raises, C gives an infinity or nan, or does not compile)
        let special = dispatch::object("sympy.utilities.autowrap.infinity_or_nan_of_C", false);
        let given: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
        let floats: Vec<String> = given.iter().map(|a| format!("float({a})")).collect();
        let source = format!(
            "def autofunc_c({}):\n    values = [{}]\n    try:\n        return float(f(*values))\n    \
             except Exception:\n        return special()\n",
            given.join(", "),
            floats.join(", ")
        );
        let captured = vec![("f".to_string(), f), ("special".to_string(), special)];
        Obj::Lambda(pyrun::function(&source, captured))
    };
    let known = helpers
        .iter()
        .map(|h| (h.attr("name"), number(h, math.clone())));
    let known = Obj::dict(known.collect());
    number(routine, Obj::list(vec![known, math.clone()]))
}

/// `binary_function(symfunc, expr, **kwargs)`.
fn binary_function(args: &mut Args) -> Obj {
    let kw = std::mem::take(&mut args.kw);
    let (own, rest) = kw
        .into_iter()
        .partition(|(k, _)| k == "symfunc" || k == "expr");
    args.kw = own;
    let [symfunc, expr] = args.bind(["symfunc", "expr"], 2);
    let mut own = Args {
        name: "autowrap".to_string(),
        pos: vec![needed(expr)],
        kw: rest,
    };
    let binary = autowrap(&mut own);
    let f = dispatch::object("sympy.utilities.lambdify.implemented_function", false);
    dispatch::call(&f, vec![needed(symfunc), binary], vec![])
}

/// `ufuncify(args, expr, language, backend, ...)`, up to where it runs a
/// compiler.
fn ufuncify(args: &mut Args) -> Obj {
    let names = [
        "args", "expr", "language", "backend", "tempdir", "flags", "verbose", "helpers",
    ];
    args.kw.retain(|(k, _)| names.contains(&&**k));
    let [
        sequence,
        expr,
        language,
        backend,
        tempdir,
        flags,
        verbose,
        helpers,
    ] = args.bind(names, 2);
    let mut sequence = match needed(sequence) {
        o @ Obj::Expr(_) if sympified(&o).is_a(Tag::Symbol) => Obj::tuple(vec![o]),
        o => Obj::tuple(iterate(&o)),
    };
    let backend = backend.unwrap_or_else(|| Obj::str("numpy"));
    language_for(&backend, language);
    if upper(&backend) != "NUMPY" {
        not_ported("ufuncify by way of autowrap: it compiles and imports what it wrote");
    }
    // (the loop's names are those of the function: the last helper takes
    // the place of the expression and of the arguments)
    let mut expr = needed(expr);
    let mut helps = Vec::new();
    let language = Obj::str("F95");
    for h in given(helpers).map_or_else(Vec::new, |h| iterate(&h)) {
        let [name, e, a] = helper(&h);
        helps.push(make_routine(name, &e, Some(&a), None, &language));
        (expr, sequence) = (e, a);
    }
    let code_gen = generators::code_gen("C99CodeGen", Obj::str("ufuncify"), None);
    let flags = given(flags)
        .filter(Obj::truthy)
        .unwrap_or_else(|| Obj::tuple(vec![]));
    let pos = vec![
        Obj::Inst(code_gen),
        tempdir.unwrap_or(Obj::None),
        flags,
        verbose.unwrap_or(Obj::Bool(false)),
    ];
    let w = wrapper("UfuncifyCodeWrapper", pos, vec![]);
    let expr = match &expr {
        Obj::List(_) | Obj::Tuple(_) => iterate(&expr),
        _ => vec![expr],
    };
    if expr.is_empty() {
        raise(ErrorKind::ValueError, "Expression iterable has zero length");
    }
    // maxargs is set by numpy compile-time constant NPY_MAXARGS
    let count = match &sequence {
        Obj::Expr(e) if !e.is_cls(C::Tuple) => type_error("the object has no len()"),
        o => iterate(o).len(),
    };
    if expr.len() + count > 32 {
        raise(
            ErrorKind::ValueError,
            format!(
                "Cannot create ufunc with more than 32 total arguments: got {count} in, {} out",
                expr.len()
            ),
        );
    }
    let routine = |(i, e): (usize, &Obj)| {
        let name = Obj::str(&format!("autofunc{i}"));
        make_routine(name, e, Some(&sequence), None, &language)
    };
    let routines: Vec<Rc<Inst>> = expr.iter().enumerate().map(routine).collect();
    files(&w, &routines, &helps, "wrapped_");
    not_ported("ufuncify: it compiles and imports what it wrote")
}

fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path.strip_prefix(OBJECTS.prefix)? {
        "_infer_language" => {
            let [backend] = args.bind(["backend"], 1);
            Obj::str(languages(&needed(backend))[0])
        }
        "_validate_backend_language" => {
            let [backend, language] = args.bind(["backend", "language"], 2);
            validate(&needed(backend), &needed(language));
            Obj::None
        }
        "autowrap" => autowrap(args),
        "ufuncify" => ufuncify(args),
        "binary_function" => binary_function(args),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// the evaluator's side

fn property(_: &str, name: &str, w: &Rc<Inst>) -> Option<Obj> {
    Some(match name {
        "filename" => Obj::str(&filename(w)),
        "module_name" => Obj::str(&module_name(w)),
        "include_header" | "include_empty" => Obj::Bool(w.attr("filepath").truthy()),
        "command" => not_ported("CodeWrapper.command: it names Python's executable"),
        _ => return None,
    })
}

fn routines_of(o: Option<Obj>) -> Vec<Rc<Inst>> {
    generators::routines_of(&iterate(&needed(o)))
}

fn method(owner: &str, name: &str, w: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let owner = owner.strip_prefix(OBJECTS.prefix)?;
    let list = |v: Vec<Obj>| Obj::list(v);
    Some(match (owner, name) {
        (_, "__init__") => {
            init(owner, w, args);
            Obj::None
        }
        ("CythonCodeWrapper", "dump_pyx") => {
            let [routines, f, prefix] = args.bind(["routines", "f", "prefix"], 3);
            let prefix = text_of(&needed(prefix));
            let text = dump_pyx(w, &routines_of(routines), &prefix);
            write_to(&needed(f), &text);
            Obj::None
        }
        ("CythonCodeWrapper", "_partition_args") => {
            let [a] = args.bind(["args"], 1);
            let p = partition_args(&iterate(&needed(a)));
            Obj::tuple(vec![
                list(p.returns),
                list(p.args),
                list(p.locals),
                p.inferred,
            ])
        }
        ("CythonCodeWrapper", "_prototype_arg" | "_declare_arg" | "_call_arg" | "_string_var") => {
            let f = match name {
                "_prototype_arg" => prototype_arg,
                "_declare_arg" => declare_arg,
                "_call_arg" => call_arg,
                _ => string_var,
            };
            let [a] = args.bind([if name == "_string_var" { "var" } else { "arg" }], 1);
            Obj::str(&f(w, &needed(a)))
        }
        ("UfuncifyCodeWrapper", "dump_c") => {
            let names = ["routines", "f", "prefix", "funcname"];
            let [routines, f, prefix, funcname] = args.bind(names, 3);
            let funcname = given(funcname).map(|n| string(&n));
            let prefix = text_of(&needed(prefix));
            let text = dump_c(w, &routines_of(routines), &prefix, funcname);
            write_to(&needed(f), &text);
            Obj::None
        }
        ("UfuncifyCodeWrapper", "dump_setup") => {
            let [f] = args.bind(["f"], 1);
            write_to(&needed(f), &dump_setup(w));
            Obj::None
        }
        ("UfuncifyCodeWrapper", "_partition_args") => {
            let [a] = args.bind(["args"], 1);
            let (py_in, py_out) = ufunc_partition(&iterate(&needed(a)));
            Obj::tuple(vec![list(py_in), list(py_out)])
        }
        ("CythonCodeWrapper", "_prepare_files") => {
            let [routine, dir] = args.bind(["routine", "build_dir"], 1);
            let dir = std::path::PathBuf::from(dir.map_or(".".to_string(), |d| text_of(&d)));
            let write = |name: &str, text: String| {
                crate::ctx::need_files();
                if let Err(e) = std::fs::write(dir.join(name), text) {
                    not_ported(format!("OSError: {e}"));
                }
            };
            let (pyx, prefix) = (format!("{}.pyx", module_name(w)), filename(w));
            let routines = routines_of(Some(Obj::list(vec![needed(routine)])));
            write(&pyx, dump_pyx(w, &routines, &prefix));
            let code = format!("{prefix}.{}", class_text(&generator(w), "code_extension"));
            write("setup.py", cython_setup(w, &pyx, &code));
            Obj::None
        }
        (_, "_prepare_files" | "_generate_code" | "_process_files" | "wrap_code") => {
            not_ported(format!("{owner}.{name}: it writes files"))
        }
        _ => return None,
    })
}
