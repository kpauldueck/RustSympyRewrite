//! What `import` finds: the modules of SymPy and some of Python's own, with
//! the names in them (`oracle/gen_tables_modules.py` says how they are written).

use rsympy_num::HashMap;
use rsympy_num::InOrder;
use std::cell::RefCell;
use std::sync::OnceLock;

use crate::error::{ErrorKind, catch, not_ported, raise};
use crate::generated::ClassId as C;
use crate::testing;

use super::core::{mpctx, stdlib};
use super::generated_modules::MODULES;
use super::namespace::NsKind;
use super::pyobj::Obj;
use super::{dispatch, instance, namespace, numpy, objects};

#[derive(Default)]
struct Module {
    /// `__all__`
    all: Option<Vec<&'static str>>,
    /// The rest of the entry by its name.
    names: crate::expr::NameMap<&'static str, &'static str>,
}

/// The place of a module in [`MODULES`].
fn place(path: &str) -> Option<usize> {
    MODULES.binary_search_by(|(p, ..)| (*p).cmp(path)).ok()
}

/// `dir(module)`, but for the names that every module has, of the modules
/// that SymPy asks for it.
pub(super) fn dir(module: &Obj) -> Option<Vec<String>> {
    let path = super::objects::module_name(module)?;
    if &*path != "sympy.plotting.intervalmath.lib_interval" {
        return None;
    }
    let mut names: Vec<String> = known(&path)?.names.keys().map(|n| n.to_string()).collect();
    names.in_order();
    Some(names)
}

fn known(path: &str) -> Option<&'static Module> {
    /// Those that were asked for: the lines of a module are read only then.
    static READ: [OnceLock<Module>; MODULES.len()] = [const { OnceLock::new() }; MODULES.len()];
    let at = place(path)?;
    Some(READ[at].get_or_init(|| {
        let (_, from, to) = MODULES[at];
        let mut module = Module::default();
        for line in include_str!("generated_modules.txt")[from..to].lines() {
            if let Some(all) = line.strip_prefix("* ") {
                module.all = Some(all.split(' ').collect());
                continue;
            }
            let mut add = |entry: &'static str| {
                let end = entry.find(['.', '=', '$', '@', '%', '?', ':', '~']);
                let (name, rest) = entry.split_at(end.unwrap_or(entry.len()));
                module.names.insert(name, rest);
            };
            // (a constant has a line of its own)
            match line.find([':', '~', ' ']) {
                Some(i) if !line[i..].starts_with(' ') => add(line),
                _ => line.split(' ').filter(|e| !e.is_empty()).for_each(add),
            }
        }
        module
    }))
}

thread_local! {
    /// The constants that were asked for.
    static CONSTANTS: RefCell<HashMap<String, Obj>> = RefCell::default();
}

pub(super) fn reset() {
    IMPORTED.take();
    let old = CONSTANTS.take();
    drop(old);
    stdlib::reset();
}

/// `C.__module__` of the class at this path, which may be in another class.
pub(super) fn of_class(path: &str) -> &str {
    let mut module = path;
    while let Some((before, _)) = module.rsplit_once('.') {
        module = before;
        if !path.starts_with("sympy.") || is_module(module) {
            break;
        }
    }
    module
}

fn is_module(path: &str) -> bool {
    numpy::is_module(path) || place(path).is_some()
}

/// `sympy.name` for a function or class that `from sympy import *` gives too,
/// without reading the lines of `sympy`, which are long.
fn function_of_sympy(name: &str) -> Option<Obj> {
    let e = namespace::default_global(name)?;
    matches!(e.kind, NsKind::Type | NsKind::Callable).then(|| Obj::from_entry(e))
}

/// `module.name`; `None` where the module has no such name.
pub(super) fn member(module: &str, name: &str) -> Option<Obj> {
    if numpy::is_module(module) {
        return numpy::member(module, name);
    }
    if module == "sympy.physics.quantum.matrixutils"
        && let Some(c) = numpy::quantum_class(name)
    {
        return Some(c);
    }
    if module == "pytest" {
        let own = super::pyrun::library::python_object(&format!("pytest.{name}"));
        return own.or_else(|| member("sympy.testing.pytest", name));
    }
    if module == "sympy"
        && let Some(o) = function_of_sympy(name)
    {
        return Some(o);
    }
    let path = format!("{module}.{name}");
    if path == "sympy.__version__" {
        return Some(Obj::str("1.14.0"));
    }
    if path == "sympy.printing.latex.greek_letters_set" {
        let letters = crate::generated_printing::GREEK_LETTERS;
        let letters = letters.iter().map(|s| Obj::str(s)).collect();
        return Some(Obj::frozenset(letters));
    }
    if module == "sympy.plotting.backends.base_backend" && name == "_show" {
        return Some(Obj::Bool(crate::plotting::shows()));
    }
    // (`import_module("numpy")` without NumPy)
    if module == "sympy.physics.quantum.matrixutils" && matches!(name, "np" | "scipy" | "sparse") {
        return Some(Obj::None);
    }
    // (the context whose methods the functions of mpmath are)
    if path == "mpmath.mp" {
        return Some(mpctx::context());
    }
    // (what `rewriter(condition, rewrite)` made)
    if module == "sympy.integrals.manualintegrate"
        && matches!(
            name,
            "partial_fractions_rule"
                | "cancel_rule"
                | "distribute_expand_rule"
                | "trig_expand_rule"
        )
    {
        return Some(dispatch::object(&path, false));
    }
    // (what our own versions of these modules call)
    let own: &[&str] = match module {
        "re" => &["_flag", "_names", "_spans", "_expand"],
        "random" => &["_new", "_own"],
        _ => &[],
    };
    if own.contains(&name) {
        return Some(dispatch::object(&path, false));
    }
    let Some(entry) = known(module)?.names.get(name) else {
        return is_module(&path).then(|| objects::module(&path));
    };
    let (kind, rest) = entry.split_at(usize::from(!entry.is_empty()));
    let at = |rest: &'static str| rest.strip_prefix('=').map_or(path.clone(), str::to_string);
    Some(match kind {
        "" | "=" => match at(entry).as_str() {
            "sympy.core.NumberKind" => kind_of(crate::kind::Kind::Number),
            "sympy.core.UndefinedKind" => kind_of(crate::kind::Kind::Undefined),
            "sympy.core.BooleanKind" => kind_of(crate::kind::Kind::Boolean),
            "sympy.physics.quantum.kind.KetKind" => crate::kind::Kind::Ket.to_obj(),
            "sympy.physics.quantum.kind.BraKind" => crate::kind::Kind::Bra.to_obj(),
            "sympy.physics.quantum.kind.OperatorKind" => crate::kind::Kind::Operator.to_obj(),
            CARTAN_TYPE => constant(
                CARTAN_TYPE.to_string(),
                ":",
                "sympy.liealgebras.cartan_type.CartanType_generator()",
            ),
            path => (path.starts_with("sympy."))
                .then(|| super::pyrun::library::python_object(path))
                .flatten()
                .unwrap_or_else(|| dispatch::object(path, false)),
        },
        "?" => match own_text(&path) {
            Some(text) => constant(path, ":", text),
            None if path == "sympy.tensor.tensor.TensorType" => dispatch::object(&path, true),
            None if path.starts_with("sympy.strategies.") && name == "basic_fns" => {
                super::strategies::basic_fns()
            }
            None => super::pyrun::library::python_object(&path)
                .unwrap_or_else(|| not_ported(format!("{module}.{name}"))),
        },
        "." => {
            let path = at(rest);
            let name = path.strip_prefix("sympy.testing.pytest.");
            let class = name
                .and_then(super::pyrun::glue::pytest_class)
                .or_else(|| super::pyrun::library::python_object(&path));
            match class {
                Some(c) => c,
                None => dispatch::object(&path, true),
            }
        }
        "$" => {
            let name = if rest.is_empty() { name } else { rest };
            namespace::default_global_obj(name).expect("a name of sympy")
        }
        "@" => objects::module(rest),
        "%" => {
            let (module, name) = rest.rsplit_once('.').expect("a place");
            member(module, name).expect("a constant")
        }
        _ => return Some(constant(path, kind, rest)),
    })
}

/// Python code for a constant that the table has not.
fn own_text(path: &str) -> Option<&'static str> {
    Some(match path {
        "sympy.codegen.rewriting.optims_numpy" => {
            "sympy.codegen.rewriting.optims_c99 + (sympy.codegen.rewriting.logaddexp_opt, \
             sympy.codegen.rewriting.logaddexp2_opt) + sympy.codegen.rewriting.sinc_opts"
        }
        "sympy.codegen.rewriting.optims_scipy" => {
            "(sympy.codegen.rewriting.cosm1_opt, sympy.codegen.rewriting.powm1_opt)"
        }
        "sympy.strategies.util.expr_fns" => {
            "sympy.strategies.util.assoc(sympy.strategies.util.basic_fns, 'new', \
             lambda op, *args: op(*args))"
        }
        "sympy.core.assumptions._assume_rules" => {
            "sympy.core.assumptions._load_pre_generated_assumption_rules()"
        }
        _ => return None,
    })
}

const PERMUTATION: &str = "sympy.combinatorics.permutations.Permutation";
const CARTAN_TYPE: &str = "sympy.liealgebras.CartanType";

/// The constant at this path, if it was made.
fn made(path: &str) -> Option<Obj> {
    CONSTANTS.with(|c| c.borrow().get(path).cloned())
}

/// The function that `sympy.core.sympify.converter` has for the first of
/// these classes that it knows.
pub(super) fn converter_for(classes: &[Obj]) -> Option<Obj> {
    let Some(Obj::Dict(known)) = made("sympy.core.sympify.converter") else {
        return None;
    };
    let known = known.borrow();
    classes.iter().find_map(|c| {
        let mut entries = known.iter();
        let entry = entries.find(|(k, _)| super::pyrun::same_class(k, c));
        entry.map(|(_, v)| v.clone())
    })
}

/// The constant at this path, which is made once.
fn constant(path: String, kind: &str, text: &str) -> Obj {
    if path.ends_with(".global_assumptions") {
        return objects::global_context();
    }
    if let Some(o) = made(&path) {
        return o;
    }
    let made = catch(|| match (kind, text) {
        (":", _) => {
            let mut code = super::pyrun::Session::default();
            code.import_all();
            code.bind("Permutation", dispatch::object(PERMUTATION, true));
            for root in ["sympy", "math", "cmath", "operator", "itertools", "mpmath"] {
                code.bind(root, objects::module(root));
            }
            match code.run(text) {
                Ok((Some(v), _)) => v,
                Ok((None, _)) => Obj::None,
                Err(e) => crate::error::reraise(e),
            }
        }
        _ => {
            // (the text numbers its objects from 1)
            instance::forget();
            let o = testing::parse_object(text);
            instance::forget();
            o
        }
    });
    let o = made.unwrap_or_else(|e| match e.kind {
        crate::error::ErrorKind::NotPortedYet => crate::error::reraise(e),
        _ => not_ported(format!("the constant {path}: {e}")),
    });
    // (its text has no `latex_repr`)
    let o = match o {
        Obj::Expr(e) if e.is_cls(C::Prefix) => {
            Obj::Expr(crate::physics::units::state::known_prefix(&e).unwrap_or(e))
        }
        o => o,
    };
    CONSTANTS.with(|c| c.borrow_mut().insert(path, o.clone()));
    o
}

fn kind_of(kind: crate::kind::Kind) -> Obj {
    Obj::Kind(std::rc::Rc::new(kind))
}

/// The modules that warn as they are imported: the message, the version and
/// the page.
static DEPRECATED: [(&str, &str, &str, &str); 7] = [
    (
        "sympy.core.compatibility",
        "The sympy.core.compatibility submodule is deprecated.\n\nThis module was only ever intended for internal use. Some of the functions\nthat were in this module are available from the top-level SymPy namespace,\ni.e.,\n\n    from sympy import ordered, default_sort_key\n\nThe remaining were only intended for internal SymPy use and should not be used\nby user code.",
        "1.10",
        "deprecated-sympy-core-compatibility",
    ),
    (
        "sympy.core.trace",
        "sympy.core.trace is deprecated. Use sympy.physics.quantum.trace\ninstead.",
        "1.10",
        "sympy-core-trace-deprecated",
    ),
    (
        "sympy.testing.randtest",
        "The sympy.testing.randtest submodule is deprecated. Use sympy.core.random instead.",
        "1.10",
        "deprecated-sympy-testing-randtest",
    ),
    (
        "sympy.utilities.pytest",
        "The sympy.utilities.pytest submodule is deprecated. Use sympy.testing.pytest instead.",
        "1.6",
        "deprecated-sympy-utilities-submodules",
    ),
    (
        "sympy.utilities.randtest",
        "The sympy.utilities.randtest submodule is deprecated. Use sympy.core.random instead.",
        "1.6",
        "deprecated-sympy-utilities-submodules",
    ),
    (
        "sympy.utilities.runtests",
        "The sympy.utilities.runtests submodule is deprecated. Use sympy.testing.runtests instead.",
        "1.6",
        "deprecated-sympy-utilities-submodules",
    ),
    (
        "sympy.utilities.tmpfiles",
        "The sympy.utilities.tmpfiles submodule is deprecated. Use sympy.testing.tmpfiles instead.",
        "1.6",
        "deprecated-sympy-utilities-submodules",
    ),
];

thread_local! {
    /// Those of [`DEPRECATED`] that were imported before.
    static IMPORTED: RefCell<Vec<&'static str>> = const { RefCell::new(Vec::new()) };
}

/// The warning of a module that is imported for the first time.
fn warn_import(path: &str) {
    let Some((path, message, version, page)) = DEPRECATED.iter().find(|d| d.0 == path) else {
        return;
    };
    if IMPORTED.with_borrow(|i| i.contains(path)) {
        return;
    }
    IMPORTED.with_borrow_mut(|i| i.push(path));
    let warn = dispatch::object(
        "sympy.utilities.exceptions.sympy_deprecation_warning",
        false,
    );
    let kw = [
        ("deprecated_since_version", *version),
        ("active_deprecations_target", *page),
    ];
    let kw = kw.map(|(k, v)| (k.to_string(), Obj::str(v))).to_vec();
    dispatch::call(&warn, vec![Obj::str(message)], kw);
}

/// `import path`: the module.
pub(super) fn module(path: &str) -> Obj {
    if path == "pytest" {
        return objects::module("pytest");
    }
    // (they are made for antlr4, which is not there)
    if path.starts_with("sympy.parsing.") && path.contains("._antlr.") {
        raise(ErrorKind::ModuleNotFoundError, "No module named 'antlr4'");
    }
    if !is_module(path) {
        // (which importing it would run)
        if path == "sympy.utilities.runtests" {
            warn_import(path);
            return objects::module(path);
        }
        if let Some(m) = stdlib::module(path) {
            return m;
        }
        let package = path.split('.').next().expect("a name");
        if path.starts_with("sympy.")
            || super::pyrun::glue::OTHERS.contains(&package)
            || matches!(package, "pymc" | "pymc3")
        {
            raise(
                ErrorKind::ModuleNotFoundError,
                format!("No module named '{path}'"),
            );
        }
        not_ported(format!("importing {path}"));
    }
    warn_import(path);
    objects::module(path)
}

/// `from module import name`.
pub fn import_from(module: &str, name: &str) -> Obj {
    if !is_module(module) && module != "pytest" {
        return dispatch::attribute(&self::module(module), name);
    }
    warn_import(module);
    member(module, name).unwrap_or_else(|| {
        raise(
            ErrorKind::ImportError,
            format!("cannot import name '{name}' from '{module}'"),
        )
    })
}

/// The class or function at this path, as an import gives it.
pub fn object_at(path: &str, is_class: bool) -> Obj {
    if let Some(name) = path.strip_prefix("operator.") {
        return import_from("operator", name);
    }
    (path.starts_with("sympy."))
        .then(|| super::pyrun::library::python_object(path))
        .flatten()
        .unwrap_or_else(|| dispatch::object(path, is_class))
}

/// The names that `from module import *` gives.
pub(super) fn star(module: &str) -> Vec<&'static str> {
    if numpy::is_module(module) {
        not_ported(format!("from {module} import *"));
    }
    let Some(m) = known(module) else {
        self::module(module);
        unreachable!("no such module");
    };
    warn_import(module);
    match &m.all {
        Some(all) => all.clone(),
        None => {
            let mut names: Vec<_> = m.names.keys().copied().collect();
            names.retain(|n| !n.starts_with('_'));
            names.sort_unstable();
            names
        }
    }
}

/// `m.name` for a module object.
pub(super) fn attribute(module: &str, name: &str) -> Obj {
    // (what the table leaves out is there in SymPy)
    member(module, name).unwrap_or_else(|| {
        if super::numpy::on() && super::numpy::lacks(module, name) {
            let word = match module {
                "scipy" | "scipy.sparse" => "Module",
                _ => "module",
            };
            raise(
                ErrorKind::AttributeError,
                format!("{word} '{module}' has no attribute '{name}'"),
            );
        }
        not_ported(format!("{module}.{name}"))
    })
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn finds_each_module() {
        let text = include_str!("generated_modules.txt");
        let heads = text.lines().filter(|l| l.starts_with('[')).count();
        assert_eq!(heads, MODULES.len());
        for (at, (path, from, _)) in MODULES.iter().enumerate() {
            assert!(text[..*from].ends_with(&format!("\n[{path}]\n")), "{path}");
            assert_eq!(place(path), Some(at));
        }
        assert_eq!(place("sympy.no_such_module"), None);
    }

    /// The short way to a function of `sympy` gives what the table has.
    pub(crate) fn functions_of_sympy_are_those_of_the_table() {
        let names = &known("sympy").expect("sympy").names;
        let mut short = 0;
        for e in super::super::generated_namespace::DEFAULT_GLOBALS {
            if function_of_sympy(e.name).is_none() {
                continue;
            }
            short += 1;
            let entry = names
                .get(e.name)
                .unwrap_or_else(|| panic!("{} is not there", e.name));
            let target = match entry.split_at(usize::from(!entry.is_empty())) {
                ("$", "") => e.target.to_string(),
                ("$", other) => namespace::default_global(other)
                    .expect(other)
                    .target
                    .to_string(),
                ("" | "=" | ".", _) => match entry.trim_start_matches(['.', '=']) {
                    "" => format!("sympy.{}", e.name),
                    path => path.to_string(),
                },
                _ => panic!("{} is {entry}", e.name),
            };
            assert_eq!(target, e.target, "{}", e.name);
        }
        assert!(short > 500, "{short}");
    }
}
