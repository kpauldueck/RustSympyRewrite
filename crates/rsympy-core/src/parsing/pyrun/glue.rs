//! Functions and classes of SymPy that only pass Python functions around.
//! They are run from their source, without what a call can't show.

use std::borrow::Cow;
use std::cell::RefCell;
use std::rc::Rc;

use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;

use super::{Code, Flow, Scope};

pub(crate) static TUPLES: ObjectArea = ObjectArea {
    prefix: "sympy.core.containers.tuple_wrapper",
    function: call,
    ..ObjectArea::NONE
};

pub(crate) static VECTORIZE: ObjectArea = ObjectArea {
    prefix: "sympy.core.multidimensional.vectorize",
    method: vectorize,
    ..ObjectArea::NONE
};

pub(crate) static METHODS: ObjectArea = ObjectArea {
    prefix: "sympy.core.decorators.sympify_",
    function: call,
    ..ObjectArea::NONE
};

pub(crate) static PYTEST: ObjectArea = ObjectArea {
    prefix: "sympy.testing.pytest.",
    function: call,
    ..ObjectArea::NONE
};

/// Packages that are not installed: rsympy can't run any of them.
pub(crate) const OTHERS: &[&str] = &[
    "Cython",
    "IPython",
    "aesara",
    "antlr4",
    "autowrap",
    "clang",
    "cloudpickle",
    "cupy",
    "cython",
    "flint",
    "gmpy",
    "gmpy2",
    "jax",
    "latex2sympy2",
    "lfortran",
    "llvmlite",
    "lxml",
    "matchpy",
    "matplotlib",
    "mpl_toolkits",
    "notebook",
    "numba",
    "numexpr",
    "numpy",
    "pycosat",
    "pyglet",
    "pymc",
    "pysat",
    "sage",
    "scipy",
    "setuptools",
    "symengine",
    "tensorflow",
    "theano",
    "torch",
    "wurlitzer",
    "z3",
];

pub(crate) static IMPORTTOOLS: ObjectArea = ObjectArea {
    prefix: "sympy.external.importtools.",
    function: |path, args| {
        let module = match (path, args.pos.first()) {
            ("sympy.external.importtools.import_module", Some(Obj::Str(m))) => m.clone(),
            _ => return None,
        };
        // (what of it is there: `core/stdlib.rs`)
        if matches!(&*module, "hypothesis" | "lark") {
            args.pos.clear();
            args.kw.clear();
            return crate::parsing::core::stdlib::module(&module);
        }
        let known = OTHERS.contains(&module.split('.').next()?);
        if let Some(there) = crate::parsing::numpy::import_module(&module) {
            args.pos.clear();
            args.kw.clear();
            return Some(there);
        }
        known.then(|| {
            args.pos.clear();
            args.kw.clear();
            Obj::None
        })
    },
    ..ObjectArea::NONE
};

/// The class `sympy.testing.pytest.name`, which `raises` and the others use.
pub(crate) fn pytest_class(name: &str) -> Option<Obj> {
    let there = PYTEST_SOURCE.contains(&format!("class {name}"));
    there.then(|| defined_in("sympy.testing.pytest", PYTEST_SOURCE, name))
}

/// (`slow` and the others only mark a test)
static PYTEST_SOURCE: &str = "
from sympy.testing.pytest import Failed

class ExceptionInfo:
    def __init__(self, value):
        self.value = value

    def __repr__(self):
        return '<ExceptionInfo {!r}>'.format(self.value)

class Skipped(Exception):
    pass

class RaisesContext:
    def __init__(self, expectedException):
        self.expectedException = expectedException

    def __enter__(self):
        return None

    def __exit__(self, exc_type, exc_value, traceback):
        if exc_type is None:
            raise Failed('DID NOT RAISE')
        return issubclass(exc_type, self.expectedException)

def raises(expectedException, code=None):
    if code is None:
        return RaisesContext(expectedException)
    elif callable(code):
        try:
            code()
        except expectedException as e:
            return ExceptionInfo(e)
        raise Failed('DID NOT RAISE')
    elif isinstance(code, str):
        raise TypeError('raises(xxx, \"code\") has been phased out')
    else:
        raise TypeError('raises() expects a callable for the 2nd argument.')

def skip(str):
    raise Skipped(str)

def SKIP(reason):
    def wrapper(func):
        def func_wrapper():
            raise Skipped(reason)
        return func_wrapper
    return wrapper

class XFail(Exception):
    pass

class XPass(Exception):
    pass

def XFAIL(func):
    def wrapper():
        try:
            func()
        except Exception as e:
            message = str(e)
            if message != 'Timeout':
                raise XFail(func.__name__)
            else:
                raise Skipped('Timeout')
        raise XPass(func.__name__)
    return wrapper

def tooslow(func):
    def func_wrapper():
        skip('Too slow')
    return func_wrapper

def slow(func):
    def func_wrapper():
        func()
    return func_wrapper

def nocache_fail(func):
    return func

def _both_exp_pow(func):
    from sympy.core.parameters import _exp_is_pow
    def func_wrap():
        with _exp_is_pow(True):
            func()
        with _exp_is_pow(False):
            func()
    return func_wrap
";

fn vectorize(_: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let pos = std::mem::take(&mut args.pos);
    match name {
        "__init__" => {
            args.no_more_keywords();
            if !(pos.iter()).all(|a| matches!(a, Obj::Int(_) | Obj::Bool(_) | Obj::Str(_))) {
                type_error("a is of invalid type");
            }
            obj.set("mdargs", Obj::tuple(pos));
            Some(Obj::None)
        }
        "__call__" => {
            let mdargs = dispatch::iterate(&obj.get("mdargs"));
            let made = dispatch::call(&defined(MULTIDIMENSIONAL, "vectorize"), mdargs, vec![]);
            Some(dispatch::call(&made, pos, std::mem::take(&mut args.kw)))
        }
        _ => None,
    }
}

const CONTAINERS: &str = "
def tuple_wrapper(method):
    def wrap_tuples(*args, **kw_args):
        newargs = []
        for arg in args:
            if isinstance(arg, tuple):
                newargs.append(Tuple(*arg))
            else:
                newargs.append(arg)
        return method(*newargs, **kw_args)
    return wrap_tuples
";

static MULTIDIMENSIONAL: &str = "
def apply_on_element(f, args, kwargs, n):
    if isinstance(n, int):
        structure = args[n]
        is_arg = True
    elif isinstance(n, str):
        structure = kwargs[n]
        is_arg = False

    def f_reduced(x):
        if hasattr(x, '__iter__'):
            return list(map(f_reduced, x))
        else:
            if is_arg:
                args[n] = x
            else:
                kwargs[n] = x
            return f(*args, **kwargs)
    return list(map(f_reduced, structure))

def structure_copy(structure):
    if hasattr(structure, 'copy'):
        return structure.copy()
    return list(structure)

class vectorize:
    def __init__(self, *mdargs):
        for a in mdargs:
            if not isinstance(a, (int, str)):
                raise TypeError('a is of invalid type')
        self.mdargs = mdargs

    def __call__(self, f):
        def wrapper(*args, **kwargs):
            if self.mdargs:
                mdargs = self.mdargs
            else:
                mdargs = range(len(args)) + kwargs.keys()
            arglength = len(args)
            for n in mdargs:
                if isinstance(n, int):
                    if n >= arglength:
                        continue
                    entry = args[n]
                    is_arg = True
                elif isinstance(n, str):
                    try:
                        entry = kwargs[n]
                    except KeyError:
                        continue
                    is_arg = False
                if hasattr(entry, '__iter__'):
                    if is_arg:
                        args = list(args)
                        args[n] = structure_copy(entry)
                    else:
                        kwargs[n] = structure_copy(entry)
                    return apply_on_element(wrapper, args, kwargs, n)
            return f(*args, **kwargs)
        return wrapper
";

static DECORATORS: &str = "
class _SympifyWrapper:
    def __init__(self, func, args):
        self.func = func
        self.args = args

    def make_wrapped(self, cls):
        func = self.func
        parameters, retval = self.args
        [(parameter, expectedcls)] = parameters
        if expectedcls == cls.__name__:
            expectedcls = cls
        def _func(self, other):
            if not hasattr(other, '_op_priority'):
                try:
                    other = sympify(other, strict=True)
                except SympifyError:
                    return retval
            if not isinstance(other, expectedcls):
                return retval
            return func(self, other)
        return _func

def sympify_return(*args):
    def wrapper(func):
        return _SympifyWrapper(func, args)
    return wrapper

def sympify_method_args(cls):
    if isinstance(cls, type):
        own = getattr(cls, '(own attributes)')
    else:
        own = cls.__dict__.items()
    for attrname, obj in own:
        if hasattr(obj, 'make_wrapped'):
            setattr(cls, attrname, obj.make_wrapped(cls))
    return cls
";

fn call(path: &str, args: &mut Args) -> Option<Obj> {
    let (module, name) = path.rsplit_once('.')?;
    let source = match (module, name) {
        ("sympy.core.containers", "tuple_wrapper") => CONTAINERS,
        ("sympy.core.decorators", "sympify_return" | "sympify_method_args") => DECORATORS,
        (
            "sympy.testing.pytest",
            "Failed" | "Skipped" | "SKIP" | "XFAIL" | "XFail" | "XPass" | "raises" | "skip"
            | "slow" | "tooslow" | "nocache_fail" | "_both_exp_pow",
        ) => PYTEST_SOURCE,
        _ => return None,
    };
    let made = defined_in(module, source, name);
    let (pos, kw) = (std::mem::take(&mut args.pos), std::mem::take(&mut args.kw));
    Some(dispatch::call(&made, pos, kw))
}

/// What `name` is after this source has run.
pub(super) fn defined(source: &'static str, name: &str) -> Obj {
    defined_in("", source, name)
}

thread_local! {
    /// The definitions that ran, by the place of their source.
    static DEFINED: RefCell<Vec<(usize, Rc<Scope>)>> = RefCell::default();
}

/// Forgets what the sources define: it can depend on which packages are there.
pub(in crate::parsing) fn forget() {
    DEFINED.with(|d| d.borrow_mut().clear());
}

pub(in crate::parsing) fn defined_in(module: &str, source: &'static str, name: &str) -> Obj {
    let at = source.as_ptr() as usize;
    let known = DEFINED.with(|d| {
        let d = d.borrow();
        d.iter().find(|(a, _)| *a == at).map(|(_, s)| s.clone())
    });
    if let Some(scope) = known {
        return scope.lookup(name);
    }
    let scope = Scope::module(vec![("__name__".to_string(), Obj::str(module))]);
    scope.star.set(true);
    scope.library.set(true);
    let (now, later) = parts(source);
    scope.define_later(later);
    run_definitions(&scope, &now);
    DEFINED.with(|d| d.borrow_mut().push((at, scope.clone())));
    scope.lookup(name)
}

pub(super) fn run_definitions(scope: &Rc<Scope>, source: &str) {
    let body = crate::parsing::parser::parse_module(source);
    let body = body.borrow().children("body");
    match Code(scope.clone()).block(&body).settled() {
        Flow::Next => {}
        _ => unreachable!("definitions only"),
    }
}

/// The statements of a module to run at once, and the functions and classes
/// that can wait until somebody asks for their name: those without a decorator
/// (which may note them somewhere) whose name is defined once. Most programs
/// need a few of SciPy's hundreds, and reading the others is most of the time
/// of a first call.
fn parts(source: &'static str) -> (Cow<'static, str>, Vec<(&'static str, &'static str)>) {
    // (a statement goes up to the next line that starts at the margin, other
    // than one that closes its brackets)
    let mut starts = vec![];
    let mut at = 0;
    for line in source.split_inclusive('\n') {
        if !line.starts_with([' ', '\n', '#', ')', ']', '}']) {
            starts.push(at);
        }
        at += line.len();
    }
    starts.push(source.len());
    let name = |i: usize| {
        let text = &source[starts[i]..starts[i + 1]];
        let rest = (text.strip_prefix("def ")).or_else(|| text.strip_prefix("class "))?;
        let decorated = i > 0 && source[starts[i - 1]..].starts_with('@');
        let end = rest.find(|c: char| !c.is_alphanumeric() && c != '_')?;
        (!decorated).then_some((&rest[..end], text))
    };
    let all: Vec<_> = (0..starts.len() - 1).map(name).collect();
    let mut number = rsympy_num::HashMap::<&str, usize>::default();
    for (name, _) in all.iter().flatten() {
        *number.entry(name).or_default() += 1;
    }
    let (mut now, mut later) = (source[..starts[0]].to_string(), vec![]);
    for (i, d) in all.into_iter().enumerate() {
        match d {
            Some(d) if number[d.0] == 1 => later.push(d),
            _ => now.push_str(&source[starts[i]..starts[i + 1]]),
        }
    }
    (now.into(), later)
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// A module of the library in parts has the statements of the whole, and no name of a
    /// function or class that waits is set in another way.
    pub(crate) fn parts_make_the_whole() {
        let source = |of: &'static str| {
            let body = |text: &str| {
                let n = crate::parsing::parser::parse_module(text);
                n.borrow().children("body")
            };
            let (now, later) = parts(of);
            let now = body(&now);
            for n in &now {
                let text = format!("{n:?}");
                for (name, _) in &later {
                    assert!(
                        !text.contains(&format!(
                            "Str({name:?}), Node(RefCell {{ value: Node {{ kind: Store"
                        )),
                        "{name}"
                    );
                }
            }
            let mut all: Vec<String> = now.iter().map(|n| format!("{n:?}")).collect();
            for (name, text) in later {
                let one = body(text);
                assert_eq!(one.len(), 1, "{name}");
                all.push(format!("{:?}", one[0]));
            }
            let mut whole: Vec<String> = body(of).iter().map(|n| format!("{n:?}")).collect();
            all.sort();
            whole.sort();
            assert!(all == whole, "{}", &of[..of.len().min(80)]);
        };
        for f in crate::parsing::parser::tests::files_of_python() {
            let text = std::fs::read_to_string(f).expect("a file");
            // (one file has the parts of many modules)
            for part in text.leak().split("\n#: ") {
                source(part);
            }
        }
    }
}
