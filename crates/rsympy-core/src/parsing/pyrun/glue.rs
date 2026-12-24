//! Functions and classes of SymPy that only pass Python functions around.
//! They are run from their source, without what a call can't show.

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

const MULTIDIMENSIONAL: &str = "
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

const DECORATORS: &str = "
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
    for attrname, obj in list(cls.__dict__.items()):
        if hasattr(obj, 'make_wrapped'):
            setattr(cls, attrname, obj.make_wrapped(cls))
    return cls
";

fn call(path: &str, args: &mut Args) -> Option<Obj> {
    let (module, name) = path.rsplit_once('.')?;
    let source = match (module, name) {
        ("sympy.core.containers", "tuple_wrapper") => CONTAINERS,
        ("sympy.core.decorators", "sympify_return" | "sympify_method_args") => DECORATORS,
        _ => return None,
    };
    let made = defined(source, name);
    let (pos, kw) = (std::mem::take(&mut args.pos), std::mem::take(&mut args.kw));
    Some(dispatch::call(&made, pos, kw))
}

/// What `source` defines as `name`.
fn defined(source: &str, name: &str) -> Obj {
    let module = Scope::module(vec![]);
    module.star.set(true);
    let body = crate::parsing::parser::parse_module(source);
    let body = body.borrow().children("body");
    match Code(module.clone()).block(&body) {
        Flow::Next => {}
        _ => unreachable!("definitions only"),
    }
    module.lookup(name)
}
