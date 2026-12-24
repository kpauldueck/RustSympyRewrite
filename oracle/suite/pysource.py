"""The Python that a test hands to SymPy: functions and classes by their
source, and the functions SymPy makes as it runs.

    PyFunc_(3, 'lambda i, j: i + a*j', {'a': Symbol('a')})
    PyFunc_(3, 'def f(x, n=2):\\n    return x**n', {}, (2, ))
    PyClass_(4, 'class my_func(Function):\\n    ...', {'Function': Function}, {})
    Closure_(5, 'sympy.polys.orderings', 'build_product_order.<locals>.<lambda>', 0,
             {'grlex': 'sympy.grlex'}, ())

The dict holds the values of the names that the source leaves open: what it
captured, and the globals of its module (builtins are left out). A
function that `lambdify` made has its docstring as sixth argument. A class has
two: what its header and body need when it is made, and what only its methods
look up. Reading one back compiles the source in a module of its own.

The source is that of SymPy's file, as `ast.unparse` writes it: no comments,
no docstrings, no decorators of the function or class itself.
"""

import ast
import builtins
import linecache
import symtable
import sys
import types

MODULE = "test_recording"  # (codec.is_test_module says yes to it)

# code object -> source of a function; class -> (source, names it was made with)
FUNCTIONS = {}
CLASSES = {}
_KEEP = []


def clean(node):
    """The source of a function, lambda or class node."""
    node = ast.parse(ast.unparse(node)).body[0]
    if isinstance(node, ast.Expr):
        return ast.unparse(node.value)
    node.decorator_list = []
    for n in ast.walk(node):
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and ast.get_docstring(n) is not None:
            n.body = n.body[1:] or [ast.Pass()]
    return ast.unparse(node)


def add_function(f, source):
    FUNCTIONS[f.__code__] = source
    _KEEP.append(f.__code__)


def add_class(c, source, names):
    early, late = open_names(source)
    CLASSES[c] = source, {k: names[k] for k in early | late if k in names}


def is_lambda(source):
    return source.startswith("lambda")


def _tables(source):
    if is_lambda(source):
        return symtable.symtable(source, MODULE, "eval")
    return symtable.symtable(source, MODULE, "exec")


_OPEN = {}


def open_names(source):
    """The names a source does not define itself: (those needed when it is
    run, those that its functions look up when they are called). The default
    values of a function are not among them."""
    if source in _OPEN:
        return _OPEN[source]

    def inner(t):
        out = set()
        for s in t.get_symbols():
            # (a free one belongs to a function of this source)
            if s.is_global():
                out.add(s.get_name())
        for c in t.get_children():
            out |= inner(c)
        return out

    top = _tables(source)
    if source.startswith("class"):
        early = {s.get_name() for s in top.get_symbols() if s.is_referenced()}
        late = set()
        for c in top.get_children():
            for s in c.get_symbols():
                if s.is_referenced() and (s.is_global() or s.is_free() or not s.is_assigned()):
                    early.add(s.get_name())
            for m in c.get_children():
                late |= inner(m)
    else:
        early, late = set(), inner(top)
        early.discard(".0")
    own = {"__class__", "_rec_", "__debug__"}
    out = early - own, late - own - early
    _OPEN[source] = out
    return out


def lambdified(f):
    """The source of a function that `lambdify` made, or None."""
    code = getattr(f, "__code__", None)
    if type(f) is not types.FunctionType or not code.co_filename.startswith("<lambdifygenerated-"):
        return None
    if code not in FUNCTIONS:
        add_function(f, "".join(linecache.cache[code.co_filename][2]))
    return FUNCTIONS[code]


def make_lambdified(source, doc):
    """Such a function again, and the globals to put its names in."""
    ns = {"__builtins__": builtins, "builtins": builtins}
    name = f"<lambdifygenerated-{len(linecache.cache)}r>"
    found = {}
    exec(compile(source, name, "exec"), ns, found)  # noqa: S102
    f = found["_lambdifygenerated"]
    linecache.cache[name] = len(source), None, source.splitlines(True), name
    f.__doc__ = doc
    add_function(f, source)
    return f, ns


def lookup(f, name, missing):
    """What `name` means in the function `f` now."""
    code = f.__code__
    if name in code.co_freevars:
        try:
            return f.__closure__[code.co_freevars.index(name)].cell_contents
        except ValueError:  # not set yet
            return missing
    return f.__globals__.get(name, missing)


def _plain(v, name):
    return getattr(builtins, name, v) is v and hasattr(builtins, name)


def captured(f, source):
    """{name: value} for the open names of a function."""
    out, missing = {}, object()
    for name in sorted(open_names(source)[1]):
        v = lookup(f, name, missing)
        # (`lambdify` always puts the module `builtins` there)
        if v is not missing and v is not builtins and not _plain(v, name):
            out[name] = v
    return out


def class_names(c):
    """The two dicts of a class: what it was made with, what it looks up."""
    source, made = CLASSES[c]
    early, late = open_names(source)
    methods = []
    for x in vars(c).values():
        x = getattr(x, "__func__", x)
        x = getattr(x, "fget", x) if isinstance(x, property) else x
        x = getattr(x, "__wrapped__", x)
        if isinstance(x, types.FunctionType):
            methods.append(x)
    module = sys.modules.get(c.__module__)
    missing = object()

    def later(name):
        for m in methods:
            if name in m.__code__.co_freevars:
                return lookup(m, name, missing)
        if module is not None and name in vars(module):
            return vars(module)[name]
        for m in methods:
            if name in m.__globals__:
                return m.__globals__[name]
        return made.get(name, missing)

    first = {k: made[k] for k in sorted(early) if k in made and not _plain(made[k], k)}
    second = {}
    for k in sorted(late):
        v = later(k)
        if v is not missing and v is not c and not _plain(v, k):
            second[k] = v
    return first, second


# ---------------------------------------------------------------------------
# reading back


def _module():
    return {"__builtins__": builtins, "__name__": MODULE}


def make_function(source, defaults, kwdefaults):
    """The function, and the globals to put its names in."""
    ns = _module()
    if is_lambda(source):
        # (the default values are given: any expression will do here)
        f = eval(compile(_no_defaults(source, "eval"), MODULE, "eval"), ns)  # noqa: S307
    else:
        tree = _no_defaults(source, "exec")
        exec(compile(tree, MODULE, "exec"), ns)  # noqa: S102
        f = ns[tree.body[0].name]
    f.__defaults__ = tuple(defaults) if defaults else None
    f.__kwdefaults__ = dict(kwdefaults) if kwdefaults else None
    add_function(f, source)
    return f, ns


def _no_defaults(source, mode):
    tree = ast.parse(source, MODULE, mode)
    node = tree.body if mode == "eval" else tree.body[0]
    none = lambda n: ast.copy_location(ast.Constant(None), n)  # noqa: E731
    node.args.defaults = [none(n) for n in node.args.defaults]
    node.args.kw_defaults = [n and none(n) for n in node.args.kw_defaults]
    if mode == "exec":
        node.returns = None
        for a in (*node.args.args, *node.args.kwonlyargs, *node.args.posonlyargs):
            a.annotation = None
    return tree


def make_class(source, early):
    ns = _module()
    ns.update(early)
    tree = ast.parse(source, MODULE, "exec")
    exec(compile(tree, MODULE, "exec"), ns)  # noqa: S102
    c = ns[tree.body[0].name]
    add_class(c, source, early)
    return c, ns


# ---------------------------------------------------------------------------
# functions made inside SymPy

_CODES = {}


def _codes(module):
    """Every code object of a module's source, by qualified name."""
    if module not in _CODES:
        out = {}

        def walk(code):
            for c in code.co_consts:
                if isinstance(c, types.CodeType):
                    out.setdefault(c.co_qualname, []).append(c)
                    walk(c)

        mod = sys.modules[module]
        walk(mod.__spec__.loader.get_code(module))
        _CODES[module] = out
    return _CODES[module]


def inner_place(f):
    """(module, qualname, number among those of this name) of a function
    that SymPy's own source makes, or None."""
    module = f.__globals__.get("__name__") or ""
    if not module.startswith("sympy.") or module not in sys.modules \
            or vars(sys.modules[module]) is not f.__globals__:
        return None
    try:
        found = _codes(module).get(f.__code__.co_qualname, [])
    except Exception:  # noqa: BLE001
        return None
    for i, c in enumerate(found):
        if c == f.__code__:
            return module, f.__code__.co_qualname, i
    return None


def make_inner(module, qualname, i, cells, defaults, kwdefaults):
    __import__(module)
    code = _codes(module)[qualname][i]
    f = types.FunctionType(code, vars(sys.modules[module]), None,
                           tuple(defaults) or None, cells)
    f.__kwdefaults__ = dict(kwdefaults) if kwdefaults else None
    return f
