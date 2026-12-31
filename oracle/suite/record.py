"""Records what SymPy's own tests ask SymPy, and what it answers.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python PYTHON oracle/suite/record.py \
        [-j N] [--limit SECONDS] [--force] [FILE_OR_DIRECTORY ...]

For every `test_*.py` in the installed SymPy it writes
`oracle/suite/events/<path>.jsonl.gz`: one line per different event of the
file, then one line per test function (see `Shard` below and docs/PORTING.md,
"SymPy's own tests"). Files already recorded are skipped, so a run can be
stopped and continued. Each file is then replayed on SymPy itself by
`verify.py`, which labels the events SymPy does not answer the same twice.

An event is one call, method call, operator, comparison, attribute or
subscript that the test's own code (or a helper in a test file) makes on
SymPy: a function defined in SymPy, or an operation with a SymPy object in
it. What SymPy does inside is not recorded, and neither is plain Python glue
(`range(5)`, comparing two strings).
"""

import argparse
import ast
import enum
import gc
import gzip
import hashlib
import importlib
import inspect
import io
import itertools
import json
import os
import pathlib
import re
import resource
import signal
import subprocess
import sys
import tempfile
import time
import types
import warnings

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))

VERSION = 1
EVENTS = pathlib.Path(os.environ.get("RSYMPY_SUITE_EVENTS") or HERE / "events")
MEMORY = 6 << 30
EVENT_LIMIT = int(os.environ.get("RSYMPY_EVENT_LIMIT", 15))  # CPU seconds for one event on its own


# ---------------------------------------------------------------------------
# what cannot be replayed outside Python (docs/PLAN.md, "Where 'exactly'
# stops"): name prefixes, and the reason shown for them

UNPORTABLE = [
    ("sympy.utilities.autowrap.autowrap", "autowrap"),
    ("sympy.utilities.autowrap.binary_function", "autowrap"),
    ("sympy.utilities.autowrap.ufuncify", "autowrap"),
    ("sympy.utilities._compilation", "compiling generated code"),
    ("sympy.testing.", "SymPy's test runner"),
    ("sympy.interactive.", "the IPython integration"),
    ("sympy.plotting.experimental_lambdify.lambdify", "lambdify"),
    ("sympy.plotting.experimental_lambdify.vectorized_lambdify", "lambdify"),
    ("sympy.plotting.pygletplot", "a plotting backend"),
    ("sympy.plotting.backends", "a plotting backend"),
    ("sympy.plotting.plot", "a plotting backend"),
    ("sympy.physics.quantum.circuitplot", "a plotting backend"),
    ("sympy.printing.llvmjitcode", "llvmlite"),
    ("sympy.printing.preview", "running LaTeX"),
    ("sympy.parsing.fortran", "LFortran"),
    ("sympy.parsing.c.", "libclang"),
    ("sympy.stats.sampling", "sampling with numpy, scipy or pymc"),
    ("sympy.external.importtools", "importing Python modules"),
    ("sympy.utilities.misc.find_executable", "the files of this machine"),
    ("sympy.utilities.decorator", "Python decorators"),
    ("sympy.utilities.runtests", "SymPy's test runner"),
    ("sympy.utilities.exceptions", "Python warnings"),
    ("sympy.core.cache", "SymPy's cache"),
    ("builtins.hash", "Python's hash values"),
    ("builtins.id", "object identity"),
    ("_pickle.", "pickling"), ("pickle.", "pickling"),
    ("copy.", "Python's copy module"),
    ("inspect.", "Python introspection"),
]
# the same for whole names: control_plots also has functions that only compute
UNPORTABLE_NAMES = {
    f"sympy.physics.control.control_plots.{name}": "a plotting backend"
    for name in ("pole_zero_plot", "step_response_plot", "impulse_response_plot",
                 "ramp_response_plot", "bode_magnitude_plot", "bode_phase_plot",
                 "bode_plot", "nyquist_plot", "nichols_plot")
}
UNPORTABLE_ATTRIBUTES = {
    "__dict__", "__slots__", "__doc__", "__module__", "__code__", "__wrapped__",
    "__annotations__", "__signature__", "__hash__", "__reduce__",
    "__reduce_ex__", "__getstate__", "__setstate__", "__getnewargs__",
    "__getnewargs_ex__", "__sizeof__", "__weakref__", "__subclasses__",
    "__mro__", "__bases__", "__slotnames__",
}
# Methods of a Dispatcher that show its functions' docstrings and files.
SOURCES = {"help", "_help", "source", "_source", "__doc__"}
# Builtins that ask a SymPy object given to them directly.
BUILTINS = {
    "str", "repr", "len", "bool", "int", "float", "complex", "abs", "hash",
    "isinstance", "issubclass", "type", "list", "tuple", "set", "frozenset",
    "sorted", "sum", "pow", "divmod", "round", "max", "min", "hasattr",
    "next", "iter", "format", "callable", "id", "reversed", "dict",
}
# ... or in an iterable, because they call its operators.
AGGREGATE = {"sum", "max", "min", "sorted"}

# How many calls of one function that `lambdify` made are recorded: a test
# that integrates one numerically calls it tens of thousands of times.
LAMBDIFIED_CALLS = 200


# The iterators of Python's containers.
ITERATORS = {type(iter(v)) for v in ((), [], "", {}, set(), range(0))}


class Timeout(BaseException):
    pass


class Recorder:
    def __init__(self):
        self.on = False
        self.depth = 0
        self.slice = slice
        self.types = {}
        self.warned = 0
        self.sources = {}  # module -> sources of its functions and classes

    def function_(self, module, k):
        def note(f):
            pysource.add_function(f, self.sources[module][k])
            return f
        return note

    def class_(self, module, k):
        frame = sys._getframe(1)

        def note(c):
            pysource.add_class(c, self.sources[module][k], {**frame.f_globals, **frame.f_locals})
            return c
        return note

    def start(self, fresh=(), strict=()):
        # inputs whose answers hang on what the test did before: these events
        # run from a fresh state, and the `strict` ones have the whole state
        # of their objects written (see `record_file`)
        self.fresh, self.strict = fresh, strict
        from sympy.assumptions.assume import global_assumptions
        from sympy.core.parameters import global_parameters
        self.codec = codec.Codec()
        self.events = []
        self.calls = {}
        self.depth = 0
        self.params = global_parameters
        self.assumptions = global_assumptions
        self.on = True

    # ------------------------------------------------ what is an event

    def is_sympy(self, v):
        t = type(v)
        r = self.types.get(t)
        if r is None:
            r = (t.__module__ or "").split(".")[0] == "sympy" and not (
                issubclass(t, enum.Enum) and codec.is_test_module(t.__module__))
            self.types[t] = r
        if r:
            return True
        if isinstance(v, (type, types.FunctionType)):
            if pysource.lambdified(v):
                return True
            mod = getattr(v, "__module__", None) or ""
            if isinstance(v, enum.EnumType) and codec.is_test_module(mod):
                return False  # (nothing of SymPy's is in it)
            return mod.startswith("sympy.") and not mod.startswith("sympy.testing") \
                and not (codec.is_test_module(mod) and isinstance(v, types.FunctionType))
        return False

    def involves(self, v, depth=0):
        if self.is_sympy(v):
            return True
        t = type(v)
        if depth < 5:
            if t in (tuple, list, set, frozenset):
                return any(self.involves(x, depth + 1) for x in v)
            if t is dict:
                return any(self.involves(k, depth + 1) or self.involves(x, depth + 1)
                           for k, x in v.items())
        return False

    @property
    def idle(self):
        return not self.on or self.depth > 0

    def context(self):
        c = {}
        p = self.params
        if p.evaluate is not True:
            c["evaluate"] = bool(p.evaluate)
        if p.distribute is not True:
            c["distribute"] = bool(p.distribute)
        if p.exp_is_pow:
            c["exp_is_pow"] = True
        if self.assumptions:
            c["assuming"] = codec.assumed(self.assumptions)
        c.update(codec.settings())
        return c

    def event(self, op, name, args, kwargs, thunk, func=None, unportable=None,  # noqa: PLR0913
              mutates=None):
        """Runs `thunk` as one event: `op`, a name, the arguments (with the
        object a method belongs to first), and the outcome."""
        ev = {"o": op, "n": name}
        why = None
        ctx = self.context()
        if name == "sympy.core.symbol.Dummy" and not args:
            ctx["dummy_count"] = codec.sp.Dummy._count  # Dummy() is called Dummy_<count>
        if ctx:
            ev["c"] = ctx
        c = self.codec
        if unportable:
            why = "unportable", unportable
        else:
            try:
                self.inputs(c, ev, func, args, kwargs)
                if self.fresh:
                    key = input_key(ev)
                    if key in self.strict:
                        c = codec.Codec(strict=True)
                        c.given = self.codec.given
                        self.inputs(c, ev, func, args, kwargs)
                        c = c.usual()  # (verify.py knows only the inputs)
                    if key in self.fresh:
                        exprenc.fresh_state()
            except codec.Unencodable as exc:
                why = "unencodable", str(exc)
        before = ev["a"][0] if mutates is not None and why is None else None
        count = codec.sp.Dummy._count
        self.events.append(ev)
        out = sys.stdout
        mark = out.tell() if isinstance(out, io.StringIO) else None
        warned = self.warned
        self.depth += 1
        try:
            r = thunk()
        except Exception as exc:
            if why is None:
                if isinstance(exc, (RecursionError, MemoryError)):
                    why = "unportable", "Python's recursion limit"
                else:
                    ev["r"] = {"error": type(exc).__name__}
            raise
        except BaseException:
            self.events.pop()
            raise
        else:
            if self.warned > warned:
                ev["w"] = True  # it gave a SymPyDeprecationWarning
            if mark is not None and out is sys.stdout and out.tell() > mark:
                ev["p"] = out.getvalue()[mark:]
            if (isinstance(r, types.GeneratorType) or type(r).__module__ == "itertools"
                    or op == "call" and type(r) in ITERATORS) and not why:
                return self.generator(ev, r, c)
            if why is None:
                try:
                    if op != "setitem":
                        ev["r"] = c.encode(r)
                        if count and "dummy_count" not in ctx and shows_count(ev, count):
                            ev["c"] = {**ctx, "dummy_count": count}
                    if mutates is not None:
                        after = c.encode(mutates)
                        if after != before:
                            ev["m"] = after
                    changed = codec.changed_arguments(c, ev, args, kwargs)
                    if changed:
                        ev["ma"] = changed
                except codec.Unencodable as exc:
                    why = "unencodable", str(exc)
            return r
        finally:
            self.depth -= 1
            if why:
                self.drop(ev, *why)

    @staticmethod
    def inputs(c, ev, func, args, kwargs):
        if func is not None:
            ev["f"] = c.encode(func)
        ev["a"] = [c.encode(a) for a in args]
        if kwargs:
            ev["k"] = {k: c.encode(v) for k, v in kwargs.items()}

    def iterators(self, args):
        """The arguments, with a generator in the place of every iterator:
        the event holds the items it gives (the test's own code makes them,
        before the call and not during it)."""
        def one(v):
            t = type(v)
            if t.__module__ not in ("builtins", "itertools") or not hasattr(t, "__next__") \
                    or t is types.GeneratorType and v.gi_code is codec.numbered_symbols.__code__ \
                    or id(v) in self.codec.given:
                return v
            items = list(itertools.islice(v, 5000))
            gen = (x for x in itertools.chain(items, v))
            more = len(items) == 5000
            self.codec.given[id(gen)] = gen, codec._Items(items[:50] if more else items, more)
            return gen
        return tuple(map(one, args))

    @staticmethod
    def drop(ev, status, reason):
        name = ev["n"]
        op = ev["o"]
        ev.clear()
        ev.update(o=op, n=name, x=[status, reason])

    def generator(self, ev, gen, c):
        """Records what the test takes from a generator, as it takes it: the
        first 2000 items, and how it ends if it does so before."""
        items = []
        ev["r"] = {"iter": items, "done": False}
        full = False

        def pull():
            nonlocal full
            while True:
                self.depth += 1
                try:
                    v = next(gen)
                except StopIteration:
                    if "r" in ev and not full:
                        ev["r"]["done"] = True
                    return
                except Exception as exc:
                    if "r" in ev and not full:
                        ev["r"]["error"] = type(exc).__name__
                    raise
                finally:
                    self.depth -= 1
                full = full or len(items) == 2000
                if "r" in ev and not full:
                    try:
                        items.append(c.encode(v))
                    except codec.Unencodable as exc:
                        self.drop(ev, "unencodable", str(exc))
                yield v

        out = pull()
        if getattr(gen, "gi_code", None) is codec.numbered_symbols.__code__:
            self.codec.given[id(out)] = out, gen
        return out

    # ------------------------------------------------ the hooks

    def unportable(self, name):
        if name == "sympy.utilities.lambdify.implemented_function":
            return None  # only makes a class
        for prefix, reason in UNPORTABLE:
            if name.startswith(prefix):
                return reason
        return UNPORTABLE_NAMES.get(name)

    def c(self, f):
        """f(...)"""
        if self.idle:
            return f
        if isinstance(f, (types.MethodType, types.BuiltinMethodType)) \
                and not isinstance(f.__self__, types.ModuleType):
            if self.is_sympy(f.__self__) and f.__self__ is not None:
                return self.method(f.__self__, f.__name__, f)
        return self.function(f)

    def function(self, f):
        name = codec.global_name(f)
        if name is None and not self.is_sympy(f):
            return f
        if name is None:
            mod = getattr(f, "__module__", None)
            if codec.is_test_module(mod if isinstance(mod, str) else ""):
                if not isinstance(f, type):
                    return f
        top = (name or "").split(".")[0]
        if name and name.startswith("sympy.testing."):
            return f
        if name and top == "builtins":
            short = name[9:]
            if short not in BUILTINS:
                return f
            return self.builtin(f, short)
        if name and top != "sympy":
            return self.foreign(f, name)
        if getattr(f, "__name__", None) in ("evaluate", "distribute", "assuming",
                                            "_exp_is_pow", "workprec", "ignore_warnings",
                                            "using") or \
                name == "sympy.matrices.utilities.dotprodsimp":
            return f  # context managers: the events in them carry the setting

        def call(*args, **kwargs):
            if self.idle:
                return f(*args, **kwargs)
            if name is None and pysource.lambdified(f):
                # (the function is kept, so that its id stays its own)
                count = self.calls.setdefault(id(f), [f, 0])
                count[1] += 1
                if count[1] > LAMBDIFIED_CALLS:
                    return f(*args, **kwargs)
            args = self.iterators(args)
            shown = name or pysource.lambdified(f) and f.__name__ or (f"{type(f).__name__} object" if not isinstance(f, type)
                             else f.__name__)
            return self.event("call", shown, args, kwargs, lambda: f(*args, **kwargs),
                              func=f, unportable=self.unportable(shown))
        return call

    def builtin(self, f, short):
        def call(*args, **kwargs):
            if self.idle:
                return f(*args, **kwargs)
            if short == "hash":
                return HashOf(*args)
            if args and isinstance(args[0], (types.GeneratorType, map, filter, zip)) \
                    and short in ("sum", "max", "min", "sorted", "list", "tuple", "set",
                                  "frozenset"):
                args = (list(args[0]), *args[1:])  # the test's own code runs here
            asks = any(self.is_sympy(a) for a in args)
            if not asks and args:
                if short in AGGREGATE:
                    asks = self.involves(args[0]) or (
                        "key" in kwargs and self.is_sympy(kwargs["key"]))
                elif short in ("str", "repr", "format"):
                    asks = self.involves(args[0])
            if short in ("isinstance", "issubclass", "type", "callable") and args:
                asks = asks or (self.involves(args[1]) if len(args) > 1 else False)
            if not asks:
                return f(*args, **kwargs)
            if short in ("iter", "reversed", "list", "tuple", "set", "frozenset", "next") \
                    and isinstance(args[0], types.GeneratorType):
                return f(*args, **kwargs)
            name = "builtins." + short
            args = self.iterators(args)
            why = self.unportable(name)
            if short == "hasattr" and args[1] in UNPORTABLE_ATTRIBUTES:
                why = "Python introspection"
            return self.event("call", name, args, kwargs, lambda: f(*args, **kwargs),
                              func=f, unportable=why)
        return call

    def foreign(self, f, name):
        """A function of another library: an event if it is handed a SymPy
        object and gives back a plain answer; its Python callbacks run as
        the test's own code."""
        if name.split(".")[0] in ("functools", "itertools", "contextlib", "warnings",
                                  "collections", "hypothesis", "pytest", "_pytest",
                                  "unittest", "types", "typing", "io", "re", "json"):
            return f

        def call(*args, **kwargs):
            if self.idle or not any(self.is_sympy(a) for a in args):
                return f(*args, **kwargs)
            why = self.unportable(name)
            if name == "inspect.getsource" and pysource.lambdified(args[0]):
                why = None
            return self.event("call", name, args, kwargs, lambda: f(*args, **kwargs),
                              func=f, unportable=why)
        return call

    def m(self, o, name):
        """o.name(...)"""
        if self.idle:
            return getattr(o, name)
        if isinstance(o, types.ModuleType):
            return self.c(getattr(o, name))
        if not self.is_sympy(o):
            f = getattr(o, name)
            if isinstance(f, types.BuiltinMethodType) or not self.is_sympy(f):
                return f
            return self.c(f)
        if codec.is_test_module(type(o).__module__) and type(o).__name__.startswith("Test"):
            return getattr(o, name)  # self.<name>() in a test class
        try:
            f = getattr(o, name)
        except Exception:
            return self.a(o, name)
        if isinstance(o, types.FunctionType):
            return self.c(f)
        bound = getattr(f, "__self__", None)
        if bound is o or type(f).__name__ in ("method-wrapper", "MethodWrapper"):
            return self.method(o, name, f)
        if isinstance(o, type) and isinstance(f, (types.FunctionType, types.BuiltinFunctionType,
                                                  types.MethodType)):
            return self.method(o, name, f)  # C.method(obj), static methods
        if bound is not None and not isinstance(bound, types.ModuleType) \
                and isinstance(f, types.MethodType):
            return self.method(o, name, f)
        if isinstance(f, types.FunctionType) and name not in getattr(o, "__dict__", ()):
            return self.method(o, name, f)  # a static method
        return self.c(self.a(o, name))

    def method(self, o, name, f):
        def call(*args, **kwargs):
            if self.idle:
                return f(*args, **kwargs)
            args = self.iterators(args)
            why = None
            if name in UNPORTABLE_ATTRIBUTES or name in SOURCES and codec.type_path(
                    type(o)).startswith("sympy.multipledispatch."):
                why = "Python introspection"
            if why is None and isinstance(o, type):
                why = self.unportable(codec.type_path(o))
            if why is None and not isinstance(o, type):
                why = self.unportable(codec.type_path(type(o)))
            shown = f"{(o if isinstance(o, type) else type(o)).__name__}.{name}"
            return self.event("method", shown, (o, *args), kwargs,
                              lambda: f(*args, **kwargs), unportable=why,
                              mutates=None if isinstance(o, (type, Basic_)) else o)
        return call

    def a(self, o, name):
        """o.name"""
        if self.idle or isinstance(o, types.ModuleType) or not self.is_sympy(o):
            return getattr(o, name)
        if codec.is_test_module(type(o).__module__) and type(o).__name__.startswith("Test"):
            return getattr(o, name)
        probe = None
        try:
            self.depth += 1
            try:
                probe = getattr(o, name)
            finally:
                self.depth -= 1
        except Exception:  # noqa: BLE001
            probe = None
        if isinstance(probe, (types.MethodType, types.BuiltinMethodType)) or \
                type(probe).__name__ == "method-wrapper" or (
                    isinstance(o, type) and isinstance(probe, types.FunctionType)):
            return probe  # a method that is not called here
        why = "Python introspection" if name in UNPORTABLE_ATTRIBUTES else None
        if name == "__doc__" and pysource.lambdified(o):
            why = None
        elif why is None:
            why = self.unportable(codec.type_path(o if isinstance(o, type) else type(o)))
        owner = (o if isinstance(o, type) else type(o)).__name__
        return self.event("getattr", f"{owner}.{name}", (o,), {},
                          lambda: getattr(o, name), unportable=why)

    def s(self, o, idx):
        """o[idx]"""
        if self.idle or not self.is_sympy(o) or isinstance(o, type(dict[int, int])):
            return o[idx]
        return self.event("getitem", f"{type(o).__name__}[]", (o, idx), {},
                          lambda: o[idx])

    def setitem(self, o, idx, v):
        """o[idx] = v"""
        def run():
            o[idx] = v
        if self.idle or not self.is_sympy(o):
            return run()
        return self.event("setitem", f"{type(o).__name__}[]=", (o, idx, v), {}, run,
                          mutates=o)

    def _op(self, sign, a, b, f, op="op"):
        if self.idle or not (self.involves(a) or self.involves(b)):
            return f(a, b)
        return self.event(op, sign, (a, b), {}, lambda: f(a, b))

    def b(self, sign, a, b):
        return self._op(sign, a, b, OPS[sign])

    def ib(self, sign, a, b):
        f = IOPS[sign]
        if self.idle or not (self.involves(a) or self.involves(b)):
            return f(a, b)
        if hasattr(type(a), INAMES[sign]):
            return self.event("op", sign + "=", (a, b), {}, lambda: f(a, b), mutates=a)
        return self._op(sign, a, b, OPS[sign])

    def u(self, sign, a):
        f = UOPS[sign]
        if self.idle or not self.is_sympy(a):
            return f(a)
        return self.event("unary", sign, (a,), {}, lambda: f(a))

    def cmp(self, sign, a, b):
        f = OPS[sign]
        if self.idle:
            return f(a, b)
        if isinstance(a, HashOf) and isinstance(b, HashOf) and sign in ("==", "!=") \
                and (self.is_sympy(a.of) or self.is_sympy(b.of)):
            r = f(a, b)
            return self.event("cmp", "hash " + sign, (a.of, b.of), {}, lambda: r)
        if sign in ("is", "is not"):
            r = f(a, b)
            if not (self.is_sympy(a) and self.is_sympy(b)):
                return r  # `x.is_real is None`: the event is x.is_real
            # (there is one object of a Kind for each value)
            fixed = any(isinstance(v, (type, Kind)) or isinstance(type(v), Singleton_)
                        for v in (a, b))
            return self.event("cmp", sign, (a, b), {}, lambda: r,
                              unportable=None if fixed else "object identity")
        return self._op(sign, a, b, f, "cmp")

    def chain(self, a, *rest):
        last = len(rest) - 1
        for i, (sign, thunk) in enumerate(rest):
            b = thunk()
            r = self.cmp(sign, a, b)
            if i == last or not r:
                return r
            a = b

    def t(self, v):
        """`assert v` and `not v`"""
        if self.idle or not self.is_sympy(v) or isinstance(v, type):
            return v
        return self.event("bool", "bool", (v,), {}, lambda: bool(v))

    def it(self, v):
        """`for x in v`"""
        if self.idle or not self.is_sympy(v) or isinstance(v, type):
            return v
        try:
            self.depth += 1
            try:
                gen = iter(v)
            finally:
                self.depth -= 1
        except Exception:  # noqa: BLE001: raised again as an event
            return self.event("iter", f"iter({type(v).__name__})", (v,), {}, lambda: iter(v))
        return self.event("iter", f"iter({type(v).__name__})", (v,), {},
                          lambda: (x for x in gen))


def _operators():
    import operator as op
    table = {
        "+": op.add, "-": op.sub, "*": op.mul, "/": op.truediv, "%": op.mod,
        "**": op.pow, "//": op.floordiv, "@": op.matmul, "<<": op.lshift,
        ">>": op.rshift, "|": op.or_, "^": op.xor, "&": op.and_,
        "==": op.eq, "!=": op.ne, "<": op.lt, "<=": op.le, ">": op.gt,
        ">=": op.ge, "is": op.is_, "is not": op.is_not,
        "in": lambda a, b: a in b, "not in": lambda a, b: a not in b,
    }
    inames = {"+": "iadd", "-": "isub", "*": "imul", "/": "itruediv", "%": "imod",
              "**": "ipow", "//": "ifloordiv", "@": "imatmul", "<<": "ilshift",
              ">>": "irshift", "|": "ior", "^": "ixor", "&": "iand"}
    return (table, {k: getattr(op, v) for k, v in inames.items()},
            {k: f"__{v}__" for k, v in inames.items()},
            {"-": op.neg, "+": op.pos, "~": op.invert})


OPS, IOPS, INAMES, UOPS = _operators()


class HashOf(int):
    """`hash(v)`. Another language has other hash values, so that only
    comparing two of them is an event: `hash(a) == hash(b)`."""

    def __new__(cls, v):
        self = int.__new__(cls, hash(v))
        self.of = v
        return self


# ---------------------------------------------------------------------------
# finding and running the tests of a file


def test_functions(path):
    """[(name, class or None, line)] of every `def test_...` at module level
    (also under `if`/`try`) or in a class."""
    out = []

    def walk(body, cls):
        for n in body:
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
                if n.name.startswith("test_"):
                    out.append((n.name, cls, n.lineno))
            elif isinstance(n, ast.ClassDef) and cls is None:
                walk(n.body, n.name)
            elif isinstance(n, (ast.If, ast.Try, ast.With)):
                walk(n.body, cls)
                walk(getattr(n, "orelse", []), cls)
                for h in getattr(n, "handlers", []):
                    walk(h.body, cls)

    walk(ast.parse(path.read_text(encoding="utf-8")).body, None)
    return out


def _marks(f):
    return list(getattr(f, "pytestmark", []))


def parameter_sets(f, extra=()):
    """The argument dicts of pytest.mark.parametrize, all combinations."""
    axes = []
    for mark in [*_marks(f), *extra]:
        if mark.name != "parametrize":
            continue
        names = mark.args[0]
        if isinstance(names, str):
            names = [n.strip() for n in names.split(",")]
        sets = []
        for v in mark.args[1]:
            v = getattr(v, "values", v) if type(v).__name__ == "ParameterSet" else (
                v if len(names) > 1 else (v,))
            sets.append(dict(zip(names, v)))
        axes.append(sets)
    return [dict(itertools.chain(*(d.items() for d in combo)))
            for combo in itertools.product(*axes)]


class Fixtures:
    """The part of pytest's fixtures that SymPy's tests use: by name, with
    autouse, in a class or the module, returning or yielding."""

    def __init__(self, module, obj, params):
        # What parametrize gives counts as a fixture of that name.
        self.module, self.obj, self.values, self.open = module, obj, dict(params), []

    @staticmethod
    def definition(f):
        return type(f).__name__ == "FixtureFunctionDefinition"

    def autouse(self):
        for scope in (self.module, type(self.obj) if self.obj is not None else None):
            if scope is None:
                continue
            for name in sorted(dir(scope)):
                f = inspect.getattr_static(scope, name)
                if self.definition(f) and f._fixture_function_marker.autouse:
                    self.get(name)

    def get(self, name):
        if name in self.values:
            return self.values[name]
        f = None
        if self.obj is not None:
            f = inspect.getattr_static(type(self.obj), name, None)
        bound = self.definition(f)
        if not bound:
            f = getattr(self.module, name, None)
        if not self.definition(f):
            raise LookupError(f"fixture {name}")
        func = f._fixture_function
        args = [self.obj] if bound else []
        params = list(inspect.signature(func).parameters)[len(args):]
        v = func(*args, **{p: self.get(p) for p in params})
        if isinstance(v, types.GeneratorType):
            self.open.append(v)
            v = next(v)
        self.values[name] = v
        return v


NEEDS = re.compile(
    r"not installed|No module named|numpy|scipy|matplotlib|not available|requires|"
    r"tensorflow|jax|torch|cupy|antlr|lfortran|clang|autowrap|cython|"
    r"compiler|module|flint|gmpy|z3|pycosat|wurlitzer|IPython|llvmlite|pymc|"
    r"missing|dependency|dependencies", re.I)


def run_test(module, name, cls):
    """Runs one test function; returns (outcome, reason)."""
    import pytest
    from sympy.testing import pytest as sp_pytest
    f = getattr(module, cls)().__getattribute__(name) if cls else getattr(module, name)
    # A static method has no `__self__`; its class still has fixtures.
    obj = (getattr(f, "__self__", None) or getattr(module, cls)()) if cls else None
    extra = _marks(getattr(module, cls)) if cls else []
    try:
        for mark in [*_marks(f), *extra]:
            if mark.name == "skip" or (mark.name == "skipif" and mark.args[0]):
                reason = mark.kwargs.get("reason", "skipped")
                return ("needs_dependency" if NEEDS.search(reason) else "skipped"), reason
        sets = parameter_sets(f, extra)
        # (pytest counts each set as a test: one that is skipped, for want
        # of FLINT say, leaves what the others show)
        skips = []
        for params in sets:
            fix = Fixtures(module, obj if len(sets) == 1 or not cls
                           else getattr(module, cls)(), params)
            f2 = getattr(fix.obj, name) if cls else f
            fix.autouse()
            wanted = inspect.signature(f2).parameters
            args = {p: params[p] if p in params else fix.get(p) for p in wanted
                    if p in params or wanted[p].default is inspect.Parameter.empty}
            try:
                f2(**args)
            except (sp_pytest.Skipped, pytest.skip.Exception) as exc:
                if len(sets) == 1:
                    raise
                skips.append(exc)
            for g in fix.open:
                next(g, None)
        if skips and len(skips) == len(sets):
            raise skips[0]
    except sp_pytest.XFail:
        return "xfail", None
    except sp_pytest.XPass:
        return "xpass", None
    except sp_pytest.Skipped as exc:
        reason = str(exc)
        return ("needs_dependency" if NEEDS.search(reason) else "skipped"), reason
    except pytest.skip.Exception as exc:
        reason = str(exc)
        return ("needs_dependency" if NEEDS.search(reason) else "skipped"), reason
    except (ImportError, ModuleNotFoundError) as exc:
        return "needs_dependency", str(exc)
    except Timeout:
        return "timeout", None
    except MemoryError:
        return "timeout", "out of memory"
    except Exception as exc:  # noqa: BLE001
        text = f"{type(exc).__name__}: {exc}".split("\n")[0][:200]
        return "sympy_fails", text
    return "passed", None


def in_child(limit, job):
    """Runs `job()` in a forked child with a CPU limit; its JSON result, or
    None if the child was killed."""
    with tempfile.TemporaryFile("w+") as f:
        pid = os.fork()
        if pid == 0:
            code = 1
            try:
                resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
                resource.setrlimit(resource.RLIMIT_CPU, (int(limit * 1.5) + 5,) * 2)

                def expire(*_):
                    raise Timeout

                signal.signal(signal.SIGPROF, expire)
                signal.signal(signal.SIGALRM, expire)
                signal.setitimer(signal.ITIMER_PROF, limit, 1.0)
                signal.setitimer(signal.ITIMER_REAL, limit * 6, 1.0)
                sys.stdout = io.StringIO()
                sys.stderr = io.StringIO()
                r = job()
                signal.setitimer(signal.ITIMER_PROF, 0)
                signal.setitimer(signal.ITIMER_REAL, 0)
                f.write(codec.dumps(r))
                f.flush()
                code = 0
            finally:
                os._exit(code)
        _, status = os.waitpid(pid, 0)
        if status != 0:
            return None
        f.seek(0)
        return json.load(f)


def input_key(ev):
    """The inputs of an event, as a short text."""
    ev = {k: v for k, v in ev.items() if k in ("o", "n", "f", "a", "k", "c")}
    c = ev.get("c", {})
    if "dummy_count" in c:
        ev["c"] = {k: v for k, v in c.items() if k != "dummy_count"}
        if not ev["c"]:
            del ev["c"]
    text = codec.number_dummies(codec.dumps(ev), "")[0]
    return hashlib.sha256(text.encode("utf-8", "surrogatepass")).hexdigest()[:20]


NAMED = re.compile(r"Dummy_(\d+)")


def shows_count(ev, count):
    """Whether the answer holds a `Dummy()` that the event made: its name is
    the number of Dummies before it."""
    text = codec.dumps(ev["r"])
    return "Dummy_" in text and any(int(m[1]) >= count for m in NAMED.finditer(text))


class File:
    """One test file: its tests, and what each did when it was run."""

    def __init__(self, path, root, limit):
        self.rel = path.relative_to(root).as_posix()
        codec.for_file(self.rel)
        self.limit = limit
        self.found = test_functions(path)
        self.error = self.module = None
        try:
            self.module = importlib.import_module("sympy." + self.rel[:-3].replace("/", "."))
        except BaseException as exc:  # noqa: BLE001
            if isinstance(exc, KeyboardInterrupt):
                raise
            self.error = f"{type(exc).__name__}: {exc}".split("\n")[0][:200]
        gc.collect()
        gc.freeze()
        self.ran = {}  # number of the test -> (outcome, reason, events)

    def skipped(self, i):
        """The outcome of a test that is not run, or None."""
        name, cls, _ = self.found[i]
        if (name, cls) in [(n, c) for n, c, _ in self.found[i + 1:]]:
            # Python keeps only the last definition, so SymPy never runs it.
            return "skipped", "a later test of the same name replaces it"
        if self.module is None:
            return ("needs_dependency" if NEEDS.search(self.error) else "sympy_fails"), self.error
        if getattr(self.module, "disabled", False):
            return "needs_dependency", "the file disables itself"
        if not hasattr(getattr(self.module, cls, None) if cls else self.module, name):
            return "needs_dependency", "only defined with another package"
        return None

    def run(self, i, fresh=(), strict=()):
        name, cls, _ = self.found[i]

        def job():
            exprenc.fresh_state()
            codec.reset_counts()
            REC.start(fresh, strict)
            try:
                outcome, why = run_test(self.module, name, cls)
            finally:
                REC.on = False
            return [outcome, why, [finish(ev) for ev in REC.events]
                    if outcome not in ("timeout",) else []]

        start = time.time()
        r = in_child(self.limit, job) or ("timeout", "killed", [])
        seconds = time.time() - start
        if seconds > self.limit / 2:
            print(f"  {self.rel}::{name}: {r[0]}, {seconds:.0f} s", flush=True)
        return r

    def lines(self):
        """The file's shard."""
        lines, index, tests = [], {}, []
        for i, (name, cls, line) in enumerate(self.found):
            test = {"t": f"{cls}.{name}" if cls else name}
            tests.append(test)
            if skip := self.skipped(i):
                test["o"], test["why"] = skip
                if skip[0] == "skipped":
                    test["l"] = line
                continue
            outcome, why, events = self.ran[i]
            test["o"] = outcome
            if why:
                test["why"] = why
            ids = []
            for key in events:
                if key not in index:
                    index[key] = len(index)
                    lines.append(key)
                ids.append(index[key])
            # each event once per test, in the order they first happen
            test["e"] = list(dict.fromkeys(ids))
        head = codec.dumps({"file": self.rel, "version": VERSION, "events": len(lines),
                            "tests": len(tests)})
        return [head, *lines, *map(codec.dumps, tests)]


def record_file(path, root, limit):
    """Records a file, asks SymPy every event again (verify.py), and labels
    what it answers differently.

    Before that an event gets two more chances. Its answer may hang on what
    the test did before it, because SymPy caches answers and draws random
    numbers: then the test runs again with that event from a fresh state,
    caches empty and the random numbers at their start. SymPy's answer to
    that is recorded, and it stands if a fresh process that only has the
    recording gives the same one. If not, the recording has lost something
    of an object: the third run writes the whole state of the objects."""
    file = File(path, root, limit)
    todo = [i for i in range(len(file.found)) if not file.skipped(i)]
    for i in todo:
        file.ran[i] = file.run(i)
    good, fresh, strict = set(), set(), set()
    for attempt in range(3):
        lines = file.lines()
        write_shard(file.rel, lines)
        bad = check(file.rel, limit, lines, good)
        good |= {x for i, x in enumerate(lines) if i not in bad}
        hang = {input_key(json.loads(lines[i])) for i, why in bad.items() if why == "history"}
        if attempt == 2 or not hang - strict:
            break
        fresh |= hang
        if attempt == 1:
            strict |= hang
        again = {lines[i] for i, why in bad.items() if why == "history"}
        for i in todo:
            if not again.isdisjoint(file.ran[i][2]):
                r = file.run(i, fresh, strict)
                if r[0] == file.ran[i][0]:  # (else it needs its history)
                    file.ran[i] = r
    # (two items of a set come in the same order under two hash seeds half of
    # the time, so a third seed is asked)
    lost = {i: why for i, why in bad.items() if why != "dict order"}
    bad = {**bad, **check(file.rel, limit, lines, {lines[i] for i in lost}, "3"), **lost}
    if "RSYMPY_SUITE_UNSTABLE" in os.environ:  # (to find out why)
        with open(os.environ["RSYMPY_SUITE_UNSTABLE"], "a") as f:
            f.writelines(f"{file.rel}\t{why}\t{lines[i]}\n" for i, why in bad.items())
    for i, why in bad.items():
        lines[i] = codec.unstable(lines[i], why)
    head = json.loads(lines[0])
    head["verified"] = True
    write_shard(file.rel, [codec.dumps(head), *lines[1:]])


def check(rel, limit, lines, known, seed="1"):
    """{line number: reason} for the events that SymPy does not answer again
    as recorded under this hash seed, but for the lines in `known`."""
    known = [i for i, x in enumerate(lines) if x in known]
    env = dict(os.environ, PYTHONHASHSEED=seed)
    r = subprocess.run([sys.executable, str(HERE / "verify.py"), rel, "--list", "--limit",
                        str(min(limit, EVENT_LIMIT))], env=env, check=True, text=True,
                       input=json.dumps(known), stdout=subprocess.PIPE)
    return {int(i): why for i, why in json.loads(r.stdout.splitlines()[-1]).items()}


def finish(ev):
    """An event's line, with its Dummies numbered and strings that show a
    Dummy's index or an address marked."""
    if "x" in ev:
        return codec.dumps(ev)
    out = {k: ev.pop(k) for k in ("r", "m", "ma", "w", "p") if k in ev}
    a, b = codec.number_dummies(codec.dumps(ev), codec.dumps(out))
    if '"str"' in b and re.search(r"dummy_index=(?=1\d{6})|0x[0-9a-f]{8,}", "".join(
            re.findall(r'"str":"(?:[^"\\]|\\.)*"', b))) or any(
                int(n) <= codec.BASE_DUMMY + 100 + codec.sp.Dummy._count for n in codec.SHOWN_DUMMY.findall(b)):
        Recorder.drop(ev, "unstable", "the answer shows a Dummy's index or an address")
        return codec.dumps(ev)
    return a[:-1] + ("," + b[1:] if out else "}")


def write_shard(rel, lines):
    out = EVENTS / (rel[:-3] + ".jsonl.gz")
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(".tmp")
    with open(tmp, "wb") as f, gzip.GzipFile("", "wb", 9, f, mtime=0) as z:
        z.write(("\n".join(lines) + "\n").encode())
    tmp.rename(out)


def finished(rel):
    try:
        with gzip.open(EVENTS / (rel[:-3] + ".jsonl.gz"), "rt") as f:
            head = json.loads(f.readline())
    except (OSError, EOFError):
        return False
    return head["version"] == VERSION and head.get("verified", False)


def setup():
    global codec, exprenc, pysource, REC, Basic_, Singleton_, Kind
    import codec as codec_
    import exprenc as exprenc_
    import instrument
    import pysource as pysource_
    import sympy
    from sympy.core.singleton import Singleton
    from sympy.utilities.exceptions import SymPyDeprecationWarning
    codec, exprenc, pysource = codec_, exprenc_, pysource_
    Basic_, Singleton_, Kind = sympy.Basic, Singleton, sympy.core.kind.Kind
    warnings.simplefilter("ignore")
    REC = Recorder()
    instrument.install(REC)

    init = SymPyDeprecationWarning.__init__

    def counted(self, *args, **kwargs):
        REC.warned += 1
        init(self, *args, **kwargs)

    SymPyDeprecationWarning.__init__ = counted
    # `warns` checks which file a warning points at; the recorder is one
    # frame in between.
    from sympy.testing import pytest as sp_pytest
    sp_pytest.warns.__wrapped__.__kwdefaults__["test_stacklevel"] = False
    import hypothesis
    hypothesis.settings.register_profile(
        "suite", deadline=None, derandomize=True, database=None,
        suppress_health_check=list(hypothesis.HealthCheck))
    hypothesis.settings.load_profile("suite")
    codec._global_names()
    return pathlib.Path(sympy.__file__).parent


def select(root, wanted):
    """The test files under the given paths (all of them for none)."""
    files = sorted(root.rglob("test_*.py"))
    if wanted:
        files = [f for f in files if any(
            f.relative_to(root).as_posix().startswith(w) for w in wanted)]
    return files


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("paths", nargs="*", help="e.g. core, core/tests/test_add.py")
    p.add_argument("-j", type=int, default=2)
    p.add_argument("--limit", type=float, default=120, help="CPU seconds per test")
    p.add_argument("--force", action="store_true", help="record again")
    p.add_argument("--one", help=argparse.SUPPRESS)
    args = p.parse_args()
    if os.environ.get("PYTHONHASHSEED") != "0" or \
            os.environ.get("SYMPY_GROUND_TYPES") != "python":
        sys.exit("set PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python")
    if args.one:
        root = setup()
        path = root / args.one
        record_file(path, root, args.limit)
        return
    import sympy
    root = pathlib.Path(sympy.__file__).parent
    todo = [f.relative_to(root).as_posix() for f in select(root, args.paths)]
    if not args.force:
        todo = [r for r in todo if not finished(r)]
    print(f"{len(todo)} files to record", flush=True)
    def shard(rel):
        out = EVENTS / (rel[:-3] + ".jsonl.gz")
        return out.read_bytes() if out.exists() else None

    running, start, failed = {}, time.time(), []
    before = {}
    done = 0
    while todo or running:
        while todo and len(running) < args.j:
            rel = todo.pop(0)
            cmd = [sys.executable, __file__, "--one", rel, "--limit", str(args.limit)]
            before[rel] = shard(rel)
            running[subprocess.Popen(cmd)] = rel
        time.sleep(0.05)
        for proc in [q for q in running if q.poll() is not None]:
            rel = running.pop(proc)
            done += 1
            if proc.returncode:
                failed.append(rel)
            print(f"[{time.time() - start:6.0f} s] {done} {rel}"
                  + (" FAILED" if proc.returncode else
                     "" if shard(rel) == before.pop(rel) else " (changed)"), flush=True)
    if failed:
        sys.exit("could not record: " + ", ".join(failed))


if __name__ == "__main__":
    main()
