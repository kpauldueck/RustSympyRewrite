"""How the suite recorder writes Python values down, and reads them back.

This extends `oracle/exprenc.py` (tagged JSON, SymPy objects as
unevaluated constructor text) to what SymPy's own tests handle:

    {"expr": text}          a Basic object. Classes outside
                            `from sympy import *` are written with their
                            module, `sympy.physics.quantum.state.Ket(...)`.
    {"obj": [type, text]}   a non-Basic object with a constructor text
                            (domains, polynomials' coefficients, mpf, ...)
    {"class": "mod.name"}   a class
    {"global": "mod.name"}  a function, or an object that lives in a SymPy
                            module (S, Q, lex, ...)
    {"complex": [re, im]}   {"bytes": hex}     {"slice": [a, b, c]}
    {"file": text}          a text file open for reading: all that is left to
                            read of it. Its name and encoding are not kept: read
                            back it has none, so an answer that uses them does
                            not pass verify.py.
    {"set": [...]}          {"fset": [...]}    sorted by their text
    {"iter": [...], "done": bool}  what a generator gave, and whether it
                            was used up
    plus exprenc's bool, none, int, float, str, tuple, list, dict, error.

An object that no constructor text rebuilds (a ReferenceFrame, a codegen
Token, a FreeGroup, ...) is written with its state,

    New_(7, 'sympy.physics.vector.frame.ReferenceFrame', base, {'name': 'N', ...})

where `base` is what it holds as a Basic (args), tuple, list, dict, str, ...,
the braces hold its attributes (a function among them that SymPy compiled is
`Lambda_('lambda x0 : ( x0 + 1 )', {name: value})`), and 7 is its number in the
event: the same number is the same object, and `Ref_(7)` stands for it inside
its own text.

Functions and classes of a test file are written by their source, with the
values of the names they use (pysource.py), and run by whoever reads them:

    {"obj": ["builtins.function", "PyFunc_(1, 'lambda i, j: i + a*j', {'a': Symbol('a')})"]}
    {"obj": ["builtins.type", "PyClass_(1, 'class f(Function): ...', {'Function': Function}, {})"]}

and an object of such a class is `New_(2, PyClass_(1, ...), args, {...})`.
A generator (or `zip`, `map`, an itertools object) that a test passes is
`{"obj": ["builtins.generator", "Gen_([...])"]}`, the items it gives; of one
that gives thousands `Gen_([...], True)`, the first ones (an event in which
SymPy asks for more than those does not come out the same, and is dropped).

`encode(v)` raises `Unencodable(reason)` for anything else, and for objects
that do not come back equal from their text. Nothing is ever approximated.
"""

import array
import ast
import builtins
import collections
import enum
import fractions
import io
import json
import os
import random
import re
import sys
import types
import typing

# numpy has fast versions of exp, acos, tanh, ... for newer CPUs, which differ
# from the C library (and so from each other) in the last digit. Without them
# it asks the C library, on every x86-64 CPU, as Python's math module does and
# as Rust does. (These are all that numpy 2.5 has there; it reads this when it
# is imported.)
assert "numpy" not in sys.modules, "numpy is loaded before codec.py"
os.environ["NPY_DISABLE_CPU_FEATURES"] = "X86_V3 X86_V4 AVX512_ICL AVX512_SPR"

import mpmath
import sympy as sp
from mpmath.ctx_iv import ivmpf
from sympy.assumptions.assume import global_assumptions
from sympy.combinatorics.permutations import Cycle, Permutation
from sympy.core.assumptions import StdFactKB
from sympy.core.basic import Basic
from sympy.core.function import UndefinedFunction
from sympy.core import numbers
from sympy.core.singleton import S, Singleton
from sympy.external.pythonmpq import PythonMPQ
from sympy.matrices.matrixbase import MatrixBase
from sympy.polys.agca.extensions import ExtElem, FiniteExtension
from sympy.polys.domains.domain import Domain
from sympy.polys.fields import FracElement, FracField
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.ddm import DDM
from sympy.polys.matrices.sdm import SDM
from sympy.polys.orderings import build_product_order
from sympy.polys.polyclasses import ANP, DMF, DMP
from sympy.polys.puiseux import PuiseuxRing
from sympy.polys.rings import PolyElement, PolyRing
from sympy.tensor.array import NDimArray

import exprenc
import pysource

MAX_TEXT = 4_000_000  # longer texts are not written down

# Whether numpy's arrays and the functions `lambdify` returned are written down
# (see `numeric.py`): only in the files that need them.
NUMERIC = False


def for_file(rel):
    """Sets the module up for a test file."""
    global NUMERIC
    if rel.startswith(("plotting/tests/", "physics/control/tests/test_control_plots")):
        import numeric
        if numeric.np is not None:
            NUMERIC = numeric
            numeric.watch_lambdify()


class Unencodable(Exception):
    """No faithful text for this value; `str(exc)` says why."""


def type_path(t):
    return f"{t.__module__}.{t.__qualname__}"


def is_test_module(name):
    return ".tests." in (name or "") or (name or "").startswith("test_")


# ---------------------------------------------------------------------------
# objects found by name

_GLOBAL_NAMES = None


def _global_names():
    """id -> dotted name of the objects SymPy's modules hold that are not
    classes, functions, modules or plain values: S, Q, lex, SI, ..."""
    global _GLOBAL_NAMES
    if _GLOBAL_NAMES is None:
        found = {}
        plain = (int, float, str, bytes, complex, tuple, list, dict, set,
                 frozenset, type(None), types.ModuleType, type, Basic,
                 types.FunctionType, types.BuiltinFunctionType)
        for mod in sorted(m for m in sys.modules
                          if m.split(".")[0] == "sympy" and not is_test_module(m)):
            for name, v in sorted(vars(sys.modules[mod]).items()):
                if name.startswith("__") or isinstance(v, plain):
                    continue
                if not type(v).__module__.startswith("sympy"):
                    continue
                key = (len(mod), mod, name)
                if id(v) not in found or key < found[id(v)][0]:
                    found[id(v)] = (key, f"{mod}.{name}", v)
        _GLOBAL_NAMES = found
    return _GLOBAL_NAMES


def resolve(dotted):
    """The object of a dotted name: the longest prefix that is a module,
    then attributes. (`sympy.solvers.solveset` the module is shadowed by the
    function, so modules are looked up in sys.modules.)"""
    parts = dotted.split(".")
    if len(parts) == 1:
        return resolve_module(dotted)
    for i in range(len(parts) - 1, 0, -1):
        name = ".".join(parts[:i])
        mod = sys.modules.get(name)
        if mod is None:
            try:
                __import__(name)
                mod = sys.modules[name]
            except ImportError:
                continue
        obj = mod
        try:
            for p in parts[i:]:
                obj = getattr(obj, p)
        except AttributeError:
            continue
        return obj
    raise LookupError(dotted)


def resolve_module(name):
    try:
        __import__(name)
    except ImportError:
        raise LookupError(name) from None
    return sys.modules[name]


def global_name(v):
    """The dotted name of a class or function, if it can be found by it."""
    mod = getattr(v, "__module__", None)
    qual = getattr(v, "__qualname__", None)
    if mod is None and isinstance(v, types.BuiltinFunctionType):
        mod = "builtins"
    if not isinstance(mod, str) or not isinstance(qual, str):
        return None
    if is_test_module(mod):
        return None
    name = f"{mod}.{qual}"
    try:
        if resolve(name) is v:
            return name
    except LookupError:
        pass
    return None


_MPMATH = {id(v): name for name, v in sorted(vars(mpmath).items(), reverse=True)
           if not name.startswith("_") and not isinstance(v, types.ModuleType)
           and callable(v)}


def mpmath_name(v):
    """The name of a function, class or constant of `mpmath` (the first, if
    it has more than one)."""
    return _MPMATH.get(id(v))


# ---------------------------------------------------------------------------
# text of SymPy objects

_KNOWN = {v for v in exprenc._NS.values() if isinstance(v, type)}


from sympy.core.function import Lambda  # noqa: E402
from sympy.physics.secondquant import (  # noqa: E402
    FermionState, FockStateFermionBra, FockStateFermionKet)
from sympy.physics.units.quantities import Quantity  # noqa: E402
from sympy.printing.printer import Printer  # noqa: E402
from sympy.utilities.iterables import numbered_symbols  # noqa: E402
from sympy.vector.coordsysrect import CoordSys3D  # noqa: E402
from sympy.vector.scalar import BaseScalar  # noqa: E402
from sympy.vector.vector import BaseVector  # noqa: E402


# classes of exprenc's namespace whose args may not say all about an object
LOSE_STATE = ("RootSum", "GroebnerBasis", "IndexedBase", "Indexed")
# and classes outside of it (IndexedIntegral keeps what its Dummies stand for)
LOSE_STATE_OUTSIDE = ("IndexedIntegral",)

# a sparse array with more places than this is written by the ones it holds
LARGE_ARRAY = 10_000


class _Text(exprenc._Encoder):
    """exprenc's encoder, plus the classes outside its namespace. With
    `codec`, objects may also be written with their state (`New_`)."""

    def _print(self, expr, **kwargs):
        if NUMERIC and (text := NUMERIC.text(expr, self)) is not None:
            return text
        if self.codec is None or type(expr) in _PLAIN:
            return self._constructor(expr, **kwargs)
        if type(expr) in _CONTAINERS:
            return self._container(expr)
        ref = self.codec.refs.get(id(expr))
        if ref is None and isinstance(expr, Basic) and (
                (exprenc._NS.get(type(expr).__name__) is type(expr)
                 or isinstance(expr, (AppliedUndef, Singleton_, sp.core.symbol.Str)))
                and type(expr).__name__ not in LOSE_STATE and not self.codec.strict
                or isinstance(expr, (Singleton_, UndefinedFunction))
                or not self.codec.needs_state(expr)):
            return self._constructor(expr, **kwargs)
        if ref is None and not isinstance(expr, Basic):
            try:
                return self._constructor(expr, **kwargs)
            except Unencodable as exc:
                return self._state(expr, exc)
        return self._state(expr, Unencodable(f"a {type_path(type(expr))}"))

    def _print_Wild(self, expr):
        known = exprenc._PROPERTY_NAMES
        if all(id(f) in known for f in expr.properties):
            return super()._print_Wild(expr)
        if self.codec is None:
            raise Unencodable("a Wild with a Python function as a property")
        text = self._print_Symbol(expr)
        head = f"Wild({expr.name!r}"
        extra = f", exclude={_tuple(map(self._print, expr.exclude))}" if expr.exclude else ""
        items = _tuple(known.get(id(f)) or self._print(f) for f in expr.properties)
        return f"{head}{extra}, properties={items}{text[len(head):]}"

    def _print_UndefinedFunction(self, expr):
        self._name(expr.__name__)
        if all(isinstance(v, (bool, int, str, type(None))) for v in expr._kwargs.values()):
            return super()._print_UndefinedFunction(expr)
        kw = "".join(f", {k}={self._print(v)}" for k, v in sorted(expr._kwargs.items()))
        return f"Function({expr.__name__!r}{kw})"

    def __init__(self, codec=None, shared=()):
        super().__init__({"order": "none"})
        self.codec = codec
        self.written = set()
        self.tokens = {}
        # Lists, dicts and sets that are in several places of an object's
        # state (`frame._dlist[0] is frame._dcm_dict`): `Shared_(8, {...})`
        # where they come first, and `Ref_(8)` after that.
        self.shared = shared
        self.places = collections.Counter()
        self.keep = []

    def _container(self, v):
        t = type(v)
        if t in (list, dict, set) and not self.blank:
            self.keep.append(v)
            self.places[id(v)] += 1
            if id(v) in self.shared:
                n, old = self._number(v)
                return f"Ref_({n})" if old else f"Shared_({n}, {self._items(v, t)})"
        return self._items(v, t)

    def _items(self, v, t):
        if t is tuple:
            return _tuple(map(self._print, v))
        if t is list:
            return "[" + ", ".join(map(self._print, v)) + "]"
        if t is dict:
            return "{" + ", ".join(f"{self._print(k)}: {self._print(x)}"
                                   for k, x in v.items()) + "}"
        # in an order that depends neither on hashes nor on the numbers
        items = ", ".join(map(self._print, self._sorted(v)))
        return ("Set_" if t is set else "FrozenSet_") + f"([{items}])"

    # SymPy's Lark parser makes symbols and functions whose name is a
    # `lark.Token`, a str that knows its terminal. They are written with the
    # plain name: a Token is equal to the str, and what differs is only that
    # it is not equal to a Token of the same text from another terminal
    # (`\mathit{x} + x` has two unlike x). An object with two such names has
    # no text.

    def _name(self, name):
        if type_path(type(name)) == "lark.lexer.Token" \
                and self.tokens.setdefault(str(name), name.type) != name.type:
            raise Unencodable("a lark.lexer.Token")

    def _print_Symbol(self, expr):
        self._name(expr.name)
        if type(expr) is sp.Symbol and not expr._assumptions_orig:
            return f"Symbol({str.__repr__(expr.name)})"
        return super()._print_Symbol(expr)

    blank = False

    def _anonymous(self, v):
        """A short text of `v` with no numbers in it, to sort by."""
        if self.blank:
            return self._print(v)
        p = _Text(self.codec)
        p.blank = True
        return p._print(v)

    def _sorted(self, v):
        items = sorted(v, key=self._anonymous)
        if len({self._anonymous(x) for x in items}) < len(items):
            items.sort(key=lambda x: (self._anonymous(x), self._details(x, 0),
                                      self._details(x, 3)))
        return items

    def _details(self, v, depth):
        """More of `v`, for two objects that `_anonymous` writes the same."""
        if isinstance(v, (type, types.FunctionType)):
            return ""
        if depth and isinstance(v, (tuple, list, set, frozenset)):
            items = [(self._anonymous(x), self._details(x, depth - 1)) for x in v]
            return repr(items if isinstance(v, (tuple, list)) else sorted(items))
        return repr([(k, self._anonymous(x), *([self._details(x, depth - 1)] if depth else ()))
                     for k, x in sorted(_attributes(v).items())])

    def _number(self, v):
        """v's number, and whether v was written already"""
        old = id(v) in self.written
        self.written.add(id(v))
        return self.codec.number(v), old

    def _function(self, v, why):
        """A function of a test file, or one that SymPy's code made."""
        if self.codec is None or v.__dict__:
            raise why
        made = pysource.lambdified(v)
        source = made or pysource.FUNCTIONS.get(v.__code__)
        place = None if source else pysource.inner_place(v)
        if source is None and place is None:
            raise why
        if source is None and not v.__closure__:
            # one that a module keeps: `_subs0 = lambda x: x[0]`
            for name, x in vars(sys.modules[place[0]]).items():
                if x is v:
                    return f"{place[0]}.{name}"
        if self.blank:
            return source or f"{place[0]}.{place[1]}"
        n, old = self._number(v)
        if old:
            return f"Ref_({n})"
        if source:
            text = f"PyFunc_({n}, {source!r}, {self._print(pysource.captured(v, source))}"
            if made:
                return f"{text}, (), {{}}, {v.__doc__!r})"
        else:
            cells = {name: c.cell_contents for name, c in zip(
                v.__code__.co_freevars, v.__closure__ or ())}
            text = f"Closure_({n}, {place[0]!r}, {place[1]!r}, {place[2]}, {self._print(cells)}"
        if v.__defaults__ or v.__kwdefaults__:
            text += ", " + self._print(tuple(v.__defaults__ or ()))
        if v.__kwdefaults__:
            text += ", " + self._print(dict(v.__kwdefaults__))
        return text + ")"

    def _simple(self, v):
        """Python's own objects that a short text rebuilds, or None."""
        t = type(v)
        if isinstance(v, enum.Enum):
            if global_name(t):
                return f"{type_path(t)}.{v.name}"
        elif type(v) is type(typing.Callable[[int], int]):
            return f"Callable_({', '.join(map(self._print, v.__args__))})"
        elif t in (staticmethod, classmethod):
            return f"{'Static_' if t is staticmethod else 'ClassMethod_'}({self._print(v.__func__)})"
        elif t is re.Pattern:
            return f"Pattern_({v.pattern!r}, {v.flags})"
        elif t is array.array:
            return f"Array_({v.typecode!r}, {v.tolist()!r})"
        elif t is random.Random:
            return f"Random_({v.getstate()!r})"
        elif t in _VIEWS:
            return f"{_VIEWS[t]}({self._print(list(v))})"
        elif t is io.StringIO:
            return f"StringIO_({v.getvalue()!r}, {v.tell()})"
        elif self.codec and id(v) in self.codec.given:
            of = self.codec.given[id(v)][1]
            if isinstance(of, types.GeneratorType):
                return self._numbered(of)
            return f"Gen_({self._print(of.items)}{', True' if of.more else ''})"
        elif t is types.GeneratorType and v.gi_code is _generator.__code__:
            of = v.gi_frame.f_locals
            return f"Gen_({self._print(list(of['items']))}{', True' if of['more'] else ''})"
        elif t is types.GeneratorType and v.gi_code is numbered_symbols.__code__:
            return self._numbered(v)
        elif t.__module__ == "xml.dom.minidom" or t.__name__ == "RawText":
            return self._xml(v)
        elif t.__module__ == "mpmath.ctx_mp_python" and t.__name__ == "constant" \
                and getattr(mpmath.mp, v.name, None) is v:
            return f"mpmath_({v.name!r})"
        elif t is mpmath.matrix:
            return f"mpmatrix_({self._print(v.tolist())})"
        return None

    def _numbered(self, v):
        """`numbered_symbols(...)`, at the number it has come to."""
        import inspect
        state = inspect.getgeneratorstate(v)
        if state not in (inspect.GEN_CREATED, inspect.GEN_SUSPENDED):
            raise Unencodable("a running generator")
        at = v.gi_frame.f_locals
        start = at["start"] + (state == inspect.GEN_SUSPENDED)
        cls = at["cls"]
        items = [at["prefix"], cls, start, set(at["exclude"] or ()), tuple(at["args"]),
                 dict(at["assumptions"])]
        return f"numbered_symbols_({', '.join(map(self._print, items))})"

    def _xml(self, v):
        """What printing/mathml.py builds with xml.dom.minidom"""
        name = type(v).__name__
        if name == "Document":
            # (a printer's writes text without escaping it)
            own = "'MathML'" if "createTextNode" in vars(v) else None
            return f"Xml_('Document', {own}, {{}}, {self._nodes(v)})"
        if name == "Element":
            attributes = {k: a.value for k, a in v._attrs.items()} if v._attrs else {}
            return f"Xml_('Element', {v.tagName!r}, {attributes!r}, {self._nodes(v)})"
        if name in ("Text", "RawText"):
            return f"Xml_({name!r}, {v.data!r}, {{}}, [])"
        raise Unencodable(f"a {type_path(type(v))}")

    def _nodes(self, v):
        return "[" + ", ".join(map(self._xml, v.childNodes)) + "]"

    def _state(self, v, why):
        """`New_(...)`; raises `why` if the object cannot be written so."""
        t = type(v)
        path = type_path(t)
        if isinstance(v, types.FunctionType):
            source = _LAMBDAS.get(v.__code__.co_code) if v.__name__ == "<lambda>" and \
                v.__module__ in (LAMBDIFY, None) else None  # (None: read back)
            if source is not None:
                return self._print(_Lambda(source, v, {}))
            return self._function(v, why)
        if t is _Lambda:
            return f"Lambda_({v.source!r}, {self._print(v.names)})"
        if t is _Name:
            return v.name
        if t is types.ModuleType and sys.modules.get(v.__name__) is v:
            return f"Module_({v.__name__!r})"
        text = self._simple(v)
        if text is not None:
            return text
        if isinstance(v, types.MethodType) and not is_test_module(
                type(v.__self__).__module__) or \
                isinstance(v, types.BuiltinMethodType) and type(v.__self__) is list:
            return f"Method_({self._print(v.__self__)}, {v.__name__!r})"
        if isinstance(v, type):
            return self._class(v, why)
        if not (t is object or isinstance(v, Exception) or t in pysource.CLASSES
                or (t.__module__ or "").split(".")[0] in ("sympy", "collections")
                and not is_test_module(t.__module__)) or isinstance(v, enum.Enum):
            raise why
        if self.blank:
            return f"{path}({self._print(_base(v))}, {getattr(v, 'name', None)!s})"
        n, old = self._number(v)
        if old:
            return f"Ref_({n})"
        cls = repr(path) if global_name(t) == path else self._class(t, why)
        base = _base(v)
        text = self._print(base)
        attributes = _attributes(v)
        for k in _HASH_ORDER.get(path, ()):
            attributes[k] = tuple(self._sorted(attributes[k]))
        attributes = self._print(attributes)
        if path == "sympy.physics.vector.frame.ReferenceFrame":
            # a running count, like a Dummy's index
            attributes = re.sub(r"'index': (\d+)\}$", r"'index': Count_(\1)}", attributes)
        return f"New_({n}, {cls}, {text}, {attributes})"

    def _class(self, t, why):
        """A class that SymPy makes as it runs: each FreeGroup has its own
        subclass of FreeGroupElement, whose `group` is that group."""
        if t in pysource.CLASSES:
            if t in Basic._constructor_postprocessor_mapping:
                raise Unencodable("a class with constructor postprocessors")
            if self.blank:
                return t.__name__
            n, old = self._number(t)
            if old:
                return f"Ref_({n})"
            first, second = pysource.class_names(t)
            return (f"PyClass_({n}, {pysource.CLASSES[t][0]!r}, {self._print(first)}, "
                    f"{self._print(second)})")
        if not (t.__module__ or "").startswith("sympy.") or is_test_module(t.__module__) \
                or issubclass(t, Basic) or type(t) is not type \
                or any(global_name(b) is None for b in t.__bases__):
            raise why
        if self.blank:
            return type_path(t)
        n, old = self._number(t)
        if old:
            return f"Ref_({n})"
        own = {k: x for k, x in sorted(vars(t).items()) if k not in (
            "__doc__", "__module__", "__dict__", "__weakref__", "__static_attributes__",
            "__firstlineno__")}
        bases = _tuple(map(repr, map(global_name, t.__bases__)))
        return f"Class_({n}, {t.__name__!r}, {bases}, {self._print(own)})"

    def _constructor(self, expr, **kwargs):
        t = type(expr)
        if isinstance(expr, Basic) and not isinstance(expr, sp.core.function.AppliedUndef):
            if is_test_module(t.__module__):
                raise Unencodable("an object of a class defined in the test file")
            if isinstance(expr, (MatrixBase, NDimArray, Permutation, sp.Poly)):
                return _structured(expr, self._print)
            if exprenc._NS.get(t.__name__) is not t and not isinstance(
                    expr, sp.core.symbol.Str) and not isinstance(t, Singleton):
                return self._generic(expr)
            if isinstance(t, Singleton):
                text = super()._print(expr, **kwargs)
                try:
                    if exprenc.dec(text) is expr:
                        return text
                except Exception:  # noqa: BLE001
                    pass
                if exprenc._NS.get(t.__name__) is t:
                    return f"{t.__name__}()"
                return f"{type_path(t)}()"
        elif isinstance(expr, _PLAIN):
            if type(expr) in _PLAIN:
                return repr(expr) if type(expr) is not float else f"float({repr(expr)!r})"
            if t.__module__ == "lark.lexer":
                return repr(str(expr))  # (the name of a Symbol)
            return self._state(expr, Unencodable(f"a {type_path(t)}")) \
                if self.codec else _bad(expr)
        elif type(expr) is tuple:
            return "(" + "".join(self._print(x) + ", " for x in expr) + ")"
        elif not isinstance(expr, (Basic, UndefinedFunction)):
            if (name := mpmath_name(expr)) is not None:
                return f"mpmath_({name!r})"
            if isinstance(expr, types.BuiltinFunctionType) and (name := global_name(expr)):
                return name
            if isinstance(expr, types.ModuleType):
                return f"Module_({expr.__name__!r})"
            if isinstance(expr, type):
                if exprenc._NS.get(expr.__name__) is expr:
                    return expr.__name__
                name = global_name(expr)
                if name:
                    return name
                if self.codec:
                    return self._class(expr, Unencodable(f"the class {type_path(expr)}"))
            return _structured(expr, self._print)
        return super()._print(expr, **kwargs)

    def _generic(self, expr):
        items = [*map(self._print, expr.args)]
        # What the args of these leave out: the names of a coordinate system,
        # and how its vectors and scalars print.
        if type(expr) in (BaseVector, BaseScalar):
            items += [repr(expr._pretty_form), repr(expr._latex_form)]
        elif type(expr) is Quantity:
            for key, name in (("latex_repr", "_latex_repr"),
                              ("pretty_unicode_repr", "_unicode_repr"),
                              ("pretty_ascii_repr", "_ascii_repr"),
                              ("mathml_presentation_repr", "_mathml_repr"),
                              ("is_prefixed", "_is_prefixed")):
                if getattr(expr, name):
                    items.append(f"{key}={getattr(expr, name)!r}")
        elif type(expr) is CoordSys3D:
            if expr._vector_names != ["i", "j", "k"]:
                items.append(f"vector_names={expr._vector_names!r}")
            given = isinstance(expr._transformation, Lambda)
            if expr._variable_names not in (_VARIABLES[3:] if given else _VARIABLES):
                items.append(f"variable_names={expr._variable_names!r}")
        return f"{type_path(type(expr))}({', '.join(items)})"


LAMBDIFY = "sympy.plotting.experimental_lambdify"
# The functions that Lambdifier.__init__ gives its namespace.
_LAMBDAS = {eval(s).__code__.co_code: s  # noqa: S307
            for s in ("lambda x, y: x == y", "lambda x, y: x != y")}


class _Name:
    """A function or class of a module, among the names of a `_Lambda`."""

    def __init__(self, function):
        self.name = global_name(function)


class _Lambda:
    """A function that SymPy compiled from a text: `Lambda_(source, {name:
    value})`, with all of the names it can see besides Python's own."""

    def __init__(self, source, function, names=None):
        if names is None:
            names = function.__globals__
            code = compile(f"MYNEWLAMBDA = {source}", "", "exec").co_consts[0]
            if code != function.__code__ or function.__closure__ or function.__defaults__:
                raise Unencodable("a function that is not its text")
        self.source = source
        self.names = {k: _Name(v) if isinstance(v, (types.FunctionType, type)) and global_name(v) else v
                      for k, v in sorted(names.items())
                      if k not in ("__builtins__", "MYNEWLAMBDA")}


def _make_lambda(source, names):
    """The function of `Lambda_(source, names)`."""
    exec(f"MYNEWLAMBDA = {source}", names)  # noqa: S102: SymPy's own text
    # (the names are filled in after this)
    _LATER.append(lambda: names.update({k: _undot(v) for k, v in names.items()}))
    return names["MYNEWLAMBDA"]


_VARIABLES = (["x", "y", "z"], ["r", "theta", "phi"], ["r", "theta", "z"], ["x1", "x2", "x3"])


def _bad(v):
    raise Unencodable(f"a {type_path(type(v))}")


class _Items:
    """The items of an iterator that a test hands to SymPy; the first of
    them if there are `more`."""

    def __init__(self, items, more=False):
        self.items = items
        self.more = more


_VIEWS = {type({}.keys()): "Keys_", type({}.values()): "Values_", type({}.items()): "ItemsView_"}
AppliedUndef = sp.core.function.AppliedUndef
_PLAIN = (int, bool, str, bytes, float, complex, type(None))
_CONTAINERS = (tuple, list, dict, set, frozenset)


class _SingletonCheck(type):
    def __instancecheck__(cls, v):
        return isinstance(type(v), Singleton)


class Singleton_(metaclass=_SingletonCheck):
    """isinstance(v, Singleton_): v is one of SymPy's singletons"""


def _base(v):
    """What an object holds besides its attributes."""
    if isinstance(v, Basic):
        return tuple(v._args)
    if isinstance(v, BaseException):
        return tuple(v.args)
    if type(v) is collections.deque:
        return list(v)
    for t in (*_CONTAINERS, *_PLAIN[:-1]):
        if isinstance(v, t):
            return t(v) if t is not dict else dict(dict.items(v))
    return None


# (`_hash` depends on the hash seed; `_new` works it out again)
_SKIP = {"_hash", "_mhash", "_args", "_assumptions", "__weakref__", "__dict__"}


# Tuples that SymPy makes in the order of the items' hash values: they are
# written like sets.
_HASH_ORDER = {
    "sympy.core.logic.And": ("args",),
    "sympy.core.logic.Or": ("args",),
    "sympy.physics.units.unitsystem.UnitSystem": ("_units",),
}


def _attributes(v):
    out = {}
    if type(v) is collections.deque:
        return {"maxlen": v.maxlen}
    for t in reversed(type(v).__mro__):
        slots = t.__dict__.get("__slots__", ())
        for name in (slots,) if isinstance(slots, str) else slots:
            if name.startswith("__") and not name.endswith("__"):
                name = f"_{t.__name__.lstrip('_')}{name}"
            if name not in _SKIP and hasattr(v, name):
                out[name] = getattr(v, name)
    for name, x in getattr(v, "__dict__", {}).items():
        if name not in _SKIP:
            out[name] = x
    if "_assumptions_orig" in out:  # (cached symbols share the dict)
        out["_assumptions_orig"] = dict(out["_assumptions_orig"])
    if isinstance(v, (sp.IndexedBase, sp.Indexed)) and v._assumptions._generator:
        out["_generator"] = dict(v._assumptions._generator)  # IndexedBase("A", real=True)
    # (lists that only exist to warn: Manifold.patches, ...)
    out = {k: x for k, x in out.items() if type(x).__name__ != "_deprecated_list"}
    if isinstance(v, collections.defaultdict):
        out["default_factory"] = v.default_factory
    if type_path(type(v)) == f"{LAMBDIFY}.Lambdifier" and "lambda_func" in out:
        out["lambda_func"] = _Lambda(v.eval_str, v.lambda_func)
    return out


def _tuple(items):
    return "(" + "".join(x + ", " for x in items) + ")"


def _domain_text(K, p):
    if K.is_ZZ:
        return "ZZ"
    if K.is_QQ:
        return "QQ"
    if K.is_ZZ_I:
        return "ZZ_I"
    if K.is_QQ_I:
        return "QQ_I"
    if K.is_EX:
        return "EX"
    if K.is_EXRAW:
        return "EXRAW"
    if K.is_FF:
        return f"GF_({int(K.mod)}, {K.sym})"
    if K.is_RR:
        return f"RR_({K.precision})"
    if K.is_CC:
        return f"CC_({K.precision})"
    if K.is_PolynomialRing and hasattr(K, "ring") and isinstance(K.ring, PolyRing):
        return f"PolyDomain_({_ring_text(K.ring, p)})"
    if K.is_FractionField and hasattr(K, "field") and isinstance(K.field, FracField):
        return f"FracDomain_({_field_text(K.field, p)})"
    if K.is_AlgebraicField:
        ext = _tuple(p(e) for e in K.orig_ext)
        alias = getattr(K.ext, "alias", None)
        return f"AlgField_({_domain_text(K.dom, p)}, {ext}, {p(alias) if alias is not None else None})"
    if type(K) is FiniteExtension:
        return f"ExtField_({_structured(K.modulus, p)})"
    raise Unencodable(f"a {type_path(type(K))}")


def _order_text(o):
    g = _global_names().get(id(o))
    if g is None:
        raise Unencodable("a monomial order built by hand")
    return repr(g[1])


def _ring_text(R, p):
    if type(R) is not PolyRing and type(R).__name__ != "PolyRing":
        raise Unencodable(f"a {type_path(type(R))}")
    return (f"PolyRing_({_tuple(p(s) for s in R.symbols)}, "
            f"{_domain_text(R.domain, p)}, {_order_text(R.order)})")


def _field_text(F, p):
    return (f"FracField_({_tuple(p(s) for s in F.symbols)}, "
            f"{_domain_text(F.domain, p)}, {_order_text(F.order)})")


def _elem_text(c, p):
    """An element of a domain, in the domain's own type."""
    if type(c) is int:
        return repr(c)
    return _structured(c, p)


def _nested(rep, p):
    """dense polynomials: nested lists of coefficients"""
    if isinstance(rep, list):
        return "[" + ", ".join(_nested(x, p) for x in rep) + "]"
    return _elem_text(rep, p)


def _structured(v, p):
    """Constructor text for the classes whose `args` do not rebuild them."""
    t = type(v)
    if isinstance(v, MatrixBase):
        if t.__name__ not in ("MutableDenseMatrix", "ImmutableDenseMatrix",
                              "MutableSparseMatrix", "ImmutableSparseMatrix"):
            raise Unencodable(f"a {type_path(t)}")
        return f"{t.__name__}({v.rows}, {v.cols}, {_tuple(p(x) for x in v.flat())})"
    if isinstance(v, NDimArray):
        if not t.__module__.startswith("sympy.tensor.array."):
            raise Unencodable(f"a {type_path(t)}")
        if v._loop_size > LARGE_ARRAY and "Sparse" in t.__name__:
            held = ", ".join(f"{int(k)}: {p(x)}" for k, x in sorted(
                dict(v._sparse_array).items(), key=lambda kx: int(kx[0])))
            return f"{t.__name__}({{{held}}}, {tuple(v.shape)!r})"
        flat = [v[v._get_tuple_index(i)] for i in range(v._loop_size)] if v.shape else [v[()]]
        return f"{t.__name__}({_tuple(p(x) for x in flat)}, {tuple(v.shape)!r})"
    if t is Permutation:
        return f"Permutation({list(v.array_form)!r}, {v.size})"
    if t is Cycle:
        return f"Cycle_({dict(v)!r})"
    if t in (sp.Poly, sp.PurePoly):
        rep = v.rep
        if not hasattr(rep, "to_list"):
            raise Unencodable("a Poly over a generic domain")
        return (f"{t.__name__}({_nested(rep.to_list(), p)}, {_domain_text(rep.dom, p)}, "
                f"{_tuple(p(g) for g in v.gens)})")
    if t is PythonMPQ:
        return f"MPQ_({v.numerator}, {v.denominator})"
    if isinstance(v, Domain):
        return _domain_text(v, p)
    if isinstance(v, PolyElement):
        terms = _tuple(f"({tuple(m)!r}, {_elem_text(c, p)})" for m, c in dict.items(v))
        return f"PolyElement_({_ring_text(v.ring, p)}, {terms})"
    if isinstance(v, FracElement):
        return (f"FracElement_({_field_text(v.field, p)}, "
                f"{_structured(v.numer, p)}, {_structured(v.denom, p)})")
    if isinstance(v, PolyRing) or t.__name__ == "PolyRing":
        return _ring_text(v, p)
    if isinstance(v, FracField) or t.__name__ == "FracField":
        return _field_text(v, p)
    if t.__name__ == "PuiseuxRing":
        return f"PuiseuxRing_({p(tuple(v.symbols))}, {_domain_text(v.domain, p)})"
    if isinstance(v, DMP):
        return f"DMP_({_nested(v.to_list(), p)}, {_domain_text(v.dom, p)}, {v.lev})"
    if isinstance(v, DMF):
        return f"DMF_({_nested(v.num, p)}, {_nested(v.den, p)}, {_domain_text(v.dom, p)}, {v.lev})"
    if type(v) is ExtElem:
        # (inside a polynomial; as a value of its own it is a New_)
        return f"ExtElement_({_nested(v.rep.to_list(), p)}, {_domain_text(v.ext, p)})"
    if isinstance(v, ANP):
        return (f"ANP_({_nested(v.to_list(), p)}, {_nested(v.mod_to_list(), p)}, "
                f"{_domain_text(v.dom, p)})")
    if t is DomainMatrix:
        rep = v.rep
        fmt = {"DDM": "dense", "SDM": "sparse"}.get(type(rep).__name__)
        if fmt is None:
            raise Unencodable(f"a DomainMatrix over {type(rep).__name__}")
        return f"DomainMatrix_({_structured(rep, p)})"
    if t is DDM:
        rows = "[" + ", ".join(_nested(list(r), p) for r in v) + "]"
        return f"DDM_({rows}, {tuple(v.shape)!r}, {_domain_text(v.domain, p)})"
    if t is SDM:
        rows = "{" + ", ".join(
            f"{i}: {{" + ", ".join(f"{j}: {_elem_text(x, p)}" for j, x in r.items()) + "}"
            for i, r in v.items()) + "}"
        return f"SDM_({rows}, {tuple(v.shape)!r}, {_domain_text(v.domain, p)})"
    name = t.__name__
    if t.__module__.startswith("sympy.polys.domains"):
        if hasattr(v, "mod") and hasattr(v, "val"):
            return f"FF_({int(v.val)}, {int(v.mod)}, {v.sym})"
        if name in ("GaussianInteger", "GaussianRational"):
            return f"{name}_({_elem_text(v.x, p)}, {_elem_text(v.y, p)})"
        if name == "Expression":
            return f"EXElement_({p(v.ex)})"
    if name in ("MatrixKind", "ArrayKind", "SetKind") and t.__module__.startswith("sympy."):
        return f"{name}_({p(v.element_kind)})"
    if name == "TupleKind":
        return f"TupleKind_({', '.join(map(p, v.element_kind))})"
    g = _global_names().get(id(v))
    if g is not None:
        return g[1]
    if t is mpmath.mpf:
        return f"mpf_({v._mpf_!r})"
    if t is mpmath.mpc:
        return f"mpc_({v._mpc_!r})"
    # elements of RR and CC: mpf and mpc of the domain's own mpmath context
    if t.__module__ == "mpmath.ctx_mp_python" and name == "mpf":
        return f"RealElement_({v._mpf_!r}, {t.context.prec})"
    if t.__module__ == "mpmath.ctx_mp_python" and name == "mpc":
        return f"ComplexElement_({v._mpc_!r}, {t.context.prec})"
    if t is ivmpf:
        return f"mpi_({v._mpi_!r})"
    if t is fractions.Fraction:
        return f"Fraction_({v.numerator}, {v.denominator})"
    if t is range:
        return repr(v)
    if t.__module__ == "decimal":
        return f"Decimal_({str(v)!r})"
    raise Unencodable(f"a {type_path(t)}")


# ---------------------------------------------------------------------------
# reading the text back


def _build_generic(cls, args):
    """`cls(*args)`, SymPy's own rule for rebuilding (`e.func(*e.args)`);
    the plain node when the constructor gives something else."""
    try:
        v = cls(*args)
        if type(v) is cls:
            return v
    except Exception:  # noqa: BLE001
        pass
    return Basic.__new__(cls, *args)


def _rebuild(cls, raw):
    """For the classes that set more than their args when they are made
    (FiniteSet, Integral, ...): `cls(*args)` if that gives these very args
    back, or else the plain node."""
    def build(*args):
        try:
            v = cls(*args)
        except Exception:  # noqa: BLE001
            return raw(*args)
        if type(v) is cls and len(v.args) == len(args) and all(
                a is b or (type(a) is type(b) and a == b) for a, b in zip(v.args, args)):
            return v
        return raw(*args)
    return build


def _equations(args):
    """The args of a CoordSys3D after its name, with a Lambda as the two tuples
    that give it: SymPy calls a given Lambda with symbols of its own."""
    if args and isinstance(args[0], Lambda):
        return ((tuple(args[0].signature), tuple(args[0].expr)), *args[1:])
    return args


class _Dotted:
    def __init__(self, path):
        self.path = path

    def __getattr__(self, name):
        return _Dotted(f"{self.path}.{name}")

    def __call__(self, *args, **names):
        cls = resolve(self.path)
        if names:  # the names of a CoordSys3D
            name, *rest = args
            return cls(name.name, *_equations(rest), **names)
        if cls is CoordSys3D and _equations(args[1:]) != args[1:]:
            return cls(args[0].name, *_equations(args[1:]))
        return _build_generic(cls, [_undot(a) for a in args])


# exprenc builds without evaluation with functions named like the classes;
# where a class itself stands in a text, it is meant
_CLASS_OF = {id(f): exprenc._NS[name] for name, f in exprenc._RAW_NS.items()
             if f is not exprenc._NS[name]}


def _undot(v):
    return resolve(v.path) if isinstance(v, _Dotted) else _CLASS_OF.get(id(v), v)


def _namespace():
    from sympy.polys.domains import (CC, EX, EXRAW, GF, QQ, QQ_I, RR, ZZ,
                                     ZZ_I, AlgebraicField, ComplexField,
                                     RealField)
    from sympy.polys.domains.fractionfield import FractionField
    from sympy.polys.domains.gaussiandomains import (GaussianInteger,
                                                     GaussianRational)
    from sympy.polys.domains.polynomialring import PolynomialRing
    from sympy.core.containers import TupleKind
    from sympy.core.operations import LatticeOp
    from sympy.matrices.kind import MatrixKind
    from sympy.sets.sets import SetKind
    from sympy.tensor.array.ndim_array import ArrayKind

    def assoc(cls):
        # `is_commutative` as Add.flatten and Mul.flatten find it: an Order
        # term, whose own is None, does not make an Add noncommutative.
        def build(*args):
            v = cls._from_args(args)
            if v.is_commutative is None:
                v.is_commutative = all(
                    a.is_commutative or (cls is sp.Add and a.is_Order) for a in args)
            return v
        return build

    def lattice(cls):
        # And, Or, Max, ...: make_args reads the `_argset` that __new__ sets
        def build(*args):
            v = Basic.__new__(cls, *args)
            v._argset = frozenset(args)
            return v
        return build

    def nd_array(cls):
        return lambda flat, shape: cls(flat if isinstance(flat, dict) else list(flat), shape)

    def algfield(dom, ext, alias):
        return AlgebraicField(dom, *ext, alias=alias)

    def algebraic_number(root, coeffs, *alias):
        # (__new__ works out what the args leave out: the minimal polynomial)
        cls = sp.AlgebraicNumber
        try:
            v = cls((sp.minimal_polynomial(root, polys=True), root), list(coeffs), *alias)
            if v.args[0] is root and list(v.native_coeffs()) == list(coeffs):
                return v
        except Exception:  # noqa: BLE001, S110
            pass
        return exprenc._RAW_NS["AlgebraicNumber"](root, coeffs, *alias)

    def poly_element(ring, terms):
        out = ring.zero
        for m, c in terms:
            dict.__setitem__(out, m, c)
        return out

    def poly(rep, dom, gens, cls=sp.Poly):
        return cls.new(DMP(rep, dom, len(gens) - 1), *gens)

    def field(cls, default, prec):
        K = fields.get((cls, prec))
        if K is None:
            K = default if prec == default.precision else cls(prec)
            fields[cls, prec] = K  # one mpf class for each precision
        return K

    fields = {}

    def make_cycle(d):
        c = Cycle()
        dict.update(c, d)
        return c

    ns = dict(exprenc._RAW_NS)
    stateless = (sp.Add, sp.Mul, sp.Pow, sp.core.function.Application,
                 sp.core.relational.Relational, sp.Atom, sp.Subs)
    for name, cls in exprenc._NS.items():
        if isinstance(cls, type) and issubclass(cls, Basic) \
                and not issubclass(cls, stateless):
            ns[name] = cls if isinstance(cls, Singleton) else _rebuild(cls, ns[name])
        if isinstance(cls, type) and issubclass(cls, LatticeOp):
            ns[name] = lattice(cls)
    ns.update(Add=assoc(sp.Add), Mul=assoc(sp.Mul))

    def wild(name, exclude=(), properties=(), **kw):
        return exprenc._RAW_NS["Wild"](name, exclude=[_undot(x) for x in exclude],
                                       properties=properties, **kw)

    ns.update(Wild=wild, Tuple=lambda *args, new=ns["Tuple"]: new(*map(_undot, args)))
    for cls in (sp.MutableDenseMatrix, sp.ImmutableDenseMatrix,
                sp.MutableSparseMatrix, sp.ImmutableSparseMatrix):
        ns[cls.__name__] = lambda r, c, flat, cls=cls: cls(r, c, (
            # (from a list, SparseMatrix takes a matrix as a block)
            lambda i, j: flat[int(i * c + j)])
            if any(isinstance(x, sp.MatrixBase) for x in flat) else list(flat))
    for name in ("ImmutableDenseNDimArray", "MutableDenseNDimArray",
                 "ImmutableSparseNDimArray", "MutableSparseNDimArray"):
        ns[name] = nd_array(getattr(sp, name))
    if NUMERIC:
        ns.update(numpy=_Dotted("numpy"), Lambdified_=NUMERIC.make_lambdified)
    ns.update(
        sympy=_Dotted("sympy"), builtins=_Dotted("builtins"),
        math=_Dotted("math"), cmath=_Dotted("cmath"), Module_=resolve_module, ZZ=ZZ, QQ=QQ, ZZ_I=ZZ_I, QQ_I=QQ_I, EX=EX,
        EXRAW=EXRAW, GF_=lambda p, sym: GF(p, symmetric=sym),
        RR_=lambda prec: field(RealField, RR, prec),
        CC_=lambda prec: field(ComplexField, CC, prec),
        PolyDomain_=PolynomialRing, FracDomain_=FractionField,
        AlgField_=algfield,
        PolyRing_=lambda syms, dom, o: PolyRing(syms, dom, resolve(o)),
        FracField_=lambda syms, dom, o: FracField(syms, dom, resolve(o)),
        PuiseuxRing_=lambda syms, dom: PuiseuxRing(syms, dom), AlgebraicNumber=algebraic_number,
        MPQ_=PythonMPQ, PolyElement_=poly_element,
        FracElement_=lambda f, n, d: f.raw_new(n, d),
        DMP_=DMP, DMF_=lambda n, d, dom, lev: DMF.new((n, d), dom, lev),
        ANP_=ANP, Poly=poly, ExtField_=FiniteExtension,
        ExtElement_=lambda rep, K: ExtElem(DMP(rep, K.domain, 0), K),
        PurePoly=lambda *a: poly(*a, cls=sp.PurePoly),
        DomainMatrix_=DomainMatrix.from_rep,
        DDM_=lambda rows, shape, dom: DDM(rows, shape, dom),
        SDM_=lambda rows, shape, dom: SDM(rows, shape, dom),
        FF_=lambda v, m, sym: GF(m, symmetric=sym).dtype(v),
        GaussianInteger_=GaussianInteger, GaussianRational_=GaussianRational,
        EXElement_=lambda e: EX.dtype(e),
        RealElement_=lambda v, prec: field(
            RealField, RR, prec)._context.make_mpf(v),
        ComplexElement_=lambda v, prec: field(
            ComplexField, CC, prec)._context.make_mpc(v),
        MatrixKind_=lambda k: MatrixKind(_undot(k)),
        ArrayKind_=lambda k: ArrayKind(_undot(k)),
        SetKind_=lambda k: SetKind(_undot(k)),
        TupleKind_=lambda *k: TupleKind(*map(_undot, k)),
        mpf_=mpmath.mp.make_mpf, mpc_=mpmath.mp.make_mpc,
        mpi_=lambda v: mpmath.iv.make_mpf(v), Fraction_=fractions.Fraction,
        Decimal_=__import__("decimal").Decimal, range=range,
        PyFunc_=_py_func, PyClass_=_py_class, Closure_=_closure, Class_ref_=_class_ref,
        Static_=staticmethod, ClassMethod_=classmethod, Pattern_=re.compile, Array_=array.array, Random_=_random,
        Keys_=lambda v: dict.fromkeys(v).keys(), Values_=lambda v: dict(enumerate(v)).values(),
        ItemsView_=lambda v: dict(v).items(), StringIO_=_string_io, Gen_=_generator,
        numbered_symbols_=_numbered_symbols, Xml_=_xml,
        mpmath_=lambda name: getattr(mpmath, name), mpmatrix_=mpmath.matrix,
        Permutation=lambda af, size: Permutation(af, size=size),
        Cycle_=make_cycle, New_=_new, Class_=_new_class, Ref_=_ref, Shared_=_shared, Count_=int, Holding_=_holding,
        Callable_=lambda *t: typing.Callable[[*map(_undot, t[:-1])], _undot(t[-1])],
        Method_=getattr, Lambda_=_make_lambda, Set_=lambda v: _later_set(v) if callable(v) else set(v),
        LaterDict_=_later_dict, FrozenSet_=frozenset, float=float)
    return ns


# texts that hold numbered objects
_HELD = re.compile(r"\b(New_|Class_|PyFunc_|PyClass_|Closure_|Method_|Static_|ClassMethod_|Gen_|Keys_|"
                   r"Values_|ItemsView_|numbered_symbols_)\(")
# a class as a value: a name that is not called
_VALUE = re.compile(r"(?<![\w.'\"])[A-Z]\w*(?![\w(.'\"=])")
# number -> object, for the New_ objects of the event being read
OBJECTS = {}
# What to do once every object has its attributes: dicts and sets are filled
# last, because hashing a key may need them.
_LATER = []


def _later_dict(pairs):
    d = {}
    _LATER.append(lambda: d.update(map(_undot_all, pairs())))
    return d


def _later_set(items):
    v = set()
    _LATER.append(lambda: v.update(_undot_all(items())))
    return v


def _new(n, path, base, attributes):
    """`base` and `attributes` are functions (see `_Lazy`): the object must
    exist before what refers back to it."""
    if n in OBJECTS:
        return OBJECTS[n]
    if path == "numpy.ndarray":
        OBJECTS[n] = NUMERIC.array(*base())
        return OBJECTS[n]
    cls = resolve(path) if isinstance(path, str) else path
    if n in OBJECTS:  # (made while its class was)
        return OBJECTS[n]
    filled = cls is not collections.deque and issubclass(cls, (dict, list, set))
    if not filled:
        b = base()
        if n in OBJECTS:  # (made while its args were, which refer to it)
            return OBJECTS[n]
    if issubclass(cls, BaseException):
        v = cls.__new__(cls, *b)
        v.args = b
    elif issubclass(cls, Basic):
        v = Basic.__new__(cls, *b)
    elif cls is collections.deque:
        v = cls(b, attributes()["maxlen"])
    elif filled:
        v = cls.__new__(cls)
        OBJECTS[n] = v
        b = base()
        fill = {dict: dict.update, list: list.extend, set: set.update}[type(b)]
        if cls is collections.OrderedDict:
            fill = cls.update
        _LATER.append(lambda: fill(v, b))
    else:
        v = None
        for t in (tuple, frozenset, *_PLAIN[:-1]):
            if issubclass(cls, t):
                v = t.__new__(cls, b)
        if v is None:
            v = object.__new__(cls)
    OBJECTS[n] = v
    if cls is collections.deque:
        return v
    for name, x in attributes().items():
        x = _undot_all(x)
        if name == "_generator" and isinstance(v, (sp.IndexedBase, sp.Indexed)):
            sp.IndexedBase._set_assumptions(v, dict(x))
        elif isinstance(v, collections.defaultdict) and name == "default_factory":
            v.default_factory = x
        elif hasattr(v, "__dict__") and not _slot(cls, name):
            v.__dict__[name] = x
        else:
            object.__setattr__(v, name, x)
    if isinstance(v, sp.Symbol):
        v._assumptions = StdFactKB(dict(v._assumptions0))
    if path == "sympy.combinatorics.free_groups.FreeGroup":
        v._hash = hash((cls.__name__, v.symbols, v._rank))
    return v


def _py_func(n, source, names, defaults=tuple, kwdefaults=dict, doc=None):  # noqa: PLR0913
    if n not in OBJECTS and doc is not None:
        OBJECTS[n], ns = pysource.make_lambdified(source, doc())
        ns.update(_undot_all(names()))
    if n not in OBJECTS:
        # the default values come first, as they do in Python
        f, ns = pysource.make_function(source, _undot_all(defaults()), _undot_all(kwdefaults()))
        OBJECTS[n] = f
        names = _undot_all(names())
        if f.__name__ not in names:  # (it was local to a test)
            ns.pop(f.__name__, None)
        ns.update(names)
    return OBJECTS[n]


def _py_class(n, source, first, second):
    if n not in OBJECTS:
        names = _undot_all(first())
        if n not in OBJECTS:
            OBJECTS[n], ns = pysource.make_class(source, names)
            ns.update(_undot_all(second()))
    return OBJECTS[n]


def _closure(n, module, qualname, i, names, defaults=tuple, kwdefaults=dict):  # noqa: PLR0913
    if n not in OBJECTS:
        code = pysource._codes(module)[qualname][i]
        cells = tuple(types.CellType() for _ in code.co_freevars)
        OBJECTS[n] = pysource.make_inner(module, qualname, i, cells, _undot_all(defaults()),
                                         _undot_all(kwdefaults()))
        values = _undot_all(names())
        for name, cell in zip(code.co_freevars, cells):
            cell.cell_contents = values[name]
    return OBJECTS[n]


def _class_ref(name):
    return exprenc._NS[name]


def _random(state):
    r = random.Random()
    r.setstate(state)
    return r


def _string_io(text, at):
    f = io.StringIO(text)
    f.seek(at)
    return f


def _generator(items, more=False):
    yield from _undot_all(items)
    if more:
        raise Unencodable("an iterator without an end")


def _numbered_symbols(prefix, cls, start, exclude, args, assumptions):  # noqa: PLR0913
    return numbered_symbols(prefix, _undot(cls), start, exclude, *args, **assumptions)


def mathml_document():
    return resolve("sympy.printing.mathml.MathMLContentPrinter")().dom


def _xml(kind, name, attributes, nodes):
    from xml.dom import minidom
    if kind == "Document":
        v = minidom.Document() if name is None else mathml_document()
    elif kind == "Element":
        v = minidom.Element(name)
        for k, x in attributes.items():
            v.setAttribute(k, x)
    else:
        v = minidom.Text() if kind == "Text" else mathml_document().createTextNode("")
        v.data = name
    for x in nodes:
        v.appendChild(x)
    if kind == "Document":
        own = [v]
        while own:
            for x in own.pop().childNodes:
                x.ownerDocument = v
                own.append(x)
    return v


_PENDING = {}


def _holding(objects, body):
    _PENDING.clear()
    _PENDING.update(objects)
    return body()


def _shared(n, make):
    if n not in OBJECTS:
        OBJECTS[n] = make()
    return OBJECTS[n]


def _ref(n):
    return OBJECTS[n] if n in OBJECTS else _PENDING[n]()


def _new_class(n, name, bases, attributes):
    if n not in OBJECTS:
        OBJECTS[n] = t = type(name, tuple(map(resolve, bases)),
                              {"__module__": bases[0].rsplit(".", 1)[0]})
        for k, x in attributes().items():
            setattr(t, k, _undot_all(x))
    return OBJECTS[n]


def _slot(cls, name):
    return any(name in t.__dict__ and type(t.__dict__[name]).__name__ == "member_descriptor"
               for t in cls.__mro__)


def _thunk(node):
    none = ast.arguments(posonlyargs=[], args=[], kwonlyargs=[], kw_defaults=[], defaults=[])
    return ast.Lambda(none, node)


class _Lazy(ast.NodeTransformer):
    @staticmethod
    def refers(node):
        return any(isinstance(n, ast.Name) and n.id == "Ref_" for n in ast.walk(node))

    """New_(7, path, base, {...})  ->  Ref_(7), and in `objects`
                           7: lambda: New_(7, path, lambda: base, lambda: {...})
    {k: v}  ->  LaterDict_(lambda: [(k, v)])        Set_([...]) likewise"""

    def __init__(self):
        self.objects = {}

    def visit_Name(self, node):
        if isinstance(exprenc._NS.get(node.id), type) and _NS.get(node.id) \
                is not exprenc._NS[node.id]:
            return ast.Call(ast.Name("Class_ref_", ast.Load()), [ast.Constant(node.id)], [])
        return node

    # the first argument that is only evaluated once the object exists
    FIRST = {"New_": 2, "Class_": 3, "PyFunc_": 2, "PyClass_": 2, "Closure_": 4}

    def names(self, node):
        """{attribute: value}, filled at once"""
        if isinstance(node, ast.Dict):
            node.values = list(map(self.visit, node.values))
            return node
        return self.visit(node)

    def visit_Call(self, node):
        name = getattr(node.func, "id", None)
        if name is None:
            node.func = self.visit(node.func)
        node.keywords = [ast.keyword(k.arg, self.visit(k.value)) for k in node.keywords]
        if name in self.FIRST:
            first = self.FIRST[name]
            plain = slice(first, None) if name != "New_" else slice(-1, None)
            node.args[:plain.start] = map(self.visit, node.args[:plain.start])
            node.args[plain] = map(self.names, node.args[plain])
            node.args[first:] = map(_thunk, node.args[first:])
            self.objects[node.args[0].value] = node
            return ast.Call(ast.Name("Ref_", ast.Load()), [node.args[0]], [])
        node.args = list(map(self.visit, node.args))
        if name == "Shared_":
            node.args[1:] = map(_thunk, node.args[1:])
            self.objects[node.args[0].value] = node
            return ast.Call(ast.Name("Ref_", ast.Load()), [node.args[0]], [])
        if name == "Set_" and self.refers(node):
            node.args = list(map(_thunk, node.args))
        return node

    def visit_Dict(self, node):
        before = len(self.objects)
        node.keys = list(map(self.visit, node.keys))
        node.values = list(map(self.visit, node.values))
        if len(self.objects) == before and not self.refers(node):
            return node
        pairs = [ast.Tuple([k, v], ast.Load()) for k, v in zip(node.keys, node.values)]
        return ast.Call(ast.Name("LaterDict_", ast.Load()),
                        [_thunk(ast.List(pairs, ast.Load()))], [])


_NS = None


def dec_text(text):
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        return _dec_text(text)
    finally:
        sys.set_int_max_str_digits(old)


def _dec_text(text):
    global _NS
    if _NS is None:
        _NS = _namespace()
    code = text
    held = _HELD.search(text) or any(
        isinstance(exprenc._NS.get(m[0]), type) for m in _VALUE.finditer(text))
    if held:
        lazy = _Lazy()
        body = lazy.visit(ast.parse(text, mode="eval")).body
        table = ast.Dict([ast.Constant(n) for n in lazy.objects],
                        list(map(_thunk, lazy.objects.values())))
        tree = ast.Expression(ast.Call(ast.Name("Holding_", ast.Load()),
                                       [table, _thunk(body)], []))
        code = compile(ast.fix_missing_locations(tree), "<recording>", "eval")
    _LATER.clear()
    v = _undot(eval(code, dict(_NS)))  # noqa: S307: our own text
    while _LATER:
        _LATER.pop(0)()
    return _undot_all(v) if held else v


def _undot_all(v):
    if type(v) is tuple:
        return tuple(map(_undot_all, v))
    if type(v) is list:
        v[:] = map(_undot_all, v)
    elif type(v) is dict:
        for k in v:
            v[k] = _undot_all(v[k])
    return _undot(v)


def _same(a, b):
    """Equal and of the same type (the caller compares the texts)."""
    if type(a) is not type(b):
        # each RR and CC makes its own mpf and mpc classes
        return type(a).__module__ == type(b).__module__ == "mpmath.ctx_mp_python" \
            and type(a).__name__ == type(b).__name__
    if isinstance(a, (mpmath.mpf, mpmath.mpc, ivmpf, types.FunctionType)) \
            or NUMERIC and NUMERIC.is_value(a):
        return True  # (nan, a function; the text comparison decides)
    r = a == b
    return r is True or (r is not False and bool(r) is True)


class Codec:
    """Encodes values, remembering the objects of one test (by identity)."""

    def __init__(self, objects=None, strict=False):
        self.strict = strict  # write every attribute that the text would lose
        # id of a generator -> (generator, its _Items, or the generator of
        # `numbered_symbols` that it passes on)
        self.given = {}
        self.memo = {}
        self.simple = {}  # id -> (object, whether it needs its state)
        # id -> (object, number) of the objects written with their state;
        # `objects` (number -> object) are known from the inputs
        self.refs = {id(v): (v, n) for n, v in (objects or {}).items()}
        self.next = NEW_DUMMY if objects is not None else 1

    def usual(self):
        """The same objects under the same numbers, written the usual way."""
        c = Codec()
        c.given, c.refs, c.next = self.given, self.refs, self.next
        return c

    has_numbers = staticmethod(re.compile(
        r"\b(New_|Shared_|Class_|PyFunc_|PyClass_|Closure_)\(").search)

    def number(self, v):
        if id(v) not in self.refs:
            self.refs[id(v)] = (v, self.next)
            self.next += 1
        return self.refs[id(v)][1]

    def needs_state(self, v):
        hit = self.simple.get(id(v))
        if hit is None:
            try:
                text = self._checked(_Text(), v)
                hit = v, self.strict and self._loses(v, dec_text(text))
            except Unencodable:
                hit = v, True
            self.simple[id(v)] = hit
        return hit[1]

    @staticmethod
    def _loses(v, back):
        """Whether some attribute of `v` is another one in `back`."""
        a, b = _attributes(v), _attributes(back)
        try:
            return a.keys() != b.keys() or any(
                x is not b[k] and _Text(Codec())._print(x) != _Text(Codec())._print(b[k])
                for k, x in a.items())
        except (Exception, RecursionError):  # noqa: BLE001
            return True

    def text(self, v):
        mutable = not isinstance(v, Basic) or isinstance(v, MatrixBase)
        if not mutable:
            hit = self.memo.get(id(v))
            if hit is not None:
                if isinstance(hit[1], Unencodable):
                    raise hit[1]
                return hit[1]
        old = sys.getrecursionlimit()
        digits = sys.get_int_max_str_digits()
        sys.setrecursionlimit(max(old, 20_000))
        sys.set_int_max_str_digits(0)
        held = class_state()
        try:
            out = self._text(v)
        except Unencodable as exc:
            if not mutable:
                self.memo[id(v)] = (v, exc)
            raise
        finally:
            set_class_state(held)
            sys.setrecursionlimit(old)
            sys.set_int_max_str_digits(digits)
        if not mutable and not self.has_numbers(out):
            self.memo[id(v)] = (v, out)
        return out

    def _text(self, v):
        if id(v) not in self.refs:
            try:
                if self.strict:
                    raise Unencodable("its state")
                return self._checked(_Text(), v)
            except Unencodable as exc:
                why = exc
        else:
            why = None
        # again, with the state of the objects that need it
        try:
            printer = _Text(self)
            text = self._guard(printer, v)
            shared = {i for i, n in printer.places.items() if n > 1}
            if shared:
                text = self._guard(_Text(self, shared), v)
        except Unencodable as exc:
            raise (exc if why is None or str(why).startswith("a sympy.") else why) from None
        if not self.has_numbers(text):
            try:
                if _Text(self)._print(dec_text(text)) == text:
                    return text
            except Exception:  # noqa: BLE001, S110
                pass
            raise why or Unencodable(f"a {type_path(type(v))}")
        return text

    def _guard(self, printer, v):
        params = sp.core.parameters.global_parameters
        saved = params.evaluate, params.distribute
        try:
            params.evaluate, params.distribute = True, True
            text = printer._print(v)
        except (Exception, RecursionError) as exc:  # noqa: BLE001
            if isinstance(exc, Unencodable):
                raise
            raise Unencodable(f"a {type_path(type(v))} whose state cannot be read "
                              f"({type(exc).__name__})") from None
        finally:
            params.evaluate, params.distribute = saved
        if len(text) > MAX_TEXT:
            raise Unencodable("a very large object")
        return text

    def _checked(self, printer, v):
        params = sp.core.parameters.global_parameters
        saved = params.evaluate, params.distribute
        try:
            params.evaluate, params.distribute = True, True
            text = printer._print(v)
            if len(text) > MAX_TEXT:
                raise Unencodable("a very large object")
            back = dec_text(text)
            if not _same(back, v):
                raise Unencodable(f"a {type_path(type(v))} that its args do not rebuild")
            if _Text()._print(back) != text:
                raise Unencodable(f"a {type_path(type(v))} that its args do not rebuild")
            if text.startswith("sympy.") and hasattr(v, "__dict__"):
                self._check_state(v, back)
                if type(v).__name__ in LOSE_STATE_OUTSIDE and self._loses(v, back):
                    raise Unencodable(f"a {type_path(type(v))} that its args do not rebuild")
        except Unencodable:
            raise
        except KeyError:
            raise Unencodable("a Wild with a Python function as a property") from None
        except (Exception, RecursionError) as exc:  # noqa: BLE001
            raise Unencodable(
                f"a {type_path(type(v))} whose text cannot be read back "
                f"({type(exc).__name__})") from None
        finally:
            params.evaluate, params.distribute = saved
        return text

    @staticmethod
    def _check_state(v, back):
        if type(v).__name__ in ("Polyhedron", "GrayCode"):  # (their methods change them)
            raise Unencodable(f"a {type_path(type(v))}")
        if type(v) is CoordSys3D and v._variable_names != back._variable_names:
            raise Unencodable("a CoordSys3D that its args do not rebuild")
        missing = {k for k in _attributes(v) if not k.startswith("_")} - set(_attributes(back))
        if missing:
            raise Unencodable(f"a {type_path(type(v))} that its args do not rebuild")

    def encode(self, v, depth=0):  # noqa: C901, PLR0911, PLR0912
        if depth > 40:
            raise Unencodable("a deeply nested container")
        t = type(v)
        if t is bool:
            return {"bool": v}
        if v is None:
            return {"none": None}
        if t is int:
            return {"int": _int_text(v)}
        if t is float:
            return {"float": repr(v)}
        if t is str:
            if len(v) > MAX_TEXT:
                raise Unencodable("a very large object")
            try:
                v.encode()
            except UnicodeEncodeError:
                raise Unencodable("a string that is not valid Unicode") from None
            return {"str": v}
        if t is complex:
            return {"complex": [repr(v.real), repr(v.imag)]}
        if t is bytes:
            return {"bytes": v.hex()}
        if t is io.TextIOWrapper:
            return {"file": _rest_of_file(v)}
        sub = lambda items: [self.encode(x, depth + 1) for x in items]  # noqa: E731
        if t is tuple:
            return {"tuple": sub(v)}
        if t is list:
            return {"list": sub(v)}
        if t is dict:
            return {"dict": [sub(kv) for kv in v.items()]}
        if t in (set, frozenset):
            return {"set" if t is set else "fset": sorted(sub(v), key=_set_key)}
        if t is slice:
            return {"slice": sub((v.start, v.stop, v.step))}
        if v is Ellipsis:
            return {"global": "builtins.Ellipsis"}
        if v is NotImplemented:
            return {"global": "builtins.NotImplemented"}
        if v is S:
            return {"global": "sympy.S"}
        if isinstance(v, Basic) and not isinstance(v, type):
            return {"expr": self.text(v)}
        if isinstance(v, UndefinedFunction):
            return {"expr": self.text(v)}
        if (name := mpmath_name(v)) is not None:
            return {"obj": ["mpmath", f"mpmath_({name!r})"]}
        if NUMERIC and (j := NUMERIC.encode(v)) is not None:
            return j
        if isinstance(v, types.BuiltinMethodType) and type(v.__self__) is list:
            # (`warns.append`, given to a function that calls it)
            return {"obj": [type_path(t), self.text(v)]}
        if isinstance(v, (type, types.FunctionType, types.BuiltinFunctionType)):
            name = global_name(v)
            if name is not None:
                return {"class" if isinstance(v, type) else "global": name}
            if isinstance(v, type) and (v in pysource.CLASSES or not is_test_module(
                    v.__module__) and not issubclass(v, Basic)):
                return {"obj": ["builtins.type", self.text(v)]}
            if isinstance(v, types.FunctionType):
                try:
                    return {"obj": ["builtins.function", self.text(v)]}
                except Unencodable as exc:
                    if str(exc) != "a builtins.function":
                        raise
            if isinstance(v, type):
                raise Unencodable("a class defined in the test file"
                                  if is_test_module(v.__module__)
                                  else f"the class {type_path(v)}")
            raise Unencodable("a Python function (a lambda or local helper)")
        if isinstance(v, enum.Enum):
            return {"global": f"{type_path(t)}.{v.name}"}
        g = _global_names().get(id(v))
        if g is not None and not isinstance(v, Domain):
            return {"global": g[1]}
        if isinstance(v, types.ModuleType):
            return {"global": v.__name__}
        if isinstance(v, types.MethodType):
            try:
                return {"obj": ["builtins.method", self.text(v)]}
            except Unencodable:
                raise Unencodable("a bound method as a value") from None
        if callable(v) and (name := global_name(v)):
            return {"global": name}
        if is_test_module(t.__module__) and t not in pysource.CLASSES:
            raise Unencodable("an object of a class defined in the test file")
        if isinstance(v, StdFactKB):
            raise Unencodable("a StdFactKB")
        return {"obj": [f"test.{t.__name__}" if t in pysource.CLASSES else type_path(t),
                        self.text(v)]}


def changed_arguments(c, ev, args, kwargs):
    """{position: what it is afterwards} for the lists, dicts, sets and
    files given to a function that changed them, and {name: ...} for the
    `warns.append` it has called. (What that adds is written sorted: SymPy
    warns about the items of a set.)"""
    out = {}
    first = 1 if ev["o"] in ("method", "setitem", "op") else 0
    if ev["o"] not in ("call", "method"):
        return out
    for i, v in enumerate(args[first:], first):
        if type(v) in (list, dict, set, io.StringIO):
            after = c.encode(v)
            if after != ev["a"][i]:
                out[str(i)] = after
    for k, v in kwargs.items():
        if isinstance(v, types.BuiltinMethodType) and type(v.__self__) is list:
            old = len(dec_text(ev["k"][k]["obj"][1]).__self__)
            if len(v.__self__) > old:
                new = [*v.__self__[:old], *sorted(v.__self__[old:], key=repr)]
                out[k] = c.encode(new.append)
    return out


def _rest_of_file(f):
    """What is left to read of an open text file, which stays where it is."""
    try:
        at = f.tell()
        text = f.read()
        f.seek(at)
        text.encode()
    except (OSError, ValueError) as exc:  # not for reading, closed, a pipe, ...
        raise Unencodable(f"a _io.TextIOWrapper ({type(exc).__name__})") from None
    if len(text) > MAX_TEXT:
        raise Unencodable("a very large object")
    if "\r" in text:  # its lines may end in other ways than "\n"
        raise Unencodable("a _io.TextIOWrapper with carriage returns")
    return text


def _set_key(j):
    text = dumps(j)
    return _INDEX.sub(r"\1", text), text


def _int_text(v):
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        return str(v)
    finally:
        sys.set_int_max_str_digits(old)


# Attributes that SymPy's constructors set on the class, for all its objects.
CLASS_STATE = [(FockStateFermionKet, "fermi_level", 0), (FockStateFermionBra, "fermi_level", 0),
               (FermionState, "fermi_level", 0)]


def class_state():
    return [getattr(c, name) for c, name, _ in CLASS_STATE]


def set_class_state(values):
    for (c, name, _), v in zip(CLASS_STATE, values):
        if getattr(c, name) is not v:
            setattr(c, name, v)


def settings():
    """SymPy's other global settings, where they are not the usual ones:
    `with dotprodsimp(True)` and the polys configuration."""
    from sympy.matrices.utilities import _dotprodsimp_state as dps
    from sympy.polys import polyconfig
    out = {}
    if dps.state is not None:
        out["dotprodsimp"] = dps.state
    changed = {k: v for k, v in sorted(polyconfig._current_config.items())
               if polyconfig._default_config[k] != v}
    if changed:
        out["polys"] = changed
    if mpmath.mp.prec != 53:
        out["mp_prec"] = mpmath.mp.prec
    if numbers._errdict["divide"]:
        out["seterr"] = True  # 0/0 raises
    data = resolve("sympy.tensor.tensor._tensor_data_substitution_dict")
    if data._substitutions_dict or data._substitutions_dict_tensmul:
        # the (deprecated) components set with `A.data = ...`
        try:
            out["tensor_data"] = [Codec().encode(dict(d)) for d in (
                data._substitutions_dict, data._substitutions_dict_tensmul)]
        except Unencodable:
            pass
    changed = {f"{c.__name__}.{name}": v for (c, name, usual), v in zip(
        CLASS_STATE, class_state()) if v != usual}
    if changed:
        out["class"] = {k: str(v) for k, v in changed.items()}
    if Printer._global_settings:
        out["printer"] = {k: v if isinstance(v, (bool, str, int, type(None))) else repr(v)
                          for k, v in sorted(Printer._global_settings.items())}
    return out


def assumed(facts):
    """The facts of `with assuming(...)`; True if they cannot be written."""
    try:
        return Codec().encode(set(facts))
    except Unencodable:
        return True


def apply_settings(ctx):
    global_assumptions.clear()
    if isinstance(facts := ctx.get("assuming"), dict):
        global_assumptions.update(decode(facts))
    numbers._errdict["divide"] = ctx.get("seterr", False)
    mpmath.mp.prec = ctx.get("mp_prec", 53)
    data = resolve("sympy.tensor.tensor._tensor_data_substitution_dict")
    for d, v in zip((data._substitutions_dict, data._substitutions_dict_tensmul),
                    ctx.get("tensor_data", ({"dict": []}, {"dict": []}))):
        d.clear()
        d.update(decode(v))
    from sympy.matrices.utilities import _dotprodsimp_state as dps
    from sympy.polys import polyconfig
    dps.state = ctx.get("dotprodsimp")
    polyconfig._current_config.update(polyconfig._default_config)
    polyconfig._current_config.update(ctx.get("polys", {}))
    changed = ctx.get("class", {})
    set_class_state([
        usual if (v := changed.get(f"{c.__name__}.{name}")) is None else int(v)
        for c, name, usual in CLASS_STATE])
    Printer._global_settings.clear()
    Printer._global_settings.update(ctx.get("printer", {}))


def dumps(v):
    return json.dumps(v, ensure_ascii=False, separators=(",", ":"))


def decode(j):  # noqa: C901, PLR0911, PLR0912
    """The value of `encode`'s output."""
    (tag, v), *_ = j.items()
    if tag in ("bool", "str"):
        return v
    if tag == "none":
        return None
    if tag == "int":
        old = sys.get_int_max_str_digits()
        sys.set_int_max_str_digits(0)
        try:
            return int(v)
        finally:
            sys.set_int_max_str_digits(old)
    if tag == "float":
        return float(v)
    if tag == "complex":
        return complex(float(v[0]), float(v[1]))
    if tag == "bytes":
        return bytes.fromhex(v)
    if tag == "file":
        return io.TextIOWrapper(io.BytesIO(v.encode()), encoding="utf-8", newline="\n")
    if tag == "tuple":
        return tuple(map(decode, v))
    if tag == "list":
        return list(map(decode, v))
    if tag == "dict":
        return {decode(k): decode(x) for k, x in v}
    if tag == "set":
        return set(map(decode, v))
    if tag == "fset":
        return frozenset(map(decode, v))
    if tag == "slice":
        return slice(*map(decode, v))
    if tag in ("global", "class"):
        return resolve(v)
    if tag == "expr":
        return dec_text(v)
    if tag == "obj":
        return dec_text(v[1])
    raise ValueError(tag)


# ---------------------------------------------------------------------------
# Dummy numbering

BASE_DUMMY = 7_310_000
# (`Dummy.as_dummy` and others make indices from hashes: they can be negative)
_INDEX = re.compile(r"(dummy_index=|New_\(|Class_\(|Shared_\(|Ref_\(|Count_\(|PyFunc_\(|PyClass_\(|Closure_\()"
                    r"(-?\d+)")
NEW_DUMMY = 1_000_000


def reset_counts():
    sp.Dummy._count = 0
    sp.Dummy._base_dummy_index = BASE_DUMMY
    frame = sys.modules.get("sympy.physics.vector.frame")
    if frame:
        frame.ReferenceFrame._count = BASE_DUMMY


# codegen.py names a result after `hash(expr)`.
_HASH_NAME = re.compile(r"\b(result|out)_(\d{10,})\b")


def any_order(outcome):
    """An event's outcome with the items of its dicts in one order, whatever
    the order was, and its objects without their numbers."""
    if isinstance(outcome, list):
        return [any_order(x) for x in outcome]
    if not isinstance(outcome, dict):
        return outcome
    out = {k: any_order(x) for k, x in outcome.items()}
    if isinstance(out.get("dict"), list):
        out["dict"].sort(key=dumps)
    if isinstance(out.get("expr"), str):
        out["expr"] = _any_order(out["expr"])
    if "obj" in out:
        out["obj"] = [x if i == 0 or not isinstance(x, str) else _any_order(x)
                      for i, x in enumerate(out["obj"])]
    return out


def unstable(line, why):
    """An event's line, labelled with why SymPy answers it differently. If
    only the order in dicts differs, the event keeps its outcome, and `u`
    says that this order says nothing."""
    ev = json.loads(line)
    if why == "dict order":
        return dumps({**ev, "u": True})
    return dumps({"o": ev["o"], "n": ev["n"], "x": ["unstable", why]})


def _any_order(text):
    if "{" not in text:
        return text

    class Order(ast.NodeTransformer):
        def visit_Call(self, node):
            self.generic_visit(node)
            if isinstance(node.func, ast.Name) and _INDEX.fullmatch(node.func.id + "(0") \
                    and isinstance(node.args[0], ast.Constant):
                node.args[0] = ast.Constant(0)
            return node

        def visit_Dict(self, node):
            self.generic_visit(node)
            pairs = sorted(zip(node.keys, node.values), key=lambda p: tuple(map(ast.dump, p)))
            node.keys, node.values = map(list, zip(*pairs)) if pairs else ([], [])
            return node

    return ast.dump(Order().visit(ast.parse(text, mode="eval")))


# the indices of the Dummies made while a test is recorded (see record.py)
SHOWN_DUMMY = re.compile(r"(?<!\d)731\d{4}(?!\d)")


def number_dummies(inputs, output):
    """Renumbers the Dummies of one event's JSON texts.

    A Dummy's index is a running count, so its value says only which came
    first. The Dummies of the inputs get 1, 2, ... in that order (sort_key
    looks at it), and the ones the call made get 1000000, ... in the order
    they appear in the output; the replayer numbers its own output the same
    way before it compares. The objects written with their state (`New_`) are
    numbered likewise in the inputs, where one number means one object. In
    the output they are numbered from 1 again: whether SymPy hands back the
    very object or an equal one depends on its caches. A name that ends in a
    hash value (`result_5397460570204848505`) gets 1, 2, ... in its place.
    """
    def kind(m):
        return {"dummy_index=": "Dummy", "Count_(": "frame"}.get(m[1], "object")

    hashes = {}
    inputs, output = (_HASH_NAME.sub(
        lambda m: f"{m[1]}_{hashes.setdefault(m[2], len(hashes) + 1)}", text)
        for text in (inputs, output))
    table = {}
    for k in ("Dummy", "frame", "object"):
        seen = sorted({int(m[2]) for m in _INDEX.finditer(inputs) if kind(m) == k})
        table.update({(k, str(i)): str(n) for n, i in enumerate(seen, 1)})
    inputs = _INDEX.sub(lambda m: m[1] + table[kind(m), m[2]], inputs)
    table = {k: v for k, v in table.items() if k[0] != "object"}
    count = {"Dummy": NEW_DUMMY, "frame": NEW_DUMMY, "object": 1}

    def new(m):
        k = kind(m)
        if (k, m[2]) not in table:
            table[k, m[2]] = str(count[k])
            count[k] += 1
        return m[1] + table[k, m[2]]

    output = _INDEX.sub(new, output)
    # a text may show the index of a Dummy of the inputs (C code's `i_7310005`)
    return inputs, SHOWN_DUMMY.sub(lambda m: table.get(("Dummy", m[0]), m[0]), output)
