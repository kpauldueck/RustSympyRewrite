"""Shared helpers for rsympy-core's differential vector generators.

A generator `oracle/gen_diff_<area>.py` builds vectors with `vector(...)`
and writes them with `write(area, vectors)` to `oracle/diff/core_<area>.json`;
`crates/rsympy-core/tests/diff_<area>.rs` replays them (see
`crates/rsympy-core/tests/common/mod.rs` and docs/PORTING.md).

Values are tagged JSON:

    {"expr": "<enc(e)>"}   a SymPy object
    {"bool": true}         {"none": null}
    {"int": "123"}         a Python int (as a string: it may be big)
    {"str": "..."}         {"float": "<repr(f)>"}
    {"tuple": [...]}       {"list": [...]}
    {"dict": [[k, v], ...]}  in iteration order
    {"error": "TypeError"} the exception class SymPy raised

`enc(e)` is `srepr(e, order='none')` (args in storage order, not printing
order) with undefined functions' assumptions and Wilds' `exclude` and `properties`
(see `PROPERTIES`) spelled out, so that
`dec(enc(e)) == e` holds; `enc` checks this for every value it encodes.
"""

import json
import pathlib
import random

import sympy as sp
from sympy.concrete.expr_with_limits import ExprWithLimits
from sympy.core.function import AppliedUndef, UndefinedFunction
from sympy.external.gmpy import GROUND_TYPES
from sympy.printing.repr import ReprPrinter

assert sp.__version__ == "1.14.0", sp.__version__
assert GROUND_TYPES == "python", "set SYMPY_GROUND_TYPES=python"

DIFF = pathlib.Path(__file__).parent / "diff"


def _mpmath_constant_memos():
    """The memo holders of mpmath's @constant_memo constants (pi, e, ln2,
    euler, ...): the decorated function, reached through the wrapper's
    closure."""
    import mpmath.libmp as libmp

    found = {}
    for mod in (libmp.libelefun, libmp.gammazeta):
        for name in dir(mod):
            g = getattr(mod, name)
            for cell in getattr(g, "__closure__", None) or ():
                f = cell.cell_contents
                if callable(f) and hasattr(f, "memo_prec"):
                    found[id(f)] = f
    return list(found.values())


_MEMOS = _mpmath_constant_memos()


def _mpmath_caches():
    """libmp's caches of computed values whose contents change the last
    guard bits of later results (rsympy-mpf's `clear_constant_cache`)."""
    from mpmath.libmp import gammazeta

    from mpmath import mp
    from mpmath.functions import bessel

    mp.stieltjes_cache = {}
    return [gammazeta.bernoulli_cache, gammazeta.zeta_int_cache,
            gammazeta.gamma_taylor_cache, mp._misc_const_cache,
            mp.stieltjes_cache, mp._tanh_sinh.standard_cache,
            mp._tanh_sinh.transformed_cache, mp._tanh_sinh.interval_count,
            bessel.bessel_zero.__defaults__[-1]]


_CACHES = _mpmath_caches()


def reset_mpmath():
    """mpmath as a fresh process has it: no memoized constants or values."""
    from mpmath.libmp import libelefun

    for f in _MEMOS:
        f.memo_prec = -1
        f.memo_val = None
    for cache in _CACHES + [libelefun.atan_taylor_cache, libelefun.log_int_cache]:
        cache.clear()


def fresh_state():
    """Reset everything that makes SymPy's answers depend on history: its
    caches, the factorint cache, all random streams, and mpmath's memoized
    constants (a constant memoized at a higher precision is truncated, not
    recomputed, so its last bits depend on what ran before)."""
    sp.core.cache.clear_cache()
    from sympy.core.random import seed
    from sympy.ntheory import factor_

    factor_.factor_cache.clear()
    random.seed(0)
    seed(0)
    for f in _MEMOS:
        f.memo_prec = -1
        f.memo_val = None
    for cache in _CACHES:
        cache.clear()


# The functions a Wild's `properties` can name in an encoding
# (`prop_<name>`); the Rust side is `rsympy_core::testing::wild_property`.
PROPERTIES = {
    "prop_is_Integer": lambda e: e.is_Integer,
    "prop_is_Symbol": lambda e: e.is_Symbol,
    "prop_is_Add": lambda e: e.is_Add,
    "prop_nonzero": lambda e: e != 0,
    "prop_is_positive": lambda e: e.is_positive,
}
_PROPERTY_NAMES = {id(f): name for name, f in PROPERTIES.items()}


class _Encoder(ReprPrinter):
    def _print_Wild(self, expr):
        text = self._print_Symbol(expr)
        extra = ""
        if expr.exclude:
            items = "".join(
                (x.__name__ if isinstance(x, type)
                 and not isinstance(x, UndefinedFunction)
                 else self._print(x)) + ", " for x in expr.exclude)
            extra += f", exclude=({items})"
        if expr.properties:
            items = "".join(_PROPERTY_NAMES[id(f)] + ", "
                            for f in expr.properties)
            extra += f", properties=({items})"
        head = f"Wild({expr.name!r}"
        assert text.startswith(head)
        return head + extra + text[len(head):]

    def _print_UndefinedFunction(self, expr):
        kw = "".join(f", {k}={v!r}" for k, v in sorted(expr._kwargs.items()))
        return f"Function({str.__repr__(expr.__name__)}{kw})"  # (a lark.Token is a str)

    def _print_Heaviside(self, expr):
        # srepr leaves out the second argument when it is 1/2
        return self.emptyPrinter(expr)


def _namespace():
    ns = {}
    exec("from sympy import *", ns)
    from sympy.core.symbol import Str
    from sympy.core.relational import (Equality, GreaterThan, LessThan,
                                       StrictGreaterThan, StrictLessThan,
                                       Unequality)
    from sympy.functions.elementary.miscellaneous import IdentityFunction
    from sympy.functions.elementary.piecewise import ExprCondPair
    from sympy.logic.boolalg import Exclusive, Xnor
    from sympy.functions.combinatorial.numbers import udivisor_sigma
    from sympy.logic.boolalg import Boolean
    from sympy.sets.fancysets import CartesianComplexRegion, PolarComplexRegion
    from sympy.sets.ordinals import (OmegaPower, Ordinal, OrdinalOmega,
                                     OrdinalZero)
    from sympy.sets.setexpr import SetExpr

    ns.update(udivisor_sigma=udivisor_sigma, Boolean=Boolean,
              PolarComplexRegion=PolarComplexRegion, OmegaPower=OmegaPower,
              Ordinal=Ordinal, OrdinalOmega=OrdinalOmega,
              OrdinalZero=OrdinalZero, SetExpr=SetExpr)
    ns.update(Str=Str, Equality=Equality, Unequality=Unequality,
              IdentityFunction=IdentityFunction,
              Xnor=Xnor, Exclusive=Exclusive,
              StrictLessThan=StrictLessThan, LessThan=LessThan,
              StrictGreaterThan=StrictGreaterThan, GreaterThan=GreaterThan,
              CartesianComplexRegion=CartesianComplexRegion,
              UniversalSet=sp.S.UniversalSet, ExprCondPair=ExprCondPair, true=sp.true, false=sp.false,
              EmptySet=sp.S.EmptySet, AccumulationBounds=sp.AccumBounds,
              **PROPERTIES)
    return ns


_NS = _namespace()


def _raw(cls):
    """`cls(*args)` without evaluation, as rsympy's testing::parse builds
    it: `_from_args` for Add and Mul, `Pow(b, e, evaluate=False)`, and
    `Basic.__new__` for everything else."""
    if cls in (sp.Add, sp.Mul):
        return lambda *args: cls._from_args(args)
    if cls is sp.Pow:
        return lambda b, e: sp.Pow(b, e, evaluate=False)
    if cls in (sp.Xor, sp.Equivalent, sp.Union, sp.Intersection):
        return _raw_argset(cls)
    if cls.__name__ == "IdentityFunction":
        return lambda: sp.S.IdentityFunction  # (tested with `is`)
    if cls in (sp.FiniteSet, sp.Dict):
        return _raw_with_elements(cls)
    if cls is sp.Subs:
        # (its __eq__ needs the `_expr` that __new__ sets; __new__ does not
        # evaluate, and `enc` checks that the args come back)
        return sp.Subs
    if cls in (sp.IndexedBase, sp.Indexed):
        # (likewise the assumptions they take from the label)
        return cls
    if cls is sp.ComplexRootOf:
        # (its __eq__ needs the `poly` and the `index`)
        return lambda f, i: cls._new(sp.PurePoly(f, greedy=False), int(i))
    if issubclass(cls, ExprWithLimits):
        return _raw_with_limits(cls)
    return lambda *args: sp.Basic.__new__(cls, *args)


def _raw_with_limits(cls):
    """Integral, Sum and Product get their `is_commutative` in `__new__`."""
    def build(*args):
        obj = sp.Basic.__new__(cls, *args)
        if args:
            obj.is_commutative = args[0].is_commutative
        return obj
    return build


def _raw_argset(cls):
    """Xor and Equivalent answer `.args` from the `_argset` frozenset their
    `__new__` sets (`ordered(_argset)`, which is how `enc` prints them), and
    Equivalent stores `(FiniteSet(*argset),)` as its `_args`. Union and
    Intersection only keep an `_argset` beside their args."""
    def build(*args):
        if cls is sp.Equivalent:
            obj = sp.Basic.__new__(cls, sp.FiniteSet(*args))
        else:
            obj = sp.Basic.__new__(cls, *args)
        obj._argset = frozenset(args)
        return obj
    return build


def _raw_with_elements(cls):
    """FiniteSet and Dict keep their elements in a frozenset (and a dict)
    beside their args."""
    def build(*args):
        obj = sp.Basic.__new__(cls, *args)
        if cls is sp.Dict:
            obj.elements = frozenset(args)
            obj._dict = dict(args)
        else:
            obj._args_set = set(args)
        return obj
    return build


_RAW_NS = {
    name: _raw(obj)
    if isinstance(obj, type) and issubclass(obj, sp.Basic)
    and not issubclass(obj, sp.Atom) and obj is not sp.Function else obj
    for name, obj in _NS.items()
}


def dec(text):
    """Rebuilds an object from `enc` output without evaluating it."""
    return eval(text, dict(_RAW_NS))


def enc(e):
    """The lossless encoding of a SymPy object (see the module docs)."""
    text = _Encoder({"order": "none"}).doprint(e)
    back = dec(text)
    if back != e or type(back) != type(e):
        raise AssertionError(f"encoding does not round-trip: {text}")
    return text


def value(v):
    """Tags a Python value for JSON."""
    if isinstance(v, bool):
        return {"bool": v}
    if v is None:
        return {"none": None}
    if isinstance(v, int):
        return {"int": str(v)}
    if isinstance(v, float):
        return {"float": repr(v)}
    if isinstance(v, str):
        return {"str": v}
    if isinstance(v, (sp.Basic, UndefinedFunction)) and not isinstance(v, type):
        return {"expr": enc(v)}
    if isinstance(v, tuple):
        return {"tuple": [value(x) for x in v]}
    if isinstance(v, list):
        return {"list": [value(x) for x in v]}
    if isinstance(v, dict):
        return {"dict": [[value(k), value(x)] for k, x in v.items()]}
    raise TypeError(f"no encoding for {type(v).__name__}: {v!r}")


def vector(op, args, fn, **params):
    """Runs `fn(*args)` from a fresh state and records the outcome.

    `args` are SymPy objects or plain values; `params` are extra JSON-able
    settings the Rust side needs (e.g. a precision), recorded verbatim.
    """
    vec = {"op": op, "args": [value(a) for a in args]}
    if params:
        vec["params"] = params
    fresh_state()
    # Call fn on fresh copies, as the Rust side does: SymPy objects cache
    # the facts they work out (obj._assumptions), so reusing an object
    # would make this answer depend on earlier vectors.
    args = [dec(enc(a)) if isinstance(a, sp.Basic) else a for a in args]
    try:
        out = fn(*args)
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
    else:
        vec["out"] = value(out)
    return vec


def write(area, vectors, doc, names=None, **fields):
    """Writes oracle/diff/core_<area>.json; `doc` says what it tests.

    `names` maps names to texts that the vectors hold as `@name@` (the later
    ones may hold earlier ones). `fields` go beside the vectors (`polys`: see
    polyrec.py)."""
    path = DIFF / f"core_{area}.json"
    body = {"doc": doc, "sympy": sp.__version__, "vectors": vectors,
            **fields}
    if names:
        body = {**body, "names": names}
    path.write_text(json.dumps(body, indent=1, ensure_ascii=False) + "\n")
    print(f"wrote {path} ({len(vectors)} vectors)")


__all__ = ["dec", "enc", "fresh_state", "value", "vector", "write",
           "AppliedUndef"]
