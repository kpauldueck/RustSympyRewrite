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
    {"set": [...]}          {"fset": [...]}    sorted by their text
    {"iter": [...], "done": bool}  what a generator gave, and whether it
                            was used up
    plus exprenc's bool, none, int, float, str, tuple, list, dict, error.

`encode(v)` raises `Unencodable(reason)` for anything else, and for objects
that do not come back equal from their text. Nothing is ever approximated.
"""

import builtins
import enum
import fractions
import json
import re
import sys
import types

import mpmath
import sympy as sp
from mpmath.ctx_iv import ivmpf
from sympy.combinatorics.permutations import Cycle, Permutation
from sympy.core.assumptions import StdFactKB
from sympy.core.basic import Basic
from sympy.core.function import UndefinedFunction
from sympy.core.singleton import S, Singleton
from sympy.external.pythonmpq import PythonMPQ
from sympy.matrices.matrixbase import MatrixBase
from sympy.polys.domains.domain import Domain
from sympy.polys.fields import FracElement, FracField
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.ddm import DDM
from sympy.polys.matrices.sdm import SDM
from sympy.polys.orderings import build_product_order
from sympy.polys.polyclasses import ANP, DMF, DMP
from sympy.polys.rings import PolyElement, PolyRing
from sympy.tensor.array import NDimArray

import exprenc

MAX_TEXT = 200_000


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


# ---------------------------------------------------------------------------
# text of SymPy objects

_KNOWN = {v for v in exprenc._NS.values() if isinstance(v, type)}


class _Text(exprenc._Encoder):
    """exprenc's encoder, plus the classes outside its namespace."""

    def _print(self, expr, **kwargs):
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
                return f"{type_path(t)}()"
        elif isinstance(expr, (int, str)) or expr is None:
            return repr(expr)
        elif type(expr) is tuple:
            return "(" + "".join(self._print(x) + ", " for x in expr) + ")"
        elif not isinstance(expr, (Basic, UndefinedFunction)):
            if isinstance(expr, type):
                if exprenc._NS.get(expr.__name__) is expr:
                    return expr.__name__
                name = global_name(expr)
                if name:
                    return name
            return _structured(expr, self._print)
        return super()._print(expr, **kwargs)

    def _generic(self, expr):
        return f"{type_path(type(expr))}({', '.join(map(self._print, expr.args))})"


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
        flat = [v[v._get_tuple_index(i)] for i in range(v._loop_size)] if v.shape else [v[()]]
        return f"{t.__name__}({_tuple(p(x) for x in flat)}, {tuple(v.shape)!r})"
    if t is Permutation:
        return f"Permutation({list(v.array_form)!r}, {v.size})"
    if t is Cycle:
        return f"Cycle_({dict(v)!r})"
    if t is sp.Poly:
        rep = v.rep
        if not hasattr(rep, "to_list"):
            raise Unencodable("a Poly over a generic domain")
        return (f"Poly({_nested(rep.to_list(), p)}, {_domain_text(rep.dom, p)}, "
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
    if isinstance(v, DMP):
        return f"DMP_({_nested(v.to_list(), p)}, {_domain_text(v.dom, p)}, {v.lev})"
    if isinstance(v, DMF):
        return f"DMF_({_nested(v.num, p)}, {_nested(v.den, p)}, {_domain_text(v.dom, p)}, {v.lev})"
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


class _Dotted:
    def __init__(self, path):
        self.path = path

    def __getattr__(self, name):
        return _Dotted(f"{self.path}.{name}")

    def __call__(self, *args):
        cls = resolve(self.path)
        return _build_generic(cls, [_undot(a) for a in args])


def _undot(v):
    return resolve(v.path) if isinstance(v, _Dotted) else v


def _namespace():
    from sympy.polys.domains import (CC, EX, EXRAW, GF, QQ, QQ_I, RR, ZZ,
                                     ZZ_I, AlgebraicField, ComplexField,
                                     RealField)
    from sympy.polys.domains.fractionfield import FractionField
    from sympy.polys.domains.gaussiandomains import (GaussianInteger,
                                                     GaussianRational)
    from sympy.polys.domains.polynomialring import PolynomialRing
    from sympy.core.containers import TupleKind
    from sympy.matrices.kind import MatrixKind
    from sympy.sets.sets import SetKind
    from sympy.tensor.array.ndim_array import ArrayKind

    def array(cls):
        return lambda flat, shape: cls(list(flat), shape)

    def algfield(dom, ext, alias):
        return AlgebraicField(dom, *ext, alias=alias)

    def poly_element(ring, terms):
        out = ring.zero
        for m, c in terms:
            dict.__setitem__(out, m, c)
        return out

    def poly(rep, dom, gens):
        return sp.Poly.new(DMP(rep, dom, len(gens) - 1), *gens)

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
            ns[name] = _rebuild(cls, ns[name])
    for cls in (sp.MutableDenseMatrix, sp.ImmutableDenseMatrix,
                sp.MutableSparseMatrix, sp.ImmutableSparseMatrix):
        ns[cls.__name__] = lambda r, c, flat, cls=cls: cls(r, c, list(flat))
    for name in ("ImmutableDenseNDimArray", "MutableDenseNDimArray",
                 "ImmutableSparseNDimArray", "MutableSparseNDimArray"):
        ns[name] = array(getattr(sp, name))
    ns.update(
        sympy=_Dotted("sympy"), ZZ=ZZ, QQ=QQ, ZZ_I=ZZ_I, QQ_I=QQ_I, EX=EX,
        EXRAW=EXRAW, GF_=lambda p, sym: GF(p, symmetric=sym),
        RR_=lambda prec: field(RealField, RR, prec),
        CC_=lambda prec: field(ComplexField, CC, prec),
        PolyDomain_=PolynomialRing, FracDomain_=FractionField,
        AlgField_=algfield,
        PolyRing_=lambda syms, dom, o: PolyRing(syms, dom, resolve(o)),
        FracField_=lambda syms, dom, o: FracField(syms, dom, resolve(o)),
        MPQ_=PythonMPQ, PolyElement_=poly_element,
        FracElement_=lambda f, n, d: f.raw_new(n, d),
        DMP_=DMP, DMF_=lambda n, d, dom, lev: DMF.new((n, d), dom, lev),
        ANP_=ANP, Poly=poly,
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
        Permutation=lambda af, size: Permutation(af, size=size),
        Cycle_=make_cycle)
    return ns


_NS = None


def dec_text(text):
    global _NS
    if _NS is None:
        _NS = _namespace()
    return _undot(eval(text, dict(_NS)))  # noqa: S307: our own text


def _same(a, b):
    """Equal and of the same type (the caller compares the texts)."""
    if type(a) is not type(b):
        # each RR and CC makes its own mpf and mpc classes
        return type(a).__module__ == type(b).__module__ == "mpmath.ctx_mp_python" \
            and type(a).__name__ == type(b).__name__
    if isinstance(a, (mpmath.mpf, mpmath.mpc, ivmpf)):
        return True  # (nan; the text comparison decides)
    r = a == b
    return r is True or (r is not False and bool(r) is True)


class Codec:
    """Encodes values, remembering the objects of one test (by identity)."""

    def __init__(self):
        self.memo = {}

    def text(self, v):
        mutable = not isinstance(v, Basic) or isinstance(v, MatrixBase)
        if not mutable:
            hit = self.memo.get(id(v))
            if hit is not None:
                if isinstance(hit[1], Unencodable):
                    raise hit[1]
                return hit[1]
        old = sys.getrecursionlimit()
        sys.setrecursionlimit(max(old, 20_000))
        try:
            out = self._text(v)
        except Unencodable as exc:
            if not mutable:
                self.memo[id(v)] = (v, exc)
            raise
        finally:
            sys.setrecursionlimit(old)
        if not mutable:
            self.memo[id(v)] = (v, out)
        return out

    def _text(self, v):
        printer = _Text({"order": "none"})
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
            if _Text({"order": "none"})._print(back) != text:
                raise Unencodable(f"a {type_path(type(v))} that its args do not rebuild")
            if text.startswith("sympy.") and hasattr(v, "__dict__"):
                self._check_state(v, back)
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
        missing = {k for k in v.__dict__ if not k.startswith("_")} - set(back.__dict__)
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
            return {"str": v}
        if t is complex:
            return {"complex": [repr(v.real), repr(v.imag)]}
        if t is bytes:
            return {"bytes": v.hex()}
        sub = lambda items: [self.encode(x, depth + 1) for x in items]  # noqa: E731
        if t is tuple:
            return {"tuple": sub(v)}
        if t is list:
            return {"list": sub(v)}
        if t is dict:
            return {"dict": [sub(kv) for kv in v.items()]}
        if t in (set, frozenset):
            return {"set" if t is set else "fset": sorted(sub(v), key=dumps)}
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
            if is_test_module(v.__module__) and v.__bases__ != (
                    sp.core.function.AppliedUndef,):
                raise Unencodable("a class defined in the test file")
            return {"expr": self.text(v)}
        if isinstance(v, (type, types.FunctionType, types.BuiltinFunctionType)):
            name = global_name(v)
            if name is not None:
                return {"class" if isinstance(v, type) else "global": name}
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
            raise Unencodable("a bound method as a value")
        if callable(v) and (name := global_name(v)):
            return {"global": name}
        if is_test_module(t.__module__):
            raise Unencodable("an object of a class defined in the test file")
        if isinstance(v, (dict, list, tuple, set, str, int, float)) and not isinstance(
                v, (PolyElement, SDM, DDM, Cycle)):
            raise Unencodable(f"a {type_path(t)}")
        if isinstance(v, StdFactKB):
            raise Unencodable("a StdFactKB")
        return {"obj": [type_path(t), self.text(v)]}


def _int_text(v):
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        return str(v)
    finally:
        sys.set_int_max_str_digits(old)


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
_INDEX = re.compile(r"dummy_index=(\d+)")
NEW_DUMMY = 1_000_000


def number_dummies(inputs, output):
    """Renumbers the Dummies of one event's JSON texts.

    A Dummy's index is a running count, so its value says only which came
    first. The Dummies of the inputs get 1, 2, ... in that order (sort_key
    looks at it), and the ones the call made get 1000000, ... in the order
    they appear in the output; the replayer numbers its own output the same
    way before it compares.
    """
    seen = sorted({int(i) for i in _INDEX.findall(inputs)})
    table = {str(i): str(n) for n, i in enumerate(seen, 1)}
    inputs = _INDEX.sub(lambda m: "dummy_index=" + table[m[1]], inputs)

    def new(m):
        if m[1] not in table:
            table[m[1]] = str(NEW_DUMMY + len(table) - len(seen))
        return "dummy_index=" + table[m[1]]

    return inputs, _INDEX.sub(new, output)
