"""Differential vectors for `sympy.simplify.hyperexpand`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_hyperexpand.py

Writes oracle/diff/core_hyperexpand.json, replayed by
crates/rsympy-core/tests/diff_hyperexpand.rs: the residue classes and
invariants of the function descriptors, the order reduction, the plans, the
search for an origin with the formula it finds, every formula of the
collections, the recognised special sums, and whole expansions.

A Hyper_Function is written as `(ap, bq)`, a G_Function as
`(an, ap, bm, bq)`, and an operator as `(class name, arguments)`: they are
recorded while SymPy makes them. The module's own Dummies become Symbols.
"""

import itertools
import sys

from sympy import (Dummy, Float, I, Matrix, Rational, S, Symbol, cos, exp_polar, log, pi,
                   simplify, sin, sqrt, symbols)
from sympy.functions.special import hyper as special

import exprenc
from exprenc import vector, write

H = sys.modules["sympy.simplify.hyperexpand"]
# classes of the formulae that `from sympy import *` does not have
exprenc._RAW_NS.update({k: exprenc._raw(v) for k, v in vars(special).items()
                        if k.startswith("HyperRep_") or k == "TupleArg"})
HF, GF = H.Hyper_Function, H.G_Function
a, b, c, x, y, z = symbols("a b c x y z")
n = Symbol("n", integer=True)
half, third = S.Half, S.One / 3
AT = Rational(7, 3)  # where the polynomial of a ReduceOrder is compared

COLLECTION = H.FormulaCollection()
FORMULAE = [f for k in (COLLECTION.symbolic_formulae, COLLECTION.concrete_formulae)
            for v in k.values() for f in (v if isinstance(v, list) else v.values())]
MEIJER = [f for v in H.MeijerFormulaCollection().formulae.values() for f in v]


# ---------------------------------------------------------------------------
# operators as (class name, arguments)

def plain(v):
    return [S(t) for t in v] if hasattr(v, "__iter__") else v


def record_init(cls):
    init = cls.__init__

    def new_init(self, *args):
        init(self, *args)
        args = [S(args[0])] if len(args) == 1 else [plain(v) for v in args]
        self.recorded = (cls.__name__, args)
    cls.__init__ = new_init


for name in ("MultOperator", "ShiftA", "ShiftB", "UnShiftA", "UnShiftB",
             *(f"Meijer{u}Shift{k}" for u in ("", "Un") for k in "ABCD")):
    record_init(getattr(H, name))


POLY = H.Poly


class RecordPoly:
    """Poly, which also keeps the last expression it was made from."""

    last = None

    def __new__(cls, e, *gens, **kw):
        RecordPoly.last = e
        return POLY(e, *gens, **kw)


def record_reduce(new):
    def wrapped(*args):
        op = new(*args)
        if op is not None:
            p = S(RecordPoly.last).xreplace({H._x: AT})
            op.recorded = ("ReduceOrder", [op._a, op._b, p])
        return op
    return wrapped


H.Poly = RecordPoly
H.ReduceOrder.__new__ = staticmethod(record_reduce(H.ReduceOrder.__new__))
H.ReduceOrder._meijer = classmethod(
    lambda cls, *args, _old=H.ReduceOrder._meijer.__func__:
    record_reduce(_old)(cls, *args))


def ops(l):
    return [o.recorded for o in l]


def op(o):
    return None if o is None else o.recorded


def hf(f):
    return tuple(list(p) for p in f.args)


def F(p):
    return HF(*p)


def G(p):
    return GF(*p)


# ---------------------------------------------------------------------------
# formulae

def named(e):
    return e.xreplace({d: Symbol(d.name) for d in e.atoms(Dummy)})


def entries(m):
    return [named(e) for e in m]


def formula(f):
    return ([[named(e) for e in p] for p in f.func.args],
            [named(s) for s in f.symbols],
            entries(f.B), entries(f.C), entries(f.M))


def candidates(f):
    """The functions of the origins `lookup_origin` tries, best first."""
    made = []
    init = H.Formula.__init__

    def new_init(self, func, *args):
        made.append(hf(func))
        raise StopIteration
    H.Formula.__init__ = new_init
    try:
        got = COLLECTION.lookup_origin(f)
        return None if got is None else [[named(e) for e in p] for p in got.func.args]
    except StopIteration:
        return [list(p) for p in made[0]]
    finally:
        H.Formula.__init__ = init


def lookup(f):
    got = COLLECTION.lookup_origin(f)
    return None if got is None else formula(got)


def instantiations(f, func):
    return [[(named(k), v) for k, v in r.items()] for r in f.find_instantiations(func)]


def coefficient(func):
    class Found(Exception):
        pass

    def apart(e, t):
        raise Found(e.xreplace({t: Symbol("t")}))
    old, H.apart = H.apart, apart
    try:
        return H.try_lerchphi(func)
    except Found as e:
        return e.args[0]
    finally:
        H.apart = old


def match(f, func):
    r = f._matcher(func)
    return None if r is None else ([(named(k), v) for k, v in r[0].items()], hf(r[1]))


def shifted_sum(func, z):
    r = H.try_shifted_sum(func, z)
    return None if r is None else (hf(r[0]), ops(r[1]), S(r[2]))


def buckets(g):
    return tuple([(k, v) for k, v in d.items()] for d in g.compute_buckets())


# ---------------------------------------------------------------------------
# whole expansions: (upper, lower) parameters and the argument

F0 = third / 2
WHOLE = [
    # 1F0 and 2F1 with elementary answers
    (((third,), ()), z), (((-half,), ()), x * y), (((x + 1,), ()), z**2),
    (((1, 1), (2,)), z**3), (((1, 1), (3,)), z), (((1, 2), (4,)), z), (((2, 2), (3,)), z),
    (((half, 1), (half + 1,)), z**2), (((half, 1), (half + 2,)), z),
    (((half, 2), (half + 2,)), z), (((half, half), (half + 1,)), z),
    (((half, half), (half + 2,)), -z), (((-half, half), (half + 1,)), z),
    (((1, 1), (half,)), z), (((1, 1), (half + 1,)), z), (((1, 2), (half,)), z),
    (((third, -third), (half,)), z), (((third, 1 - third), (half,)), z),
    (((third, 2 - third), (half + 1,)), z), (((third, third + half), (half,)), z),
    (((third, third + half), (2 * third,)), z), (((third, third + half), (2 * third + 1,)), z),
    (((third, third + half), (half + 1,)), z), (((F0, F0 + half), (2 * F0 + 2,)), z),
    (((x, x + half), (half,)), z), (((x, x + half), (2 * x,)), z),
    (((x, x + half), (2 * x + 1,)), z**2), (((x, 1 - x), (half,)), z),
    (((x, -x), (half,)), z), (((-x, x + 1), (half + 1,)), z),
    (((half, half), (1,)), z), (((-half, half), (1,)), z), (((-half, -half), (1,)), z),
    (((half, half + 1), (1,)), z), (((half, half), (2,)), z), (((half + 1, half + 1), (1,)), z),
    # 3F2 and more
    (((1, 1, 1), (2, 2)), z), (((1, 1, 1, 1), (2, 2, 2)), z), (((1, 1, 2), (3, 3)), z),
    (((1, half, half), (half + 1, half + 1)), z), (((1, x), (x + 1,)), z),
    (((1, x, x), (x + 1, x + 1)), z), (((1, x, y), (x + 1, y + 1)), z),
    (((2, x), (x + 1,)), z), (((1, third), (third + 1,)), z), (((1, third), (third + 2,)), z),
    (((2, 2), (1,)), z), (((2, 3), (1,)), z), (((x + 1, 2), (x, 1)), z),
    (((-half, 1, half), (half + 1, 2)), z), (((half, 1, 1), (half + 1, 2)), z),
    (((x, y), (a,)), z), (((third, half), (half + third,)), z), (((x, y, 3), (a, 1)), z),
    (((third,), (half - third, F0)), z), (((x, 2), (y, 1)), z),
    # 0F1, 1F1
    (((), ()), -z), (((), (half,)), z), (((), (half + 1,)), -z**2 / 4), (((), (half + 2,)), z),
    (((), (-half,)), z), (((), (1,)), -z), (((), (2,)), z), (((), (3,)), z**2),
    (((), (x,)), z), (((), (x + 1,)), -z), (((), (x - 1,)), z), (((), (third,)), z),
    (((1,), (2,)), z), (((1,), (3,)), z), (((half,), (half + 1,)), -z**2),
    (((half,), (half + 2,)), z), (((1,), (half,)), z), (((1,), (half + 1,)), -z),
    (((half,), (1,)), z), (((half,), (2,)), z), (((half,), (3,)), z), (((half + 1,), (2,)), z),
    (((x,), (x + 1,)), z), (((x,), (x + 2,)), -z), (((x,), (2 * x,)), z), (((1,), (x,)), z),
    (((2,), (x,)), z), (((x + 1,), (x,)), z), (((x + 2,), (x,)), z), (((x,), (y,)), z),
    (((third,), (third + 1,)), z), (((third,), (2 * third,)), z), (((third,), (2 * third + 1,)), z),
    # 0F2 ... 2F3
    (((), (half, 1)), z), (((), (1, 1)), z), (((), (x, x + half)), z),
    (((), (half, x, x + half)), z), (((), (S(1) / 4, half, S(3) / 4)), z),
    (((), (half, S(3) / 4, S(5) / 4)), z), (((), (S(5) / 4, half + 1, S(7) / 4)), z**4),
    (((1,), (S(3) / 4, S(5) / 4)), z), (((1,), (half, half)), z), (((1,), (2, 2)), z),
    (((half,), (half + 1, 1)), z), (((half,), (1, 1)), z), (((half,), (half + 1, half + 1)), z),
    (((S(1) / 4,), (half, S(5) / 4)), z), (((S(3) / 4,), (half + 1, S(7) / 4)), -z**2),
    (((x,), (x + 1, half)), z), (((x,), (x + half, 2 * x)), z), (((half,), (x, 1 - x)), z),
    (((half,), (x, 2 - x)), z), (((half,), (x, -x)), z),
    (((1, 1), (2, 2)), z), (((1, 1), (2, 2, half + 1)), z), (((1, 1), (2, 2, 2)), z),
    (((1, x), (2, x + 1)), z), (((1, 1), (2, 3)), z), (((2, 2), (1, 1)), z),
    (((2,), (1,)), z), (((3,), (1, 1)), z), (((x, 1), (x + 1, 2, 2)), z),
    # Floats, complex parameters, arguments that are special
    (((Float("0.5"),), (Float("1.5"),)), z), (((Float("0.5"), 1), (Float("1.5"),)), z),
    (((1 + I,), (2 + I,)), z), (((I, 1), (1 + I,)), z), (((1 + I,), ()), z),
    (((x, y), (a,)), S(1)), (((1, 2), (5,)), S(1)), (((half, third), (2,)), S(1)),
    (((half, half), (half + 1,)), S(1)), (((1, 1), (half + 2,)), S(1)), (((x, 1), (y,)), S(1)),
    (((x,), (y,)), S(0)), (((1, 1), (2,)), half), (((1, 1), (2,)), S(2)), (((1, 1), (2,)), I),
    (((half, 1), (half + 1,)), S(1) / 4), (((), (half,)), S(-4)), (((1,), ()), S(3)),
    (((half, half), (1,)), half), (((1, 1, 1), (2, 2)), half), (((1, 1, 1), (2, 2)), S(1)),
    (((1, 1), (2,)), exp_polar(I * pi) * z), (((third,), ()), exp_polar(2 * I * pi) * z),
    (((half,), (half + 1,)), exp_polar(I * pi) * z**2), (((x,), (x + 1,)), exp_polar(-I * pi) * z),
    # polynomials, shifted sums: these simplify
    (((-2,), (half,)), z), (((-1, x), (y,)), z), (((-3, 2), (1,)), z), (((0, x), (y,)), z),
    (((), (-1,)), z), (((3, x), (2, y)), z), (((2, half), (3, half + 1)), z),
    (((1, half), (3, half + 1)), z), (((2,), (3, half + 1)), z), (((x, y), (1 + x - y,)), S(-1)),
]

GWHOLE = [
    ([], [], [0], []), ([], [], [x], []), ([1, 1], [], [1], [0]), ([1, 1], [], [1], [1]),
    ([], [], [half], [0]), ([], [], [0], [half]), ([], [], [x], [-x]), ([], [], [x], [y]),
    ([], [], [0], [0]), ([], [], [1], [0]), ([1], [], [], [0]), ([], [1], [0], []),
    ([half], [], [0], []), ([x], [], [0], []), ([x], [], [y], []),
    ([0], [], [0], []), ([1], [], [half], [0]), ([1], [], [1], [0]), ([1], [], [x], [0]),
    ([half], [], [0], [-half]), ([1, half], [], [half], [0]),
    ([half, 1], [], [half], [half]), ([1, 1], [], [half], [0]),
    ([], [half], [0], [0]), ([], [half + 1], [0], []), ([], [2], [0], []), ([], [x], [0], []),
    ([], [x + 1], [x], []), ([], [x + 2], [x], []), ([], [x], [half], [0]),
    ([], [], [0, half], []), ([], [], [x, x + half], []), ([], [], [x, y], []),
    ([], [], [third, -third], []), ([], [], [third, 0], []), ([], [], [0, third], [half]),
    ([], [], [0], [third, 2 * third]), ([], [], [third], [0, half]),
    ([half], [], [0], [third, -third]), ([half], [], [third, -third], []),
    ([], [half], [third, -third], []), ([1], [], [half], [0, 0]), ([1], [], [x], [0, 0]),
    ([1], [], [half], [-half, 0]),
    ([0, 1], [], [half], [0]), ([0, 2], [], [], [-1, 1]),
    ([0], [1], [0], [0]), ([1], [half], [half], [0]),
    ([third], [1], [0], [half]), ([1, 1], [2], [1], [0]), ([1, 1], [2, 2], [1], [0]),
    ([half, half], [], [0], [0]), ([half, half], [], [0], [half]), ([0, half], [], [0], [-half]),
    ([half], [half], [0], [0]),
    # the direct formulae
    ([x], [], [y, x], []), ([half], [], [0, half], []), ([1], [], [1, half], []),
    ([0], [], [0, 0], []), ([x], [], [x, x, x - half], []), ([half], [], [0, half, half], []),
    ([1], [], [1, half, 1], []),
    # confluent ones: these need residues
    ([], [1, 1], [0, 0], []), ([], [3, 1], [0, 0], []), ([1, 1], [], [], [0, 0]),
    ([], [2], [0, 0], []), ([], [], [0, 0], []), ([], [], [0, 1], []),
]


def whole(v):
    """Whole expansions, and the ways to ask for them."""
    def add(e, *kw):
        def call(e, allow, rewrite, place):
            H._collection = H._meijercollection = None
            return H.hyperexpand(e, allow_hyper=allow, rewrite=rewrite, place=place)
        v.append(vector("hyperexpand", [S(e), *kw], call))

    default = (False, "default", None)
    for (ap, bq), arg in WHOLE:
        add(special.hyper([S(e) for e in ap], [S(e) for e in bq], arg), *default)
    for g in GWHOLE:
        g = [[S(e) for e in p] for p in g]
        add(special.meijerg(*g, z), *default)
    few = [((half,), (half + 1,)), ((1, 1), (2,)), ((half, half), (half + 1,)), ((), (half,)),
             ((third, third + half), (half,)), ((half, 1), (half + 1,)), ((x, x + half), (2 * x,))]
    for (ap, bq), rewrite in itertools.product(few, (None, "nonrep", "nonrepsmall", "exp")):
        add(special.hyper([S(e) for e in ap], [S(e) for e in bq], z), False, rewrite, None)
    for g in ([[1, 1], [], [1], [0]], [[1], [], [], [0]], [[0, 1], [], [half], [0]],
              [[0, 2], [], [], [-1, 1]], [[x, y], [], [a], [b]],
              [[1], [], [x], [0, 0]], [[third], [1], [0], [half]]):
        g = special.meijerg(*[[S(e) for e in p] for p in g], z)
        for allow, place in ((True, None), (False, S(0)), (False, S.ComplexInfinity)):
            add(g, allow, "default", place)
        add(g, True, "nonrep", None)
    h = special.hyper([half], [half + 1], -z)
    k = special.hyper([1, 1], [2], z)
    for e in (h * k, h**2 + 1, sin(h) + k * x, k / h, Matrix([[1]])[0], x, special.hyper([1], [2], h),
              k * 2, special.meijerg([], [], [0], [], z**2), special.meijerg([], [], [0], [], 1 / z),
              special.meijerg([1, 1], [], [1], [0], 2), special.meijerg([], [], [half], [0], z**2 / 4),
              special.meijerg([], [], [half], [0], (z / 2)**2), special.meijerg([1], [], [1], [0], S(1)),
              special.meijerg([half], [], [0], [0], exp_polar(I * pi) * z),
              special.meijerg([x], [y], [a], [b], S(1))):
        add(e, *default)


NUMBERS = [S(0), S(1), S(-1), S(5), half, -half, Rational(7, 2), third, Rational(-5, 3),
           Float("1.0"), Float("0.25"), Float("-1.5"), I, 1 + I, 2 * I + Rational(7, 3)]
SYMBOLIC = [x, x + 1, x - Rational(5, 2), 2 * x + 3, n, n + half, x + y + 2, -x + third,
            x * y + 4, sqrt(2) + 3, pi - 4, x / 2 + 5, sqrt(2), Float("0.5") + x + 2,
            x + 1 + 2 * I, a**2 - 3]

HYPER = [((), ()), ((1,), ()), ((half,), (Rational(3, 2),)), ((1, 1), (2,)),
         ((-2, 3), (half,)), ((-2, -1, third), (1, 2)), ((half, third, -half, -2), (1, 2)),
         ((x, y), (x + 1,)), ((x + 1, x), (x + 2, y)), ((0, 1), (2,)), ((1, 2), (-1,)),
         ((1, 2), (0,)), ((2, half), (2,)), ((3, half), (2, Rational(5, 2))), ((n,), (n + 1,)),
         ((1 + I, 2), (3 + I,)), ((S(1) / 4, S(3) / 4), (half,)), ((x * (y + 1),), (2,)),
         ((third, third, third), (Rational(4, 3), Rational(7, 3))),
         ((Float("0.5"), 1), (Rational(3, 2),)), ((5, 7), (3, 4)), ((2, 4, 6), (2, 3, 9)),
         ((x + 5, 2), (x + 1, x + 7)), ((-3, half), (-5,)), ((-3,), (-1, 2)),
         ((-2, x), (x + 3,)), ((-4, 1, x), (y, 3))]

# (target, origin) with parameters that differ by integers, and some that do
# not or cross each other
PLANS = [(((k,), ()), ((o,), ())) for k in (1, 2, 4, -1, 0) for o in (1, 3, half)]
PLANS += [
    (((), (k,)), ((), (o,))) for k in (1, 3, half, Rational(-5, 2)) for o in (2, half, 0)]
PLANS += [
    (((half, 3), (Rational(5, 2), 5)), ((Rational(-1, 2), 1), (half, 4))),
    (((half, 1), (Rational(1, 2), 4)), ((Rational(5, 2), 3), (Rational(7, 2), 5))),
    (((1, 1), (2,)), ((1, 1), (2,))),
    (((3, 4), (6,)), ((1, 1), (2,))),
    (((1, 1), (2,)), ((3, 4), (6,))),
    (((5, 1), (6,)), ((1, 5), (7,))),
    (((2, 3), (1,)), ((1, 1), (2,))),
    (((1, 1), (2,)), ((3, 1), (2,))),
    (((x + 2, y), (x + 4,)), ((x, y + 1), (x + 1,))),
    (((x + 2,), (y - 1,)), ((x,), (y + 2,))),
    (((x, y), (x + 3,)), ((x + 1, y), (x + 2,))),
    (((x,), ()), ((y,), ())),
    (((x, x + 1), (x + 5,)), ((x + 2, x + 1), (x + 3,))),
    (((third, half), (x,)), ((third + 1, half - 2), (x + 3,))),
    (((third, half), (x, 3)), ((third + 1, half - 2), (x + 3, 2))),
    (((1 + I,), (2 + 3 * I,)), ((3 + I,), (3 * I - 1,))),
    (((half,), (1, half + 2)), ((half,), (3, half + 1))),
    (((half, half), (1,)), ((half + 1, half - 1), (2,))),
    (((-1, 2), (4,)), ((-3, 2), (4,))),
    (((-1,), (1,)), ((1,), (1,))),
    (((1, 2), (3,)), ((1, 2), (3, 4))),
    (((a + b, 2), (a + b + 3, 3)), ((a + b + 1, 1), (a + b + 2, 2))),
]

GS = [([1, 3, 2, S(3) / 2], [1 + y, y, 2, y + 3], [2], [y]), ([], [], [], []),
      ([a], [], [a, a, a - half], []), ([half], [1], [0, half], [Rational(3, 2)]),
      ([x + 2, x], [y], [x, x + 3], [y + 4, y + 1]), ([1, 1], [], [0], [0]),
      ([2], [1, 3], [1, 4], [2, 5]), ([1 + I, I], [], [2 * I, half], []),
      ([0, -3], [half + 4, half], [5, 1, 3], [-1, -7, half])]

GPLANS = [
    (([1], [2], [0], [half]), ([1], [2], [0], [half])),
    (([half], [1], [0], [2]), ([Rational(5, 2)], [3], [-2], [0])),
    (([half], [1], [0], [Rational(5, 3)]), ([Rational(-3, 2)], [-1], [3], [Rational(8, 3)])),
    (([1], [], [0], []), ([3], [], [2], [])),
    (([0], [], [2], []), ([3], [], [1], [])),
    (([1], [], [0], []), ([half], [], [0], [])),
    (([x], [y], [x + third], [y + half]),
    ([x + 2], [y - 1], [x + third - 1], [y + half + 2])),
    (([x, y], [], [a, b], []), ([x + 1, y - 1], [], [a + 1, b - 2], [])),
    (([1, half], [2], [0, third], [5]), ([-1, half + 1], [1], [1, third], [7])),
    (([half, half], [], [0, 0], []), ([half + 1, half], [], [-1, 1], [])),
]


def main():
    v = []

    def add(name, args, fn):
        v.append(vector(name, args, fn))

    for e in NUMBERS + SYMBOLIC:
        add("mod1", [e], H._mod1)

    hs = [tuple([S(e) for e in p] for p in f) for f in HYPER]
    for f in hs:
        add("new", [f], lambda f: hf(F(f)))
        add("invariants", [f], lambda f: F(f).build_invariants())
        add("suitable", [f], lambda f: F(f)._is_suitable_origin())
        add("reduce_order", [f], lambda f: (lambda r: (hf(r[0]), ops(r[1])))(
            H.reduce_order(F(f))))
        add("shifted_sum", [f, z], lambda f, z: shifted_sum(F(f), z))
        add("polynomial", [f, z], lambda f, z: H.try_polynomial(F(f), z))
        add("lerchphi", [f], lambda f: coefficient(F(f)))
    for f in [((1, half), (3, half)), ((1, 1), (3,)), ((3, half), (5, Rational(3, 2))),
              ((4, x), (4, y)), ((1, x), (2, x + 1)), ((2, 1, half), (3, half + 2)),
              ((1, 1, 1), (2, 2)), ((-3, half), (x,)), ((-2, 5, x), (y, -4))]:
        f = tuple([S(e) for e in p] for p in f)
        add("shifted_sum", [f, z], lambda f, z: shifted_sum(F(f), z))
        add("polynomial", [f, z], lambda f, z: H.try_polynomial(F(f), z))
        add("lerchphi", [f], lambda f: coefficient(F(f)))

    plans = [tuple(tuple([S(e) for e in p] for p in f) for f in q) for q in PLANS]
    for t, o in plans:
        add("difficulty", [t, o], lambda t, o: S(F(t).difficulty(F(o))))
        add("plan", [t, o, z], lambda t, o, z: ops(H.devise_plan(F(t), F(o), z)))

    gs = [tuple([S(e) for e in p] for p in g) for g in GS]
    for g in gs:
        add("buckets", [g], lambda g: buckets(G(g)))
        add("reduce_order_meijer", [g], lambda g: (lambda r: (hf(r[0]), ops(r[1])))(
            H.reduce_order_meijer(G(g))))
    for fro, to in GPLANS:
        fro, to = (tuple([S(e) for e in p] for p in g) for g in (fro, to))
        add("plan_meijer", [fro, to, z],
            lambda f, t, z: ops(H.devise_plan_meijer(G(f), G(t), z)))
        add("plan_meijer", [to, fro, z],
            lambda f, t, z: ops(H.devise_plan_meijer(G(f), G(t), z)))

    pairs = [(2, 0), (3, 1), (1, 3), (x + 3, x), (x, x + 1), (x, y), (half + 2, half),
             (half, half - 3), (4, 4), (-1, -3), (5 + I, 2 + I), (n + 2, n), (x + 1, x)]
    for p, q in pairs:
        p, q = S(p), S(q)
        add("ReduceOrder", [p, q], lambda p, q: op(H.ReduceOrder(p, q)))
        add("meijer_minus", [p, q], lambda p, q: op(H.ReduceOrder.meijer_minus(p, q)))
        add("meijer_plus", [p, q], lambda p, q: op(H.ReduceOrder.meijer_plus(p, q)))
    for k, e in itertools.product(("ShiftA", "ShiftB"), (S(0), S(1), x, half)):
        add("shift", [k, e], lambda k, e: op(getattr(H, k)(e)))
    for (ap, bq), k in itertools.product(
            [([1, half], [2]), ([2, half], [2]), ([x], [x - 1]), ([x, 3], [y, 1]),
             ([3, x], [2, x]), ([5, 0], [-1]), ([x, y], [x + 1, y])], "AB"):
        ap, bq = [S(e) for e in ap], [S(e) for e in bq]
        for i, arg in itertools.product((0, 1), (z, S(0))):
            add("unshift", [k, ap, bq, i, arg],
                lambda k, *r: op(getattr(H, "UnShift" + k)(*r)))
    for g, k, i in itertools.product(
            [([1], [2], [3], [4]), ([x], [x + 1], [x + 2], [x - 1]), ([half], [0], [0], [2]),
             ([2, 3], [half], [1, 3], [half + 1, 0])], "ABCD", (0, 1)):
        g = [[S(e) for e in p] for p in g]
        add("unshift_meijer", [k, *g, i, z],
            lambda k, *r: op(getattr(H, "MeijerUnShift" + k)(*r)))

    # origins
    targets = [((), ()), ((1,), ()), ((x,), ()), ((half,), ()), ((), (half,)), ((), (Rational(5, 2),)),
               ((), (3,)), ((1,), (half,)), ((1,), (2,)), ((half,), (Rational(3, 2),)),
               ((third,), (Rational(7, 3),)), ((half,), (1,)), ((half,), (half + 2, 3)),
               ((1, 1), (2,)), ((half, half), (1,)), ((half, 1), (Rational(3, 2),)),
               ((S(1) / 4, S(3) / 4 + 4), (half,)), ((x, x + half), (half,)),
               ((x, x + half), (2 * x,)), ((third, -third), (half,)), ((S(1) / 5, -S(6) / 5), (half,)),
               ((x, -x), (half,)), ((third, 2 * third + 1), (Rational(3, 2),)),
               ((-half, half), (1,)), ((1, 1, half), (2, Rational(3, 2))),
               ((third, 1), (Rational(4, 3),)), ((S(1) / 4,), (half, S(5) / 4)),
               ((S(3) / 4,), (Rational(3, 2), S(7) / 4)), ((1, 1), (2, 2)),
               ((half, half), (Rational(3, 2), Rational(3, 2))), ((1,), (S(3) / 4, S(5) / 4)),
               ((x, y), (a,))]
    targets = [tuple([S(e) for e in p] for p in f) for f in targets]
    for f in targets:
        add("candidate", [f], lambda f: candidates(F(f)))
        add("lookup", [f], lambda f: lookup(F(f)))
    symbolic = [f for f in FORMULAE if f.symbols]
    numeric = [f for f in targets if not any(e.free_symbols for p in f for e in p)]
    for f, t in itertools.product(symbolic, numeric):
        if (len(t[0]), len(t[1])) == f.func.sizes:
            key = tuple([named(e) for e in p] for p in f.func.args)
            add("instantiations", [key, t], lambda _, t, f=f: instantiations(f, F(t)))

    for f in FORMULAE:
        key = tuple([named(e) for e in p] for p in f.func.args)
        add("formula", [key], lambda _, f=f: formula(f))
    for i, f in enumerate(MEIJER):
        add("meijer_formula", [i], lambda _, f=f: formula(f))
    for u in [([half], [], [0, half], []), ([half], [], [half, 0], []), ([2], [], [2, half], []),
              ([2], [], [half, 4], []), ([2], [], [half, 1], []), ([1], [], [2, 3], [])]:
        u = tuple([S(e) for e in p] for p in u)
        add("uppergamma", [u], lambda u: match(MEIJER[0], G(u)))
    for w in itertools.product((half, S(0), S(1), S(2)), repeat=3):
        u = ([S(1)], [], list(w), [])
        add("3113", [u], lambda u: match(MEIJER[1], G(u)))

    # matrices as the expansion uses them
    ms = [[[x, 1], [y, z]], [[0, half], [x + 1, 0]], [[0, 0], [0, 0]], [[1, 0], [0, 1]]]
    for p, q in itertools.product(ms, ms):
        p, q = [[S(e) for e in r] for r in p], [[S(e) for e in r] for r in q]
        add("matmul", [p, q], lambda p, q: list(Matrix(p) * Matrix(q)))
        add("matadd", [p, q, x], lambda p, q, x: list(x * Matrix(p) + Matrix(q)))
    # formulae made for one function
    def made(f):
        return None if f is None else formula(f)

    for f in hs + targets:
        add("build", [f], lambda f: formula(H.build_hypergeometric_formula(F(f))))
        if len(f[0]) == len(f[1]) + 1:
            add("try_lerchphi", [f], lambda f: made(H.try_lerchphi(F(f))))
    for f in [((1, x), (x + 1,)), ((1, 1, 1), (2, 2)), ((2, 2, 2), (1, 1)), ((1, x, x), (x + 1, x + 1)),
              ((1, x, half + 1), (x + 1, half)), ((1, half, x), (half + 1, x + 1)), ((3, 2), (1,))]:
        f = tuple([S(e) for e in p] for p in f)
        add("try_lerchphi", [f], lambda f: made(H.try_lerchphi(F(f))))
    for f, res in [(((1, 1), (2,)), -log(1 - z) / z), (((), (half,)), cos(2 * z)),
                   (((x, 2), (y,)), z**x), (((1, 2, half), (3, Rational(5, 2))), special.hyper(
                       [1, 2, half], [3, Rational(5, 2)], z))]:
        f = tuple([S(e) for e in p] for p in f)
        add("closed_form", [f, z, res, [x, a]],
            lambda f, z, res, l: formula(H.Formula(F(f), z, res, l)))
    # what the expansion simplifies, as far as that changes nothing
    for c, e in itertools.product((S(1), S(-1), Rational(3, 2), Rational(-945, 32)), (
            1, -1, -3, 4, half, Rational(-3, 2), x, 1 - x, x / 2 - 3, x + y)):
        add("simplify", [c * z**e], simplify)
    whole(v)
    write("hyperexpand", v, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
