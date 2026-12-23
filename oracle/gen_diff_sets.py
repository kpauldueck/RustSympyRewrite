"""Differential vectors for the sets of `sympy.sets` (sets.py, fancysets.py,
conditionset.py, contains.py, powerset.py and their handlers),
`AccumulationBounds`, `Boolean.as_set` and the methods of `Tuple` and `Dict`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_sets.py

Writes oracle/diff/core_sets.json, replayed by
crates/rsympy-core/tests/diff_sets.rs. The corpus is a pool of sets of every
class (numeric, symbolic, unevaluated and nested ones) combined at random
with a fixed seed, plus lists for what random choice would seldom reach.

Arguments travel as `enc()` text, parsed inside the op. A set that comes
back is recorded as its `enc()` text, not as an expression, because equality
would not tell `Reals` from `Interval(-oo, oo)`.

SymPy keeps the arguments of a Union in a Python set, so what comes out can
follow the hash seed. Every case is therefore run in child processes with
the hash seeds of `SEEDS` (and `MORE_SEEDS`), and only the cases with one answer are kept. The
cases themselves are always made under hash seed 0. Answers with a Dummy in
them are dropped too.
"""

import itertools
import json
import os
import random
import signal
import subprocess
import sys
import warnings

from sympy import (Abs, AccumBounds, And, Complement, Contains, Dict, Dummy, E, Eq,
                   FiniteSet, Float, Ge, I, ITE, ImageSet, Intersection,
                   Interval, Lambda, Mod, Ne, Not, Or, Pow, ProductSet, Range,
                   Rational, S, Symbol, SymmetricDifference, Tuple, Union,
                   Xor, ceiling, cos, exp, floor, imageset, latex, log, nan,
                   oo, pi, simplify, sin, sqrt, srepr, symbols, sympify, zoo, Add, Mul)
from sympy.core.basic import Basic
from sympy.core.relational import is_ge, is_le
from sympy.core.sorting import default_sort_key
from sympy.sets.conditionset import ConditionSet
from sympy.sets.fancysets import CartesianComplexRegion, ComplexRegion
from sympy.sets.powerset import PowerSet
from sympy.sets.sets import (set_add, set_div, set_mul, set_pow, set_sub)

from exprenc import _NS, dec, enc, vector, write

SEEDS = ("0", "1", "3")
# for what depends on the order most: three sets and more to combine
MORE_SEEDS = tuple(str(k) for k in range(10, 22))
COUNT = int(os.environ.get("SETS_COUNT", "6000"))
R = random.Random(int(os.environ.get("SETS_SEED", "20251104")))

warnings.simplefilter("ignore")

x, y, z, a, b, c = symbols("x y z a b c")
r, s = symbols("r s", real=True)
n, m = symbols("n m", integer=True)
p = Symbol("p", positive=True)
q = Symbol("q", negative=True)
i0 = Symbol("i0", integer=True, positive=True)
im = Symbol("im", imaginary=True)
er = Symbol("er", extended_real=True)
H = Rational(1, 2)

# ---------------------------------------------------------------------------
# the pool

NUMBERS = [S(k) for k in range(-4, 6)] + [
    H, -H, Rational(3, 2), Rational(-7, 3), Rational(7, 2), S(10), S(20),
    pi, -pi, sqrt(2), -sqrt(3), E, Float("1.5"), Float("2.0"), 1 + sqrt(2)]
ENDS = NUMBERS + [oo, -oo]
SYMS = [x, y, r, s, n, m, p, q, i0, im, er]
ELEMENTS = NUMBERS + SYMS + [
    I, 1 + I, 2*I, oo, -oo, zoo, nan, x + 1, 2*n, n + H, r**2, p + 1,
    Tuple(1, 2), Tuple(0, 1), Tuple(x, y), Tuple(H, 3), Tuple(1, 2, 3),
    Tuple(1, Tuple(2, 3)), S.true, S.EmptySet, FiniteSet(1), Interval(0, 1)]

INTERVALS = [
    Interval(0, 1), Interval.open(0, 1), Interval.Lopen(0, 2),
    Interval.Ropen(1, 3), Interval(-1, 1), Interval(2, 5),
    Interval(-oo, 0), Interval(0, oo), Interval.open(-oo, 2),
    Interval.open(0, oo), Interval(-oo, oo), Interval(H, Rational(7, 2)),
    Interval(sqrt(2), pi), Interval(-pi, pi), Interval.open(-3, 4),
    Interval(Float("1.5"), 3), Interval(0, Float("2.0")), Interval(-20, 20)]
SYMBOLIC = [
    Interval(r, s), Interval(0, r), Interval.open(r, 5), Interval(r, r + 1),
    Interval(p, p + 2), Interval(q, p), Interval(-oo, s), Interval(er, oo)]
FINITE = [
    FiniteSet(1), FiniteSet(0, 1), FiniteSet(1, 2, 3), FiniteSet(0),
    FiniteSet(-1, H, 2), FiniteSet(pi, 3), FiniteSet(sqrt(2), -1, 5),
    FiniteSet(x), FiniteSet(1, x), FiniteSet(x, y), FiniteSet(1, 2, x, y),
    FiniteSet(r, 2), FiniteSet(p, q), FiniteSet(n, m, 1), FiniteSet(I, 1),
    FiniteSet(oo, 1), FiniteSet(-oo, oo), FiniteSet(Tuple(1, 2)),
    FiniteSet(Tuple(1, 2), Tuple(0, H)), FiniteSet(1, Tuple(1, 2)),
    FiniteSet(FiniteSet(1), 2), FiniteSet(S.EmptySet, 1),
    FiniteSet(Interval(0, 1), 1), FiniteSet(Float("1.5"), 1), FiniteSet(1 + I)]
RANGES = [
    Range(5), Range(1, 10, 3), Range(0, -10, -2), Range(0), Range(1, 1),
    Range(0, oo), Range(-oo, 5), Range(1, oo, 2), Range(oo, 0, -3),
    Range(-oo, oo), Range(oo, -oo, -1), Range(-3, 4), Range(2, 100, 7),
    Range(n), Range(0, n), Range(n, n + 5), Range(n, m), Range(n, m, 2),
    Range(i0), Range(n, oo), Range(-oo, n, 2), Range(3, 4), Range(1, i0, 2),
    Range(n, n - 4, -2), Range(-oo, 0, 4)]
NUMBER_SETS = [S.Naturals, S.Naturals0, S.Integers, S.Rationals, S.Reals,
               S.Complexes, S.UniversalSet, S.EmptySet]
PRODUCTS = [
    ProductSet(Interval(0, 1), Interval(0, 2)),
    ProductSet(Interval(0, 1), Interval(0, 1)),
    ProductSet(FiniteSet(1, 2), FiniteSet(0, 1)),
    ProductSet(FiniteSet(1, x), Interval(0, 1)),
    ProductSet(S.Reals, S.Reals), ProductSet(S.Integers, S.Naturals),
    ProductSet(Range(3), FiniteSet(x, y), FiniteSet(1)),
    ProductSet(ProductSet(FiniteSet(1), Range(2)), Interval(0, 1)),
    ProductSet(FiniteSet(1, 2)), ProductSet(Interval(1, 2), Interval(0, 2)),
    ProductSet(Interval(0, 1), Interval(1, 5))]
IMAGES = [
    ImageSet(Lambda(x, x**2), S.Naturals),
    ImageSet(Lambda(x, 2*x), S.Integers),
    ImageSet(Lambda(n, 2*n + 1), S.Integers),
    ImageSet(Lambda(n, n*pi), S.Integers),
    ImageSet(Lambda(x, sin(x)), S.Reals),
    ImageSet(Lambda(x, 1/x), S.Naturals),
    ImageSet(Lambda((x, y), x + y), FiniteSet(1, 2), FiniteSet(0, 10)),
    ImageSet(Lambda(((x, y),), x*y), ProductSet(Range(3), Range(3))),
    ImageSet(Lambda(x, 3*x), Interval(0, 1))]
CONDITIONS = [
    ConditionSet(x, x**2 > 2, S.Reals), ConditionSet(x, x > 1, S.Integers),
    ConditionSet(x, sin(x) > 0, Interval(0, 10)),
    ConditionSet(x, Eq(sin(x), H), S.Reals),
    ConditionSet(x, x > y, Interval(0, 1)), ConditionSet(x, x > a),
    ConditionSet((x, y), x + y > 1, ProductSet(S.Reals, S.Reals)),
    ConditionSet(n, n**2 > 10, S.Naturals)]
UNIONS = [
    Union(Interval(0, 1), Interval(2, 3)),
    Union(Interval(-oo, 0), Interval.open(3, oo)),
    Union(Interval.Ropen(0, 1), Interval.Lopen(1, 2)),
    Union(Interval(0, 1), FiniteSet(5, x)), Union(FiniteSet(7), Range(3)),
    Union(S.Integers, Interval(0, 1)), Union(S.Rationals, FiniteSet(pi)),
    Union(Interval(0, 1), Interval(2, 3), evaluate=False),
    Union(Interval(0, r), Interval(1, 2)),
    Union(FiniteSet(1, 2), FiniteSet(2, 3), evaluate=False)]
OTHERS = [
    Intersection(S.Integers, Interval(0, r)),
    Intersection(FiniteSet(x), Interval(0, 1)),
    Intersection(FiniteSet(1, x), FiniteSet(1, y)),
    Intersection(Interval(0, 2), Interval(1, 3), evaluate=False),
    Intersection(S.Naturals, S.Integers, evaluate=False),
    Complement(S.Reals, S.Integers), Complement(S.Reals, FiniteSet(0)),
    Complement(FiniteSet(1, x), FiniteSet(y)),
    Complement(FiniteSet(1, 2, 3), Interval(2, 5), evaluate=False),
    Complement(Interval(0, 5), S.Integers),
    SymmetricDifference(Interval(0, 2), Interval(1, 3), evaluate=False),
    SymmetricDifference(FiniteSet(1, 2), FiniteSet(2, 3), evaluate=False),
    PowerSet(FiniteSet(1, 2)), PowerSet(S.Integers), PowerSet(S.EmptySet),
    ComplexRegion(Interval(0, 1)*Interval(0, 1)),
    ComplexRegion(Union(Interval(0, 1)*Interval(2, 3),
                        Interval(4, 5)*Interval(0, 1))),
    ComplexRegion(S.Reals*FiniteSet(0))]

GROUPS = [INTERVALS, SYMBOLIC, FINITE, RANGES, NUMBER_SETS, PRODUCTS, IMAGES,
          CONDITIONS, UNIONS, OTHERS]
WEIGHTS = [10, 3, 8, 6, 7, 3, 3, 2, 4, 5]


def pick():
    k = R.random()
    if k < 0.05:
        lo, hi = R.choice(ENDS), R.choice(ENDS)
        if (lo < hi) == True:  # noqa: E712
            return Interval(lo, hi, R.random() < .5, R.random() < .5)
    if k < 0.10:
        return FiniteSet(*R.sample(NUMBERS, R.randint(1, 4)))
    if k < 0.14:
        return Range(R.randint(-9, 9), R.randint(-9, 30), R.choice([1, 1, 2, 3, -1, -2, -4]))
    return R.choice(R.choices(GROUPS, WEIGHTS)[0])


# ---------------------------------------------------------------------------
# the operations: name -> function of the arguments

def text(v):
    """A SymPy answer as text: its class shows."""
    if isinstance(v, Basic):
        if v.atoms(Dummy):
            raise Skip
        return enc(v)
    if isinstance(v, (list, tuple)):
        return [text(e) for e in v]
    return v


class Skip(Exception):
    pass


class Endless(BaseException):
    pass


def timeout(*_):
    raise Endless


def take(e, count):
    return [text(sympify(v)) for v in itertools.islice(iter(e), count)]


def by_key(items):
    return [text(v) for v in sorted(items, key=lambda v: (default_sort_key(v), enc(v)))]


def maybe(v):
    """A Python bool or None, or a SymPy one."""
    return v if v is None or isinstance(v, bool) else text(v)


def index_of(t, v, *lims):
    return t.index(v, *lims)


BIN = {
    "add": lambda u, v: u + v, "sub": lambda u, v: u - v,
    "mul": lambda u, v: u * v, "div": lambda u, v: u / v,
    "pow": lambda u, v: u ** v, "mod": lambda u, v: u % v,
    "and": lambda u, v: u & v, "or": lambda u, v: u | v,
    "xor": lambda u, v: u ^ v,
    "lt": lambda u, v: u < v, "le": lambda u, v: u <= v,
    "gt": lambda u, v: u > v, "ge": lambda u, v: u >= v,
    "Eq": Eq, "Ne": Ne, "Add": Add, "Mul": Mul, "Pow": Pow,
}

PROPS = ["inf", "sup", "boundary", "interior", "closure", "is_open",
         "is_closed", "is_empty", "is_finite_set", "is_iterable"]


OPS = {
    # construction: `cls(*args)` and `cls(*args, evaluate=False)`
    "new": lambda name, *args: text(_NS[name](*args)),
    "new_unevaluated": lambda name, *args: text(_NS[name](*args, evaluate=False)),
    "union": lambda *args: text(Union(*args)),
    "intersection": lambda *args: text(Intersection(*args)),
    "complement": lambda u, v: text(Complement(u, v)),
    "symmetric_difference": lambda u, v: text(SymmetricDifference(u, v)),
    "contains": lambda u, v: text(u.contains(v)),
    "Contains": lambda v, u: text(Contains(v, u)),
    "in": lambda v, u: v in u,
    "is_subset": lambda u, v: maybe(u.is_subset(v)),
    "is_superset": lambda u, v: maybe(u.is_superset(v)),
    "is_proper_subset": lambda u, v: maybe(u.is_proper_subset(v)),
    "is_proper_superset": lambda u, v: maybe(u.is_proper_superset(v)),
    "is_disjoint": lambda u, v: maybe(u.is_disjoint(v)),
    "prop": lambda name, u: maybe(getattr(u, name)),
    # (0 for a FiniteSet)
    "measure": lambda u: text(sympify(u.measure)),
    "bool": lambda u: bool(u),
    "powerset": lambda u: text(u.powerset()),
    "free_symbols": lambda u: by_key(u.free_symbols),
    "as_relational": lambda u, *syms: text(u.as_relational(*syms)),
    "subs": lambda u, old, new: text(u.subs(old, new)),
    "evalf": lambda u, dps: text(u.evalf(dps)),
    "as_dummy": lambda u: text(u.as_dummy()),
    "doit": lambda u: text(u.doit()),
    "flatten": lambda u: text(u.flatten()),
    "iter": lambda u, count: take(u, count),
    "imageset": lambda f, *sets: text(imageset(f, *sets)),
    "set_add": lambda u, v: text(set_add(u, v)),
    "set_sub": lambda u, v: text(set_sub(u, v)),
    "set_mul": lambda u, v: text(set_mul(u, v)),
    "set_div": lambda u, v: text(set_div(u, v)),
    "set_pow": lambda u, v: text(set_pow(u, v)),
    "bin": lambda name, u, v: maybe(BIN[name](u, v)),
    "py_eq": lambda u, v: u == v,
    "str": str, "latex": latex, "srepr": srepr,
    # Range
    "size": lambda u: text(u.size),
    "len": lambda u: len(u),
    "reversed": lambda u: text(u.reversed),
    "item": lambda u, i: text(u[i]),
    "slice": lambda u, i, j, k: text(u[i:j:k]),
    # AccumBounds
    "neg": lambda u: text(-u),
    "abs": lambda u: text(abs(u)),
    "delta": lambda u: text(u.delta),
    "mid": lambda u: text(u.mid),
    "bounds_intersection": lambda u, v: maybe(u.intersection(v)),
    "bounds_union": lambda u, v: maybe(u.union(v)),
    "is_ge": lambda u, v: maybe(is_ge(u, v)),
    "is_le": lambda u, v: maybe(is_le(u, v)),
    "exp": lambda u: text(exp(u)),
    "log": lambda u: text(log(u)),
    "fact": lambda name, u: getattr(u, "is_" + name),
    # Boolean.as_set
    "as_set": lambda u: text(u.as_set()),
    # Tuple and Dict
    "tuple_count": lambda u, v: u.tuple_count(v),
    "index": index_of,
    "keys": lambda u: by_key(u.keys()),
    "values": lambda u: by_key(u.values()),
    "items": lambda u: sorted([text(k), text(v)] for k, v in u.items()),
    "get": lambda u, k: maybe(u.get(k)),
    "getitem": lambda u, k: text(u[k]),
}

CASES = []


def case(op, *args):
    CASES.append((op, [("e", enc(v)) if isinstance(v, Basic) else ("v", v)
                       for v in args]))


def run(op, args):
    """One case's vector, or None where there is no answer to keep (or
    SymPy looks for one without end)."""
    signal.setitimer(signal.ITIMER_VIRTUAL, 10)
    skipped = []

    def fn(*texts):
        vals = [dec(t) if k == "e" else t for (k, _), t in zip(args, texts)]
        try:
            return OPS[op](*vals)
        except Skip:
            skipped.append(1)
    # (encoding what comes back must not change what it is)
    try:
        vec = vector(op, [t for _, t in args], fn)
    except (AssertionError, Endless):
        return None
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)
    if skipped or "Dummy(" in json.dumps(vec["out"]):
        return None
    return vec


# ---------------------------------------------------------------------------
# the cases

def constructors():
    bools = [True, False]
    for lo, hi in itertools.product([0, 1, -oo, oo, H, pi, r, p, q, er], repeat=2):
        for lt, rt in [(False, False), (True, False), (True, True)]:
            case("new", "Interval", S(lo), S(hi), S(lt), S(rt))
    for args in [(x, 1), (I, 1), (0, im), (1, 0), (Float(1.0), 1), (1, zoo),
                 (nan, 1), (0, sqrt(2) + 1), (S(0), S(1), x), (S(0), S(1), S(1))]:
        case("new", "Interval", *map(S, args))
    for k in range(60):
        case("new", "FiniteSet", *R.sample(ELEMENTS, R.randint(0, 5)))
    case("new", "FiniteSet", x, x, S(1), S(1), Float(1.0))
    case("new", "FiniteSet", Lambda(x, x + 1), Lambda(y, y + 1))
    for args in [(), (5,), (1, 5), (1, 10, 3), (10, 1, -3), (1, 5, 0), (H,),
                 (0, oo), (oo,), (-oo, oo), (0, oo, oo), (oo, 0), (oo, oo),
                 (n,), (n, m), (n, n + 3), (n, n + 10, 3), (x,), (r,), (p,),
                 (n, oo), (0, n, 2), (n + 1, n), (0, 10, n), (0, 10, i0),
                 (2*n, 2*n + 6, 2), (-oo, 3), (-oo, 3, -1), (oo, 3, -2),
                 (Float(3.0),), (I,), (0, -oo), (0, -oo, -2), (0, 1, -1),
                 (n, n), (3, 3), (0, 7, 100), (nan,), (zoo,), (0, H, 1)]:
        case("new", "Range", *map(S, args))
    sets = [Interval(0, 1), S.EmptySet, FiniteSet(1), S.Reals, x, S(1), Range(3)]
    for k in range(4):
        for args in itertools.product(sets, repeat=k):
            if R.random() < (1 if k < 2 else .4 if k == 2 else .05):
                case("new", "ProductSet", *args)
    for f in [Lambda(x, x), Lambda(x, 5), Lambda(x, y), Lambda(x, x**2),
              Lambda((x, y), x + y), Lambda(((x, y),), x), x, sin(x)]:
        for sets in [(S.Reals,), (S.Integers,), (S.EmptySet,), (FiniteSet(1, 2),),
                     (S.Reals, S.Integers), (S.Integers**2,), (x,), (),
                     (Interval(r, s),)]:
            case("new", "ImageSet", f, *sets)
    for sym in [x, Tuple(x, y), S(1), x + 1, r, n]:
        for cond in [x > 1, S.true, S.false, Eq(x, 2), x + y > 1, x, S(1),
                     Contains(x, S.Integers), FiniteSet(x - 1), n > 3, r**2 > 3]:
            for base in [S.Reals, FiniteSet(1, 2, 3), FiniteSet(1, a, 5), S.EmptySet,
                         S.UniversalSet, S.Integers, ConditionSet(y, y**2 > 5, S.Reals),
                         ConditionSet(x, x < 9, S.Reals), S.Reals**2, S(1)]:
                if R.random() < .35:
                    case("new", "ConditionSet", sym, cond, base)
    for v in [S.Reals, S(1), FiniteSet(1), S.EmptySet]:
        case("new", "PowerSet", v)
    for v in [Interval(0, 1)**2, S.Reals**2, FiniteSet(1, 2)*FiniteSet(3, x),
              Union(Interval(0, 1)*Interval(2, 3), Interval(4, 5)*Interval(6, 7)),
              FiniteSet(1)*Interval(0, 1)]:
        case("new", "CartesianComplexRegion", v)
    for name in ("Union", "Intersection"):
        case("new", name)
        case("new_unevaluated", name)
        case("new", name, x, Interval(0, 1))
        case("new", name, Interval(0, 1))
    for g in GROUPS:
        for v in g:
            case("str", v)
            case("latex", v)
            case("srepr", v)


def algebra():
    for k in range(COUNT // 4):
        u, v = pick(), pick()
        op = R.choice(["union", "intersection", "complement", "union",
                       "intersection", "complement", "symmetric_difference"])
        case(op, u, v)
    for k in range(COUNT // 12):
        op = R.choice(["union", "intersection"])
        case(op, *(pick() for _ in range(R.randint(3, 4))))
    for k in range(COUNT // 40):
        case("new_unevaluated", R.choice(["Union", "Intersection"]),
             *(pick() for _ in range(R.randint(2, 3))))
        case("new_unevaluated", R.choice(["Complement", "SymmetricDifference"]),
             pick(), pick())


def relations():
    for k in range(COUNT // 6):
        u, v = pick(), R.choice(ELEMENTS)
        case(*R.choice([("contains", u, v), ("contains", u, v), ("in", v, u),
                        ("Contains", v, u)]))
    ops = ["is_subset"]*5 + ["is_superset", "is_proper_subset",
                             "is_proper_superset", "is_disjoint"]
    for k in range(COUNT // 6):
        case(R.choice(ops), pick(), pick())
    case("is_subset", S.Reals, x)
    case("is_disjoint", S.Reals, S(1))
    for k in range(COUNT // 20):
        case("py_eq", pick(), pick())
        case("bin", R.choice(["Eq", "Ne"]), pick(), R.choice([pick(), pick(), R.choice(ELEMENTS)]))
    for k in range(COUNT // 30):
        case("bin", R.choice(["lt", "le", "gt", "ge"]), R.choice(FINITE + UNIONS),
             R.choice(FINITE + INTERVALS + [x, S(1)]))
    for k in range(COUNT // 30):
        case("bin", R.choice(["add", "sub", "mul", "and", "or", "xor", "pow", "div"]),
             pick(), R.choice([pick(), pick(), pick(), S(2), S(0), S(-1), x,
                               Tuple(1, 2), S.true, x > 1]))


def properties():
    pool = [v for g in GROUPS for v in g]
    for v in pool:
        for name in PROPS:
            case("prop", name, v)
        case("measure", v)
        if isinstance(v, ImageSet):
            case("doit", v)
        if v == Intersection(S.Integers, Interval(0, r)):
            continue  # its iterator never ends
        for op in ("bool", "powerset", "free_symbols", "as_dummy"):
            case(op, v)
        case("as_relational", v, x)
        if v.is_ProductSet:
            case("as_relational", v, *symbols("a b c")[:len(v.args)])
            case("flatten", v)
        case("iter", v, 12)
    for k in range(COUNT // 12):
        try:
            v = R.choice([Union, Union, Intersection])(pick(), pick())
        except (TypeError, ValueError, NotImplementedError):
            continue
        name = R.choice(PROPS)
        if not (v.is_Union and v.has(ProductSet)):  # (may not end)
            case("prop", name, v)
        if R.random() < .3:
            case("as_relational", v, R.choice([x, r, n]))
        if R.random() < .3:
            case(R.choice(["str", "latex", "bool", "free_symbols"]), v)
    news = [S(0), S(1), S(2), S(-3), H, pi, I, oo, x, y, r, n, p, n + 1, 2*x, r + 1]
    symbolic = [v for v in pool if v.free_symbols or v.atoms(Lambda)] + CONDITIONS*2
    for k in range(COUNT // 12):
        v = R.choice(symbolic)
        old = R.choice(sorted(v.free_symbols, key=str) + [x])
        case("subs", v, old, R.choice(news))
    for v in pool:
        case("evalf", v, R.choice([5, 15, 30]))


def images():
    fs = [Lambda(x, e) for e in (
        x, x + 1, 2*x, -x, 2*x + 3, -3*x + H, x/2, x**2, x**2 - 2*x, -x**2 + 1,
        5, Abs(x), pi*x, pi*x + 1, x + pi, x + H, 2*x + pi, I*x, I*x + 1,
        2*I*x + 3*I, x + y, y*x, y*x + 1, Float(1.5)*x, 3*x + 7, 5 - x,
        x**3, sin(x), 1/x, x*(x + 1), 2*(x + 1), -x + sqrt(2), 7*x + 9 + pi,
        x + I, Tuple(x, 1), exp(x))]
    fs += [Lambda(n, 2*n + 7), Lambda(n, n + 3), Lambda(n, -n), Lambda(n, 4*n - 9),
           Lambda((x, y), x + y), Lambda(((x, y),), x + y), Lambda(r, r**2)]
    bases = [S.Integers, S.Naturals, S.Naturals0, S.Reals, S.Rationals,
             S.Complexes, S.EmptySet, S.UniversalSet, FiniteSet(1, 2, x),
             FiniteSet(0, H), FiniteSet(Tuple(1, 2)), Range(5), Range(1, 10, 3),
             Range(0), Range(3, 4), Range(-oo, 4), Range(0, oo), Range(n, n + 3),
             Interval(0, 1), Interval.open(-1, 2), Interval.Lopen(-2, 1),
             Interval(1, oo), Interval.open(-oo, 1), Interval(-3, 3), Interval(r, s),
             Interval(sqrt(2), 2), Union(Interval(0, 1), FiniteSet(5)),
             Union(Range(3), S.Naturals), Intersection(S.Integers, Interval(0, r)),
             ImageSet(Lambda(y, y**2), S.Integers), ImageSet(Lambda(y, 2*y), S.Naturals),
             ProductSet(Range(2), Range(3)), Complement(S.Reals, S.Integers)]
    for f, v in itertools.product(fs, bases):
        case("imageset", f, v)
    case("imageset", Lambda((x, y), x*y), Range(3), S.Integers)
    case("imageset", Lambda((x, y), x*y), Range(3), S(1))
    ops = ["set_add", "set_sub", "set_mul", "set_div", "set_pow"]
    nums = [Interval(0, 1), Interval(1, 2), Interval.open(-1, 2), Interval(-3, -1),
            Interval(-oo, 1), Interval(2, oo), Interval.Lopen(0, 3), FiniteSet(1, 2),
            FiniteSet(-1, x), FiniteSet(H), S.Integers, S.Naturals, S.Reals,
            Range(4), Interval(r, s), Interval(-1, 0), Interval(H, 1),
            Interval(-H, H), S(1), S(2), S(3), S(-1), S(-2), S(0), oo, -oo, H, x, pi]
    for op, u, v in itertools.product(ops, nums, nums):
        if R.random() < .5:
            case(op, u, v)


def ranges():
    pool = RANGES + [Range(R.randint(-9, 9), R.randint(-9, 40), R.choice([1, 2, 3, 5, -1, -3]))
                     for _ in range(12)]
    for v in pool:
        for op in ("size", "len", "reversed", "bool"):
            case(op, v)
        for i in (0, 1, -1, 2, -2, 5, 100, -100):
            case("item", v, i)
        idx = [None, 0, 1, 2, -1, -2, 3, -4, 7]
        for k in range(14):
            case("slice", v, R.choice(idx), R.choice(idx),
                 R.choice([None, 1, 2, 3, -1, -2, 0 if R.random() < .2 else 1]))
    for k in range(COUNT // 20):
        u, v = R.choice(pool), R.choice(pool)
        case(R.choice(["intersection", "is_subset", "union"]), u, v)


def bounds():
    ends = [S(-3), S(-1), S(0), S(1), S(2), H, pi, oo, -oo, r, p, q]
    pool = []
    for lo, hi in itertools.product(ends, repeat=2):
        case("new", "AccumulationBounds", lo, hi)
        try:
            v = AccumBounds(lo, hi)
        except ValueError:
            continue
        if isinstance(v, AccumBounds):
            pool.append(v)
    case("new", "AccumulationBounds", x, S(1))
    case("new", "AccumulationBounds", S(0), I)
    others = [S(0), S(1), S(-1), S(2), S(-2), S(3), S(-3), H, -H, Rational(2, 3),
              Rational(1, 3), Float(1.5), Float(0.0), pi, oo, -oo, zoo, nan, I, x, r, p, q, n,
              x + 1, 2*x, E, S.true, S.Reals]
    names = ["add", "sub", "mul", "div", "pow"]
    for v in pool:
        for op in ("neg", "abs", "delta", "mid", "exp", "log", "str", "latex",
                   "free_symbols"):
            case(op, v)
        for name in ("real", "extended_real", "finite", "zero", "positive",
                     "extended_nonnegative", "commutative", "number", "comparable"):
            case("fact", name, v)
        case("subs", v, r, S(2))
        case("evalf", v, 15)
    for k in range(COUNT // 5):
        u, v = R.choice(pool), R.choice(others + pool)
        if R.random() < .4:
            u, v = v, u
        case("bin", R.choice(names), u, v)
    for k in range(COUNT // 20):
        case("bin", R.choice(["lt", "le", "gt", "ge", "Eq", "mod"]),
             *R.sample([R.choice(pool), R.choice(pool), R.choice(others)], 2))
        case(R.choice(["is_ge", "is_le"]), *R.sample([R.choice(pool), R.choice(pool), R.choice(others)], 2))
        case("in", R.choice(others), R.choice(pool))
        case(R.choice(["bounds_intersection", "bounds_union"]), R.choice(pool),
             R.choice(pool + [FiniteSet(0, 1, 5), FiniteSet(1), S(1), S.Reals]))
        case("bin", R.choice(["Add", "Mul", "Pow"]), R.choice(others[:-2]), R.choice(pool))
        case("new", R.choice(["Add", "Mul"]), *R.sample(others[:-2], 2), R.choice(pool))
    for v in pool[:12]:
        case("subs", x*r + 1, r, v)
        if v.free_symbols:
            # (a TypeError inside a @cacheit function can come out as an
            # AttributeError: its message is a LazyExceptionMessage)
            continue
        case("subs", Pow(2, v, evaluate=False), S(2), x)
        case("subs", Pow(x, v, evaluate=False), x, S(3))
    for f in (sin, cos):
        for v in (oo, -oo):
            case("new", f.__name__, v)
    case("new", "atan", zoo)
    case("new", "atanh", zoo)


def booleans():
    atoms = []
    for v in (x, r, n, p):
        lhs = [v, 2*v, v + 1, -v, 3 - 2*v, v**2, v**2 - v, v**2 - 4, v**2 + v + 1,
               v*(v + 1), (v - 1)**2, v/3, v**2 - 2]
        rhs = [S(0), S(1), S(-2), H, S(5), v, v**2]
        for f in (Eq, Ne, Ge, lambda u, w: u > w, lambda u, w: u < w, lambda u, w: u <= w):
            for u, w in itertools.product(lhs, rhs):
                e = f(u, w)
                if e not in (True, False):
                    atoms.append(e)
        atoms += [e for e in (v < oo, v > -oo, v <= oo, v >= -oo, Eq(v, oo), Ne(v, oo))
                  if e not in (True, False)]
    linear = [e for e in atoms if not e.has(Pow)]
    for e in R.sample(linear, COUNT // 40) + R.sample(atoms, COUNT // 60):
        case("as_set", e)
    small = [e for e in linear if e.free_symbols == {x}]
    for k in range(COUNT // 80):
        u, v, w = R.sample(small, 3)
        e = R.choice([And(u, v), Or(u, v), Not(And(u, v)), Or(And(u, v), w),
                      And(Or(u, v), w), ITE(u, v, w), And(u, v, w), Not(u)])
        case("as_set", e)
    for e in (S.true, S.false, x, Contains(x, S.Integers), And(x > 1, Contains(x, S.Integers)),
              And(x > 0, y > 0), Eq(x, y), Xor(x > 1, x < 3), Not(x), x + 1, S(1),
              Eq(im, 1), Eq(x, I), x > pi, Eq(x, sqrt(2))):
        case("as_set", e)


def containers():
    ts = [Tuple(), Tuple(1), Tuple(1, 2, 3), Tuple(x, y, 1, x), Tuple(1, Tuple(2, 3)),
          Tuple(H, Float(2.0), 2)]
    idx = [0, 1, -1, 2, -3, 5, -7]
    for t in ts:
        case("len", t)
        case("bool", t)
        case("iter", t, 10) if t.args else None
        for i in idx:
            case("item", t, i)
        for k in range(8):
            case("slice", t, R.choice(idx + [None]), R.choice(idx + [None]),
                 R.choice([None, 1, 2, -1, -2]))
        for v in (S(1), S(2), x, Tuple(2, 3), Float(2.0), S.true):
            case("in", v, t)
            case("tuple_count", t, v)
            case("index", t, v)
            case("index", t, v, 1)
            case("index", t, v, 0, 2)
        for v in ts + [S(0), S(2), S(-1), H, x, Float(2.0), Float(1.5), S.Reals, S.true]:
            case("bin", "add", t, v)
            case("bin", "mul", t, v)
            case("bin", "mul", v, t)
            case("bin", "sub", t, v)
            case("bin", "lt", t, v)
    ds = [Dict(), Dict({1: 2}), Dict({x: 1, y: 2}), Dict({2: x, 1: y, H: 3}),
          Dict({x: Tuple(1, 2), Tuple(1): Dict({1: 1})})]
    for d in ds:
        for op in ("len", "bool", "keys", "values", "items", "str", "latex", "free_symbols"):
            case(op, d)
        for k in (S(1), x, H, S(7), Tuple(1), Float(1.0)):
            case("get", d, k)
            case("getitem", d, k)
            case("in", k, d)
        case("subs", d, x, y)
        case("subs", d, x, S(3))
        case("py_eq", d, ds[2])
        case("new", "Dict", d)
    case("new", "Dict", Tuple(1, 2), Tuple(x, y))
    case("new", "Dict", Tuple(1, 2), Tuple(1, 3))
    case("new", "Dict", Tuple(1, 2, 3))
    case("new", "Dict", S(1))
    case("new", "Dict", x, y)
    case("new", "Dict", Tuple(2, 1), Tuple(1, 5))
    case("new", "Dict")


def child():
    signal.signal(signal.SIGVTALRM, timeout)
    out = [run(op, args) for op, args in json.load(sys.stdin)]
    json.dump(out, sys.stdout)


def order_matters(op, args):
    sets = [t for k, t in args if k == "e"]
    return (op in ("union", "intersection", "complement", "new",
                   "symmetric_difference", "is_subset", "imageset")
            and (op != "new" or args[0][1] in ("Union", "Intersection"))
            and (len(sets) > 2 or any(t.startswith(("Union", "Inter", "Compl", "Symm"))
                                      for t in sets)))


def run_all(cases, seeds):
    """The vectors of every case under each hash seed."""
    feed = json.dumps(cases)
    answers = []
    # (at most four processes at a time)
    for at in range(0, len(seeds), 4):
        procs = []
        for seed in seeds[at:at + 4]:
            env = dict(os.environ, PYTHONHASHSEED=seed)
            procs.append(subprocess.Popen(
                [sys.executable, __file__, "--child"], env=env, text=True,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE))
        # (each child reads everything before it writes)
        for proc in procs:
            proc.stdin.write(feed)
            proc.stdin.close()
        answers += [json.loads(proc.stdout.read()) for proc in procs]
        for proc in procs:
            assert proc.wait() == 0
    return answers


def main():
    for f in (constructors, algebra, relations, properties, images, ranges, bounds,
              booleans, containers):
        f()
    seen, cases = set(), []
    for c in CASES:
        key = json.dumps(c)
        if key not in seen:
            seen.add(key)
            cases.append(c)
    answers = run_all(cases, SEEDS)
    more = [i for i, c in enumerate(cases) if order_matters(*c)]
    for vs in run_all([cases[i] for i in more], MORE_SEEDS):
        filled = list(answers[0])
        for i, v in zip(more, vs):
            filled[i] = v
        answers.append(filled)
    kept = [vs[0] for vs in zip(*answers)
            if vs[0] is not None and all(v == vs[0] for v in vs)]
    print(f"{len(cases)} cases, {len(kept)} with one answer")
    write("sets", kept, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    if "--child" in sys.argv:
        child()
    elif os.environ.get("PYTHONHASHSEED") == "0":
        main()
    else:
        sys.exit(subprocess.call([sys.executable, __file__],
                                 env=dict(os.environ, PYTHONHASHSEED="0")))
