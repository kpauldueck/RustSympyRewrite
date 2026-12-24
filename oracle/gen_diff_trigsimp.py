"""Differential vectors for rsympy-core's `sympy.simplify.trigsimp`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_trigsimp.py

Writes oracle/diff/core_trigsimp.json, replayed by
crates/rsympy-core/tests/diff_trigsimp.rs. Covers `trigsimp` with every
method, `exptrigsimp`, `futrig`, `trigsimp_old` and `trigsimp_groebner`, over
the expressions of sympy/simplify/tests/test_trigsimp.py, one or more for each
pattern of `_trigpats`, and random products and sums.

The calls into sympy.polys are recorded with their answers (see polyrec.py).
`trigsimp_groebner` runs with sets that keep the order of insertion: its own
order depends on the addresses of classes (see the docs of trigsimp.rs).
"""

import importlib
import inspect
import random

from sympy import (Abs, Add, Derivative, E, Eq, Function, I, Integral, Lt,
                   Mul, Piecewise, Pow, Rational, S, Subs, Symbol, Tuple, acos,
                   acosh, acot, acsc, asec, asin, asinh, atan, atan2, cos,
                   cosh, cot, coth, csc, csch, exp, gamma, log, pi, sec, sech,
                   sin, sinh, sqrt, symbols, tan, tanh)
from sympy.simplify.trigsimp import exptrigsimp, futrig, trigsimp, trigsimp_old

from exprenc import enc, value, vector, write
from polyrec import nested, record, recording, to_json

# (sympy.simplify.trigsimp as an attribute is the function)
mod = importlib.import_module("sympy.simplify.trigsimp")
ratsimp = importlib.import_module("sympy.simplify.ratsimp")

x, y, z, a, b = symbols("x y z a b")
p, q = symbols("p q", positive=True)
r = Symbol("r", real=True)
n = Symbol("n", integer=True)
m = Symbol("m", integer=True, positive=True)
A, B = symbols("A B", commutative=False)
f = Function("f")

ANSWERS = {}


# ---------------------------------------------------------------------------
# trigsimp_groebner with ordered sets, and its polys calls recorded

class OrderedSet(dict):
    def __init__(self, items=()):
        super().__init__((i, None) for i in items)

    def add(self, i):
        self[i] = None

    def intersection(self, other):
        return OrderedSet(i for i in self if i in other)

    def difference(self, other):
        return OrderedSet(i for i in self if i not in other)

    def issuperset(self, other):
        return all(i in self for i in other)

    def update(self, other):
        for i in other:
            self.add(i)


Poly = mod.Poly
real_parallel = mod.parallel_poly_from_expr
real_groebner = mod.groebner
real_ratsimp = ratsimp.ratsimpmodprime


def record_occurring(e, gens, poly):
    occurring = [g for i, g in enumerate(gens)
                 if any(monom[i] for monom in poly.monoms())]
    record(ANSWERS, "poly_occurring_gens", [e, *gens], [], occurring)


def parallel(exprs, *gens, **args):
    with nested():
        try:
            polys, opt = real_parallel(exprs, *gens, **args)
        except mod.PolificationFailed:
            record(ANSWERS, "parallel_poly_gens", exprs, [],
                   ["!PolificationFailed"])
            raise
        record(ANSWERS, "parallel_poly_gens", exprs, [], opt.gens)
        for e, poly in zip(exprs, polys):
            record_occurring(e, opt.gens, poly)
    return polys, opt


def groebner(ideal, *, order, gens, domain):
    with nested():
        G = real_groebner(ideal, order=order, gens=gens, domain=domain)
        record(ANSWERS, "groebner_zz", [*ideal, *gens],
               [str(len(gens)), order], list(G))
        for g, poly in zip(G, G.polys):
            record_occurring(g, gens, poly)
        for e in ideal:
            parallel([e])
    return G


class Ejecting:
    """`Poly(e, gens=gens)`, of which only `eject` is used."""

    def __init__(self, e, gens):
        self.e, self.gens = e, gens

    def eject(self, *eject):
        with nested():
            out = Poly(self.e, gens=self.gens).eject(*eject)
            answer = [",".join(map(str, monom)) + ";" + enc(coeff)
                      for monom, coeff in out.terms()]
            record(ANSWERS, "poly_eject_terms", [self.e, *self.gens],
                   [str(len(eject))], answer)
        return out


def poly(e, gens=None):
    return Poly(e) if gens is None else Ejecting(e, gens)


def ratsimpmodprime(e, G, *, order, gens, quick, domain, polynomial):
    with nested():
        out = real_ratsimp(e, G, order=order, gens=gens, quick=quick,
                           domain=domain, polynomial=polynomial)
        flags = f"{len(gens)} {order} {quick} {polynomial}".replace(
            "True", "true").replace("False", "false")
        record(ANSWERS, "ratsimpmodprime_zz", [e, *G, *gens], [flags], [out])
    return out


def ordered_groebner():
    """`trigsimp_groebner` with [`OrderedSet`] for `set`."""
    source = inspect.getsource(mod.trigsimp_groebner)
    old = "newgens.extend({fn(v*x) for fn, v in terms})"
    assert old in source
    source = source.replace(
        old, "newgens.extend(set([fn(v*x) for fn, v in terms]))")
    namespace = dict(vars(mod))
    namespace.update(set=OrderedSet, parallel_poly_from_expr=parallel,
                     groebner=groebner, Poly=poly)
    exec(source, namespace)
    return namespace["trigsimp_groebner"], namespace


# ---------------------------------------------------------------------------
# inputs

def pythagorean(s, c, t, ct, sign):
    """The identities of one family; sign is that of s**2 in 1 = c**2 ± s**2."""
    return [
        1 - sign * s(x)**2, 1 - c(x)**2, c(x)**2 + sign * s(x)**2,
        1 + sign * t(x)**2, 1 / c(x)**2 - 1, 1 / c(x)**2 - sign * t(x)**2,
        ct(x)**2 + sign, 1 / s(x)**2 + 1, 1 / s(x)**2 - ct(x)**2,
        5 * c(x)**2 + 5 * sign * s(x)**2, 5 * c(x / 2)**2 + 2 * s(x / 2)**2,
        s(x) / c(x), 2 * t(x) * c(x), ct(x)**3 * s(x)**3,
        y * t(x)**2 / s(x)**2, ct(x) / c(x), ct(x) * t(x), c(x) / s(x),
        s(x)**10 / c(x)**10, x * c(x) * t(x), -s(x) + c(x) * t(x),
        s(x + y) + s(x - y), s(x + y) - s(x - y),
        c(x + y) + c(x - y), c(x + y) - c(x - y),
        s(x) * c(y) + s(y) * c(x), s(x) * c(y) - s(y) * c(x),
        c(x) * c(y) + s(x) * s(y) + 3, c(x) * c(y) - s(x) * s(y),
        a * s(x) * c(y) + a * s(y) * c(x) + b,
        a * c(x) * c(y) + a * s(x) * s(y) + z,
        t(x + y) - t(x) / (1 - sign * t(x) * t(y)),
        s(x)**y / c(x)**y, s(p)**y * c(p)**(-y), s(1)**y / c(1)**y,
        t(p)**y * c(p)**y, ct(1)**y * s(1)**y,
        A - A * s(x)**2, A * s(x)**2 + A * c(x)**2, A * s(x) / c(x),
        A * c(x)**2 * B + A * B * s(x)**2, A * ct(x)**2 + A,
        2 * s(x) * c(x), s(2 * x) / s(x), t(2 * x) - 2 * t(x),
        s(x)**3 + c(x)**2 * s(x), 3 * t(x)**7 - 2 / ct(x)**7,
        sqrt(c(x)**2 - 1), log(2 * c(x)**2 + 2 * sign * s(x)**2),
        (c(x) + 1)**2 * (c(x) - 1)**2, (s(x) + 1)**y * (s(x) - 1)**y,
        z * (c(x) + 1)**3 * (c(x) - 1)**3 * t(y),
        (z * t(x) + z * t(y)) / (1 + t(x) * t(y)),
        s(x)**4 - c(x)**4, 2.0 * s(x)**2 + 2.0 * c(x)**2,
        a * s(x)**2 * s(y)**2 + a * s(x)**2 * c(y)**2 + a * c(x)**2,
        1 / c(x)**2 + s(y) - y, a - a * c(x)**2 + b * c(x),
        a - a / c(x)**2 + z, a - a / s(x)**2 + z,
        a * A - a * A * c(x)**2 + b, a * A - a * A / c(x)**2,
        a * A - a * A / s(x)**2, c(x + 1) * 3 + y, t(x + y) + a,
    ]


CIRCULAR = pythagorean(sin, cos, tan, cot, 1)
HYPERBOLIC = pythagorean(sinh, cosh, tanh, coth, -1)

TESTS = [
    sin(2)**2 * cos(3) * exp(2) / cos(2)**2,
    cot(2) * cos(3) * exp(2) * sin(2),
    tanh(2) * cos(3) * exp(2) / sinh(2),
    cos(x)**2 * sin(y)**2 + cos(x)**2 * cos(y)**2 + sin(x)**2,
    -4 * sin(x)**4 + 4 * cos(x)**4 - 8 * cos(x)**2,
    -2 * cos(x)**2 + cos(x)**4 - sin(x)**4,
    (-sin(x)**3 / 4) * cos(x) + (cos(x)**3 / 4) * sin(x)
    - sin(2 * x) * cos(2 * x) / 8,
    sin(a)**2 * sin(b)**2 + cos(a)**2 * cos(b)**2 * tan(a)**2 + cos(a)**2,
    cos(x) / sin(x)**7, sin(2) * cos(3) + sin(3) * cos(2),
    sin(2) * sin(3) + cos(2) * cos(3) + cos(2),
    sinh(2) * sinh(3) + cosh(2) * cosh(3),
    cos(x)**2 / sin(x)**2 * cos(y)**2 / sin(y)**2,
    cos(x) / sin(x) * cos(x + y) / sin(x + y),
    cos(2) * (cos(3) + 1)**2 / (cos(3) - 1)**2,
    cos(2) * (cos(3) + 1)**2 * (cos(3) - 1)**2,
    x * cos(x) * tan(x), tan(2 * x).expand(trig=True),
    2**(m / 2) * cos(pi * m / 4) / 2 + 2**(m - 1) / 2,
    cosh(pi / 4), sinh(pi * I / 6) * cosh(x) + cosh(pi * I / 6) * sinh(x),
    -sinh(I * pi / 4) * cosh(x) + cosh(I * pi / 4) * sinh(x),
    cos(0.12345)**2 + sin(0.12345)**2, tan(x) - 1 / cot(x),
    (x + 1) / (x + sin(x)**2 + cos(x)**2),
    4 * (-19 * sin(x) * y + 5 * sin(3 * x) * y + 15 * cos(2 * x) * z
         - 21 * z) * a / (9 * cos(x) - 5 * cos(3 * x)),
    Piecewise((x * (x + y) - y * (x + y),
               Lt((x + y) * y / x, sin(x)**2 + cos(x)**2)), (1, True)),
    1 / tan(x)**2, sinh(x) / tanh(x), sec(x)**2 - tan(x)**2, csc(x) * tan(x),
    csch(x) * cosh(x), sech(x)**2 + tanh(x)**2,
    sin(x) * cos(x) + sinh(y) * cosh(y), sinh(x)**2 + sin(x)**2 + cos(x)**2,
    2 * (x + sin(x)**2 + cos(x)**2), sin(x + y + z), cos(5 * x) * cos(3 * x),
    sin(x / 3) * cos(x / 3), sin(sin(x)**2 + cos(x)**2),
]

# (what is not an Expr, or has parts that are not)
CONTAINERS = [
    Eq(sin(x)**2 + cos(x)**2, y), Lt(sin(x) / cos(x), 1 - cosh(x)**2),
    Subs(x, x, sin(y)**2 + cos(y)**2),
    Tuple(sin(x) / cos(x), 1 - cos(x)**2),
    Integral(sin(x)**2 + cos(x)**2, x), Derivative(f(sin(x) / cos(x)), x),
    Derivative(f(x), x) * sin(x) / cos(x),
    Integral(sin(x), (x, 0, 1)) * (1 - cos(y)**2),
    Piecewise((sin(x)**2 + cos(x)**2, x > 0), (tan(x) * cos(x), True)) + tan(x),
    x, S.One, pi, f(x), S.true, sin(x), S.EmptySet,
]

EXPONENTIAL = [
    exp(x) + exp(-x), exp(x) - exp(-x),
    (2 * exp(x) - 2 * exp(-x)) / (exp(x) + exp(-x)),
    (2 * exp(2 * x) - 2) / (exp(2 * x) + 1), cos(x) + I * sin(x),
    cos(x) - I * sin(x), cosh(x) - sinh(x), cosh(x) + sinh(x),
    cos(x) + sin(x), cosh(x) + I * sinh(x), 1 / sqrt(E) + E,
    exp(A) * exp(x), exp(A) * exp(B) - exp(B) * exp(A),
    exp(1) + exp(-1), exp(2) - exp(-2), (E - 1 / E) / (E + 1 / E) * y,
    y * (exp(I * x) - exp(-I * x)) / (exp(I * x) + exp(-I * x)),
    y * (exp(1 + I) - exp(-1 - I)) / (exp(1 + I) + exp(-1 - I)),
    (1 + exp(x))**2 * exp(-x), (1 - exp(x))**3 * exp(-3 * x / 2),
    (a + a * exp(x)) * y, (1 + exp(x)) * (1 - exp(x)),
    (1 + exp(x))**2 / (1 - exp(x))**2, (3 - 3 * exp(2 * x)) / (1 + exp(2 * x)),
    (1 - exp(y)) * z, (1 + E) * x, (1 - E)**2 / E, (2 + 2 * E) / sqrt(E),
    A * (1 + exp(x)) * exp(-x / 2), A * B * (1 + exp(x)) * exp(-x / 2),
    (1 + exp(x)) * (y + exp(z)) / sqrt(E), (x + exp(y)) * (x - exp(y)),
    exp(x) * cos(y), sin(I * x), exp(sin(x) / cos(x)), exp(x) / 2 + exp(-x) / 2,
    (1 + exp(p))**y * exp(-p * y / 2), exp(exp(x) + exp(-x)),
    sinh(x) / cosh(x) + sin(x) / cos(x), tanh(x) * cosh(x) * exp(x),
]

INVERSE = [
    *(g(h(a)) for g, h in ((asin, sin), (acos, cos), (atan, tan),
                           (acot, cot), (asec, sec), (acsc, csc))),
    sin(asin(x)), log(exp(x)), exp(log(x)), asinh(sinh(x)), acosh(cosh(x)),
    asin(cos(x)), 2 * asin(sin(x)) + acos(cos(y)), asin(sin(asin(sin(x)))),
    *(atan2(i * u(a), j * v(a)) for i in (1, -1) for j in (1, -1)
      for u, v in ((sin, cos), (cos, sin))),
    atan2(y, x), atan2(-y, x), atan2(sin(x), cos(y)), atan2(tan(x), cos(x)),
    atan2(2, -x), Abs(sin(x)), f(asin(sin(x))),
]


def random_exprs(rng, count):
    """Sums of products of powers of trig (or hyperbolic) functions."""
    out = []
    circular, hyperbolic = [sin, cos, tan, cot], [sinh, cosh, tanh, coth]
    while len(out) < count:
        functions = rng.choice([circular, circular, hyperbolic])
        # (hyperbolic functions of a sum are slow in SymPy)
        angles = rng.choice([[x], [x, y], [x, 2 * x], [p, x]]
                            + [[x, y, x + y]] * (functions is circular))

        def term():
            t = Mul(*[rng.choice(functions)(rng.choice(angles))
                      ** rng.choice([1, 1, 1, 2, 2, -1, -2])
                      for _ in range(rng.randint(1, 3))])
            return t * rng.choice([1, 1, -1, 2, a, Rational(1, 2)])
        e = Add(*[term() for _ in range(rng.randint(1, 3))])
        if e.args and e not in out:
            out.append(e)
    return out


GROEBNER = [
    (sin(x) / cos(x), {"hints": ["tan"]}),
    (sin(x) / cos(x), {}),
    (cos(x) * sin(x), {}), (cos(x) * sin(x), {"hints": [2]}),
    (sin(x)**2 - cos(x)**2, {"hints": [2]}),
    (sin(x) * cos(x), {"hints": [sin(2 * x)]}),
    (sinh(2 * x) / sinh(x), {}), (sinh(x) / cosh(x), {"hints": [tanh(x)]}),
    ((tan(x) + tan(y)) / (1 - tan(x) * tan(y)),
     {"hints": [["tan", x, y]]}),
    ((tanh(x) + tanh(y)) / (1 + tanh(x) * tanh(y)),
     {"hints": [["tanh", x, y]]}),
    (sin(x) * cos(y) + cos(x) * sin(y), {"hints": [["sin", x, y]]}),
    (sin(I * x) / cos(I * x), {"hints": ["tanh"]}),
    ((1 - sin(x)) / cos(x) + cos(x) / (1 - sin(x)), {}),
    ((1 - sin(x)) / cos(x) + cos(x) / (1 - sin(x)), {"polynomial": True}),
    ((1 - sin(x)) / cos(x) + cos(x) / (1 - sin(x)), {"quick": True}),
    (y * sin(x)**2 + y * cos(x)**2 + z, {}),
    (y**2 * (1 - sin(x)**2) + y * sin(x) + 3, {}),
    ((y * sin(x)**2 + y * cos(x)**2) / z, {}),
    (I * sin(x)**2 + I * cos(x)**2, {}),
    (I * y * sin(x)**2 + I * y * cos(x)**2 + z, {}),
    (y * sin(z)**2 + y * cos(z)**2 + a * sin(x) / cos(x), {}),
    (y * sin(z)**2 + y * cos(z)**2 + a * sin(x)**2 + a * cos(x)**2, {}),
    (S(3), {}), (x + y, {}), (I, {}), (gamma(x) * sin(x)**2, {}),
    (sin(x / 2)**2 + cos(x / 2)**2, {}), (sin(x / 2) + sin(x), {}),
    (sin(2 * x) + sin(4 * x), {}), (sin(x)**2, {"order": "lex"}),
    (tan(3 * x), {"hints": [1]}), (tanh(x), {"hints": ["cosh"]}),
    (sin(x)**2 + cosh(x)**2 - sinh(x)**2, {}),
]

# answers to `trigsimp(e, **opts)` that the options change
OPTIONS = [
    ((1 - sin(x)) / cos(x) + cos(x) / (1 - sin(x)), {"method": "groebner"}),
    (exp((1 - sin(x)) / cos(x) + cos(x) / (1 - sin(x))),
     {"method": "groebner"}),
    ((1 - sin(x)) / cos(x) + cos(x) / (1 - sin(x)),
     {"method": "groebner", "polynomial": True}),
    (sin(x) * cos(x), {"method": "combined"}),
    (sqrt(sin(x)**2 + cos(x)**2 + y), {"method": "combined"}),
    (sin(x)**2 + cos(x)**2, {"method": "groebner", "compare": True}),
    (sin(x)**2 + cos(x)**2, {"method": "groebner", "first": False}),
    (sin(x)**2 + cos(x)**2, {"method": "matching", "compare": True}),
    (sin(x)**2 + cos(x)**2, {"method": "fu"}),
    (sin(x)**2 + cos(x)**2, {"method": "fu", "deep": True}),
    (sin(x)**2 + cos(x)**2, {"method": "fu", "first": True}),
    (sin(x)**2 + cos(x)**2, {"method": "old", "deep": True}),
    (sin(50) ** 2 + 5 * cos(50)**2 - 1, {"method": "fu"}),
    (log(sin(x)**2 + cos(x)**2), {"old": True}),
    (log(sin(x)**2 + cos(x)**2), {"old": True, "deep": True}),
    (log(sin(x)**2 + cos(x)**2), {"method": "old", "deep": True}),
    (1 - sin(sin(x)**2 + cos(x)**2)**2, {"old": True, "deep": True}),
    (sin(x) / cos(x), {"old": True, "method": "combined"}),
    (sin(x) / cos(x), {"old": True, "method": "groebner"}),
    (sin(x) / cos(x), {"old": True, "method": "groebner", "hints": ["tan"]}),
    (sqrt(sin(x)**2 + cos(x)**2 + y),
     {"old": True, "method": "groebner", "deep": True}),
    (sin(x) / cos(x), {"old": True, "method": "fu"}),
    (sin(x)**2 * cos(y) / cos(x), {"old": True, "method": "groebner"}),
    (cosh(x)**2 * cosh(y)**2 - cosh(x)**2 * sinh(y)**2 - sinh(x)**2,
     {"old": True, "recursive": True}),
    (cos(x)**2 * sin(y)**2 + cos(x)**2 * cos(y)**2 + sin(x)**2,
     {"old": True, "recursive": True}),
    (Eq(asin(sin(x)), 1), {"inverse": True}),
    (Eq(sin(x)**2 + cos(x)**2, y), {"old": True}),
]


# ---------------------------------------------------------------------------

FUNCTIONS = {"sin": sin, "cos": cos, "tan": tan, "sinh": sinh, "cosh": cosh,
             "tanh": tanh}


def python_hints(hints):
    def one(h):
        if isinstance(h, str):
            return FUNCTIONS[h]
        if isinstance(h, list):
            return (FUNCTIONS[h[0]], *h[1:])
        return h
    return [one(h) for h in hints]


def json_hints(hints):
    def one(h):
        if isinstance(h, list):
            return {"list": [value(v) for v in h]}
        return value(h)
    return [one(h) for h in hints]


def main():
    vectors = []

    def add(op, fn, e, opts):
        kwargs = dict(opts)
        params = dict(opts)
        if "hints" in opts:
            kwargs["hints"] = python_hints(opts["hints"])
            params["hints"] = json_hints(opts["hints"])
        vectors.append(vector(op, [e], lambda e: fn(e, **kwargs), opts=params))

    groebner_simp, namespace = ordered_groebner()
    real = mod.trigsimp_groebner
    mod.trigsimp_groebner = groebner_simp
    ratsimp.ratsimpmodprime = ratsimpmodprime
    try:
        with recording(ANSWERS):
            # (the copy has its own globals)
            namespace["cancel"] = mod.cancel
            rng = random.Random(1)
            exprs = CIRCULAR + HYPERBOLIC + TESTS
            generated = random_exprs(rng, 60)
            for e in exprs + CONTAINERS + generated:
                add("trigsimp", trigsimp, e, {})
            for e in exprs + CONTAINERS[:7] + generated[:35]:
                add("trigsimp", trigsimp, e, {"old": True})
            for e in EXPONENTIAL + TESTS[:12] + generated[35:]:
                add("exptrigsimp", exptrigsimp, e, {})
            for e in INVERSE:
                add("trigsimp", trigsimp, e, {"inverse": True})
            for e in HYPERBOLIC[:12] + TESTS[-10:]:
                add("futrig", futrig, e, {"hyper": False})
            for e in CIRCULAR[::3]:
                add("trigsimp_old", trigsimp_old, e, {"deep": True})
                add("trigsimp_old", trigsimp_old, e, {"first": False})
            for e, opts in OPTIONS:
                add("trigsimp", trigsimp, e, opts)
            for e, opts in GROEBNER:
                add("trigsimp_groebner", groebner_simp, e, opts)
    finally:
        mod.trigsimp_groebner = real
        ratsimp.ratsimpmodprime = real_ratsimp
    write("trigsimp", vectors, __doc__.split("\n")[0], polys=to_json(ANSWERS))


if __name__ == "__main__":
    main()
