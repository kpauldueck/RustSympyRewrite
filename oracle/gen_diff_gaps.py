"""Differential vectors for the functions SymPy's own core, simplify,
concrete and sets tests call: radsimp and its relatives, sqrtdenest, cse,
fu, finite sums and products, sums over KroneckerDelta, ordinals,
AccumBounds.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_gaps.py

Writes oracle/diff/core_gaps.json, replayed by
crates/rsympy-core/tests/diff_gaps.rs through the routes by name that the
test suite replay uses: an op `call NAME` calls the function NAME, `method
NAME` the first argument's method, `op SYMBOL` a binary operator. All
expressions come from one seeded generator (GAPS_SEED and GAPS_COUNT change
it, GAPS_OUT names another area, for a throwaway comparison).
"""

import importlib
import operator
import os
import random

from sympy import (AccumBounds, Add, Function, I, Integer, KroneckerDelta,
                   Mul, Pow, Product, Rational, S, Sum, Symbol, cos, cot, csc,
                   exp, factorial, oo, pi, sec, sin, sqrt, symbols, tan)
from sympy.sets.ordinals import omega

from exprenc import vector, write

x, y, z = symbols("x y z")
p = Symbol("p", positive=True)
k, l, n, m = symbols("k l n m", integer=True)
A, B = symbols("A B", commutative=False)
f = Function("f")

OPS = {"+": operator.add, "*": operator.mul, "**": operator.pow,
       "-": operator.sub, "/": operator.truediv, "<": operator.lt,
       "<=": operator.le}


class Pool:
    """Random expressions of the kinds the functions work on."""

    def __init__(self, seed):
        self.rng = random.Random(seed)

    def pick(self, items):
        return items[self.rng.randrange(len(items))]

    def number(self):
        i = Integer(self.pick([-5, -3, -2, -1, 1, 1, 2, 3, 4, 7]))
        return i / self.pick([1, 1, 1, 2, 3, 6])

    def root(self):
        return sqrt(self.pick([2, 3, 5, 6, 7, 10, 15]))

    def surd(self, size=3):
        """A sum of rational multiples of square roots."""
        terms = [self.number() * self.pick([1, self.root(), self.root()])
                 for _ in range(self.rng.randint(1, size))]
        return Add(*terms)

    def nested(self):
        a = self.surd(2) ** 2 if self.rng.random() < 0.5 else self.surd(3)
        r = sqrt(a.expand())
        if self.rng.random() < 0.3:
            r = r + self.surd(2)
        if self.rng.random() < 0.2:
            r = 1 / r
        return r

    def ratio(self):
        num = self.pick([S.One, self.number(), self.surd(), x, x + self.root()])
        syms = [self.root(), sqrt(x), sqrt(y), x, self.number(), sqrt(p),
                y * sqrt(x), sqrt(x + 1)]
        # (four symbolic roots take SymPy minutes)
        den = Add(*[self.number() * self.pick(syms)
                    for _ in range(self.rng.randint(1, 3))])
        return num / den

    def poly(self, syms, size=4, degree=3):
        terms = []
        for _ in range(self.rng.randint(1, size)):
            term = self.number()
            for _ in range(self.rng.randint(0, degree)):
                term *= self.pick(syms)
            terms.append(term)
        return Add(*terms)

    def angle(self):
        a = self.pick([x, x, y, 2 * x, 3 * x, 4 * x, x / 2, x + y, x - y,
                       2 * x + y, x + y + z, x + 1, x + pi / 7])
        return a

    def trig(self, kinds=(sin, cos), terms=3, factors=3):
        """A sum of products of trigonometric functions."""
        out = []
        for _ in range(self.rng.randint(1, terms)):
            term = self.pick([S.One, S.One, self.number(), self.root(), x])
            for _ in range(self.rng.randint(1, factors)):
                g = self.pick(kinds)(self.angle())
                term *= g ** self.pick([1, 1, 1, 2, 2, 3, 4, -1, -2])
            out.append(term)
        return Add(*out)

    def shared(self, depth=3):
        """An expression with subexpressions that repeat."""
        subs = [x + y, x * y, sin(x), sqrt(x + y), x + y + z, f(x), x * y * z,
                x**2, x - y, A * B, A * B + x, 1 / (x + y)]
        e = self.pick(subs)
        for _ in range(depth):
            t = self.pick(subs)
            e = self.pick([lambda: e + t, lambda: e * t, lambda: e**2 + t,
                           lambda: cos(e) + t, lambda: e / (1 + t),
                           lambda: exp(t) * e])()
        return e

    def summand(self, i):
        c = self.rng.random()
        if c < 0.4:
            return self.poly([i, i, n, x], 3)
        if c < 0.6:
            return self.pick([x, S(2), S.Half, y, S(3)]) ** (
                self.pick([1, 2, -1]) * i + self.pick([0, 1, n])) * self.number()
        if c < 0.75:
            return 1 / (i + self.pick([1, 2, 3])) * self.number()
        if c < 0.85:
            return self.number() / ((i + 1) * (i + self.pick([2, 3])))
        return self.pick([f(i), i * f(i), sin(i), factorial(i), x, S(2),
                          f(i) - f(i + 1)])

    def limits(self, i):
        lo = self.pick([Integer(0), S.One, S(2), S(-2), m])
        hi = self.pick([lo + 1, lo + 3, lo + 5, lo - 1, lo - 2, n, n, n + 1,
                        n - 1, m, oo])
        return (i, lo, hi)

    def delta(self, i):
        d = KroneckerDelta(i, self.pick([l, n, m + 1, S(2), l - 1, 2 * l]))
        e = self.pick([S.One, x, f(i), i, x + i, y])
        out = d * e
        if self.rng.random() < 0.4:
            out = out + self.pick([x, y, KroneckerDelta(i, m), i])
        if self.rng.random() < 0.2:
            out = out * (x + KroneckerDelta(i, l))
        return out

    def ordinal(self):
        w = omega
        c = self.pick
        terms = [c([w**w, w**(w + 1), w**3, w**2, w, w**2 * 3, w * 5])
                 for _ in range(self.rng.randint(0, 3))]
        e = c([w, w**2, w * 3, w**w])
        for t in terms:
            e = e + t
        if self.rng.random() < 0.6:
            e = e + c([1, 2, 7])
        return e

    def bounds(self):
        a, b = sorted([self.number(), self.number()])
        a = self.pick([a, a, a, -oo, S.Zero])
        b = self.pick([b, b, b, oo])
        if a > b:
            a, b = b, a
        return AccumBounds(a, b)


def call(name, *args):
    """The vector of the function called `name`."""
    module, function = name.rsplit(".", 1)
    fn = getattr(importlib.import_module(module), function)
    return vector(f"call {name}", list(args), fn)


def method(name, *args):
    return vector(f"method {name}", list(args),
                  lambda e, *rest: getattr(e, name)(*rest))


def binary(op, a, b):
    return vector(f"op {op}", [a, b], OPS[op])


FU = "sympy.simplify.fu."
RADSIMP = "sympy.simplify.radsimp."


def surds(pool, count):
    for _ in range(count):
        e = pool.ratio()
        yield call(RADSIMP + "radsimp", e)
        yield call(RADSIMP + "collect_sqrt", pool.surd(4) * pool.pick([1, x, x + 1]))
        yield call(RADSIMP + "collect_const",
                   Add(*[pool.number() * pool.pick([1, pool.root()]) * pool.pick([x, y, z, 1])
                         for _ in range(4)]))
        yield call(RADSIMP + "split_surds", pool.surd(4) + sqrt(2) + sqrt(3))
        yield call(RADSIMP + "rad_rationalize", pool.number(), sqrt(2) + pool.surd(2))
        yield call(RADSIMP + "rcollect", pool.poly([x, y, z], 5), x, y)
        yield call("sympy.simplify.sqrtdenest.sqrtdenest", pool.nested())
        yield call("sympy.simplify.sqrtdenest.sqrtdenest",
                   sqrt((pool.surd(3) ** 2).expand()))
        yield method("normal", pool.ratio() + pool.number())


def trigonometric(pool, count):
    of_one = ["TR1", "TR2", "TR2i", "TR3", "TR4", "TR5", "TR6", "TR7", "TR8", "TR9",
              "TR10", "TR10i", "TR11", "TR13", "TRmorrie", "TR14", "TR15", "TR16",
              "TR22", "TR111", "TRpower", "L", "sincos_to_sum"]
    kinds = {"TR1": (sec, csc, sin), "TR2": (tan, cot, sin), "TR13": (tan, cot),
             "TR22": (tan, cot), "TR111": (tan, sin, cos), "TR3": (sin, cos, tan, sec)}
    for _ in range(count):
        for name in of_one:
            size = 2 if name in ("TR8", "TRpower", "sincos_to_sum", "TR11") else 3
            e = pool.trig(kinds.get(name, (sin, cos)), size, size)
            yield call(FU + name, e)
        c = pool.number()
        a, b = pool.angle(), pool.angle()
        for g, h in ((sin, sin), (cos, cos), (sin, cos)):
            yield call(FU + "TR9", c * g(a) + pool.pick([1, -1]) * c * h(b))
            yield call(FU + "TR10i", c * sin(a) * g(b) + pool.pick([1, -1]) * c * cos(a) * h(b))
        yield call(FU + "TR10i", pool.pick([1, sqrt(3)]) * cos(a) + pool.pick([1, sqrt(3)]) * sin(a))
        yield call(FU + "TRmorrie", Mul(*[cos(2**i * x) ** pool.pick([1, 1, 2]) for i in range(4)
                                          if pool.rng.random() < 0.8]))
        yield call(FU + "TR14", (cos(x) - 1) ** pool.pick([1, 2, 3]) * (cos(x) + 1) ** pool.pick([1, 2]) * (sin(y) - 1))
        yield call(FU + "TR12", tan(pool.angle()) + tan(pool.angle()))
        yield call(FU + "trig_split", pool.trig(terms=1), pool.trig(terms=1))
        yield call(FU + "as_f_sign_1", pool.trig(terms=1) * pool.number() + pool.number())
        yield call(FU + "TR4", pool.pick([sin, cos, tan])(
            Mul(pi, pool.pick([S.Half, Rational(1, 3), Rational(5, 6)]), evaluate=False)))


def shared(pool, count):
    for i in range(count):
        exprs = [pool.shared() for _ in range(pool.rng.randint(1, 3))]
        yield call("sympy.simplify.cse_main.cse", exprs)
        yield call("sympy.simplify.cse_main.cse", [pool.poly([x, y, z, A, B], 5)] + exprs[:1])


def sums(pool, count):
    concrete = "sympy.concrete."
    for _ in range(count):
        e = Sum(pool.summand(k), pool.limits(k))
        yield method("doit", e)
        yield method("doit", Product(pool.summand(k), pool.limits(k)))
        if pool.rng.random() < 0.3:
            yield method("doit", Sum(pool.poly([k, l, x], 3), (k, 0, pool.pick([l, n, S(3)])),
                                     (l, 1, pool.pick([n, S(4), m]))))
        yield method("change_index", e, k, pool.pick([k + 1, k - 2, -k, 1 - k, k + n]), l)
        yield method("reverse_order", e, k)
        yield call(concrete + "delta.deltasummation", pool.delta(k), pool.limits(k))
        yield call(concrete + "delta.deltaproduct", pool.delta(k), pool.limits(k))
        yield call(concrete + "delta._simplify_delta", pool.delta(k) * KroneckerDelta(l, k))


def orders(pool, count):
    for _ in range(count):
        a, b = pool.ordinal(), pool.ordinal()
        yield binary("+", a, b)
        yield binary("*", a, b)
        yield binary("<", a, b)
        yield binary("**", a, pool.pick([1, 2, 3, omega]))
        a, b = pool.bounds(), pool.bounds()
        for op in ("+", "-", "*", "/", "<", "<="):
            yield binary(op, a, b)
        yield binary("**", a, pool.pick([S(2), S(3), S(-1), S(-2), S.Half]))
        yield binary("*", a, pool.number())
        yield binary("+", pool.number(), a)


def binomials(pool, count):
    for _ in range(count):
        a = pool.rng.randint(400, 3000)
        yield call("sympy.functions.combinatorial.factorials.binomial",
                   Integer(a), Integer(pool.rng.randint(200, a)))


def powers(pool, count):
    for _ in range(count):
        b = pool.pick([x, p, x * y, p * x, x**2, exp(x), x + y, -x])
        e = Pow(Pow(b, pool.pick([n, y, S(2), S.Half, 2 * n, y / 2])),
                pool.pick([n, S.Half, y, S(3), x / 2])) * pool.pick([S.One, x**n, p**y, exp(y)])
        yield call("sympy.simplify.powsimp.powdenest", e)
        yield call("sympy.simplify.powsimp.powsimp", e, False, pool.pick(["all", "exp", "base"]))
        yield call("sympy.simplify.powsimp.powsimp", e, True, pool.pick(["all", "exp"]))
        yield call("sympy.functions.combinatorial.numbers._nT", pool.rng.randint(0, 30),
                   pool.rng.randint(0, 12))


def main():
    pool = Pool(int(os.environ.get("GAPS_SEED", "0")))
    count = int(os.environ.get("GAPS_COUNT", "40"))
    vectors = []
    for part, times in ((surds, 3), (trigonometric, 1), (shared, 2), (sums, 2),
                        (orders, 2), (powers, 2), (binomials, 1)):
        vectors.extend(part(pool, count * times))
    write(os.environ.get("GAPS_OUT", "gaps"), vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
