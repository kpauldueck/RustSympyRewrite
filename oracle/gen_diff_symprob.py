"""Differential vectors for `sympy.stats.symbolic_probability` and
`sympy.stats.error_prop`: constructors, expand() and the rewrites that
evaluate nothing.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_symprob.py

Writes oracle/diff/core_symprob.json, replayed by
crates/rsympy-core/tests/diff_symprob.rs.
"""

import json
import random

from sympy import Add, Integer, Mul, Rational, Symbol, exp, sin, symbols
from sympy.stats import (CentralMoment, Covariance, Expectation, Moment, Probability,
                         Variance)
from sympy.stats.error_prop import variance_prop
from sympy.stats.rv import RandomSymbol

from areaenc import vector, write

R = random.Random(20261225)
a, b, c = symbols("a b c")
p = Symbol("p", positive=True)
X, Y, Z = map(RandomSymbol, symbols("X Y Z"))
VECTORS = []


def add(op, args, fn):
    v = vector(op, args, fn)
    if "New_(" not in json.dumps(v):
        VECTORS.append(v)


def number():
    return R.choice([Integer(R.randint(-3, 5)), Rational(R.randint(1, 9), R.randint(1, 5)), a, b, p])


def linear():
    return Add(*[number()*v for v in R.sample([X, Y, Z, a, 1], R.randint(1, 3))])


def random_expr(depth=2):
    if depth == 0 or R.random() < 0.15:
        return R.choice([X, X, Y, Y, Z, number(), X**2, a*Y])
    kind = R.random()
    if kind < 0.4:
        return Mul(*[random_expr(depth - 1) for _ in range(R.randint(2, 3))])
    if kind < 0.85:
        return Add(*[random_expr(depth - 1) for _ in range(R.randint(2, 3))])
    return R.choice([lambda e: e**2, sin, exp])(random_expr(depth - 1))


def condition():
    return R.choice([X > a, Y < 1, X + Y >= b])


def cases(cls, *args):
    add(cls.__name__, args, cls)
    try:
        e = cls(*args)
    except Exception:  # noqa: BLE001
        return
    if isinstance(e, cls):
        add("expand", [e], lambda e: e.expand())
        for target in (Expectation, Covariance, Variance, Probability):
            if cls is not Probability and target is not cls:
                add(f"rewrite {target.__name__}", [e], lambda e, t=target: e.rewrite(t))


for i in range(90):
    e, f = (linear(), linear()) if i % 3 == 0 else (random_expr(), random_expr(1))
    given = [condition()] if i % 4 == 0 else []
    cases(Expectation, e, *given)
    cases(Variance, e, *given)
    cases(Covariance, e, f, *given)
    if i % 3 == 0:
        n = R.choice([Integer(1), Integer(2), Integer(3), a])
        cases(Moment, e, n, R.choice([Integer(0), Integer(1), b]), *given)
        cases(CentralMoment, e, n, *given)
        cases(Probability, condition(), *given)

for i in range(60):
    e = R.choice([linear, random_expr])() if i % 2 else R.choice([X, a, Integer(2), X + Y, a + X])
    consts = R.sample([a, b, p, X], R.randint(0, 2))
    for covar in (False, True):
        add("variance_prop", [e, covar, *consts],
            lambda e, covar, *consts: variance_prop(e, consts, covar))

write("symprob", VECTORS,
      "symbolic probabilities and the propagation of errors "
      "(oracle/gen_diff_symprob.py)",
      {f"<{v.symbol.name}>": v for v in (X, Y, Z)})
