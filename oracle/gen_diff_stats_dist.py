"""Differential vectors for the distributions of `sympy.stats.crv_types` and
`sympy.stats.drv_types`: the constructors with their checks, and every closed
formula of every class at SymPy and Python numbers.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_stats_dist.py

Writes oracle/diff/core_stats_dist.json, replayed by
crates/rsympy-core/tests/diff_stats_dist.rs. A Dummy in an answer (the index
of a Sum) is written as the Symbol `<name>_dummy`.

An op is `make` (the constructor, which answers with the arguments of the
distribution), `new` (the class, whose check does not
run) or a method of the distribution; `params` name the class or function.
"""

import inspect

from sympy import Dummy, Float, I, Lambda, Rational, S, Symbol, oo, symbols
from sympy.core.basic import Basic
from sympy.functions.special.hyper import TupleArg
from sympy.stats import crv, crv_types, drv, drv_types

import exprenc
from exprenc import vector, write

# (the sequences inside a hyper)
exprenc._RAW_NS["TupleArg"] = lambda *args: Basic.__new__(TupleArg, *args)

x = Symbol("x")
t = Symbol("t", real=True)
POSITIVE = symbols("a b c d", positive=True)
PLAIN = symbols("a b c d")
INTEGERS = symbols("n1 n2 n3 n4", integer=True, positive=True)
NEGATIVE = symbols("a b c d", negative=True)
H = Rational(1, 2)

# parameters of every kind, for up to four of them
PARAMETERS = [
    POSITIVE, PLAIN, INTEGERS, NEGATIVE,
    (S(1), S(2), S(3), S(4)), (S(2), S(3), S(5), S(7)), (H, 3*H, 5*H, 7*H),
    (Rational(1, 3), Rational(1, 2), Rational(3, 4), S(1)),
    (S(4), S(3), S(2), S(1)), (S(0), S(0), S(0), S(0)), (S(0), S(1), S(2), S(3)),
    (S(-1), S(-2), S(-3), S(-4)), (S(-1), S(1), S(2), S(3)),
    (Float("0.5"), Float("1.5"), Float("2.5"), Float("3.5")),
    (I, 2*I, 3*I, 4*I), (POSITIVE[0], S(2), S(3), S(4)),
    (S(1), POSITIVE[0], S(3), POSITIVE[1]),
    (S(1), oo, S(2), S(3)),
]
CHECKED = [p for i, p in enumerate(PARAMETERS) if i not in (2, 3, 5, 6, 9, 15, 16)]
# for the constructors only: what Python passes
PYTHON = [(1, 2, 3, 4), (0.5, 1.5, 2.5, 3.5), (3, 2, 1, 0), (-1, 1, 2, 3),
          ("1/2", "p", "q", "2"), (2, 0.25, 1, 1)]
FORMULAS = [PARAMETERS[i] for i in (0, 4, 7)]
POINTS = [x, 3, 0.5, H, S(0), S(-2), t]
METHODS = ["pdf", "_cdf", "_characteristic_function",
           "_moment_generating_function", "_quantile"]


def plain(e):
    if not isinstance(e, Basic):
        return e
    return e.xreplace({d: Symbol(d.name + "_dummy") for d in e.atoms(Dummy)})


def classes(module, base):
    return [c for _, c in inspect.getmembers(module, inspect.isclass)
            if issubclass(c, base) and c._argnames and c.__module__ == module.__name__
            and "Handmade" not in c.__name__]


def constructors(module):
    out = []
    for name in module.__all__:
        f = getattr(module, name)
        if name in ("ContinuousRV", "DiscreteRV"):
            continue
        ps = list(inspect.signature(f).parameters.values())[1:]
        out.append((name, f, len([p for p in ps if p.default is p.empty]), len(ps)))
    return out


def main():
    vs = []
    for module in (crv_types, drv_types):
        mod = module.__name__
        for name, f, low, high in constructors(module):
            for args in CHECKED + PYTHON:
                for n in {low, high}:
                    vs.append(vector(
                        "make", list(args[:n]),
                        lambda *a, f=f: list(f("X", *a).pspace.distribution.args),
                        name=f"{mod}.{f.__name__}"))
        base = (crv.SingleContinuousDistribution if module is crv_types
                else drv.SingleDiscreteDistribution)
        for cls in classes(module, base):
            path = f"{mod}.{cls.__name__}"
            n = len(cls._argnames)

            def put(op, args, fn, cls=cls, path=path):
                vs.append(vector(op, list(args), fn, name=path))

            for k, args in enumerate(FORMULAS):
                args = args[:n]
                put("set", args, lambda *a, cls=cls: cls(*a).set)
                for m in METHODS:
                    if m != "pdf" and m not in cls.__dict__:
                        continue
                    points = [POINTS[:1], POINTS, [H]][k]
                    for p in points:
                        put(m, [*args, p],
                            lambda *a, m=m, cls=cls: plain(getattr(cls(*a[:-1]), m)(a[-1])))
            put("integral", POSITIVE[:n],
                lambda *a, cls=cls: plain(cls(*a).expectation(x**2, x, evaluate=False)))
    pdf = Lambda(x, x/2)
    vs.append(vector("pdf", [pdf, 3], lambda p, a: crv_types.ContinuousDistributionHandmade(p)(a),
                     name="sympy.stats.crv_types.ContinuousDistributionHandmade"))
    vs.append(vector("pdf", [pdf, 3], lambda p, a: drv_types.DiscreteDistributionHandmade(p)(a),
                     name="sympy.stats.drv_types.DiscreteDistributionHandmade"))
    vs = list({repr(v): v for v in vs}.values())
    write("stats_dist", vs, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    main()
