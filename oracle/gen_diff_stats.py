"""Differential vectors for `sympy.stats` on finite spaces: rv.py, frv.py,
frv_types.py and rv_interface.py.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_stats.py

Writes oracle/diff/core_stats.json, replayed by
crates/rsympy-core/tests/diff_stats.rs. A vector is a Python expression,
which the test gives to rsympy's own evaluator with the names of
`sympy.stats` in its locals (`NAMES`, written to the vectors' params).
A Dummy in an answer is written as the Symbol `<name>_dummy`, and an answer
that holds a class of `sympy.stats` as its `str`.
"""

import signal
import warnings

import sympy
from sympy import Dummy, S, Symbol
from sympy.core.basic import Basic
from sympy.stats import frv, frv_types, rv, rv_interface

from exprenc import vector, write

warnings.simplefilter("ignore")

NAMES = {}
for module, names in {
    rv: """given P:probability E:expectation density cdf where quantile
        characteristic_function moment_generating_function dependent
        independent pspace random_symbols pspace_independent is_random
        rv_subs""",
    rv_interface: """moment cmoment smoment variance std:standard_deviation
        covariance correlation skewness kurtosis entropy median
        factorial_moment coskewness""",
    frv_types: """FiniteRV DiscreteUniform Die Bernoulli Coin Binomial
        Hypergeometric Rademacher IdealSoliton RobustSoliton
        FiniteDistributionHandmade DiscreteUniformDistribution
        DieDistribution BernoulliDistribution BinomialDistribution
        HypergeometricDistribution RademacherDistribution
        IdealSolitonDistribution RobustSolitonDistribution""",
    frv: """SingleFiniteDomain ProductFiniteDomain ConditionalFiniteDomain
        SingleFinitePSpace""",
}.items():
    for n in names.split():
        short, _, name = n.partition(":")
        NAMES[short] = (module.__name__, name or short)

X, Y = "Die('X', 6)", "Die('Y', 6)"
RVS = [
    X,
    "Die('D', 4)",
    "Bernoulli('B', Rational(1, 3))",
    "Bernoulli('B', p, 2, -1)",
    "Coin('C', Rational(2, 5))",
    "Binomial('N', 3, Rational(1, 4))",
    "Binomial('N', 2, p, 1, 0)",
    "Binomial('N', 2, Rational(1, 2), a, b)",
    "Hypergeometric('H', 7, 4, 3)",
    "Rademacher('R')",
    "DiscreteUniform('U', [1, 3, 5, 8])",
    "DiscreteUniform('U', [a, b, c])",
    "FiniteRV('F', {1: Rational(1, 2), 3: Rational(1, 3), 6: Rational(1, 6)})",
    "FiniteRV('F', {-2: 0.25, 0: 0.5, 2: 0.25})",
    "FiniteRV('F', {x: Rational(1, 4), y: Rational(3, 4)})",
    "IdealSoliton('S', 5)",
    "RobustSoliton('S', 6, Rational(1, 2), Rational(3, 10))",
    "RobustSoliton('S', 6, 0.5, 0.3)",
]
NUMERIC = [r for r in RVS if not any(
    s in r for s in ("p,", "p)", "a, b", "Coin", "{x"))]
BAD = [
    "Die('X', 0)", "Die('X', -3)", "Die('X', Rational(3, 2))", "Die('X', 2.5)",
    "Bernoulli('B', 3)", "Bernoulli('B', -0.5)", "Binomial('N', -1, 0.5)",
    "Binomial('N', 2, 3)", "Binomial('N', Rational(5, 2), 0.5)",
    "Hypergeometric('H', -1, 2, 3)", "Hypergeometric('H', 5, 7.5, 3)",
    "DiscreteUniform('U', [1, 1, 2])", "DiscreteUniform('U', [])",
    "FiniteRV('F', {1: 2, 2: 3}, check=True)",
    "FiniteRV('F', {1: Rational(1, 2), 2: Rational(1, 2)}, check=True)",
    "FiniteRV('F', {1: x}, check=True)", "FiniteRV('F', {1: 2, 2: 3})",
    "IdealSoliton('S', -12)", "IdealSoliton('S', 1.5)",
    "RobustSoliton('S', -12, 0.1, 0.02)", "RobustSoliton('S', 13, 1.9, 0.4)",
    "RobustSoliton('S', 15, 0.6, -0.2)", "Die(3, 6)", "Die('X', n)", "Die(x, 6)",
]
ONE = [
    "{f}(%s)".format(f=f) for f in """E variance std skewness kurtosis entropy
        median cdf quantile characteristic_function moment_generating_function
        pspace random_symbols""".split()
] + [
    "E(%s**2)", "E(2*%s + 1)", "E(cos(%s))", "moment(%s, 3)", "moment(%s, 2, 1)",
    "cmoment(%s, 3)", "smoment(%s, 3)", "factorial_moment(%s, 2)", "cdf(%s**2)",
    "variance(3*%s - 2)", "entropy(%s, b=2)", "E(%s, evaluate=False)",
    "P(%s > 1)", "P(%s <= 2)", "P(Ne(%s, 1))", "P(%s**2 > 4)", "P(%s > 2, evaluate=False)",
    "where(%s > 1)", "where(%s**2 < 10).set", "where(%s > 1).as_boolean()",
    "E(%s, {0} > 1)", "P({0} < 4, {0} > 1)", "variance(%s, {0} > 1)",
    "cdf(%s, {0} > 1)", "given(%s, {0} > 1)", "pspace(%s).domain",
    "pspace(%s).domain.set", "pspace(%s).distribution", "pspace(%s).domain.as_boolean()",
    "pspace(%s).distribution.set", "pspace(%s).distribution.dict",
    "%s.symbol", "is_random(%s + x)", "rv_subs(%s + x)", "median(%s)", "latex(%s)",
]
XY = [f.strip().replace("X", X).replace("Y", Y) for f in """
    E(X + Y)|E(X*Y)|E(X, X + Y > 9)|E(X - Y, X > Y)|variance(X + Y)|std(X - Y)
    covariance(X, Y)|covariance(X, X + Y)|correlation(X, X + Y)|correlation(X, Y)
    skewness(X + Y)|kurtosis(X + 2*Y)|cdf(X + Y)|quantile(X + Y)|median(X + Y)
    P(X + Y > 9)|P(X > Y)|P(X*Y > 12)|P(X > 3, X + Y > 7)|P(X + Y > 7, X > 3)
    P(X > 3, Y > 2)|P(And(X > 3, Y > 2))|P(Or(X > 3, Y > 2))|P(Not(X > 3))
    P(Or(X > 5, X < 2))|P(And(X > 2, X < 5), X > 3)|P(X > 7)|P(X < 7)|P(True)|P(False)
    where(X > Y)|where(And(X > 3, Y > 4))|where(And(X > 3, Y > 4)).as_boolean()
    where(X + Y > 10).as_boolean()|where(X > Y).set|given(X + Y, X > Y)
    independent(X, Y)|pspace_independent(X, Y)|dependent(X, Y)|pspace(X + Y)
    pspace(X + Y).domain|pspace(X + Y).domain.symbols|random_symbols(X + Y)
    coskewness(X, Y, X + Y)|coskewness(X, Y, X)|moment(X + Y, 2)|E(X/Y)
    variance(X, X + Y > 9)|entropy(X + Y)|E(Max(X, Y))|cdf(X, X > Y)
    E(3)|E(x)|variance(x)|pspace(x)|given(x, X > 2)|given(X, x > 2)|P(x > 2)
    P(X)|P(X + 1)|where(x > 2)|density(3)|cdf(3)|median(3)|median(x)|E(X, Y > 2)
    pspace(X).where(X > 3)|pspace(X).probability(X > 3)|pspace(X).conditional_space(X > 3)
    pspace(X).compute_expectation(X)|pspace(X).density|pspace(X).symbols|pspace(X).value
    pspace(X).is_Finite|pspace(X).is_Continuous|pspace(X).symbol|X.name|X.pspace
    pspace(X).domain.elements|E(X).free_symbols|X.free_symbols|(X + Y).subs(X, 3)
    P(X > a)|E(X, X > a)|E(X**a)|E(a*X + b)|variance(a*X + b)|smoment(X, a)
    characteristic_function(X + Y)|moment_generating_function(X*Y)
""".replace("\n", "|").split("|") if f.strip()]
OTHER = [
    "SingleFiniteDomain(x, FiniteSet(1, 2, 3))",
    "SingleFiniteDomain(x, FiniteSet(1, 2, 3)).as_boolean()",
    "ProductFiniteDomain(SingleFiniteDomain(x, FiniteSet(1, 2)), SingleFiniteDomain(y, FiniteSet(3))).as_boolean()",
    "ProductFiniteDomain(SingleFiniteDomain(x, FiniteSet(1, 2)), SingleFiniteDomain(y, FiniteSet(3))).set",
    "ConditionalFiniteDomain(SingleFiniteDomain(x, FiniteSet(1, 2, 3)), x > 1).set",
    "ConditionalFiniteDomain(SingleFiniteDomain(x, FiniteSet(1, 2, 3)), x > 1).as_boolean()",
    "ConditionalFiniteDomain(SingleFiniteDomain(x, FiniteSet(1, 2, 3)), x > 1).elements",
    "ConditionalFiniteDomain(SingleFiniteDomain(x, FiniteSet(1, 2, 3)), x > y).set",
    "SingleFinitePSpace('Z', DieDistribution(4))",
]
DISTS = [
    "DieDistribution(6)", "DieDistribution(n)", "BernoulliDistribution(p, 1, 0)",
    "BernoulliDistribution(Rational(1, 3), x, y)", "BinomialDistribution(4, p, 1, 0)",
    "BinomialDistribution(n, p, 1, 0)", "BinomialDistribution(3, Rational(1, 3), 2, 5)",
    "HypergeometricDistribution(7, 4, 3)", "HypergeometricDistribution(n, 4, 3)",
    "RademacherDistribution()", "IdealSolitonDistribution(5)", "IdealSolitonDistribution(k)",
    "RobustSolitonDistribution(6, Rational(1, 2), Rational(3, 10))",
    "RobustSolitonDistribution(k, Rational(1, 2), Rational(3, 10))",
    "DiscreteUniformDistribution(1, 3, 5)",
]
POINTS = ["1", "2", "0", "7", "-1", "Rational(1, 2)", "1.5", "x", "k", "x + 1", "pi"]


class Timeout(Exception):
    pass


def alarm(*_):
    raise Timeout


def run(code, scope):
    v = eval(code, scope)
    if code.endswith(".dict") and isinstance(v, dict):
        # made from a Python set, whose order is the hash seed's
        v = dict(sorted(v.items(), key=lambda i: str(i[0])))
    return answer(v)


def answer(v):
    if isinstance(v, frv.FiniteDensity):
        return dict(v)
    if isinstance(v, (set, frozenset)):
        return sorted(map(str, v))
    if isinstance(v, (list, tuple)):
        return [answer(i) for i in v]
    if isinstance(v, dict):
        return {answer(k): answer(i) for k, i in v.items()}
    if not isinstance(v, Basic):
        return v
    if any(type(i).__module__.startswith("sympy.stats") for i in sympy.preorder_traversal(v)):
        return str(v)
    # (a Dummy bound by a Lambda is not in its atoms' order: by name)
    return v.xreplace({d: Symbol(d.name + "_dummy") for d in v.atoms(Dummy)})


def main():
    scope = vars(sympy).copy()
    for short, (module, name) in NAMES.items():
        scope[short] = getattr({m.__name__: m for m in (rv, frv, frv_types, rv_interface)}[module], name)
    scope |= {s: Symbol(s) for s in "abcxyz"}
    scope |= {"p": Symbol("p", positive=True), "n": Symbol("n", positive=True, integer=True),
              "k": Symbol("k", integer=True)}
    assert scope["S"] is S

    code = BAD + XY + OTHER
    for r in RVS:
        code += [t.replace("%s", r).replace("{0}", r) for t in ONE]
    for d in DISTS:
        code += [f"{d}.{a}" for a in ("set", "dict", "is_symbolic", "args")]
        code += [f"{d}.pmf({p})" for p in POINTS] + [f"{d}(2)", f"2 in {d}"]
        code += [f"{d}.{a}" for a in ("low", "high")]
    signal.signal(signal.SIGALRM, alarm)
    vs = []
    for c in dict.fromkeys(code):
        signal.alarm(3)
        try:
            vs.append(vector("eval", [c], lambda c: run(c, scope)))
        except Timeout:
            print("too slow:", c)
        finally:
            signal.alarm(0)
    names = {k: ".".join(v) for k, v in NAMES.items()}
    names["latex"] = "sympy.printing.latex.latex"
    vs.insert(0, {"op": "names", "args": [{"dict": [
        [{"str": k}, {"str": v}] for k, v in names.items()]}], "out": {"none": None}})
    write("stats", vs, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    main()
