"""Differential vectors for sympy/concrete: Sum and Product.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_concrete.py

Writes oracle/diff/core_concrete.json, replayed by
crates/rsympy-core/tests/diff_concrete.rs. Covers `doit` of sums and
products over finite, symbolic, infinite, empty and reversed ranges
(direct, polynomial, geometric, zeta and harmonic, telescoping, with
Piecewise, KroneckerDelta and several limits), `change_index`, `reorder`,
`reverse_order`, `index`, `rewrite`, `subs`, `is_convergent`,
`euler_maclaurin`, `evalf` (`hypsum` and `evalf_sum`), delta.py and
guess.py.

`crates/rsympy-core/src/concrete/hooks.rs` answers some calls into solvers and
`simplify` for simple inputs only. The families `delta`, `telescopic`,
`gosper` and "what polys and hyper do" hold those answers to SymPy.
"""

import os
import pathlib
import random
import signal

from sympy import (Eq, Float, Function, I, Integer, KroneckerDelta, Ne,
                   Piecewise, Product, Rational, S, Sum, Symbol, Tuple,
                   binomial, cos, cosh, exp, factorial, gamma, harmonic, log, oo, pi,
                   rf, sin, sqrt, symbols, tanh, zeta)
from sympy.concrete.delta import (_extract_delta, deltaproduct,
                                  deltasummation)
from sympy.concrete.gosper import gosper_normal, gosper_sum, gosper_term
from sympy.concrete.guess import (find_simple_recurrence,
                                  find_simple_recurrence_vector,
                                  guess_generating_function,
                                  guess_generating_function_rational,
                                  guess, rationalize)
from sympy.concrete.summations import eval_sum_residue, summation, telescopic
from sympy.polys.polyfuncs import rational_interpolate
from sympy.simplify.combsimp import combsimp
from sympy.simplify.simplify import factor_sum, sum_add, sum_combine

import exprenc
from exprenc import enc, vector, write

# The families make more cases than a vector file should hold, so a random
# share is kept. A throwaway run can take all of them:
#   CONCRETE_SHARE=1 CONCRETE_OUT=/tmp/x python oracle/gen_diff_concrete.py
SHARE = float(os.environ.get("CONCRETE_SHARE", "0.12"))
if "CONCRETE_OUT" in os.environ:
    exprenc.DIFF = pathlib.Path(os.environ["CONCRETE_OUT"])
PICK = random.Random(int(os.environ.get("CONCRETE_SEED", "7")))

x, y, a, b, c = symbols("x y a b c")
k = Symbol("k")
i, j, l = symbols("i j l", integer=True)
n = Symbol("n", integer=True, positive=True)
m = Symbol("m", integer=True)
p = Symbol("p", integer=True, nonnegative=True)
q = Symbol("q", positive=True)
A, B = symbols("A B", commutative=False)
f, g = Function("f"), Function("g")
half = Rational(1, 2)

V, SEEN = [], set()


class Skip(BaseException):
    """The result has a Dummy, or SymPy takes too long to find it."""


def timeout(*_):
    raise Skip


signal.signal(signal.SIGALRM, timeout)


def add(op, args, fn, share=1.0, **params):
    if PICK.random() >= SHARE * share:
        return
    key = repr((op, [enc(e) if hasattr(e, "args") else e for e in args],
                sorted(params.items())))
    if key in SEEN:
        return
    SEEN.add(key)

    def run(*args_):
        r = fn(*args_)
        for e in r if isinstance(r, tuple) else [r]:
            try:
                if hasattr(e, "args") and "Dummy(" in enc(e):
                    raise Skip
            except (ValueError, NameError) as exc:
                # an int too long for Python to print, or a hyper, which
                # holds a class the encoding does not have
                raise Skip from exc
        return r
    signal.alarm(60)
    try:
        V.append(vector(op, args, run, **params))
    except Skip:
        pass
    finally:
        signal.alarm(0)


def doit(e, share=1.0, **hints):
    add("doit", [e], lambda e_: e_.doit(**hints), share, hints=hints)


# ------------------------------------------------------------------ doit

RANGES = [(1, 4), (0, 0), (-2, 3), (3, 1), (3, 2), (5, -1), (1, n), (0, n),
          (0, p), (n, 2*n), (m, m + 3), (m + 2, m - 1), (1, n - 1), (n, 1),
          (a, b), (a, a + 2), (half, n), (1, oo), (0, oo), (2, oo), (-oo, 0),
          (-oo, oo), (n, oo), (oo, 1), (oo, 0), (-2, oo), (half, 3 + half)]


def terms(v):
    polys = [S.Zero, S.One, Integer(3), a, v, v**2, v**3, v**5, 2*v + 1,
             (v + 1)*(v - 2), a*v + b, (v + a)**2, v*(v + 1)/2, v**2*x,
             v**2/3 - v/7, 2*v**2 - 5*v + 3]
    geometric = [2**v, half**v, x**v, 3*2**v, v*2**v, x**(2*v), 2**(-v),
                 a*x**v, 2**(3*v + 1), (-1)**v, 3**v/5**v, 2**v + v, exp(v),
                 exp(-v), x**(v + 1), x**v*y**v, Float("0.5")**v, I**v]
    inverse = [1/v, 1/v**2, 1/v**3, 1/v**4, (-1)**v/v**2, (-1)**v/v, 2/v**2,
               a/v**2, 1/(v + 1), 1/(v + 3), 1/(v + 1)**2, 1/v**half,
               v**(-x), 1/(2*v), (-1)**(v + 1)/v**3, 1/v + 1/v**2,
               1/(v*(v + 1)), 1/(2*v + 1), 1/v**5, v**(-Rational(3, 2))]
    other = [f(v), f(v) - f(v + 1), f(v)*g(v), a*f(v), sin(v), log(v), sin(x),
             1/factorial(v), factorial(v), x**v/factorial(v), binomial(n, v),
             harmonic(v), f(v + 2) - f(v), sin(v) - sin(v - 1), rf(v, 2),
             A*B**v, A*v, cos(v)**2, sqrt(v), abs(v), v**v,
             Piecewise((v, v < 3), (0, True)), Piecewise((1, Eq(v, 2)), (v, True)),
             Piecewise((v, v > 1), (x, True)), Piecewise((x**v, x < 1), (v, True)),
             KroneckerDelta(v, 2), KroneckerDelta(v, m), v*KroneckerDelta(v, m),
             KroneckerDelta(v, 2) + v, tanh(v), cosh(v), zeta(v)]
    return polys + geometric + inverse + other


for v in (k, i):
    for e in terms(v):
        for lo, hi in RANGES:
            infinite = oo in (lo, hi) or -oo in (lo, hi)
            doit(Sum(e, (v, lo, hi)), 0.05 if infinite else 0.6)
            doit(Product(e, (v, lo, hi)), 0.1 if infinite else 0.35)

NESTED = [((i, 1, 3), (j, 1, 2)), ((i, 1, j), (j, 1, 3)), ((i, 1, n), (j, 1, m)),
          ((i, j, 3), (j, 1, 3)), ((i, 1, j), (j, 1, n)), ((i, 1, 2), (i, 1, 3)),
          ((i, a, b), (j, 0, 2)), ((i, 0, 2), (j, a, b)), ((i, 3, 1), (j, 1, 2)),
          ((i, 0, oo), (j, 0, 2))]
for e in [i*j, i + j, S.One, i, j**2, x**i*y**j, f(i, j), KroneckerDelta(i, j),
          2**(i + j), i**j, 1/(i + j), a, (i + j)**2]:
    for limits in NESTED:
        doit(Sum(e, *limits), 2)
        doit(Product(e, *limits))
        doit(Sum(Product(e, limits[0]), limits[1]))
        doit(Product(Sum(e, limits[0]), limits[1]))
        doit(Sum(e, *limits), 0.3, deep=False)
        doit(Sum(Sum(e, limits[0]), limits[1]), 0.3, deep=False)
for e in (i, i**2, f(i), x):
    for limits in ([i], [(i, n)], [(i, i, n)], [(i, 1, i)], [(i, 1, 2), j]):
        try:
            doit(Sum(e, *limits), 3)
            doit(Product(e, *limits), 3)
        except ValueError:
            pass

# hooks.apart: polynomials and monomials in the variable
for e in [a*b*i**2 + c, (a + b)*i, i*(i + a)*(i + b), (2*i + 1)**3, pi*i,
          sqrt(2)*i + 1, (i + 1)**2/3, i**2/a, (i + a)/b, 3/(2*i**2), a/i**4,
          (i + 1)/i, (i**2 + i)/i**3, (i - 1)*(i + 1)/(2*i), i**4 - i,
          A*i**2 + B*i, A/i**2, (i*A)*(i + 1)]:
    for lo, hi in [(1, n), (0, 3*n), (m, n), (2, n + 1), (1, oo)]:
        doit(Sum(e, (i, lo, hi)), 1.5)

# ---------------------------------------------------------- KroneckerDelta

D = KroneckerDelta
DELTAS = [D(i, j), D(i, j)*x, D(i, 2), D(i, j)*i, D(i, j) + 1, D(i, j) + x,
          D(i, j)*D(i, l), D(i, j)*D(j, l), D(j, l), x*D(i, j) + y*D(i, l),
          (D(i, j) + D(i, l))*x, D(2*i, j), D(i + 1, j), D(i + j, 3),
          D(3*i, 2*j), D(i, j)*f(i), (x + y*D(i, j))*(x + D(i, l)),
          x*(y + D(i, j)), (x + y)*D(i, j), x + y*D(i, 1), A*D(i, j),
          D(i, j)**2, D(i, i + 1), D(i, j)*A*B, i*D(i, j) + i, x**D(i, j),
          D(-i, j), D(i, -1), D(1 - i, j), A + B*D(i, j), D(l*i, j), D(i, x)]
for e in DELTAS:
    add("extract_delta", [e, i], _extract_delta, 2)
    for lo, hi in [(1, 3), (1, n), (m, n), (-oo, oo), (1, oo), (0, 0), (n, 1),
                   (a, b), (3, 1), (1, j), (l, l + 2)]:
        for flag in (False, True):
            add("deltasummation", [e, Tuple(i, lo, hi), flag],
                lambda e_, l_, fl: deltasummation(e_, tuple(l_), fl), 1.2)
        if oo not in (hi, -lo):
            add("deltaproduct", [e, Tuple(i, lo, hi)],
                lambda e_, l_: deltaproduct(e_, tuple(l_)))
        doit(Sum(e, (i, lo, hi)), 0.7)

# ------------------------------------------------------------- telescopic

for e in [f(i), 1/i, 1/(i + 1), sin(i), log(i), i**2, 2**i, factorial(i)]:
    for s1 in (0, 1, 3):
        for s2 in (0, 1, 2, -1):
            for lo, hi in [(1, n), (m, n), (1, 9), (0, oo)]:
                args = [e.subs(i, i + s1), -e.subs(i, i + s2),
                        Tuple(i, lo, hi)]
                if s1 != s2:
                    add("telescopic", args,
                        lambda L, R, t: telescopic(L, R, tuple(t)), 0.7)
                    doit(Sum(args[0] + args[1], (i, lo, hi)), 0.7)

# --------------------------------------------------------- changing limits

BASE = [Sum(i, (i, 1, n)), Sum(i*j, (i, 1, 3), (j, 2, m)), Sum(f(i), (i, a, b)),
        Product(i, (i, 1, n)), Product(f(i, j), (i, a, b), (j, i, 5)),
        Sum(x**i, (i, 0, oo)), Sum(i*j, (i, 1, j), (j, 1, n)),
        Product(x + i, (i, m, m + 4)), Sum(i, (i, 5, 1)), Sum(i*x, (i, 1, oo)),
        Sum(i + j, (i, 1, 2), (i, 1, 3)), Sum(k**2, (k, 1, half)),
        Sum(f(i, j, l), (i, a, b), (j, 1, 4), (l, 2, m))]
for e in BASE:
    for trafo in (i + 1, i - 2, -i, 3 - i, 2*i, i + n, i + x, 1 - 2*i, i**2,
                  a*i, j + 1, i, S(5), -i - m, i + half):
        for new in (None, j, l):
            args = [e, i, trafo] + ([new] if new else [])
            add("change_index", args, lambda e_, *r: e_.change_index(*r), 0.7)
    for r in ([0], [1], [2], [-1], [i], [j], [i, j], [0, 1], [x], [i, i]):
        add("reverse_order", [e] + r, lambda e_, *r_: e_.reverse_order(*r_), 2)
        add("index", [e, r[-1]], lambda e_, v_: e_.index(v_), 1.5)
        if len(r) == 2:
            for s_ in (r, [r[1], r[0]]):
                add("reorder", [e] + s_,
                    lambda e_, u, w: e_.reorder((u, w)), 5)
    for r in ((0, 1), (0, 2), (1, 2), (0, 5), (1, 1)):
        add("reorder_limit", [e, *r], lambda e_, u, w: e_.reorder_limit(u, w), 3)
    for r in ((n, 3), (i, 2), (x, i), (a, j), (m, oo)):
        add("subs", [e, *map(S, r)], lambda e_, u, w: e_.subs(u, w), 3)
    add("rewrite", [e, "Sum"], lambda e_, t: e_.rewrite(t), 5)
    add("rewrite", [e, "Product"], lambda e_, t: e_.rewrite(t), 5)
    doit(e, 5)
for e in BASE + [Sum(a*x*f(i), (i, 1, n)), Sum(2*f(i), (i, 1, n)),
                 Sum(x*f(i)*g(j), (i, 1, n), (j, 1, m))]:
    if e.func is Sum:
        add("factor", [e], lambda e_: e_.factor(), 6)

# ----------------------------------------------------------------- gosper

for e in [1/i, 1/i**2, 1/(i*(i + 1)), 1/(i*(i + 3)), i*2**i, 2**i, i*factorial(i),
          factorial(i), i**3, i**2*3**i, (4*i + 1)*factorial(i)/factorial(2*i + 1),
          binomial(2*i, i)/4**i, (2*i + 1)/(i**2*(i + 1)**2), 1/(4*i**2 - 1),
          (-1)**i*binomial(5, i), 1/(i + half), S.One, i + 3, 2**i/i,
          (i - 1)*2**i/(i*(i + 1)), i/(i + 1), factorial(i)/factorial(i + 3),
          rf(half, i)/factorial(i), 1/factorial(i), (i**2 + 1)*factorial(i),
          sin(i), f(i), x**i, 1/(i**2 + i + 1), (2*i + 1)/(i**4 + i**2 + 1),
          (i + 5)/(i*(i + 1)*(i + 2)), 5**-i*i, i**5, 2**(2*i)*3**(-i)*(i + 7),
          (3*i - 2)*(-half)**i, i*gamma(i + half)/gamma(i + 3)]:
    add("gosper_term", [e, i], gosper_term, 9)
    add("gosper_sum", [e, i], gosper_sum, 2)
    for lo, hi in [(1, n), (0, n), (m, n), (2, n + 1)]:
        add("gosper_sum", [e, Tuple(i, lo, hi)],
            lambda e_, t: gosper_sum(e_, tuple(t)), 1)
        doit(Sum(e, (i, lo, hi)), 1)
for num in [i, i + 5, 4*i + 5, i*(i + 2), (i + 1)**2, i**2 + 1, S(3), 2*i - 7]:
    for den in [i + 1, i, (2*i + 1)*(i - 3), 2*(4*i + 1)*(2*i + 3), i**2 + 2*i + 2,
                S(4), i*(i + 1), (i + 2)**2]:
        for e in ((num, den), (den, num)):
            add("gosper_normal", [*e, i],
                lambda *r: gosper_normal(*r, polys=False), 3)

# ------------------------------------------------- convergence and residues

for e in [1/i, 1/i**2, i, 2**i, half**i, (-1)**i/i, (-1)**i, 1/factorial(i),
          log(i), sin(i), S.One, S.Zero, 1/(i**2 + 1), i/(i + 1), x/i**2,
          i**-half, exp(-i), i**i, Piecewise((1/i, i > 3), (1/i**2, True))]:
    for lo, hi in [(1, oo), (3, oo), (-oo, -1), (-oo, oo), (1, 9), (1, n)]:
        for cls in (Sum, Product):
            add("is_convergent", [cls(e, (i, lo, hi))],
                lambda e_: e_.is_convergent())
        if e != sin(i):  # (slow)
            add("is_absolutely_convergent", [Sum(e, (i, lo, hi))],
                lambda e_: e_.is_absolutely_convergent())
        add("eval_sum_residue", [e, Tuple(i, lo, hi)],
            lambda e_, t: eval_sum_residue(e_, tuple(t)))
for e in [1/(i**2 + 1), 1/(i**2 + 4), 1/(i**2 - 2), (-1)**i/(i**2 + 1),
          i/(i**2 + 1), 1/(4*i**2 - 1), 1/(i**2 + i + 1),
          x/(i**2 + 1), (-1)**i/(i**2 - 1), 1/(i**2 + a), 1/i**4]:
    for lo, hi in [(-oo, oo), (0, oo), (1, oo), (2, oo), (-oo, -1), (1, n)]:
        add("eval_sum_residue", [e, Tuple(i, lo, hi)],
            lambda e_, t: eval_sum_residue(e_, tuple(t)), 2)

# ----------------------------------------------------------------- numbers

for e in [1/k**3, 1/k**2, 1/(k**2 + 1), exp(-k), 1/k, k, k**2, x*k, cos(k)]:
    for lo, hi in [(1, oo), (2, oo), (1, 9), (1, n), (a, b), (3, 1), (2, 1)]:
        for m_, n_, eps in [(0, 0, 0), (2, 1, 0), (5, 3, 0), (4, 8, 1e-5),
                            (9, 2, 0), (0, 3, 1e-3)]:
            add("euler_maclaurin", [Sum(e, (k, lo, hi)), m_, n_, S(eps)],
                lambda e_, m1, n1, eps_: e_.euler_maclaurin(
                    m1, n1, eps_, eval_integral=False), 0.5)

SERIES = [1/factorial(k), 2**-k, 1/k**2, 1/k**3, (-1)**k/k, (-1)**k/k**2,
          (-1)**k/(2*k + 1), 1/(k*(k + 1)), k/3**k, k**2/factorial(k),
          binomial(2*k, k)/5**k, 1/(k**2 + 1), factorial(k)/k**k, 1/k, 2**k,
          factorial(k), k, x**k, 1/(k**2 + 3*k + 1), (-1)**k*k/(k**2 + 3),
          Rational(-2, 3)**k, factorial(k)**2/factorial(2*k), S.Zero,
          (-1)**k, S.One, 1/k**4 - 1/k**3, (k + 1)/((k + 1)*2**k), 1/k**half,
          Rational(3, 7)**k/k, 4**-k*(k + 5)/(k + 2), 1/(k**3 + half),
          (3*k + 2)/(k**2*(k + 1)**2), (-1)**k/sqrt(k), log(k)/k**2]
for e in SERIES:
    for lo, hi in [(0, oo), (1, oo), (4, oo), (1, 7), (half, oo), (a, oo),
                   (-oo, 0), (2, n)]:
        for dps in (3, 15, 30, 60):
            # (the Euler-Maclaurin formula takes SymPy a while)
            slow = lo in (half, -oo) or "log" in str(e) or "sqrt" in str(e)
            stuck = lo == -oo or lo == 0 and e.subs(k, 0).is_finite is False
            if dps < 30 and not stuck or not (slow or stuck):
                add("evalf", [Sum(e, (k, lo, hi)), dps],
                    lambda e_, d: e_.evalf(d), 0.3 if slow else 0.7)
for e in [k, 1 + 1/k**2, k/(k + 1), S(2), 1/k, cos(1/k), sqrt(k)]:
    for lo, hi in [(1, 5), (2, 9), (1, oo), (half, 5 + half), (1, half), (1, n)]:
        if e in (k, 1/k, sqrt(k), k/(k + 1), S(2)) and (hi == oo or hi == half):
            continue  # (slow too)
        for dps in (3, 15, 40):
            add("evalf", [Product(e, (k, lo, hi)), dps],
                lambda e_, d: e_.evalf(d), 1.0)

# ------------------------------------------------------------------- guess

SEQUENCES = [[1, 1, 2, 3, 5, 8, 13, 21], [1, 2, 4, 8, 16, 32], [1]*6, [0]*6,
             [1, 2, 6, 24, 120, 720, 5040], [2, 3, 5, 7, 11, 13, 17, 19],
             [1, 1, 2, 5, 14, 42, 132, 429], list(range(9)), [0, 1, 0, 1]*2,
             [i_**2 for i_ in range(1, 10)], [1, -1]*4, [3], [], [1, 2],
             [Rational(1, i_) for i_ in range(1, 9)], [0, 0, 1, 1, 2, 3, 5, 8],
             [half**i_ for i_ in range(7)], [2, 1, 3, 4, 7, 11, 18, 29],
             [1, 0, 0, 0, 0, 0, 0, 0], [1, 3, 6, 10, 15, 21, 28, 36],
             [Rational(2, 3), Rational(4, 9), Rational(8, 27), Rational(16, 81)]]
TYPES = ["all", "ogf", "egf", "lgf", "hlgf", "lgdogf", "lgdegf"]
for seq in SEQUENCES:
    seq = [Rational(e) for e in seq]
    add("find_simple_recurrence_vector", seq,
        lambda *s: tuple(find_simple_recurrence_vector(list(s))), 9)
    add("find_simple_recurrence", seq,
        lambda *s: find_simple_recurrence(list(s)), 9)
    add("guess_generating_function_rational", seq,
        lambda *s: guess_generating_function_rational(list(s)), 9)
    for ty in TYPES:
        for root in (1, 2, 3):
            def run(*s, ty_=ty, root_=root):
                r = guess_generating_function(list(s), types=[ty_],
                                              maxsqrtn=root_)
                return tuple(e for kv in r.items() for e in kv)
            add("guess_generating_function", seq, run, 2, type=ty, root=root)
for e in [Rational(1, 3), Float("0.333333333333333333"), Float("3.14159265358979"),
          Float("-0.142857142857142857"), Float(2), Integer(7), Float("1e-9"),
          Float("0.7071067811865475")]:
    for coeff in (10, 10000):
        add("rationalize", [e, Integer(coeff)], rationalize, 5)

for e in (i, i**2, f(i), 1/i):
    add("summation", [e, Tuple(i, 1, n), Tuple(n, 1, 3)],
        lambda e_, *ls: summation(e_, *map(tuple, ls)), 9)

# ------------------------------------------------ what polys and hyper do

for e in [a**i*i**2, i*x**i, binomial(n, i), (-1)**i*binomial(n, i),
          (i - x/2)*binomial(x, i), 1/((i + a)*(i + a + 1)), i/(a*i + 1),
          factorial(i)/factorial(i + n), 1/((a*i + b)*(a*i + a + b)),
          i*a**i*b**i, (i + a)*a**i, x**i/i, 1/(i*(i + a)), a*b*i + c,
          sqrt(2)**i*i, (2 + sqrt(3))**i, i**2*2**i*a, rf(a, 2)*i,
          gamma(i + a)/gamma(i + a + 2), i*factorial(i)*a, I**i*i,
          binomial(2*i, i)*x/4**i, (i + 1)**2*a**(-i), Float("0.5")**i*i]:
    add("gosper_term", [e, i], gosper_term, 9)
    add("gosper_sum", [e, i], gosper_sum, 6)
    for lo, hi in [(1, n), (0, m), (m, n)]:
        add("gosper_sum", [e, Tuple(i, lo, hi)],
            lambda e_, t: gosper_sum(e_, tuple(t)), 4)
        doit(Sum(e, (i, lo, hi)), 2)
for num in [i + a, a*i + b, i*(i + a + 2), (i + a)**2, sqrt(2)*i + 1, a, i + I]:
    for den in [i + 1, i + a, (i + a + 1)*(2*i + b), i**2 - 2, a*i - 3]:
        for e in ((num, den), (den, num)):
            add("gosper_normal", [*e, i],
                lambda *r: gosper_normal(*r, polys=False), 3)
for u in [1/(i + a), a/(2*i + 1), 1/(x*i + 2), i/(i + 1), 1/i**2, 1/(i**2 + 1),
          i**2/(i + x)**2, 1/(i**3 - i), (i + 1)/(i**2 + i + 1), 1/(a*i + b),
          sqrt(2)/(i + 3), i**5/(i - 1), 1/(i**2 - a)]:
    for s1 in (0, 1, 3):
        for s2 in (0, 1, 2, -1):
            for lo, hi in [(1, n), (m, n), (3, oo)]:
                args = [u.subs(i, i + s1), -u.subs(i, i + s2), Tuple(i, lo, hi)]
                if s1 != s2:
                    add("telescopic", args,
                        lambda L, R, t: telescopic(L, R, tuple(t)), 0.7)
    for w in (1/i, i/(i + 1), 1/(1 - i), -a/(2*i - 5), i**2, (i + 2)/(i + 3)):
        add("telescopic", [u, w, Tuple(i, 1, n)],
            lambda L, R, t: telescopic(L, R, tuple(t)), 1.5)
for e in [i**2 + 1, i**2 + a*i + b, a*i + b, (i - a)*(i + b), i**3 - 2,
          i**5 - i - 1, i**4 - 5*i**2 + 6, 2*i**2 - 3, (i + half)*(3*i - 1),
          i*(i + x)/(i + 1), sqrt(2)*i - 1, (a + 1)*i**2 - a - 1, a*i**7 + i + a,
          i**3 - 3*i + 1, (i**2 + i + 1)**2, A*i]:
    for lo, hi in [(1, n), (m, n), (0, 120)][:3 if e == a*i + b else 2]:
        doit(Product(e, (i, lo, hi)), 5)
        doit(Sum(e, (i, lo, hi)), 2)
        doit(Sum(1/e, (i, lo, hi)), 2)
for e in [1/factorial(i), x**i/factorial(i), (-1)**i/(2*i + 1), half**i, x**i,
          (-1)**i*x**(2*i)/factorial(2*i), i*x**i, 1/(i + 2)**3, 1/(i + 1)**2,
          x**(2*i + 1)/factorial(2*i + 1), (I/2)**i, factorial(i)/factorial(i + 3),
          binomial(2*i, i)*5**(-i), (i + 1)*(i + 2)/2**i, a*i**2*half**i, I**i,
          1/((i + 1)*(i + 2)), (-1)**i/(i + 1), x**i/(i + 1), 1/(i + 1),
          3**i/factorial(i)**2, (i**2 + 1)/factorial(i), (x*y)**i, 2**i,
          factorial(2*i + 1)/factorial(2*i), rf(a, i)*x**i/factorial(i)]:
    for lo, hi in [(0, oo), (1, oo), (3, oo), (n, oo)]:
        doit(Sum(e, (i, lo, hi)), 1.5)
    if e.is_Pow and e.exp == i and not e.has(I):  # (the others can take half a minute)
        doit(Sum(e, (i, -oo, 0)), 5)
        doit(Sum(e, (i, -oo, oo)), 5)
for e in [factorial(n)/factorial(n - 3), binomial(n + 1, m + 1)/binomial(n, m),
          factorial(n)*factorial(m)/factorial(n + m), rf(n, m)/factorial(n),
          factorial(n + m)/(factorial(n)*factorial(m)), gamma(x + 1)/gamma(x),
          factorial(n)**2/factorial(2*n), factorial(n)*x, gamma(n + 2)/gamma(n),
          binomial(n, m)*binomial(m, p), rf(x, 3), factorial(x)/x, S.One, x + 1,
          factorial(2*n)/factorial(n)**2 + n, 1/(factorial(p)*factorial(n - p)),
          binomial(n, p)/binomial(n - 1, p - 1), sin(factorial(n)/factorial(n - 1)),
          rf(n + m, -m)**3*rf(n, m)**3, factorial(n)/(factorial(n - 1)*gamma(p))]:
    add("combsimp", [e], combsimp, 9)
SUMS = [Sum(f(i), (i, 1, n)), 2*Sum(f(i), (i, 1, n)), x*Sum(g(i), (i, 1, n)),
        Sum(f(i), (i, n + 1, m)), -Sum(f(i), (i, m, 2*m)), Sum(x*i, (i, 1, n)),
        3*Sum(f(i)*x, (i, n + 1, 5))]
for e in SUMS:
    add("factor_sum", [e], factor_sum, 9)
    for w in SUMS:
        for method in (0, 1):
            add("sum_add", [e, w, method], sum_add, 1.5)
        for v in SUMS:
            add("sum_combine", [e, w, v], lambda *r: sum_combine(list(r)), 1)
for seq in [[1, 2, 6, 24, 120], [1, 2, 7, 42, 429, 7436, 218348, 10850216],
            [1, 1, 2, 3, 5, 8, 13], [i_**2 for i_ in range(1, 8)], [1, 2, 0, 3],
            [Rational(1, i_) for i_ in range(1, 9)], [1, 2, 4, 8, 16], [3, 1],
            [2, 6, 12, 20, 30, 42], [1, 3, 15, 105, 945, 10395], [5]]:
    seq = [Rational(e) for e in seq]
    for flags in ({}, {"all": True}, {"evaluate": False}, {"niter": 1}, {"niter": 3}):
        add("guess", seq, lambda *s, fl=flags: tuple(guess(list(s), **fl)), 4,
            flags=flags)
    for deg in range(4):
        add("rational_interpolate", [deg, *seq],
            lambda d, *s: rational_interpolate(list(enumerate(s, 1)), d, X=x), 4)

write("concrete", V, "Sum, Product, delta.py and guess.py of sympy.concrete, "
      "and evalf of sums; see oracle/gen_diff_concrete.py")
