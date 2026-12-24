"""Differential vectors for `sympy.simplify.gammasimp`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_gammasimp.py

Writes oracle/diff/core_gammasimp.json, replayed by
crates/rsympy-core/tests/diff_gammasimp.rs. `gammasimp` and
`_gammasimp(expr, as_comb)` on products, quotients and sums of gammas that
reach the reflection, duplication and multiplication theorems and the
absorption of factors, with rational and symbolic arguments; and
combinatorial functions, masked functions and non-commutative factors.
"""

import random

from sympy import (Function, I, Integral, Rational, S, Symbol, binomial, cos, exp, factorial, gamma,
                   log, loggamma, pi, rf, sin, sqrt, symbols)
from sympy.core.cache import clear_cache
from sympy.simplify.gammasimp import _gammasimp, gammasimp

from exprenc import vector, write

x, y, a = symbols("x y a")
n, m = symbols("n m", integer=True)
p = Symbol("p", positive=True)
A, B = symbols("A B", commutative=False)
f = Function("f")
R = Rational

FIXED = [
    x, S(3), gamma(R(5, 3)), gamma(R(-7, 2)), gamma(R(1, 3))*gamma(R(2, 3)),
    gamma(x)*gamma(1 - x), gamma(x + 3)*gamma(-x), gamma(x)*gamma(-x - 2),
    1/(gamma(x)*gamma(3 - x)), gamma(n)*gamma(1 - n), gamma(2*x)/gamma(x), gamma(2*x + 3)/gamma(x),
    gamma(2*x - 2)/gamma(x), gamma(x)/gamma(2*x + 1), gamma(4*x)/gamma(x)/gamma(2*x),
    gamma(x)*gamma(x + R(1, 2)), gamma(x)*gamma(x + R(3, 2)),
    gamma(x)*gamma(x + R(1, 3))*gamma(x + R(2, 3)), gamma(x)*gamma(x + R(1, 3))*gamma(x + R(5, 3)),
    gamma(x)*gamma(x + R(1, 4))*gamma(x + R(1, 2))*gamma(x + R(3, 4)),
    1/(gamma(x + R(1, 4))*gamma(x + R(1, 2))*gamma(x + R(3, 4))*gamma(x + 1)),
    gamma(x + R(1, 6))*gamma(x + R(1, 2))*gamma(x + R(5, 6)),
    gamma(x + 0.5)*gamma(x), gamma(x + 2.5), gamma(2.5)*x, gamma(x + 1.5)*gamma(x + 0.25),
    x*gamma(x), x**2*gamma(x), x*(x + 1)*gamma(x), x*(x - 1)*gamma(x), gamma(x)/(x - 1)**2,
    2*x*gamma(x), (2*x + 2)*gamma(x + 1), gamma(x)/(3*x - 3), (x + y)*gamma(x + y),
    (x + y)/2*gamma(x + y), 1/(x*gamma(x)), (x**2 + x)*gamma(x), sqrt(x)*gamma(sqrt(x)),
    x**a*gamma(x**a), (sin(x) + 1)*gamma(sin(x) + 1), exp(x)*gamma(exp(x)), y*gamma(x),
    gamma(x) + gamma(x + 1), gamma(x)/(gamma(x) + gamma(x + 1)), x + gamma(y), 1/(x + gamma(y)),
    (gamma(x) + gamma(x + 2))*(gamma(x - 1) + gamma(x))/gamma(x), gamma(x)**2 - gamma(x + 1)**2,
    gamma(x)**a*gamma(x + 1)**a, gamma(p)**a*p**a, sqrt(gamma(x))*x, gamma(gamma(x + 1)/gamma(x)),
    A*gamma(x)*x, gamma(x)*x*B*A, A*B, gamma(x)*A + x*gamma(x)*B, gamma(x + 1)**2*A**2/gamma(x),
    factorial(n + 2)/factorial(n), binomial(n, m), binomial(x + 1, y)/binomial(x, y),
    binomial(n + 2, 2.0 + m), rf(x, 3), rf(x, y), rf(x, n)*x, binomial(0, x), factorial(x)*(x + 1),
    f(x) + gamma(y), f(x*gamma(x))*gamma(x + 1)/x, f(x)*gamma(f(x)), cos(x)*gamma(cos(x)),
    log(gamma(x)*x) + gamma(x), loggamma(x)*gamma(x)*x, exp(gamma(x + 1)/gamma(x)),
    exp(gamma(x + 1)/gamma(x))*gamma(y), Integral(gamma(x)*x, (x, 0, y))*gamma(y)*y,
    Integral(f(x), (x, 0, y))*gamma(y)*y, gamma(I)*gamma(1 - I), gamma(I*x)*gamma(-I*x),
    gamma(pi)*pi, gamma(x + pi)*(x + pi), gamma(-p + 4), gamma(n + 1)/(gamma(m + 1)*gamma(n - m + 1)),
    gamma((x + 1)**2)/gamma(x**2 + 2*x), gamma(x*(y + 1))*gamma(1 - x*y - x),
]

ARGS = [x, x + 1, x - 1, x + 2, 1 - x, -x, 2*x, 2*x + 1, x + R(1, 2), x - R(1, 2), x + R(1, 3),
        x + R(2, 3), x/2, x/2 + R(1, 2), 3*x, x + y, x + y + 1, y, y + 1, n, n + 1, 1 - n, 2*n, m - n,
        R(1, 3), R(2, 3), R(1, 4), a*x, a*x + 1]
FACTORS = [x, x + 1, x - 1, 2*x + 1, x - R(1, 2), 1 - x, y, x + y, 3, R(1, 2), pi, 2**x, 2*x, a*x, n,
           sqrt(pi), sin(pi*x), x**2, x**2 - 1]


def random_expr(rng):
    def term():
        out = rng.choice([1, 1, 1, -1, 2])
        for _ in range(rng.randint(1, 4)):
            out *= gamma(rng.choice(ARGS))**rng.choice([1, 1, 1, -1, -1, 2])
        for _ in range(rng.choice([0, 0, 1, 1, 2])):
            out *= rng.choice(FACTORS)**rng.choice([1, 1, -1])
        return out
    kind = rng.random()
    if kind < 0.75:
        return term()
    e = term() + term()
    return e/term() if kind > 0.9 else e


def main():
    clear_cache()
    vectors = []
    for e in FIXED:
        vectors.append(vector("gammasimp", [e], gammasimp))
        vectors.append(vector("_gammasimp", [e, True], _gammasimp))
    rng = random.Random(1)
    for i in range(170):
        e = random_expr(rng)
        if i % 5 == 4:
            vectors.append(vector("_gammasimp", [e, True], _gammasimp))
        else:
            vectors.append(vector("gammasimp", [e], gammasimp))
    write("gammasimp", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
