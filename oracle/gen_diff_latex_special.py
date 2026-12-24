"""Differential vectors for the LaTeX of the special functions.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_latex_special.py

Writes oracle/diff/core_latex_special.json, replayed by
crates/rsympy-core/tests/diff_latex_special.rs. Every function is printed alone,
squared, to a symbolic, a negative and a fractional power, inside a product
and as an argument, with letters, numbers and longer expressions as arguments.
"""

import sympy as sp
from sympy import S, latex, symbols, sympify
from sympy.functions.special.bessel import hn1, hn2
from sympy.functions.special.singularity_functions import SingularityFunction

from exprenc import vector, write

x, y, n, m, a, b, alpha, t = symbols("x y n m a b alpha theta")

# name -> numbers of args
FUNCTIONS = {
    "beta": (2,), "betainc": (4,), "betainc_regularized": (4,), "Chi": (1,),
    "Shi": (1,), "Ci": (1,), "Si": (1,), "Ei": (1,), "expint": (2,),
    "fresnels": (1,), "fresnelc": (1,), "dirichlet_eta": (1,), "zeta": (1, 2),
    "elliptic_k": (1,), "elliptic_f": (2,), "elliptic_e": (1, 2),
    "elliptic_pi": (2, 3), "besselj": (2,), "besseli": (2,), "besselk": (2,),
    "bessely": (2,), "yn": (2,), "jn": (2,), "hankel1": (2,), "hankel2": (2,),
    "airyai": (1,), "airybi": (1,), "airyaiprime": (1,), "airybiprime": (1,),
    "stieltjes": (1, 2), "lerchphi": (3,), "polylog": (2,), "jacobi": (4,),
    "gegenbauer": (3,), "chebyshevt": (2,), "chebyshevu": (2,),
    "legendre": (2,), "assoc_legendre": (3,), "hermite": (2,),
    "laguerre": (2,), "assoc_laguerre": (3,), "Ynm": (4,), "Znm": (4,),
    "mathieuc": (3,), "mathieus": (3,), "mathieucprime": (3,),
    "mathieusprime": (3,), "SingularityFunction": (3,), "lowergamma": (2,),
    "uppergamma": (2,), "adjoint": (1,), "transpose": (1,),
}
OTHERS = {"SingularityFunction": SingularityFunction, "hn1": hn1, "hn2": hn2}
FUNCTIONS |= {"hn1": (2,), "hn2": (2,)}
ARGS = [
    (n, m, x, y), (alpha, t, x, a), (x + 1, y / 2, x**2, a * b),
    (n, S(1) / 3, x - a, -y), (sp.sqrt(x), sp.pi, sp.exp(x), sp.sin(t)),
]


def expressions():
    for name, counts in FUNCTIONS.items():
        f = OTHERS.get(name) or getattr(sp, name)
        for count in counts:
            for args in ARGS:
                yield f(*args[-count:] if count < 3 else args[:count])
    yield sp.beta(x, evaluate=False)
    for ap, bq in [((), ()), ((a,), ()), ((a, b), (n,)), ((a, S.Half), (2, m + 1))]:
        yield sp.hyper(ap, bq, x)
        yield sp.hyper(ap, bq, x**2 / 4)
    for p in [(((), ()), ((), ())), (((a,), ()), ((0,), (b, 1))),
              (((1, 2), (n, m)), ((S.Half,), (a + 1,)))]:
        yield sp.meijerg(*p, x)
        yield sp.meijerg(*p, -x / 3)


def main():
    vectors, seen = [], set()
    for f in expressions():
        for e in (f, f**2, f**n, 1 / f, f**(S(-3) / 2), sp.sqrt(f), 2 * x * f,
                  sp.cos(f), f + 1):
            if e not in seen:
                seen.add(e)
                vectors.append(
                    # (exprenc cannot encode the parameters of these two)
                    vector("latex_str", [str(e)], lambda t: latex(sympify(t)))
                    if e.has(sp.hyper, sp.meijerg)
                    else vector("latex", [e], latex))
    write("latex_special", vectors, __doc__.split("\n")[0])


if __name__ == "__main__":
    main()
