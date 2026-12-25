"""Differential vectors for the solver classes of `sympy.solvers.ode.single`.

The equations are those of SymPy's own test_single.py. For each solver
class, `matches` gives the object's text afterwards (every attribute that
the class or the problem remembers, as `oracle/suite/codec.py` writes it),
and `solve` the text of `get_general_solution(simplify=False)`. Dummies are
numbered in the order they appear.

With RSYMPY_ODE_BUDGET=seconds it runs every class on every equation, and
leaves out what takes longer; without it, it keeps to what is quick.

Run from the repository root:  python oracle/gen_diff_ode_single.py
"""

import os
import re
import signal
import sys
from itertools import chain
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent / "suite"))

import sympy as sp  # noqa: E402
from sympy.solvers.ode import single  # noqa: E402
from sympy.solvers.ode.tests import test_single  # noqa: E402

import codec  # noqa: E402
import exprenc  # noqa: E402

BUDGET = float(os.environ.get("RSYMPY_ODE_BUDGET", 0))

# These are slow to match,
SLOW = {"factorable", "lie_group", "nth_algebraic"}
# and these to solve.
NO_SOLUTION = SLOW | {"1st_rational_riccati", "2nd_nonlinear_autonomous_conserved"}


def equations():
    seen = []
    for example in test_single._get_all_examples():
        eq, func = example["eq"], example["func"]
        if isinstance(eq, sp.Equality):
            eq = eq.lhs - eq.rhs
        if (eq, func) not in seen:
            seen.append((eq, func))
    if not BUDGET:
        seen = [(eq, func) for eq, func in seen if sp.count_ops(eq) <= 40][::7]
    return seen


def float_equations():
    """The exponent (1 - c4)/2 of 2nd_linear_bessel as a Float."""
    x, f = sp.Symbol("x"), sp.Function("f")
    for eq in (x**2*f(x).diff(x, 2) + 0.5*x*f(x).diff(x) + (x**2 - 1)*f(x),
               x**2*f(x).diff(x, 2) + 1.7*x*f(x).diff(x) + (4*x**2 - 9)*f(x),
               x**2*f(x).diff(x, 2) + x*f(x).diff(x) + (x**2 - 0.25)*f(x)):
        yield eq, f(x), ("2nd_linear_bessel",)


def numbered(text):
    seen = {}
    return re.sub(r"dummy_index=(\d+)",
                  lambda m: f"dummy_index={seen.setdefault(m[1], len(seen))}", text)


class TooSlow(BaseException):
    pass


def alarm(*_):
    raise TooSlow


def run(eq, func, hint, solve):
    exprenc.fresh_state()
    eq, func = exprenc.dec(exprenc.enc(eq)), exprenc.dec(exprenc.enc(func))
    problem = single.SingleODEProblem(eq, func, func.args[0], prep=True, xi=None, eta=None)
    solver = single.solver_map[hint](problem)
    if not solve:
        solver.matches()
        return numbered(codec.Codec().encode(solver)["obj"][1])
    sol = solver.get_general_solution(simplify=False)
    sol = sol if isinstance(sol, list) else [sol]
    try:
        return numbered("; ".join(map(exprenc.enc, sol)))
    except AttributeError:  # (exprenc cannot read a ComplexRootOf)
        raise codec.Unencodable("a ComplexRootOf") from None


def bessel_expressions():
    """Bessel functions of each kind, order and argument that `besselsimp`
    tells apart, and sums that its recursion shortens."""
    from sympy import I, Rational, S, exp, exp_polar, pi, sin, sqrt
    x, y, z = sp.symbols("x y z")
    n = sp.Symbol("n", integer=True)
    kinds = [sp.besselj, sp.bessely, sp.besseli, sp.besselk]
    orders = [S.Zero, S.One, S(2), S(3), S(-1), S(-2), S.Half, Rational(3, 2), Rational(-1, 2),
              Rational(-3, 2), Rational(1, 3), y, n, 2*y + 1, I*y]
    arguments = [z, -z, I*z, -I*z, 2*z*exp_polar(I*pi/2), z*exp_polar(-I*pi/2),
                 z*exp_polar(I*pi), sqrt(z), x**2/3]
    for f in kinds:
        for i, a in enumerate(orders):
            for j, b in enumerate(arguments):
                if (i + 2*j) % 9 == 0:
                    yield f(a, b)
        for a in (y, S.Zero, S.One, Rational(1, 3), n):
            yield f(a, z) + f(a + 2, z)
            yield f(a, z) - 2*(a + 1)*f(a + 1, z)/z + f(a + 2, z)
            yield z*f(a, z) + f(a + 1, z) - f(a + 2, z) + f(a + 3, z)
        yield exp(-I*pi*y/2)*f(y, z*exp_polar(I*pi/2))
        yield sin(z)*f(S.Half, z)*sqrt(z) + x
        yield f(y, z)*f(y, -z) + sin(x)**2
    yield x + y
    yield sp.airyai(z) + z


def bessel_vectors():
    for expr in bessel_expressions():
        exprenc.fresh_state()
        arg = exprenc.value(expr)
        try:
            out = {"str": numbered(exprenc.enc(sp.besselsimp(exprenc.dec(exprenc.enc(expr)))))}
        except Exception as exc:  # noqa: BLE001: the exception is the answer
            out = {"error": type(exc).__name__}
        yield {"op": "besselsimp", "args": [arg], "out": out}


def main():
    signal.signal(signal.SIGALRM, alarm)
    vectors = list(bessel_vectors())
    for eq, func, hints in chain(((*e, single.solver_map) for e in equations()), float_equations()):
        for hint in hints:
            for solve in (False, True):
                if not BUDGET and hint in (NO_SOLUTION if solve else SLOW):
                    continue
                signal.setitimer(signal.ITIMER_REAL, BUDGET)
                try:
                    out = {"str": run(eq, func, hint, solve)}
                except TooSlow:
                    continue
                except (codec.Unencodable, NameError):  # (exprenc cannot read a TupleArg)
                    continue
                except single.ODEMatchError:
                    continue
                except Exception as exc:  # noqa: BLE001: the exception is the answer
                    out = {"error": type(exc).__name__}
                finally:
                    signal.setitimer(signal.ITIMER_REAL, 0)
                if not solve and "'_matched': True" not in str(out) and len(str(out)) > 3000:
                    continue
                vectors.append({
                    "op": "solve" if solve else "matches",
                    "args": [exprenc.value(eq), exprenc.value(func), {"str": hint}],
                    "out": out})
    exprenc.write("ode_single", vectors, __doc__.split("\n")[0])


if __name__ == "__main__":
    if "RSYMPY_DIFF_DIR" in os.environ:
        exprenc.DIFF = Path(os.environ["RSYMPY_DIFF_DIR"])
    main()
