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
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent / "suite"))

import sympy as sp  # noqa: E402
from sympy.solvers.ode import single  # noqa: E402
from sympy.solvers.ode.tests import test_single  # noqa: E402

import codec  # noqa: E402
import exprenc  # noqa: E402

BUDGET = float(os.environ.get("RSYMPY_ODE_BUDGET", 0))

# These factor, solve or simplify a lot before they answer.
SLOW = {"factorable", "nth_algebraic", "2nd_hypergeometric", "1st_rational_riccati",
        "separable_reduced", "1st_exact", "1st_homogeneous_coeff_best",
        "linear_coefficients", "separable"}
# Their solutions integrate, simplify, or find roots.
NO_SOLUTION = SLOW | {
    "lie_group", "nth_linear_constant_coeff_undetermined_coefficients",
    "nth_linear_euler_eq_nonhomogeneous_undetermined_coefficients",
    "nth_order_reducible", "2nd_linear_bessel", "2nd_nonlinear_autonomous_conserved"}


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
    return numbered("; ".join(map(exprenc.enc, sol)))


def main():
    signal.signal(signal.SIGALRM, alarm)
    vectors = []
    for eq, func in equations():
        for hint in single.solver_map:
            for solve in (False, True):
                if not BUDGET and hint in (NO_SOLUTION if solve else SLOW):
                    continue
                signal.setitimer(signal.ITIMER_REAL, BUDGET)
                try:
                    out = {"str": run(eq, func, hint, solve)}
                except TooSlow:
                    continue
                except codec.Unencodable:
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
