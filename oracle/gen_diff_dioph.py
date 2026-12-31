"""Differential vectors for rsympy-solvers' `diophantine` module.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_dioph.py

Writes oracle/diff/core_dioph.json, replayed by
crates/rsympy-solvers/tests/diff_dioph.rs.

- `grid` calls one integer function on a list of argument tuples; an
  exception is the string of its class name.
- `call` calls a function on an equation.
- `transform` is the same for the functions that return matrices, whose
  entries are written as lists.

A set of tuples of integers has the same order in every CPython process
(their hashes do not depend on PYTHONHASHSEED), and SymPy's choice of a
solution depends on it, so those are written in that order; every other set,
and what `permute=True` gives, is written sorted.
"""

import importlib
import inspect
import random

import sympy as sp
from sympy import Eq, Integer, Rational, S, Symbol, Tuple, symbols
from sympy.matrices.matrixbase import MatrixBase
from sympy.ntheory.residue_ntheory import sqrt_mod, sqrt_mod_iter

from exprenc import enc, vector, write

# (the package has a function of the module's name)
dio = importlib.import_module("sympy.solvers.diophantine.diophantine")
VECTORS = []
x, y, z, w, t, u = symbols("x, y, z, w, t, u", integer=True)
X, Y, Z = symbols("X Y Z")


def is_int(v):
    return isinstance(v, (int, Integer)) and not isinstance(v, bool)


def plain(v):
    """`v` with its sets, generators, objects and matrices as lists."""
    if isinstance(v, dio.DiophantineSolutionSet):
        return ["solutions", in_order(v), list(v.symbols),
                list(v.parameters)]
    if isinstance(v, (set, frozenset)):
        return in_order(v)
    if isinstance(v, MatrixBase):
        return list(v)
    if isinstance(v, tuple) and not isinstance(v, sp.Basic):
        return tuple(plain(a) for a in v)
    if isinstance(v, (list, type(iter(())), type(i for i in ()), range)):
        return [plain(a) for a in v]
    if isinstance(v, dict):
        return dict(v)
    return v


def in_order(s, exact=True):
    v = list(s)
    if not exact or not all(is_int(i) for a in v for i in a):
        v.sort(key=lambda a: enc(Tuple(*a)))
    return ["set"] + v


# ---------------------------------------------------------------------------
# integers

def grid(name, rows, fn=None):
    fn = fn or getattr(dio, name)

    def run(_name, rows):
        out = []
        for r in rows:
            try:
                out.append(plain(fn(*r)))
            except Exception as exc:  # noqa: BLE001
                out.append(type(exc).__name__)
        return out

    VECTORS.append(vector("grid", [name, [tuple(r) for r in rows]], run))


def integers():
    rng = random.Random(1)
    r = rng.randint
    grid("diop_DN", [(d, n) for d in range(-7, 34) for n in range(-13, 14)])
    grid("diop_DN", [(-1, n) for n in (25, 65, 125, 325, 1105, 5525, 27625, 32045)])
    grid("diop_DN", [(-d, n) for d in (1, 2, 3) for n in range(20, 300, 7)])
    grid("diop_DN", [(r(2, 200), r(-3000, 3000)) for _ in range(120)])
    grid("diop_DN", [(Integer(d), Integer(n), t) for d in (-1, 0, 4, 5, 13, 61)
                     for n in (-4, -1, 0, 1, 4, 9, 12)])
    grid("diop_bf_DN", [(d, n) for d in range(-3, 14) for n in range(-6, 7)])
    grid("_special_diop_DN", [(d, n) for d in (13, 61, 109, 111, 157, 991)
                              for n in range(-10, 11) if n and 1 < n**2 < d])
    grid("cornacchia", [(a, b, m) for a in range(1, 5) for b in range(1, 6)
                        for m in range(2, 60, 3)])
    grid("cornacchia", [(1, 1, m) for m in (65, 1105, 5525, 27625, 160225)])
    grid("length", [(r(-30, 30), r(1, 30), r(0, 99)) for _ in range(90)])
    grid("length", [(5, 0, 3), (1, 2, -4), (-2, 4, 5), (-1, 8, 139)])
    grid("equivalent", [(r(-9, 9), r(-9, 9), r(-9, 9), r(-9, 9), r(2, 9), r(1, 6))
                        for _ in range(60)])
    grid("divisible", [(r(-30, 30), r(-5, 5)) for _ in range(40)])
    rows = [(r(-20, 20), r(-20, 20)) for _ in range(150)]
    grid("ldescent", rows)
    solvable = [(a, b) for a, b in rows if a and b and _solves(a, b)]
    grid("descent", solvable + [(7, 7), (-1, 1), (3, -3), (1, -5)])
    grid("sqf_normal", [(r(-99, 99), r(-99, 99), r(-99, 99)) for _ in range(80)])
    grid("sqf_normal", [(r(1, 400), -r(1, 400), r(1, 400), True) for _ in range(40)])
    grid("square_factor", [(n,) for n in (*range(-30, 101), 3**5 * 2**7, 0)])
    grid("reconstruct", [(a, b, c) for a in (1, 2, 6, 15, 12) for b in (1, 3, 10)
                         for c in (0, 1, 7)])
    grid("base_solution_linear", [(r(-20, 20), r(-9, 9), r(-9, 9)) for _ in range(120)])
    grid("base_solution_linear", [(r(-20, 20), r(-9, 9), r(-9, 9), t) for _ in range(120)])
    grid("_nint_or_floor", [(p, q) for p in range(-12, 13) for q in (-5, -4, 1, 2, 3, 6)])
    grid("_odd", [(i,) for i in range(-3, 4)])
    grid("_even", [(i,) for i in range(-3, 4)])
    grid("_rational_pq", [(p, q) for p in range(-6, 7) for q in (-4, -3, 0, 2, 6)])
    grid("_remove_gcd", [(4, 6), (4, 6, 9), (0, 0), (0, 5), (Integer(4), 6), (3,), (),
                         (4*x, 6), (4*x, 6*y, 2), (x, y), (0, 4*x), (Rational(1, 2), 3),
                         (0, 0, x), (2*x + 4*y, 6*x)])
    grid("gaussian_reduce", [(sqrt_mod(a, b), a, b) for b in range(2, 40)
                             for a in range(2, 12) if a != b and sqrt_mod(a, b) is not None
                             and sp.igcd(a, b) == 1 and _solves(a, b)])
    grid("holzer", [(1, 1, 1, 1, 1, 1), (2, 7, 11, 5, 3, 1), (13, 3, 14, 5, 1, 4)])

    grid("partition", [(n,) for n in range(-1, 8)])
    grid("partition", [(n, k) for n in range(0, 11) for k in range(0, 5)])
    grid("partition", [(n, k, True) for n in range(0, 9) for k in range(0, 5)])
    grid("power_representation", [(n, p, k, z) for n in range(-9, 40, 7)
                                  for p in (0, 1, 2, 3) for k in range(0, 5)
                                  for z in (False, True)])
    grid("power_representation", [(1729, 3, 2), (3**4 * 2, 4, 2), (4104, 3, 3), (2**10, 5, 1),
                                  (3 * 4**5, 2, 3, True), (50, 2, 6), (9 * 16, 2, 4, True)])
    grid("sum_of_squares", [(n, k, z) for n in range(1, 60, 4) for k in range(1, 7)
                            for z in (False, True)])
    grid("sum_of_three_squares", [(n,) for n in (*range(-1, 80), 1414, 2986, 9634, 4**6 * 58,
                                                 10**12 + 1, 10**12 + 3)])
    grid("sum_of_four_squares", [(n,) for n in (*range(-1, 80), 10**12 + 7)])
    grid("prime_as_sum_of_two_squares", [(n,) for n in range(1, 120)])
    grid("prime_as_sum_of_two_squares", [(1000033,), (10**12 + 61,)])
    grid("_can_do_sum_of_squares", [(n, k) for n in range(-1, 50) for k in range(0, 5)])
    grid("sqrt_mod", [(a, p) for p in range(-1, 49) for a in range(0, 12)], fn=sqrt_mod)
    grid("sqrt_mod_iter", [(a, p) for p in (1, 2, 8, 9, 16, 24, 27, 45, 72, 96, 105, 144, 1155)
                           for a in (0, 1, 4, 9, 16, 25, 36, -2)],
         fn=lambda a, p: list(sqrt_mod_iter(a, p)))
    signed = [((1, 2),), ((0, 1, 2),), ((0, 0),), ((1, 1, 2),), ((0, 2, 2, 5),), ((-3, 4),)]
    from sympy.utilities import iterables
    grid("signed_permutations", signed, fn=iterables.signed_permutations)
    grid("permute_signs", signed, fn=iterables.permute_signs)


def _solves(a, b):
    try:
        return dio.ldescent(a, b) is not None
    except TypeError:  # it unpacks a None
        return False


# ---------------------------------------------------------------------------
# equations

def call(name, *args, op="call", **kwargs):
    def run(_name, *args):
        r = getattr(dio, name)(*args, **kwargs)
        # (permute=True makes sets of permutations in between)
        return in_order(r, False) if "permute" in kwargs else plain(r)

    v = vector(op, [name, *args], run)
    v["params"] = {"kwargs": kwargs}
    VECTORS.append(v)


def random_quadratic(rng, k, sparse):
    def c():
        return 0 if rng.random() < sparse else rng.randint(-k, k)
    return (c()*x**2 + c()*x*y + c()*y**2 + c()*x + c()*y + c())


def equations():
    rng = random.Random(2)
    r = rng.randint

    # linear
    linear = [2*x + 3*y - 5, x + y, 4*x - 6*y - 3, 5*x + 3*y - 7*z + 1, 6*x + 10*y - 15*z - 1,
              3*x - 9, 2*x - 9, x, 4*x + 6*y + 8*z - 3, 2*x + 3*y + 4*z + 5*w - 7,
              -x - y + 1, 12*x + 6*y + 4*z - 2, X + 2*Y - 3]
    linear += [r(-9, 9)*x + r(1, 9)*y + r(-9, 9)*z + r(-20, 20) for _ in range(12)]
    for e in linear:
        call("diop_linear", e)
        call("diop_solve", e, None)
        call("diophantine", e, t)

    # one variable
    for e in (x**2 - 1, x**2 - 5*x + 6, 2*x**2 - 3*x + 1, x**3 - x, (x - 1)*(x - 2)**2, x**2 + 1,
              x**4 - 16, 6*x**2 + x):
        call("diop_solve", e.expand())
        call("diophantine", e)

    # binary quadratics
    quadratics = [
        x*y, x*y - 6, 2*x*y + 5*x + 56*y + 7, -10*x*y + 12*x - 5*y - 15, 5*x*y + 3*x - 2*y,
        3*x*y + 6*x + 2*y + 4, x*y + x, x*y + y,
        x**2 + y**2 + 2*x + 2*y + 2, 2*x**2 - 5*x*y + 5*y**2 - 11*x, 4*x**2 + 3*y**2 + 5*x - 11*y + 12,
        x**2 + y**2 - 25, x**2 + 2*y**2 - 33, x**2 + y**2 - 325, 5*x**2 + 4*x*y + 5*y**2 - 53,
        x**2 + y**2, x**2 + x*y + y**2,
        x**2 + 2*x*y + y**2 + x - y, 4*x**2 - 12*x*y + 9*y**2 - x + 5*y - 6,
        9*x**2 - 6*x*y + y**2 + 3*x - y - 2, x**2 - 7*y, y**2 - 4*x + 1, 8*x**2 - 24*x*y + 18*y**2 + 4*x + 6*y - 7,
        x**2 + 2*x*y + y**2 - 4, x**2 - 2*x*y + y**2 + 2*x + 2*y + 1,
        x**2 - y**2 - 15, 3*x**2 + 5*x*y + 7*y, x**2 - 16*y**2 - 1,
        2*y**2 + 3*x*y + x + 1, x**2 - 5*x*y + 4*y**2, x**2 - 3*x*y + 2*y**2 + x, 4*x**2 - 17*y**2 - 169,
        x**2 - 2*y**2 - 1, x**2 - 2*y**2 + 1, x**2 - 3*y**2 + 1, x**2 - 5*y**2 - 4, 3*x**2 - 2*y**2 - 1,
        x**2 - 2*x - 7*y**2 + 8, 2*x**2 - 3*x*y - 4*y**2 + 2, x**2 - 13*y**2 + 27,
        3*x**2 + 3*y**2 - 3, 5*x**2 - 6*x*y + y**2 - 5*x + y, X**2 - 3*Y**2 - 1,
    ]
    quadratics += [random_quadratic(rng, 3, 0.25) for _ in range(60)]
    for e in quadratics:
        if len(e.free_symbols) != 2 or sp.Poly(e).total_degree() != 2:
            continue
        call("diop_quadratic", e)
        call("diophantine", e)
        call("find_DN", e)
        call("transformation_to_DN", e, op="transform")
    for e in (x**2 - y**2 - 15, x**2 + y**2 - 25, 5*x**2 + 4*x*y + 5*y**2 - 53, x**2 - 7*y,
              x**2 - 2*y**2 - 1):
        call("diophantine", e, permute=True)
        call("diop_solve", e, None)

    # three variables
    ternary = [
        x**2 + y**2 - z**2, 4*x**2 + 3*y**2 - z**2, x**2 + 3*y**2 - z**2, 2*x**2 + 2*y**2 - 5*z**2,
        x**2 + y**2 + z**2, 5*x**2 + 4*y**2 - 9*z**2, 3*x**2 + 5*y**2 - 17*z**2, 124*x**2 - 30*y**2 - 7729*z**2,
        x*y - z**2 + x*z, x*y + y*z + x*z, 4*x*y + 2*y*z + 3*x*z, x*y - y*z + 2*x*z, x*y + y*z, x*z - x*y,
        3*x**2 + 7*y*z, x**2 + y*z - z**2, x**2 - 4*x*y + 6*y**2 + 5*z**2, x**2 + y*z - y**2,
        8*y*z - 3*x*y + 5*x*z, x**2 + 3*y**2 + 5*y*z - 3*z**2, y**2 - 2*x*z, z**2 + x*y,
        2*x**2 - 4*x*y + 3*x*z - y**2 + y*z, 65*y**2 - 3*z**2 + 2*x*y, x**2 - 7*x*z + 2*y*z,
    ]
    for _ in range(25):
        k = [0 if rng.random() < .4 else r(-6, 6) for _ in range(6)]
        ternary.append(k[0]*x**2 + k[1]*y**2 + k[2]*z**2 + k[3]*x*y + k[4]*y*z + k[5]*x*z)
    for e in ternary:
        if len(e.free_symbols) != 3:
            continue
        call("diop_ternary_quadratic", e)
        call("diop_ternary_quadratic_normal", e, True)
        call("parametrize_ternary_quadratic", e)
        call("transformation_to_normal", e, op="transform")
        call("diophantine", e)
    call("diophantine", x**2 + y**2 - z**2, permute=True)
    call("diophantine", 4*x**2 + 3*y**2 - z**2, permute=True)

    # the general forms
    a, b, c, d, e, f = symbols("a:f", integer=True)
    neg = Symbol("n", negative=True)
    general = [
        a**2 + b**2 + c**2 - d**2, a**2 - b**2 + 4*c**2 + 9*d**2, -a**2 + b**2 + c**2 + d**2,
        16*a**2 + 4*b**2 + 9*c**2 - 25*d**2 + e**2, 9*a**2 - b**2 - c**2 - 4*d**2, a**2 + b**2 + 16*c**2 - 4*d**2 + e**2 + f**2,
        a**2 + b**2 + c**2 - 27, a**2 + b**2 + c**2 + d**2 - 23, a**2 + b**2 + c**2 + d**2 + e**2 - 40,
        a**2 + b**2 + c**2 + 4, a**2 + b**2 + neg**2 - 29, a**2 + b**2 + c**2 + d**2,
        a**4 + b**4 - 2673, a**4 + b**4 + c**4 - 98, a**6 + b**6 + c**6 - 794, a**4 + neg**4 - 97,
        a**4 + b**4 - 3, a**2 + b**2 + c**2 - 7,
    ]
    for q in general:
        call("diop_solve", q)
        call("diophantine", q)
    for limit in (0, 1, 3, S.Infinity):
        call("diop_general_sum_of_squares", a**2 + b**2 + c**2 + d**2 - 50, limit)
        call("diop_general_sum_of_even_powers", a**4 + b**4 + c**4 - 6578, limit)
    call("diophantine", a**2 + b**2 + c**2 - 14, permute=True)
    call("diophantine", a**4 + b**4 - 97, permute=True)

    # what diophantine does around diop_solve
    for q in ((x + 1)*(y - 2), (x**2 - 4)*(x + y - 1), Eq(x**2 + y**2, 5), 2*x**2 + 2*y**2 - 10,
              1/x - 1/y + Rational(1, 3), x/y - 2, 3*x/2 + y - 1, x*(y + 3)*z, x**2*y + x*y**2,
              (x**2 + y**2 - z**2)*(x - 3), S(3), S(0), 1/x, Eq(x, y), x**3 + y**3 - 7, x**2*y - 1,
              Symbol("p", positive=True) + Symbol("q", positive=True) + 1,
              Symbol("p", positive=True)*y, (x - y)*(x + y)*z - z):
        call("diophantine", q)
    call("diophantine", x + 2*y - 3, t, [y, x])
    call("diophantine", x + 2*y - 3, t, [y, x, z])
    call("diophantine", x**2 + y**2 - 5, t, [y, x], permute=True)
    call("diophantine", x + 2*y - 3, t, [y])
    call("diophantine", x + 2*y - 3, t, x)
    call("diophantine", x + 2*y - 3, u)

    for q in linear[:4] + quadratics[:3] + ternary[:3] + general[:9] + [
            x**3 + y**3 - 1, x**2 + y*z + x, x**2 + x*y + z + w**2, x*y + z*w, S(3), x/2 + y,
            x**2 + y**2 + z**2 + x, x**4 + 1, x**4 + y**4 - 2*z**4, x**3*y - z]:
        call("classify_diop", q)
    call("merge_solution", (x, y, z), (x, z), (1, 2))
    call("merge_solution", (x, y), (x, y), (1, None))
    call("merge_solution", (neg, y), (neg, y), (1, 2))
    call("check_param", S(3) + 4*x, S(1) + 2*x, S(2), (x,))
    call("check_param", 2*x + 1, 2*y + 1, S(4), (t,))
    call("check_param", Rational(3, 2), S(4) + x, S(2), (x,))
    call("check_param", S(4) + x, Rational(3, 2), S(2), (x,))


# The tests of SymPy that the suite cannot replay: they pass a zip or a
# dict's keys to subs in between.
UNRECORDED = """
    quadratic_parabolic_case quadratic_perfect_square quadratic_non_perfect_square
    quadratic_non_perfect_slow transformation_to_pell diop_ternary_quadratic_normal
    transformation_to_normal diop_ternary_quadratic parametrize_ternary_quadratic
    no_square_ternary_quadratic diophantine general_pythagorean
    diop_general_sum_of_squares_quick
""".split()


def test_inputs():
    """The calls those tests make, each once."""
    tests = importlib.import_module("sympy.solvers.diophantine.tests.test_diophantine")
    calls = []

    def record(*call):
        if call not in calls:
            calls.append(call)
        return True

    def recorder(name, f):
        def recorded(*args, **kwargs):
            record(name, args, kwargs)
            return f(*args, **kwargs)
        return recorded

    functions = {n: f for n, f in vars(tests).items()
                 if callable(f) and not isinstance(f, type) and getattr(dio, n, None) is f
                 and f.__module__ == dio.__name__}
    # (whether SymPy's solutions are right takes long, and is not asked here)
    check, tests.check_solutions = (
        tests.check_solutions, lambda eq: record("diophantine", (eq,), {}))
    try:
        for n, f in functions.items():
            setattr(tests, n, recorder(n, f))
        for n in UNRECORDED:
            getattr(tests, "test_" + n)()
    finally:
        for n, f in functions.items():
            setattr(tests, n, f)
        tests.check_solutions = check

    def key(v):
        return v["op"], str(v["args"]), str(v.get("params"))

    known = [key(v) for v in VECTORS]
    for name, args, kwargs in calls:
        if name == "diophantine" and -112 in args[0].args:
            continue  # 25 seconds (and the suite has this one)
        # keyword arguments that are no bools, by position
        for p in list(inspect.signature(functions[name]).parameters.values())[len(args):]:
            if all(isinstance(v, bool) for v in kwargs.values()):
                break
            args += (kwargs.pop(p.name, p.default),)
        call(name, *args, op="transform" if name.startswith("transformation") else "call",
             **kwargs)
        if key(VECTORS[-1]) in known:
            VECTORS.pop()


def main():
    integers()
    equations()
    test_inputs()
    write("dioph", VECTORS, "sympy.solvers.diophantine.diophantine (oracle/gen_diff_dioph.py)")


if __name__ == "__main__":
    main()
