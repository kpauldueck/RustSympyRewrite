"""Vectors for solvers/ode/ode.py and solvers/ode/subscheck.py, with the
answers of the functions they call that are not ported yet.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_ode_core.py

Each vector holds `answers`: what simplify, solve, cse, ... returned to the
code under test, keyed by function and arguments. The Rust side
(crates/rsympy-solvers/src/recorded.rs) reads them where it has only a
placeholder, and fails when it asks something SymPy did not. The inputs of
`odesimp`, `constantsimp` and `checkodesol` are harvested from real dsolve
runs. `solver_map` is empty when `dsolve` is under test, so that only the
power series classify; inside the system solvers the inner `dsolve` is a
recorded answer too.
"""

import json
import re
import sys
import time

import sympy as sp
from sympy import (Derivative, Eq, Function, Integral, O, Rational, cos,
                   exp, log, sin, sqrt, symbols, tan)
from sympy.core.basic import Basic
from sympy.core.operations import AssocOp
from sympy.core.symbol import Dummy
from sympy.solvers.ode import ode as M
from sympy.solvers.ode import subscheck as S

from exprenc import DIFF, dec, enc, fresh_state, value

INDEX = re.compile(r"dummy_index=(\d+)")
SOLVERS = dict(M.solver_map)
ORIG = {}
answers = None  # the table of the vector being made
depth = 0


def key_and_map(name, flags, args):
    idx = sorted({d.dummy_index for a in args for d in a.atoms(Dummy)})
    pos = {n: i + 1 for i, n in enumerate(idx)}
    ren = lambda t: INDEX.sub(lambda m: f"dummy_index={pos[int(m[1])]}", t)
    return "|".join([name, flags] + [ren(enc(a)) for a in args]), pos


def rows_text(rows, pos):
    texts = [[enc(sp.sympify(e)) for e in r] for r in rows]
    new = sorted({int(n) for r in texts for t in r
                  for n in INDEX.findall(t)} - set(pos))
    full = dict(pos)
    full.update({n: 1000 + i for i, n in enumerate(new)})
    return [[INDEX.sub(lambda m: f"dummy_index={full[int(m[1])]}", t)
             for t in r] for r in texts]


def ask(name, flags, args, call, rows):
    """Runs `call`, records it, and returns its result."""
    global depth
    if answers is None or depth:
        return call()
    key, pos = key_and_map(name, flags, [sp.sympify(a) for a in args])
    depth += 1
    try:
        out = call()
    except Exception as exc:
        answers[key] = {"raised": type(exc).__name__}
        raise
    finally:
        depth -= 1
    answers[key] = {"rows": rows_text(rows(out), pos)}
    return out


def flat(d):
    return [x for kv in d.items() for x in kv]


one = lambda r: [[r]]


def simple(mod, name, rows=one):
    f = getattr(mod, name)
    ORIG[name] = f
    setattr(mod, name, lambda *a, **k: ask(name, "", a, lambda: f(*a, **k),
                                           rows))


for n in ("cancel", "collect_const", "terms_gcd", "lcm", "simplify"):
    simple(M, n)
simple(M, "cse", lambda r: [[x for p in r[0] for x in p], r[1]])
for n in ("simplify", "trigsimp", "besselsimp", "sqrtdenest"):
    simple(S, n)


def posify(eq, original=S.posify):
    """`posify`, whose dummies SymPy makes in the order of a set."""
    eq = sp.sympify(eq)
    new = {s: Dummy(s.name, positive=True, **s.assumptions0)
           for s in sorted(eq.free_symbols, key=sp.default_sort_key)
           if s.is_positive is None}
    out = eq.subs(new), {r: s for s, r in new.items()}
    again, back = original(eq)
    assert again.subs(back) == out[0].subs(out[1]) and len(back) == len(new)
    return out


S.posify = posify
simple(S, "posify", lambda r: [[r[0]], flat(r[1])])


def separatevars(e, syms, dict=False):
    f = ORIG["separatevars"]
    names = {**{s: s for s in syms}}
    return ask("separatevars", "", [e, *syms],
               lambda: f(e, syms, dict=dict),
               lambda r: [] if r is None else
               [[x for k, v in r.items()
                 for x in (sp.Symbol("coeff") if k == "coeff" else names[k],
                           v)]])


ORIG["separatevars"] = M.separatevars
M.separatevars = separatevars
ORIG["series"] = M.series
M.series = lambda e, x=None, x0=0, n=6: ask(
    "series", str(n), [e, x, sp.sympify(x0)],
    lambda: ORIG["series"](e, x=x, x0=x0, n=n), one)
ORIG["solve"] = M.solve


def solve(f, *syms, **flags):
    call = lambda: ORIG["solve"](f, *syms, **flags)
    if isinstance(f, (list, tuple)):
        ss = sorted(syms[0], key=str)

        def rows(r):
            if isinstance(r, dict):
                return [flat(r)]
            return [flat(d) if isinstance(d, dict)
                    else flat(dict(zip(syms[0], d))) for d in r]
        return ask("solve of a system", "", [*f, *ss], call, rows)
    rational = flags.get("rational")
    rational = "None" if rational is None else f"Some({str(rational).lower()})"
    force = str(flags.get("force", False)).lower()
    return ask("solve", f"{force},{rational}", [f, *syms], call,
               lambda r: [[x] for x in r])


M.solve = S.solve = solve
ORIG["checksol"] = M.checksol
M.checksol = lambda f, sol: ask(
    "checksol", "", [f, *flat(dict(sorted(sol.items(),
                                          key=lambda kv: str(kv[0]))))],
    lambda: ORIG["checksol"](f, sol),
    lambda r: [] if r is None else [[sp.S.true if r else sp.S.false]])
Poly = M.Poly


class RecordedPoly:
    def __init__(self, e, x):
        self.e, self.x = e, x

    def degree(self):
        return ask("Poly.degree", "", [self.e, self.x],
                   lambda: Poly(self.e, self.x).degree(),
                   lambda r: [] if r == -sp.oo else [[r]])

    def as_dict(self):
        name, args = "Poly.as_dict", [self.e, self.x]
        if isinstance(self.e, list):
            name, args = name + " of a list", [*self.e, self.x]
        return ask(name, "", args, lambda: Poly(self.e, self.x).as_dict(),
                   lambda r: [[y for (k,), v in r.items() for y in (k, v)]])


M.Poly = RecordedPoly


def method(cls, meth, name, when=lambda e: True):
    f = cls.__dict__[meth]

    def wrapped(self, *a, **k):
        file = sys._getframe(1).f_code.co_filename
        if (answers is None or depth
                or not file.endswith(("ode/ode.py", "ode/subscheck.py"))
                or not when(self)):
            return f(self, *a, **k)
        return ask(name, "", [self], lambda: f(self, *a, **k), one)
    setattr(cls, meth, wrapped)


method(Basic, "simplify", "simplify")
for c in (Basic, AssocOp, Integral.__mro__[0], Derivative, sp.Subs, sp.Add,
          sp.Mul):
    if "doit" in c.__dict__:
        method(c, "doit", "doit", lambda e: e.has(Integral))

ORIG["dsolve"] = M.dsolve


def inner_dsolve(eq, *a, **k):
    def call():
        M.solver_map.update(SOLVERS)
        return ORIG["dsolve"](eq, *a, **k)
    return ask("dsolve", "", [eq], call,
               lambda r: [[x] for x in (r if isinstance(r, list) else [r])])


# --- the vectors ---

vectors, seen = [], set()


def add(op, args, fn, **params):
    global answers
    vec = {"op": op, "args": [value(a) for a in args], **params}
    text = json.dumps(vec)
    if text in seen:
        return
    seen.add(text)
    fresh_state()

    def fresh(a):
        if isinstance(a, Basic):
            return dec(enc(a))
        if isinstance(a, (list, tuple)):
            return type(a)(map(fresh, a))
        if isinstance(a, dict):
            return {fresh(k): fresh(v) for k, v in a.items()}
        return a
    args = [fresh(a) for a in args]
    answers = {}
    start = time.time()
    try:
        out = value(fn(*args))
    except Exception as exc:  # noqa: BLE001
        # (NameError: an answer that exprenc cannot encode)
        if type(exc) in (NameError, AssertionError):
            print("skipped:", op, args, exc)
            answers = None
            return
        out = {"error": type(exc).__name__}
    vec["answers"], vec["out"] = answers, out
    if "-v" in sys.argv and time.time() - start > 0.5:
        print(f"{time.time() - start:.1f} s", op, vec["args"], flush=True)
    answers = None
    vectors.append(vec)


x, y, z, t, C1, C2, C3, C4, a, b, c = symbols("x y z t C1 C2 C3 C4 a b c")
f, g, h = map(Function, "fgh")
fx = f(x)
d1, d2 = fx.diff(x), fx.diff(x, 2)

# constantsimp and constant_renumber
for e in [
        C1*x*C2, C1 + C2 + x, C1*exp(C2 + x), exp(C1 + x)*C2, C1*C2*exp(x),
        2*C1*x, C1 + 2 + x, C1/x + C2/x, (C1 + C2*x)/3, log(C1*x),
        log(C1) + log(x), C1**2*x, sqrt(C1)*x + C2, x**(C1 + 1), C1**x*C2**x,
        C1*sin(x) + 2*C2*cos(x), C1*(C2 + x), C1*(C2*x + 1), C1*x + C1*C2,
        Eq(fx, C1*C2*x), Eq(fx, exp(C1)*x), Eq(log(fx), C1 + C2 + x),
        Eq(fx, C1*x + C2*x), Eq(fx, x*exp(C1 + 2) + exp(C1 + 2)),
        Eq(fx, Integral(C1*C2*x, x)), Integral(C1*exp(x), (x, 0, y))*C2,
        Eq(fx, (C1*C2 + x)/(C3 + 2)), exp(C1*C2)*exp(x*C1*C2),
        C1*exp(-x) + C2*exp(-x)*x + C3*exp(-x), sp.Piecewise((C1*2, x > 0),
                                                            (C2, True)),
        x*(C1 + C2) + (C1 + C2)*y, sp.I*C1*x, a*C1 + b*C2, C1/(C2 + x),
        C1*x**2 + 2*C2*x**2 + C3*x, -C1*x, (-C1 + x)**2]:
    add("constantsimp", [e, [C1, C2, C3]], M.constantsimp)
    add("constant_renumber", [e], M.constant_renumber)
for e in [C3*x + C1, C2*exp(C4*x) + C3, Eq(fx, C4 + C2*x)]:
    add("constant_renumber", [e], M.constant_renumber)

# homogeneous_order (through separatevars)
for e in [x**2 + y**2, x**2*log(x/y), x + y**2, sin(x/y), x*y/(x + y),
          sqrt(x**2 + y**2)*x, exp(x/y)*y**3, x**a*y, log(x) - log(y),
          fx**2 + x*fx, x**2*sin(fx/x), x*log(fx), x**Rational(1, 3) + y]:
    syms = [x, fx] if e.has(f) else [x, y]
    add("homogeneous_order", [e, syms],
        lambda e, s: M.homogeneous_order(e, *s))

# power series, from classify_ode to the series
M.solver_map.clear()


def series(eq, hint, ics, x0, n):
    r = M.dsolve(eq, fx, hint=hint, ics=ics or None, x0=x0, n=n)
    return r


ORDINARY = [
    d2 + fx, d2 + x*fx, d2 - x*d1 - fx, d2 + x**2*d1 + x*fx,
    (1 + x**2)*d2 + 3*x*d1 - x*fx, d2 + 2*x*d1 + fx, d2 - x**2*fx, d2 + d1,
    2*d2 + x*d1 + 3*fx, d2 + fx/(x + 1), Eq(d2, x*d1), (x**2 - 1)*d2 + fx,
    d2 + a*fx, d2 + exp(x)*fx, d2 + sin(x)*d1]
for e in ORDINARY:
    for x0, n in ((0, 6), (1, 4)):
        add("series", [e, "2nd_power_series_ordinary", {}, x0, n], series)
REGULAR = [
    x*d2 + d1 + fx, x**2*d2 + x*d1 + (x**2 - 4)*fx, 2*x**2*d2 - x*d1
    + (x + 1)*fx, x*d2 + 2*d1 + x*fx, x**2*d2 + x*d1 - fx,
    2*x*d2 + d1 + fx, 3*x*d2 + (2 - x)*d1 - fx, x**2*d2 + 3*x*d1 + (1 + x)*fx,
    x*d2 + sin(x)*d1 + fx, x**2*d2 + x*d1 + (x**2 - Rational(1, 4))*fx,
    x**2*d2 + 2*x*d1 + x*fx, x*(1 - x)*d2 + d1/2 - fx, x**2*d2 + exp(x)*x*d1
    - fx, x**2*d2 + a*fx, x**3*d2 + fx]
for e in REGULAR:
    for x0, n in ((0, 4),):
        add("series", [e, "2nd_power_series_regular", {}, x0, n], series)
add("series", [(x - 1)*d2 + d1 + fx, "2nd_power_series_regular", {}, 1, 4],
    series)
FIRST = [d1 - fx, d1 - x*fx, d1 - sin(x*fx), x*d1 - fx, d1 - fx**2 - x,
         d1 - exp(x)*fx, d1 + fx/(x + 1), Eq(d1, cos(fx)), d1*fx - x]
for e in FIRST:
    for ics in ({}, {f(1): 2}):
        add("series", [e, "1st_power_series", ics, 0, 5], series)
add("series", [d1 - fx, "1st_power_series", {f(x): 1}, 0, 5], series)
add("series", [d2 + fx, "2nd_power_series_ordinary",
               {f(0): 1, d1.subs(x, 0): 2}, 0, 5], series)
for e in ORDINARY + REGULAR + FIRST + [d2*fx - 1, fx**2*d2 + fx**3, d1**2 - x]:
    for hint in ("all",):
        add("classify_ode", [e, hint],
            lambda e, h: list(M.classify_ode(e, fx, hint=h)))
M.solver_map.update(SOLVERS)

# solve_ics
for sols, fs, cs, ics in [
        ([Eq(fx, C1*exp(x))], [fx], [C1], {f(0): 1}),
        ([Eq(fx, C1*sin(x) + C2*cos(x))], [fx], [C1, C2],
         {f(0): 1, d1.subs(x, 0): 2}),
        ([Eq(fx, C1*sin(x) + C2*cos(x))], [fx], [C1, C2],
         {f(0): 1, d1.subs(x, sp.pi): 2}),
        ([Eq(fx, C1*x + C2)], [fx], [C1, C2], {f(0): 1}),
        ([Eq(fx, C1*x)], [fx], [C1], {f(0): 1}),
        ([Eq(fx, C1)], [fx], [C1], {f(1): 1, f(2): 2}),
        ([Eq(fx, C1*x**2)], [fx], [C1], {f(1): a}),
        ([Eq(fx, C1*x + C2), Eq(g(x), C1 - C2)], [fx, g(x)], [C1, C2],
         {f(0): 1, g(0): 3}),
        ([Eq(fx, C1*x + C2)], [fx], [C1, C2], {f(0): 1, d2.subs(x, 1): 2}),
        ([Eq(fx, C1*x + C2)], [fx], [C1, C2], {fx + 1: 1}),
        ([Eq(fx, sqrt(C1 + x))], [fx], [C1], {f(0): 2})]:
    add("solve_ics", [sols, fs, cs, ics], M.solve_ics)

# checkinfsol
for eq, xi, eta in [
        (d1 - fx, x, 0*x), (d1 - fx, sp.S(1), sp.S(0)),
        (d1 - fx**2, sp.S(1), sp.S(0)), (d1 - x*fx, sp.S(0), y*exp(x**2/2)),
        (x*d1 - fx, x, y), (d1 - (x + fx), sp.S(0), exp(x)),
        (Eq(d1, fx/x), x, y)]:
    xf, ef = Function("xi")(x, fx), Function("eta")(x, fx)
    inf = [{xf: xi, ef: eta.subs(y, fx)}]
    add("checkinfsol", [eq, inf], lambda e, i: list(M.checkinfsol(e, i, fx)))

# systems
X, Y, Z = f(t), g(t), h(t)
dX, dY, dZ = X.diff(t), Y.diff(t), Z.diff(t)


def system(eqs, funcs):
    m = M.classify_sysode(eqs, funcs)
    M.dsolve = inner_dsolve
    try:
        n, lin = m["no_of_equation"], m["is_linear"]
        name = f"sysode_{'' if lin else 'non'}linear_{n}eq_order1"
        r = getattr(M, name)(m)
    finally:
        M.dsolve = ORIG["dsolve"]
    if isinstance(r, set):
        r = sorted(r, key=enc)
    return [e if isinstance(e, Eq) else list(e) for e in r]


LINEAR = [
    [dX - X*t - Y, dY - X - Y*t], [dX - t*X - 2*t*Y, dY - 3*t*X - t*Y],
    [dX - 5*t*X - t**2*Y, dY - t**2*X - 5*t*Y],
    [dX - 5*t*X - 2*Y, dY - 2*X - 5*t*Y],
    [dX - t*Y, dY + t*X], [dX - Y, dY - t*X]]
for eqs in LINEAR:
    add("system", [eqs, [X, Y]], system)
NONLINEAR = [
    [dX - X*Y**3, dY - Y**5], [dX - X**2*Y, dY - Y**3],
    [dX - exp(3*X)*Y**3, dY - Y**5], [dX - exp(X)*Y, dY - Y**2],
    [dX - Y, dY - Y**2], [dX - X*Y, dY - X*Y],
    [dX - X*Y**2, dY - X*Y**3], [dX - X**2*Y*t, dY - X*Y**2*t],
    [Eq(X, t*dX + dX*dY), Eq(Y, t*dY + dY**2)],
    [Eq(X, t*dX + dX**2), Eq(Y, t*dY + dY**2)]]
for eqs in NONLINEAR:
    add("system", [eqs, [X, Y]], system)
THREE = [
    [2*dX - Y*Z, 3*dY - Z*X*2, 4*dZ - X*Y],
    [4*dX - 2*Y*Z, 3*dY + Z*X, 5*dZ - X*Y],
    [2*dX - 3*Y*Z, 5*dY + 3*Z*X, 0 + 5*dZ - 0*Z - 0*X - 0 + 0*Y - 0*t],
    [4*dX - 2*Y*Z*sin(t), 3*dY + Z*X*sin(t), 5*dZ - X*Y*sin(t)],
    [dX + 2*Y**2 - Z**2, dY - Z**2 + 3*X**2, dZ - 3*X**2 + 2*Y**2],
    [dX - (2*Z*Y**2 - 3*Y*Z**2), dY - (Z**2 - X**2), dZ - (X - Y)],
    [dX - X*(2*Y - 3*Z), dY - Y*(4*Z - 2*X), dZ - Z*(3*X - 4*Y)]]
for eqs in THREE:
    add("system", [eqs, [X, Y, Z]], system)

# _remove_redundant_solutions
for eq, sols, order in [
        (d1**2 - fx**2, [Eq(fx, C1*exp(x)), Eq(fx, C1*exp(-x))], 1),
        (d1*fx, [Eq(fx, C1), Eq(fx, 0)], 1),
        (d1*fx, [Eq(fx, sp.S(0)), Eq(fx, C1)], 1),
        (d1 - fx, [Eq(fx, C1*exp(x)), Eq(fx, exp(x + C1))], 1),
        (d2, [Eq(fx, C1 + C2*x), Eq(fx, C1*x)], 2),
        (d2, [Eq(fx, C1*x), Eq(fx, C1 + C2*x)], 2)]:
    add("redundant", [eq, sols, order],
        lambda e, s, n: M._remove_redundant_solutions(e, s, n, x))

# odesimp and checkodesol on what dsolve feeds them
harvest = {"odesimp": [], "checkodesol": [], "simplicity": []}
odesimp = M.odesimp


def spy(ode, eq, func, hint):
    harvest["odesimp"].append((ode, eq, func, hint))
    return odesimp(ode, eq, func, hint)


M.odesimp = spy
ODES = [
    d1 - fx, d1 + 2*fx - x, d1 - fx**2, d1 - x*fx, x*d1 - fx, x*d1 + fx - x**2,
    d1 - fx/x - 1, d1 - x/fx, d2 + fx, d2 - fx, d2 + 2*d1 + fx, d2 - 4*d1
    + 13*fx - x, d2 + fx - sin(x), fx.diff(x, 3) - fx, x**2*d2 + x*d1 - fx,
    x**2*d2 - 2*fx, d1*fx + x, d1 - exp(fx), d1 - exp(x - fx), d1 + fx*tan(x),
    d2, d1 - x**2 - 1, (x**2 + 1)*d1 - fx, d1 + fx - fx**2,
    d1**2 - 1, fx - x*d1 - d1**2, d1 - a*fx,
    x**2*d2 + x*d1 + (x**2 - 4)*fx]
for eq in ODES:
    fresh_state()
    try:
        r = M.dsolve(eq, fx)
    except Exception:  # noqa: BLE001
        continue
    for s in r if isinstance(r, list) else [r]:
        harvest["checkodesol"].append((eq, s))
        harvest["simplicity"].append(s)
M.odesimp = odesimp


def simp(*args):
    return M.odesimp(*args)


for args in harvest["odesimp"]:
    if all(isinstance(z, (Basic, str)) for z in args):
        add("odesimp", list(args), simp)
for s in harvest["simplicity"]:
    add("simplicity", [s, True],
        lambda s, e: (lambda r: 10**6 if r == sp.oo else r)(
            M.ode_sol_simplicity(s, fx, trysolving=e)))
WRONG = [(d1 - fx, Eq(fx, C1*x)), (d2 + fx, Eq(fx, C1*exp(x))),
         (d1 - fx, Eq(fx**2, C1*exp(2*x))), (d1, Eq(fx, x)),
         (d2 + x*fx, Eq(fx, C1 + x + O(x**3))),
         (d1 - fx, Eq(fx, C1*(1 + x + x**2/2) + O(x**3))),
         (Eq(d1, x/fx), Eq(fx**2 - x**2, C1)), (d1 - fx, fx - C1*exp(x))]
for eq, s in harvest["checkodesol"] + WRONG:
    for flag in (True, False):
        add("checkodesol", [eq, s, flag],
            lambda e, s, k: S.checkodesol(e, s, fx, solve_for_func=k))
for eqs, sols in [
        ([dX - X, dY - Y], [Eq(X, C1*exp(t)), Eq(Y, C2*exp(t))]),
        ([dX - Y, dY - X], [Eq(X, C1*exp(t) - C2*exp(-t)),
                            Eq(Y, C1*exp(t) + C2*exp(-t))]),
        ([dX - Y, dY - X], [Eq(X, C1*exp(t)), Eq(Y, C2*exp(t))]),
        ([Eq(dX, Y), Eq(dY, -X)], [Eq(X, C1*sin(t)), Eq(Y, C1*cos(t))]),
        ([dX - Y, dY - X], [Eq(X, C1*exp(t))])]:
    add("checksysodesol", [eqs, sols], S.checksysodesol)

# Order of polynomials and undefined functions (rsympy-core's order.rs)
z0 = sp.Symbol("z0", zero=True)
SUMS = [
    1 + x, x + x**2, x**2*(1 + x), C1*(1 - x**2/2 + x**4/24), C1*x + C2*x**2,
    a*x - a*x + x**3, (a + b)*x - a*x + x**2, (a + 1)*x - a*x - x + x**4,
    1/x + 1 + x, x**-2*(x + x**3), sqrt(x)*(1 + x), sqrt(x)*(x + x**2)*C1,
    x**Rational(1, 3)*(x**2 - x), (1 + x)**2 - 1, (1 + x)**3 - 1 - 3*x,
    1 - exp(x), exp(x)*x + 1, sin(x)*x + x**3, sin(x)**2 - x**2 + x**5,
    sin(2*x)*C1 + x**2, cos(x) - 1, cos(x)*x - x**2, exp(-x**2)*x**3 + x**4,
    sin(x + x**2) - x**3, x/sin(x) + x**2, z0*x + x**2, sin(x)**-1 + x,
    x*(y + x), x*y + x**2*y**3, sp.pi*x + sp.E*x**2, sqrt(2)*x - x**2,
    fx, 2*fx, x*fx, fx**2, 1/fx, x**2*fx**3/3, f(2*x), f(1/x), fx*g(x), f(y),
    f(x, y), sp.I*x + x**2, x*(x - 1)*(x + 2), (x - 1)*(x - 2)*C1]
OS = [O(1, x), O(x), O(x**2), O(x**6), O(1/x), O(sqrt(x))]
for e in SUMS:
    add("order", [e], lambda e: O(e, x))
    for o in OS:
        add("contains", [o, e], lambda o, e: o.contains(e))
    add("order_sum", [e], lambda e: e + O(x**3))
for e in [x**2 - 1, x**2 - 2*x + 1, x + 1, C1*(x - 1)]:
    add("order_at_1", [e], lambda e: O(e, (x, 1)))

path = DIFF / "solvers_ode_core.json"


def renumbered(vec):
    """`vec` with the dummies of its arguments and its result numbered from 1
    in the same order: their real numbers depend on how much ran before, down
    to what timed out. (The answers are numbered by `rows_text`.)"""
    text = json.dumps([vec["args"], vec["out"]])
    order = {n: i for i, n in enumerate(sorted({int(m) for m in INDEX.findall(text)}), 1)}
    text = INDEX.sub(lambda m: f"dummy_index={order[int(m[1])]}", text)
    return dict(vec, **dict(zip(("args", "out"), json.loads(text))))


path.write_text("[\n" + ",\n".join(json.dumps(renumbered(v)) for v in vectors) + "\n]\n")
ops = {}
for v in vectors:
    ops.setdefault(v["op"], [0, 0])
    ops[v["op"]][0] += 1
    ops[v["op"]][1] += "error" in v["out"]
print(path, len(vectors), path.stat().st_size, "(op: vectors, raising)", ops)
