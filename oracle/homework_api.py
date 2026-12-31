"""Compares the functions of the Rust crate `rsympy` with SymPy on what a
homework program asks.

    cargo build --release -p rsympy --example api_lines
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/homework_api.py SEED N [KIND ...]

`oracle/homework.py` compares the evaluator, which runs the program as Python
code. Here `examples/api_lines.rs` calls the crate's functions as an
application does. Its program is `RSYMPY_API` if that is set. Kinds `noise`
and `noise_latex` read what no reader can make sense of: the answer may be any
error that SymPy has too, but no panic, and none after the time limit.
"""

import collections
import json
import multiprocessing
import multiprocessing.pool
import os
import pathlib
import re
import signal
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / ".antlr4"))

import homework  # noqa: E402
import sympy  # noqa: E402
from sympy.core.cache import clear_cache  # noqa: E402
from sympy.parsing.latex import parse_latex  # noqa: E402
from sympy.parsing.sympy_parser import convert_xor, implicit_multiplication_application, parse_expr, rationalize, standard_transformations  # noqa: E402
from sympy import geometry, stats  # noqa: E402
from sympy.physics import units  # noqa: E402

API = os.environ.get("RSYMPY_API", str(HERE.parent / "target/release/examples/api_lines"))
JOBS = int(os.environ.get("JOBS", "4"))
LIMIT = int(os.environ.get("LIMIT_MS", "2000"))
SECONDS = float(os.environ.get("LIM", "3"))


class TooLong(Exception):
    pass


class Missing(Exception):
    """The step needs a result that is not there."""


# -- the same functions in SymPy


def read(text, o):
    names = {n: sympy.Symbol(n) for n in o.get("only") or []} | ({"e": sympy.E} if o.get("e") else {})
    evaluate = not o.get("as_written")
    if not o.get("implicit"):
        return sympy.sympify(text, locals=names, rational=bool(o.get("exact")), evaluate=evaluate)
    steps = [*standard_transformations, implicit_multiplication_application]
    steps += [rationalize] * bool(o.get("exact")) + [convert_xor]
    return parse_expr(text.replace("\n", ""), local_dict=names, transformations=tuple(steps), evaluate=evaluate)


def brackets(text):
    """What a strict `Parser` does before SymPy: no `\\left`, `\\right`."""
    depth, bars, out = 0, 0, []
    for m in re.finditer(r"\\(left|right)(?![a-zA-Z])(\s*\|)?|\\([lr])vert(?![a-zA-Z])", text):
        bar = bool(m[2] or m[3])
        if bar and (m[1] == "left" or m[3] == "l"):
            depth, new = depth + 1, "(|"
        elif bar:
            if depth == 0:
                continue
            depth, new = depth - 1, "|)"
        else:
            new = " "
        out.append((m.span(), new, bar))
    for (i, j), new, bar in reversed(out):
        if not bar or depth == 0:
            text = text[:i] + new + text[j:]
    return text


def read_latex(text, o):
    # (`Parser::only` is strict)
    if o.get("only") is not None and not o.get("lark"):
        text = brackets(text)
    e = parse_latex(text, backend="lark") if o.get("lark") else parse_latex(text, strict=o.get("only") is not None)
    if o.get("exact"):
        e = sympy.nsimplify(e, rational=True)
    # (`Parser::only` takes \\pi for the number, not for a variable)
    pi = {sympy.Symbol("pi"): sympy.pi} if o.get("only") is not None and isinstance(e, sympy.Basic) else {}
    if o.get("e") and isinstance(e, sympy.Basic):
        pi[sympy.Symbol("e")] = sympy.E
    return e.xreplace(pi) if pi else e


def as_a_person(read):
    """`Parser::only` reads some texts as a person does, not as SymPy, such as
    `x(x + 1)`. `oracle/typed_answers.py` checks those; here the steps that need
    such a text are left out."""
    def reads(text, o, got=None):
        if got is None:
            return read(text, o)
        try:
            e = read(text, o)
        except Exception:
            raise Missing from None
        if shown(e) != got:
            raise Missing
        return e
    return reads


def solve_system(eqs, v):
    return Json([[[sympy.srepr(a), sympy.srepr(b)] for a, b in s.items()] for s in sympy.solve(eqs, v, dict=True)])


def unit(name):
    if not hasattr(units, name):
        raise ImportError
    return getattr(units, name)


def amount(quantity, unit):
    r = units.convert_to(quantity / unit, [units.m, units.kg, units.s, units.ampere, units.kelvin, units.mole, units.candela])
    return Json(None) if r.has(units.Quantity) else r


def angle(a, vertex, b):
    return geometry.Ray(vertex, a).angle_between(geometry.Ray(vertex, b))


def flat(pairs):
    return [x for pair in pairs.items() for x in pair]


def eigenvectors(m):
    return Json([[sympy.srepr(e), n, [shown(v) for v in vectors]] for e, n, vectors in m.eigenvects()])


def distribution(x):
    d = stats.density(x)
    return Json(sorted([sympy.srepr(sympy.sympify(a)), sympy.srepr(sympy.sympify(p))] for a, p in (d if isinstance(d, dict) else d.dict).items()))


class Json:
    def __init__(self, value):
        self.value = value


SETS = {"reals": sympy.S.Reals, "integers": sympy.S.Integers, "complexes": sympy.S.Complexes}
SAME = "simplify expand factor cancel together apart trigsimp powsimp radsimp nsimplify expand_trig expand_log logcombine numer denom sin sqrt log root collect gcd lcm diff integrate limit series nsolve real_roots".split()
FUNCTIONS = {name: getattr(sympy, name) for name in SAME} | {
    "read": as_a_person(read), "read_latex": as_a_person(read_latex), "solve_system": solve_system,
    "add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b, "div": lambda a, b: a / b,
    "subs": lambda e, a, b: e.subs(a, b), "subs_all": lambda e, a, b: e.subs(list(zip(a, b))),
    "equivalent": lambda a, b: Json(sympy.simplify(a - b) == 0), "equals": lambda a, b: Json(None if (r := a.equals(b)) is None else bool(r)),
    "diff_n": sympy.diff, "integrate_between": lambda e, x, a, b: sympy.integrate(e, (x, a, b)), "summation": lambda e, x, a, b: sympy.summation(e, (x, a, b)),
    "limit_from": lambda e, x, a, side: sympy.limit(e, x, a, side), "doit": lambda e: e.doit(), "evalf": sympy.N, "to_f64": lambda e: Json(float(e)),
    "text": lambda e: Json(str(e)), "latex": lambda e: Json(sympy.latex(e)), "pretty": lambda e: Json(sympy.pretty(e, use_unicode=True)),
    "and": lambda a, b: sympy.And(a, b), "eq": sympy.Eq, "ne": sympy.Ne, "lt": sympy.Lt, "le": sympy.Le, "gt": sympy.Gt, "ge": sympy.Ge,
    "solve": sympy.solve, "solveset": lambda e, x, d: sympy.solveset(e, x, d), "nroots": lambda e, n: sympy.nroots(e, n=n),
    "dsolve": lambda e, f: r if isinstance(r := sympy.dsolve(e, f), list) else [r],
    "interval": sympy.Interval, "contains": lambda s, x: sympy.sympify(s.contains(x)), "continuous_domain": lambda f, x: sympy.calculus.util.continuous_domain(f, x, sympy.S.Reals),
    "unit": unit, "convert_to": units.convert_to,
    "matrix": lambda m: m, "det": lambda m: m.det(), "trace": lambda m: m.trace(), "rank": lambda m: Json(m.rank()), "inverse": lambda m: m.inv(), "transpose": lambda m: m.T,
    "rref": lambda m: m.rref()[0], "matmul": lambda a, b: a * b, "matadd": lambda a, b: a + b, "matpow": lambda m, n: m**n, "matsolve": lambda a, b: a.LUsolve(b),
    "eigenvalues": lambda m: Json([[sympy.srepr(e), n] for e, n in m.eigenvals().items()]),
}
FUNCTIONS |= {name: getattr(geometry, name.capitalize()) for name in "point line ray segment circle triangle".split()}
FUNCTIONS |= {name: lambda f, name=name: getattr(f, name) for name in "area perimeter length midpoint slope centroid circumcenter incenter orthocenter".split()}
FUNCTIONS |= {name: lambda a, b, name=name: Json(getattr(a, name)(b)) for name in "is_parallel is_perpendicular is_similar".split()}
FUNCTIONS |= {name: lambda f, *a, name=name: getattr(f, name)(*a) for name in "distance reflect rotate translate scale intersection tangent_lines equation".split()}
FUNCTIONS |= {name: getattr(stats, name.capitalize()) for name in "die hypergeometric geometric poisson normal uniform exponential".split()} | {
    "polygon": lambda v: geometry.Polygon(*v), "angle": angle, "same": lambda a, b: Json(a == b),
    "medians": lambda t: flat(t.medians), "altitudes": lambda t: flat(t.altitudes), "bisectors": lambda t: flat(t.bisectors()),
    "set_union": sympy.Union, "set_intersection": sympy.Intersection, "complement": sympy.Complement, "singularities": sympy.singularities, "finite_set": lambda v: sympy.FiniteSet(*v),
    "binomial": sympy.binomial, "atan2": sympy.atan2, "rsolve": lambda e, y, n, v: sympy.rsolve(e, y, dict(zip(n, v))) if n else sympy.rsolve(e, y),
    "amount": amount, "eigenvectors": eigenvectors, "nullspace": lambda m: Json([shown(v) for v in m.nullspace()]), "nsimplify_all": lambda m: m.applyfunc(sympy.nsimplify), "simplify_all": sympy.simplify,
    "dot": lambda a, b: a.dot(b), "norm": lambda m: m.norm(),
    "binomial_variable": stats.Binomial, "finite_variable": lambda name, v, p: stats.FiniteRV(name, dict(zip(v, p))), "distribution": distribution,
    "probability": stats.P, "probability_given": stats.P, "expectation": stats.E, "expectation_given": stats.E, "variance": stats.variance, "standard_deviation": stats.std, "covariance": stats.covariance,
}
# arguments that stay texts or numbers of Python
PLAIN = dict.fromkeys("die hypergeometric geometric poisson normal uniform exponential binomial_variable finite_variable".split(), (0,)) | {"read": (0, 1, 2), "read_latex": (0, 1, 2), "diff_n": (2,), "series": (3,), "evalf": (1,), "nroots": (1,), "limit_from": (3,), "unit": (0,), "matpow": (1,)}
MATRICES = {"matrix": 1, "det": 1, "trace": 1, "rank": 1, "inverse": 1, "transpose": 1, "rref": 1, "matmul": 2, "matadd": 2, "matpow": 1, "matsolve": 2, "eigenvalues": 1} | dict.fromkeys(["eigenvectors", "nullspace", "nsimplify_all", "simplify_all", "norm"], 1) | {"dot": 2}


def shown(r):
    if isinstance(r, Json):
        return {"j": json.loads(json.dumps(r.value))}
    if isinstance(r, sympy.MatrixBase):
        return {"m": [[sympy.srepr(r[i, j]) for j in range(r.cols)] for i in range(r.rows)]}
    if isinstance(r, list | tuple):
        return {"l": [sympy.srepr(x) for x in r]}
    # (`parse_expr("1==2")` is Python's False, a sum of nothing is 0)
    return {"e": sympy.srepr(sympy.sympify(r) if isinstance(r, bool | int) else r)}


def run(steps):
    """What SymPy gives for each step; `None` where it is unknown."""
    clear_cache()
    results, out = [], []

    def value(a):
        if isinstance(a, dict):
            if results[a["at"]] is None:
                raise Missing
            return results[a["at"]]
        if isinstance(a, list):
            return [value(x) for x in a]
        return sympy.sympify(a)

    def late(*_):
        raise TooLong

    signal.signal(signal.SIGALRM, late)
    for name, *args in steps:
        signal.setitimer(signal.ITIMER_REAL, SECONDS)
        r = None
        try:
            given = [a if i in PLAIN.get(name, ()) else SETS[a] if name == "solveset" and i == 2 and a in SETS else value(a) for i, a in enumerate(args)]
            for i in range(MATRICES.get(name, 0)):
                given[i] = sympy.ImmutableMatrix(given[i]) if isinstance(given[i], list) else given[i]
            r = FUNCTIONS[name](*given)
            out.append(shown(r))
        except TooLong:
            out.append(None)
            r = None
        except Missing:
            out.append(None)
        except RecursionError:
            out.append(None)
            r = None
        except Exception as e:
            out.append({"raised": type(e).__name__})
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
        results.append(r)
    return out


# -- what is asked


SCHOOL = ["x", "y", "z", "a", "b", "t", "n", "k"]
BITS = r"""\frac{ \frac{1}{2} \sqrt \sqrt{ \left( \right) \cdot \times \int_0^1 \int \sum \lim_{x\to0} \pi \infty \sin \cos \ln \log_ \le \ge \text{ \, \; \{ \begin{matrix} & \\ ^{ _{ }{ dx d/dx sin cos tan ln log sqrt abs exp pi oo e i I E sinx e^ x^ 1,5 0,25 2x 3(x 1/2 1/0 0/0 x= == => <= >= != ** ^^ // .5 5. 1.2.3 1e5 1e999 0x1F 1_000 () (( )) [ ] {} || |x| x! 50% $5 x' x'' f(x) f'(x) lambda if not and or in is None True def __class__ x.real x.__class__ print( import""".split()
SIGNS = "0123456789xyzab+-*/^()=.,<>|\\{}[]_'\"!%&#@$:;?~` \t\n×÷−–·²³½√π∞≤≥≠∫°θαΔ€é中😀\u200b\u00a0\ufeff"


class Questions(homework.Homework):
    def options(self):
        return {"implicit": self.chance(.8), "exact": self.chance(.4), "as_written": self.chance(.08), "e": self.chance(.8), "only": SCHOOL if self.chance(.9) else None}

    def reading(self, pair, typed=False):
        """The step that reads a formula."""
        text, latex = pair
        if typed:
            text, latex = self.typo(text), self.typo(latex)
        o = self.options()
        if self.chance(.35):
            return ["read_latex", latex, {"lark": self.chance(.4), "exact": o["exact"], "e": o["e"], "only": o["only"]}]
        if not typed:
            o["implicit"] = True
        return ["read", text, o]

    def looks(self, at):
        me = {"at": at}
        return self.r.sample([["latex", me], ["text", me], ["pretty", me], ["to_f64", me], ["evalf", me, 5], ["simplify", me], ["doit", me], ["nsimplify", me], ["factor", me], ["expand", me], ["numer", me], ["denom", me], ["together", me], ["cancel", me], ["subs", me, "x", 2], ["diff", me, "x"]], 3)

    def marking(self):
        steps = [self.reading(key := self.shape()), self.reading(key if self.chance(.7) else self.shape(), typed=True)]
        a, b = {"at": 0}, {"at": 1}
        return [*steps, ["equivalent", a, b], ["equals", a, b], ["sub", a, b], ["add", a, b], ["mul", a, b], ["div", a, b], *self.looks(1)]

    def equations(self):
        steps = [self.reading(self.shape()), self.reading(self.p(self.number(), self.line_(), self.quadratic()))]
        a, b, me = {"at": 0}, {"at": 1}, {"at": 2}
        return [*steps, [self.p("eq", "eq", "eq", "ne", "lt", "le", "gt", "ge"), a, b], ["solve", me, "x"], ["solveset", me, "x", self.p("reals", "reals", "complexes", "integers")], ["latex", {"at": 4}], ["contains", {"at": 4}, self.p("1", "0", "1/2", "pi")],
                ["nsolve", me, "x", 1], ["continuous_domain", a, "x"], ["latex", {"at": 3}], ["latex", me]]

    def calculus(self):
        a = {"at": 0}
        x, y, z = "x", self.p(0, 1, -1, "pi/4", "1/2"), self.p(2, 3, "pi", "oo")
        return [self.reading(self.shape()), ["diff", a, x], ["simplify", {"at": 1}], ["diff_n", a, x, 2], ["integrate", a, x], ["latex", {"at": 4}], ["integrate_between", a, x, y, z], ["to_f64", {"at": 6}],
                *self.r.sample([["limit", a, x, y], ["limit", a, x, "oo"], ["limit_from", a, x, y, self.p("-", "+", "+-")], ["series", a, x, self.p(0, 0, 1), self.p(3, 4, 6)], ["subs", {"at": 1}, x, y], ["summation", a, x, 1, self.p(4, 10, "n", "oo")], ["solve", {"at": 1}, x], ["equals", {"at": 1}, {"at": 2}]], 4)]

    def forms(self):
        a = {"at": 0}
        one = "simplify expand factor cancel together apart trigsimp powsimp radsimp nsimplify expand_trig expand_log logcombine numer denom sin sqrt real_roots".split()
        return [self.reading(self.shape()), self.reading(self.p(self.quadratic(), self.line_(), self.number())), *([f, a] for f in self.r.sample(one, 7)),
                *self.r.sample([["gcd", a, {"at": 1}], ["lcm", a, {"at": 1}], ["collect", a, "x"], ["nroots", a, 6], ["root", a, 3], ["log", a, 2], ["subs_all", a, ["x", "y"], ["y", "x + 1"]], ["latex", {"at": 3}], ["evalf", a, 30]], 5)]

    def several(self):
        a = lambda: self.r.randint(-6, 9) or 1
        eqs = [f"{a()}*x + {a()}*y - {a()}", self.p(f"{a()}*x + {a()}*y - {a()}", "x**2 + y**2 - 25", "x*y - 6", "y - x**2", f"Eq(y, {a()}*x)")]
        return [["solve_system", eqs, ["x", "y"]], ["solve_system", eqs[:1], ["x", "y"]], ["solve", eqs[1], "y"], ["latex", {"at": 2}],
                ["dsolve", self.p(f"Eq(f(x).diff(x), {a()}*f(x))", f"f(x).diff(x, 2) + {a()}*f(x).diff(x) + {a()}*f(x)", "Eq(f(x).diff(x), x/f(x))", "Eq(f(x).diff(x), x + f(x))"), "f(x)"], ["latex", {"at": 4}]]

    def matrices(self):
        n = self.p(2, 2, 3)
        e = lambda: self.p(*range(-5, 8), *range(-5, 8), "1/2", "x", "sqrt(2)")
        m = lambda c: ["matrix", [[e() for _ in range(c)] for _ in range(n)]]
        a, b, v = {"at": 0}, {"at": 1}, {"at": 2}
        return [m(n), m(self.p(n, n, n, 2)), m(1), ["det", a], ["inverse", a], ["latex", a], ["matmul", a, b], ["matadd", a, b], ["matpow", a, self.p(0, 2, 3, -1)], ["rref", b], ["rank", b], ["trace", b], ["matsolve", a, v], ["transpose", b], ["eigenvalues", a], ["latex", {"at": 4}]]

    def quantities(self):
        u = lambda: ["unit", self.p("meter", "km", "second", "hour", "kilogram", "gram", "newton", "joule", "liter", "foot", "mile", "degree", "minute", "watt", "volt", "nothing_like_this")]
        return [u(), u(), u(), ["mul", {"at": 0}, self.k()], ["div", {"at": 3}, {"at": 1}], ["convert_to", {"at": 4}, [{"at": 2}, {"at": 1}]], ["convert_to", {"at": 3}, [{"at": 2}]], ["latex", {"at": 5}], ["simplify", {"at": 4}], ["text", {"at": 5}]]

    # what the app uses when it makes its questions

    def coordinate(self):
        return self.p(*[self.r.randint(-6, 9)] * 6, "1/2", "-7/3", "sqrt(2)", "5/2", *["a"] * self.chance(.08))

    def figures(self):
        at = lambda i: {"at": i}
        steps = [["point", self.coordinate(), self.coordinate()] for _ in range(5)]
        a, b, c, d, e = map(at, range(5))
        steps += [["triangle", a, b, c], ["circle", d, self.p(1, 2, 3, 5, "sqrt(5)", "3/2")], [self.p("line", "line", "segment", "ray"), a, b], [self.p("line", "segment", "ray"), c, d], ["polygon", [a, b, c, d]], ["polygon", self.p([b, c, d, a], [d, c, b, a], [a, c, b, d], [a, b, c, d, e])]]
        t, o, k, m, q, q2 = map(at, range(5, 11))
        asked = [[f, t] for f in "area perimeter centroid circumcenter incenter orthocenter medians altitudes bisectors".split()]
        asked += [["distance", a, b], ["distance", c, k], ["distance", k, c], ["angle", a, b, c], ["angle", c, a, d], ["segment", a, b], ["midpoint", self.p(k, m)], ["length", self.p(k, m)], ["slope", k], ["slope", m], ["equation", self.p(k, m, o)]]
        asked += [["intersection", *self.r.sample([t, o, k, m, q, a, e], 2)] for _ in range(4)]
        asked += [["tangent_lines", o, self.p(a, b, e)], ["is_parallel", k, m], ["is_perpendicular", k, m], ["is_similar", t, self.p(q, t, o)], ["same", q, q2], ["same", k, m], ["area", q], ["perimeter", q], ["centroid", q], ["area", o], ["latex", self.p(a, k, o, t)]]
        f = lambda: self.p(t, t, a, k, m, q, o)
        moved = [["reflect", f(), self.p(k, m)], ["rotate", f(), self.p("pi/2", "pi", "pi/3", "-pi/4", "pi/6"), a], ["translate", f(), self.coordinate(), self.coordinate()], ["scale", f(), self.p(2, 3, "1/2", -1), self.p(2, 2, 3), self.p(a, b)]]
        steps += self.r.sample(asked, 9)
        for s in self.r.sample(moved, 2):
            steps += [s, [self.p("area", "perimeter", "slope", "centroid", "length", "text"), at(len(steps))]]
        n = len(steps)
        steps.append(["is_similar", t, at(n - 2)])
        for i in self.r.sample(range(11, n), 3):
            steps.append([self.p("simplify", "to_f64", "latex", "evalf"), at(i)])
            if steps[-1][0] == "evalf":
                steps[-1].append(8)
        return steps

    def matrix_keys(self):
        n = self.p(2, 2, 2, 3)
        few = self.p([0, 1, 2, 3, -1, -2, 4, 5], [0, 1, 2, 3, -1, -2, 4, 5], [0, 1, 2, "1/2", "1/4", "3/4"], ["0.5", "0.25", "0.1", "0.9", "1.0", "0.75"], [1, 2, "k", "sqrt(2)", 0])
        m = lambda c: ["matrix", [[self.p(*few) for _ in range(c)] for _ in range(n)]]
        a, b, v, w = ({"at": i} for i in range(4))
        asked = [["det", a], ["inverse", a], ["matmul", a, b], ["matmul", b, a], ["transpose", a], ["matmul", a, v], ["eigenvalues", a], ["eigenvectors", a], ["eigenvectors", b], ["nsimplify_all", a], ["nullspace", a], ["dot", v, w], ["norm", v], ["rref", a], ["rank", a], ["trace", a], ["matsolve", a, v], ["simplify_all", b], ["latex", a]]
        k = self.p(2, 3, 5, 8, 12, 20)
        return [m(n), m(n), m(1), m(1), *self.r.sample(asked, 10), ["matpow", a, k], ["matmul", {"at": 14}, v], ["latex", {"at": 15}], ["nsimplify_all", {"at": 15}]]

    def measures(self):
        groups = [["m", "km", "cm", "mm", "mile", "foot", "inch", "yard"], ["s", "minute", "hour", "day", "ms"], ["kg", "g", "pound", "mg"], ["newton", "joule", "watt", "pascal", "volt", "ohm", "coulomb", "ampere", "hertz"], ["liter", "ml", "degree", "radian", "kelvin", "mole"]]
        x, t, y = self.p(*groups), self.p(*groups), self.p(*groups)
        a, b, c, d = ({"at": i} for i in range(4))
        n = self.p(*range(1, 13), "0.5", "2.54", "1/3", 60, 100, 3600, "9.8", "x")
        steps = [["unit", self.p(*x)], ["unit", self.p(*t)], ["unit", self.p(*x)], ["unit", self.p(*y)], ["mul", n, a], [self.p("div", "div", "mul"), {"at": 4}, b], ["div", c, b]]
        q, s, u = ({"at": i} for i in (4, 5, 6))
        return [*steps, ["amount", q, c], ["amount", q, b], ["amount", s, u], ["convert_to", s, [c, b]], ["convert_to", s, u], ["convert_to", s, [d]], ["convert_to", s, [d, c, b]], ["convert_to", q, [c]], ["add", q, self.p(c, q, d)], ["simplify", {"at": 15}], ["convert_to", {"at": 15}, [c]], ["latex", {"at": self.p(4, 5, 10, 11)}], ["text", {"at": 11}], ["evalf", {"at": 10}, 6]]

    def chances(self):
        x, y = {"at": 0}, {"at": 1}
        r = self.r
        p = self.p("1/2", "1/3", "1/4", "3/5", "0.3", "2/3", "9/10")

        def finite(name):
            n = self.p(2, 3, 4, 5)
            w = [r.randint(1, 6) for _ in range(n)]
            low = r.choice(["0", "0.05"]) if self.chance(.04) else None
            return ["finite_variable", name, r.sample(range(-3, 11), n), [low if low and not i else f"{v}/{sum(w)}" for i, v in enumerate(w)]]
        few = lambda name: self.p(["die", name, self.p(4, 6, 6, 8)], ["binomial_variable", name, self.p(2, 3, 4, 5, 8), p], finite(name), finite(name), ["hypergeometric", name, 10, r.randint(1, 6), r.randint(1, 4)])
        many = lambda name: self.p(["geometric", name, p], ["poisson", name, self.p(1, 2, 3, "5/2")], ["normal", name, self.p(0, 1, 70, 100), self.p(1, 2, 3, 15)], ["uniform", name, 0, self.p(1, 2, 5)], ["exponential", name, self.p(1, 2, "1/3")])
        test = lambda i: [self.p("gt", "lt", "ge", "le", "eq", "ne"), i, r.randint(0, 5)]
        if self.chance(.3):
            steps = [many("X"), test(x), test(x), ["probability", y], ["to_f64", {"at": 3}], ["expectation", x], ["variance", x], ["standard_deviation", x], ["probability_given", y, {"at": 2}]]
            return [*steps, ["simplify", {"at": 3}], ["evalf", {"at": 3}, 6], ["latex", {"at": 3}]]
        steps = [few("X"), few("Y"), ["add", x, y], ["mul", x, self.p(2, 3, y)], test(x), test(self.p(x, y, {"at": 2})), test({"at": self.p(2, 3)}), ["and", {"at": 4}, {"at": 5}]]
        c = [{"at": i} for i in range(4, 8)]
        asked = [["probability", i] for i in c] + [["probability_given", c[2], c[0]], ["probability_given", c[0], c[1]], ["expectation", x], ["expectation", {"at": 2}], ["expectation", {"at": 3}], ["expectation_given", x, c[0]], ["variance", x], ["variance", {"at": 3}], ["standard_deviation", x], ["covariance", x, y], ["covariance", x, {"at": 2}], ["distribution", x], ["distribution", {"at": 2}]]
        return steps + r.sample(asked, 9)

    def sequences(self):
        n = lambda: self.p(*range(-5, 8), "1/2", "sqrt(2)", "pi/3", "oo", "-oo")
        k = lambda: self.r.randint(-5, 6) or 2
        a, b, c = ({"at": i} for i in range(3))
        f = self.p(f"1/(x - {k()})", f"(x + {k()})/(x**2 - {abs(k())})", f"sqrt(x + {k()})", f"log(x - {k()})", "tan(x)", f"exp(1/(x + {k()}))", f"1/(x**2 + {k()}*x + {k()})", "1/sin(x)")
        e = self.p((f"y(n + 1) - {k()}*y(n)", 1), (f"y(n + 1) - y(n) - {k()}", 1), (f"y(n + 1) - {k()}*y(n) - {k()}", 1), (f"y(n + 2) - {k()}*y(n + 1) - {k()}*y(n)", 2), (f"y(n + 1) - 2*y(n) - {k()}*n", 1), ("y(n + 2) - y(n + 1) - y(n)", 2))
        term = self.p("x**2", "x*(x + 1)", "1/(x*(x + 1))", "2**x", "(1/3)**x", "(2/3)**x*5", "1/x**2", "(-1)**x/x", "x/2**x", "3*x - 1", "1/factorial(x)")
        steps = [["interval", n(), n()], ["interval", n(), n()], ["finite_set", [n() for _ in range(self.p(1, 2, 4))]], ["set_union", a, b], ["set_intersection", a, b], ["complement", a, self.p(b, c)], ["set_union", {"at": 5}, c], ["contains", {"at": 3}, n()], ["set_intersection", {"at": 6}, "Integers"], ["latex", {"at": 6}]]
        return [*steps, ["singularities", f, "x"], ["continuous_domain", f, "x"], ["latex", {"at": 11}], ["rsolve", e[0], "y(n)", [f"y({i})" for i in range(e[1])], [k() for _ in range(e[1])]], ["simplify", {"at": 13}], ["subs", {"at": 13}, "n", 5],
                ["rsolve", e[0], "y(n)", [], []], ["summation", term, "x", self.p(1, 1, 2), self.p("n", 10, "oo", "oo")], ["simplify", {"at": 17}], ["limit", term, "x", "oo"], ["binomial", self.r.randint(-2, 15), self.r.randint(-1, 9)], ["binomial", "n", self.p(1, 2, 3)], ["atan2", n(), n()], ["evalf", {"at": 22}, 8], ["nroots", f"x**{self.p(3, 4, 5)} + {k()}*x + {k()}", 8]]

    def noisy(self, text):
        for _ in range(self.p(1, 1, 2, 3, 6)):
            i, j = sorted(self.r.randrange(len(text) + 1) for _ in range(2))
            new = self.p(self.p(*SIGNS), self.p(*SIGNS), self.p(*BITS), "")
            text = text[:i] + new + text[self.p(i, i, i + 1, j):]
        return text

    def noise(self):
        text = self.noisy(self.p(self.shape()[0], self.quadratic()[0], self.number()[0], " ".join(self.p(*BITS) for _ in range(self.p(1, 2, 4, 8))), "".join(self.p(*SIGNS) for _ in range(self.p(1, 3, 8, 20)))))
        o = self.options() | {"only": SCHOOL}
        return [["read", text, o], ["equivalent", {"at": 0}, self.p("x", "x**2 + 1", "1/2")], *self.looks(0), ["solve", {"at": 0}, "x"]]

    def noise_latex(self):
        text = self.noisy(self.p(self.shape()[1], self.quadratic()[1], self.number()[1], " ".join(self.p(*BITS) for _ in range(self.p(1, 2, 4, 8))), self.shape()[0]))
        return [["read_latex", text, {"lark": self.chance(.5), "exact": self.chance(.3), "only": self.p(None, SCHOOL)}], ["equivalent", {"at": 0}, "x"], *self.looks(0), ["solve", {"at": 0}, "x"]]


KINDS = ["marking", "marking", "equations", "calculus", "forms", "several", "matrices", "quantities", "noise", "noise", "noise_latex", "figures", "figures", "matrix_keys", "measures", "chances", "sequences"]


def question(seed, kinds):
    q = Questions(seed)
    kind = q.p(*kinds)
    return kind, getattr(q, kind)()


def ask(sessions):
    """The answers of the crate; the text "crash" if its program ended."""
    out = []
    while len(out) < len(sessions):
        r = subprocess.run([API, str(LIMIT)], input="".join(json.dumps(s) + "\n" for s in sessions[len(out):]), stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        out += [json.loads(line) for line in r.stdout.splitlines()]
        if len(out) < len(sessions):
            out.append("crash")
    return out


def for_sympy(steps, got):
    """The steps that SymPy is asked: none after a text that would run as
    Python code or takes too long here."""
    out = []
    for step, (g, _) in zip(steps, got):
        if step[0] == "read" and ("not_allowed" in g or "time" in g):
            return out
        if "time" in g:
            return out
        if step[0] in ("read", "read_latex") and step[2].get("only") is not None and not step[2].get("lark"):
            step = [*step, g]
        out.append(step)
    return out


def difference(want, got):
    """What differs in one step, or `None`."""
    if "bug" in got or "not_ported" in got:
        return "bug" if "bug" in got else "not ported"
    if want is None or "time" in got or "not_allowed" in got or got.get("other_kind", "").startswith("no expression: {"):
        return None
    tree = got.get("unreadable", "")
    if tree.startswith("Tree("):
        got = {"e": tree} if want.get("e", "").startswith("Tree(") else {"other_kind": tree}
    if "raised" in want:
        if "Tree(" in got.get("other_kind", ""):
            # (`nsimplify` of an ambiguous text: here it does not come to that)
            return None if want["raised"] == "SympifyError" else "error"
        kind = got.get("raised") or got.get("unreadable", "").split(":")[0]
        return None if kind == want["raised"] else "error"
    if "other_kind" in got:
        return None if re.match(r"[A-Z]\w*\('?|\{'l|\[", str(want)) or "e" in want else "kind"
    if set(want) == set(got) == {"j"} and isinstance(want["j"], float):
        return None if repr(float(got["j"])) == repr(want["j"]) else "number"
    plain = lambda v: re.sub(r"dummy_index=\d+", "", json.dumps(v, ensure_ascii=False))
    return None if plain(want) == plain(got) else "answer"


def main():
    if sys.argv[1] == "--again":
        with multiprocessing.Pool(JOBS, maxtasksperchild=50) as pool:
            json.dump(pool.map(run, json.load(sys.stdin), chunksize=1), sys.stdout)
        return
    seed, count, kinds = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3:] or KINDS
    made = [question(s, kinds) for s in range(seed, seed + count)]
    with multiprocessing.pool.ThreadPool(JOBS) as pool:
        parts = pool.map(ask, [[steps for _, steps in made[i::JOBS]] for i in range(JOBS)])
    got = [None] * count
    for i, part in enumerate(parts):
        got[i::JOBS] = part
    asked = [[] if g == "crash" else for_sympy(steps, g) for (_, steps), g in zip(made, got)]
    with multiprocessing.Pool(JOBS, maxtasksperchild=100) as pool:
        want = pool.map(run, asked, chunksize=5)
    counts, found, slow = collections.Counter(), [], []
    for (kind, steps), g, w in zip(made, got, want):
        if g == "crash":
            print(f"## [{kind}] the program ended: {json.dumps(steps, ensure_ascii=False)[:600]}")
            counts["crashes"] += 1
            continue
        for i, (a, ms) in enumerate(g):
            counts["steps"] += 1
            counts["time limit"] += "time" in a
            counts["not allowed"] += "not_allowed" in a
            if ms > LIMIT + 300:
                slow.append((ms, kind, steps[i], steps[0]))
            if d := difference(w[i] if i < len(w) else None, a):
                found.append((kind, steps, i, d, w[i] if i < len(w) else None, a, g))
                break
            counts["compared"] += i < len(w) and w[i] is not None
    # SymPy's answers with other hash seeds count too
    sessions = [for_sympy(f[1][:f[2] + 1], f[6]) for f in found if f[4] is not None]
    others = {}
    for h in "123456" if sessions else "":
        r = subprocess.run([sys.executable, "-W", "ignore", __file__, "--again"], env=dict(os.environ, PYTHONHASHSEED=h), input=json.dumps(sessions), stdout=subprocess.PIPE, text=True, check=True)
        for s, w in zip(sessions, json.loads(r.stdout)):
            others.setdefault(json.dumps(s), []).append(w[-1])
    for kind, steps, i, d, w, a, g in found:
        if d not in ("bug", "not ported") and any(o is not None and not difference(o, a) for o in others.get(json.dumps(for_sympy(steps[:i + 1], g)), [])):
            counts["change with the hash seed"] += 1
            continue
        counts["differ" if d not in ("bug", "not ported") else d] += 1
        print(f"## [{kind}] {d}: {json.dumps(steps[i], ensure_ascii=False)}   after {json.dumps(steps[:min(i, 3)], ensure_ascii=False)[:500]}\n  sympy {str(w)[:400]}\n  rust  {str(a)[:400]}")
    for ms, kind, step, first in sorted(slow, key=lambda s: -s[0])[:20]:
        print(f"-- [{kind}] {ms:.0f} ms: {json.dumps(step, ensure_ascii=False)[:200]} after {json.dumps(first, ensure_ascii=False)[:200]}")
    print(count, "sessions:", ", ".join(f"{n} {k}" for k, n in counts.items()))


if __name__ == "__main__":
    main()
