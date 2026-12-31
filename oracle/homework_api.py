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
    names = {n: sympy.Symbol(n) for n in o.get("only") or []}
    evaluate = not o.get("as_written")
    if not o.get("implicit"):
        return sympy.sympify(text, locals=names, rational=bool(o.get("exact")), evaluate=evaluate)
    steps = [*standard_transformations, implicit_multiplication_application]
    steps += [rationalize] * bool(o.get("exact")) + [convert_xor]
    return parse_expr(text.replace("\n", ""), local_dict=names, transformations=tuple(steps), evaluate=evaluate)


def read_latex(text, o):
    # (`Parser::only` is strict)
    e = parse_latex(text, backend="lark") if o.get("lark") else parse_latex(text, strict=o.get("only") is not None)
    if o.get("exact"):
        e = sympy.nsimplify(e, rational=True)
    # (`Parser::only` takes \\pi for the number, not for a variable)
    pi = {sympy.Symbol("pi"): sympy.pi} if o.get("only") is not None and isinstance(e, sympy.Basic) else {}
    return e.xreplace(pi) if pi else e


def solve_system(eqs, v):
    return Json([[[sympy.srepr(a), sympy.srepr(b)] for a, b in s.items()] for s in sympy.solve(eqs, v, dict=True)])


def unit(name):
    if not hasattr(units, name):
        raise ImportError
    return getattr(units, name)


class Json:
    def __init__(self, value):
        self.value = value


SETS = {"reals": sympy.S.Reals, "integers": sympy.S.Integers, "complexes": sympy.S.Complexes}
SAME = "simplify expand factor cancel together apart trigsimp powsimp radsimp nsimplify expand_trig expand_log logcombine numer denom sin sqrt log root collect gcd lcm diff integrate limit series nsolve real_roots".split()
FUNCTIONS = {name: getattr(sympy, name) for name in SAME} | {
    "read": read, "read_latex": read_latex, "solve_system": solve_system,
    "add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b, "div": lambda a, b: a / b,
    "subs": lambda e, a, b: e.subs(a, b), "subs_all": lambda e, a, b: e.subs(list(zip(a, b))),
    "equivalent": lambda a, b: Json(sympy.simplify(a - b) == 0), "equals": lambda a, b: Json(None if (r := a.equals(b)) is None else bool(r)),
    "diff_n": sympy.diff, "integrate_between": lambda e, x, a, b: sympy.integrate(e, (x, a, b)), "summation": lambda e, x, a, b: sympy.summation(e, (x, a, b)),
    "limit_from": lambda e, x, a, side: sympy.limit(e, x, a, side), "evalf": sympy.N, "to_f64": lambda e: Json(float(e)),
    "text": lambda e: Json(str(e)), "latex": lambda e: Json(sympy.latex(e)), "pretty": lambda e: Json(sympy.pretty(e, use_unicode=True)),
    "eq": sympy.Eq, "ne": sympy.Ne, "lt": sympy.Lt, "le": sympy.Le, "gt": sympy.Gt, "ge": sympy.Ge,
    "solve": sympy.solve, "solveset": lambda e, x, d: sympy.solveset(e, x, d), "nroots": lambda e, n: sympy.nroots(e, n=n),
    "dsolve": lambda e, f: r if isinstance(r := sympy.dsolve(e, f), list) else [r],
    "interval": sympy.Interval, "contains": lambda s, x: sympy.sympify(s.contains(x)), "continuous_domain": lambda f, x: sympy.calculus.util.continuous_domain(f, x, sympy.S.Reals),
    "unit": unit, "convert_to": units.convert_to,
    "matrix": lambda m: m, "det": lambda m: m.det(), "trace": lambda m: m.trace(), "rank": lambda m: Json(m.rank()), "inverse": lambda m: m.inv(), "transpose": lambda m: m.T,
    "rref": lambda m: m.rref()[0], "matmul": lambda a, b: a * b, "matadd": lambda a, b: a + b, "matpow": lambda m, n: m**n, "matsolve": lambda a, b: a.LUsolve(b),
    "eigenvalues": lambda m: Json([[sympy.srepr(e), n] for e, n in m.eigenvals().items()]),
}
# arguments that stay texts or numbers of Python
PLAIN = {"read": (0, 1), "read_latex": (0, 1), "diff_n": (2,), "series": (3,), "evalf": (1,), "nroots": (1,), "limit_from": (3,), "unit": (0,), "matpow": (1,)}
MATRICES = {"matrix": 1, "det": 1, "trace": 1, "rank": 1, "inverse": 1, "transpose": 1, "rref": 1, "matmul": 2, "matadd": 2, "matpow": 1, "matsolve": 2, "eigenvalues": 1}


def shown(r):
    if isinstance(r, Json):
        return {"j": json.loads(json.dumps(r.value))}
    if isinstance(r, sympy.MatrixBase):
        return {"m": [[sympy.srepr(r[i, j]) for j in range(r.cols)] for i in range(r.rows)]}
    if isinstance(r, list | tuple):
        return {"l": [sympy.srepr(x) for x in r]}
    # (`parse_expr("1==2")` is Python's False)
    return {"e": sympy.srepr(sympy.sympify(r) if isinstance(r, bool) else r)}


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
        return {"implicit": self.chance(.8), "exact": self.chance(.4), "as_written": self.chance(.08), "only": SCHOOL if self.chance(.9) else None}

    def reading(self, pair, typed=False):
        """The step that reads a formula."""
        text, latex = pair
        if typed:
            text, latex = self.typo(text), self.typo(latex)
        o = self.options()
        if self.chance(.35):
            return ["read_latex", latex, {"lark": self.chance(.6), "exact": o["exact"], "only": o["only"]}]
        if not typed:
            o["implicit"] = True
        return ["read", text, o]

    def looks(self, at):
        me = {"at": at}
        return self.r.sample([["latex", me], ["text", me], ["pretty", me], ["to_f64", me], ["evalf", me, 5], ["simplify", me], ["nsimplify", me], ["factor", me], ["expand", me], ["numer", me], ["denom", me], ["together", me], ["cancel", me], ["subs", me, "x", 2], ["diff", me, "x"]], 3)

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


KINDS = ["marking", "marking", "equations", "calculus", "forms", "several", "matrices", "quantities", "noise", "noise", "noise_latex"]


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
                found.append((kind, steps, i, d, w[i] if i < len(w) else None, a))
                break
            counts["compared"] += i < len(w) and w[i] is not None
    # SymPy's answers with other hash seeds count too
    sessions = [f[1][:f[2] + 1] for f in found if f[4] is not None]
    others = {}
    for h in "123456" if sessions else "":
        r = subprocess.run([sys.executable, "-W", "ignore", __file__, "--again"], env=dict(os.environ, PYTHONHASHSEED=h), input=json.dumps(sessions), stdout=subprocess.PIPE, text=True, check=True)
        for s, w in zip(sessions, json.loads(r.stdout)):
            others.setdefault(json.dumps(s), []).append(w[-1])
    for kind, steps, i, d, w, a in found:
        if d not in ("bug", "not ported") and any(o is not None and not difference(o, a) for o in others.get(json.dumps(steps[:i + 1]), [])):
            counts["change with the hash seed"] += 1
            continue
        counts["differ" if d not in ("bug", "not ported") else d] += 1
        print(f"## [{kind}] {d}: {json.dumps(steps[i], ensure_ascii=False)}   after {json.dumps(steps[:min(i, 3)], ensure_ascii=False)[:500]}\n  sympy {str(w)[:400]}\n  rust  {str(a)[:400]}")
    for ms, kind, step, first in sorted(slow, key=lambda s: -s[0])[:20]:
        print(f"-- [{kind}] {ms} ms: {json.dumps(step, ensure_ascii=False)[:200]} after {json.dumps(first, ensure_ascii=False)[:200]}")
    print(count, "sessions:", ", ".join(f"{n} {k}" for k, n in counts.items()))


if __name__ == "__main__":
    main()
