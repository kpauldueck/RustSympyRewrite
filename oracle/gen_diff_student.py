"""Differential vectors for ordinary input: what a homework app would ask.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_student.py

Writes oracle/diff/core_student.json, replayed by
crates/rsympy-core/tests/diff_student.rs. Each vector is one line of code, such
as `simplify((x**2 - 9)/(x - 3))`, that both sides read with `sympify`; its op
is the function called (or `question`, for all others). The answer is recorded with its `str` and
`latex`, which is what an app shows. The expressions are made from high-school and
early-college patterns with a seeded RNG, because SymPy's own tests are mostly
about unusual input.
"""

import random
import warnings

from sympy import latex, sympify

from exprenc import vector, write

# how many vectors each function gets
COUNTS = {
    "simplify": 260, "trigsimp": 90, "limit": 220, "series": 140,
    "collect": 50, "cancel": 50, "factor": 50, "together": 35, "apart": 50,
    "radsimp": 60, "powsimp": 50, "logcombine": 20, "expand_log": 20,
    "periodicity": 50, "fourier_series": 15, "fps": 30, "question": 310,
}


# random nested problems that once went wrong
FOUND = [
    "limit((3*x/2)**a + (a + x)*x, x, 0, dir='+-')",
    "limit((Ei(x) + sin(x))*digamma(E*x), x, -oo)",
    "limit(Ei(2*a*csc(x)), x, -oo, dir='+-')",
    "limit(besselj(1, sec(x)), x, oo)",
    "limit(1/(sqrt(csc(x))*erf(x**x)), x, 0)",
    "limit(atan(1/(x*sin(x))), x, oo)",
    "limit(2*x*(x + 1)/besselj(1, x), x, Symbol('a', integer=True), dir='+-')"
    .replace("x", "Symbol('x', negative=True)"),
]

# these give an object that is a series; its first terms are asked for
SERIES = ("fourier_series", "fps")


class Student:
    """Makes the code. `v` is the variable of the exercise."""

    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.v = "x"

    # -- small parts

    def pick(self, *options):
        return self.rng.choice(options)

    def n(self, lo=2, hi=9):
        return self.rng.randint(lo, hi)

    def signed(self, hi=9):
        return self.rng.choice([-1, 1]) * self.n(1, hi)

    def number(self):
        """A coefficient as it is written: mostly small and whole."""
        return self.pick(*[str(self.n())] * 5, f"{self.n(1, 5)}/{self.n(2, 6)}",
                         f"sqrt({self.pick(2, 3, 5)})", "pi", "0.5")

    def term(self, k, power):
        v = self.v
        x = {0: "", 1: v}.get(power, f"{v}**{power}")
        return f"{k}*{x}" if x else str(k)

    def linear(self):
        return f"({self.term(self.pick(1, 1, 2, 3, -1), 1)} + {self.signed()})"

    def poly(self, degree):
        terms = [self.term(self.signed(5), d) for d in range(degree, 0, -1)
                 if d == degree or self.rng.random() < 0.7]
        return "(" + " + ".join(terms + [str(self.signed())]) + ")"

    def factored(self, roots):
        return "*".join(f"({self.v} - ({r}))" for r in roots)

    def expanded(self, roots):
        return f"expand({self.factored(roots)})"

    def rational(self):
        """A quotient of polynomials that often has a common factor."""
        r = [self.signed(5) for _ in range(4)]
        return self.pick(
            f"{self.expanded(r[:2])}/{self.factored(r[1:2])}",
            f"{self.expanded(r[:2])}/{self.expanded(r[1:3])}",
            f"{self.expanded(r[:3])}/{self.expanded(r[2:])}",
            f"{self.poly(2)}/{self.linear()}",
            f"{self.poly(1)}/{self.poly(2)}",
            f"({self.v}**{self.n(2, 4)} - 1)/({self.v} - 1)",
            f"({self.v}**3 {self.pick('+', '-')} {self.n(1, 3)}**3)/"
            f"({self.v} {self.pick('+', '-')} {self.n(1, 3)})")

    def sum_of_fractions(self):
        a, b = self.linear(), self.linear()
        return self.pick(
            f"{self.n()}/{a} + {self.n()}/{b}",
            f"{self.v}/{a} - {self.n()}/{b}",
            f"1/{self.v} + 1/{a} - 1/{b}",
            f"(1/{self.v} - 1/{self.n()})/({self.v} - {self.n()})",
            f"1/(1 + 1/{self.v})", f"(1/{a} + 1/{b})/(1/{a} - 1/{b})",
            f"{self.v}/(x + y) + y/(x + y)", f"a/b + b/a + {self.n()}")

    def powers(self):
        v, m, n = self.v, self.n(), self.n()
        return self.pick(
            f"{v}**{m}*{v}**{n}/{v}**{self.n()}", f"({m}*{v}**2*y**3)**{n % 3 + 2}",
            f"({v}**{m}*y**-{n})/({v}**-{self.n()}*y**{self.n()})",
            f"(8*{v}**3)**(1/3)", f"sqrt({v}**{2 * (n % 4) + 2})",
            f"sqrt({m * m * n}*{v}**3)", f"{v}**(1/2)*{v}**(1/3)",
            f"({v}**a)**b*{v}**a", f"{m}**{v}*{m}**(2*{v})", f"2**{v}*3**{v}",
            f"exp({v})*exp({m}*{v})/exp({n})", f"(a*b)**{m}/(a**{n}*b)",
            f"exp({m}*log({v}))", f"exp({v})**{m}*exp(-{v})", f"4**{v}/2**{v}")

    def roots(self):
        v, m, n = self.v, self.n(), self.n(2, 15)
        return self.pick(
            f"sqrt({n * self.pick(4, 9, 16)}) + {m}*sqrt({n})",
            f"1/(sqrt({n}) + {m})", f"1/(sqrt({n}) - sqrt({m}))",
            f"(sqrt({v}) - {m})/({v} - {m * m})", f"1/sqrt({v}) + sqrt({v})",
            f"({m} + sqrt({n}))/({self.n()} - sqrt({n}))",
            f"({v} - {n})/(sqrt({v}) + sqrt({n}))", f"{m}/sqrt({n})",
            f"1/(sqrt({v} + {m}) - sqrt({v}))", f"sqrt({n})*sqrt({m * n})",
            f"(sqrt({v} + {m}) - sqrt({m}))/{v}", f"{m}/(2 + 3**(1/3))",
            f"sqrt({m + n} + 2*sqrt({m * n}))", f"1/(a + b*sqrt({n}))",
            f"1/(sqrt(a) + sqrt(b))", f"({m} + {n}*I)/({self.n()} - I)",
            f"sqrt({v}**2 + 2*{v} + 1)", f"1/(1 + sqrt(2) + sqrt({n}))")

    def trig(self):
        v, m = self.pick(self.v, self.v, f"(2*{self.v})", "theta"), self.n(2, 5)
        s, c, t = f"sin({v})", f"cos({v})", f"tan({v})"
        return self.pick(
            f"{s}**2 + {c}**2", f"1 - {s}**2", f"{m} - {m}*{c}**2",
            f"{s}/{c}", f"{t}*{c}", f"{s}*cot({v})", f"sec({v})**2 - 1",
            f"1 + {t}**2", f"{s}**4 - {c}**4", f"({s} + {c})**2",
            f"2*{s}*{c}", f"{c}**2 - {s}**2", f"(1 - {c})*(1 + {c})",
            f"{s}/(1 + {c}) + (1 + {c})/{s}", f"1/(1 - {s}) + 1/(1 + {s})",
            f"(1 - {c}**2)/{s}", f"{t} + cot({v})", f"csc({v}) - cot({v})*{c}",
            f"sin({v} + y)*{c} - cos({v} + y)*{s}", f"sin({v} + pi/{m})",
            f"sin({m}*{v})/{s}", f"cos(2*{v}) + 2*{s}**2", f"{s}**3 + {s}*{c}**2",
            f"(1 - {t}**2)/(1 + {t}**2)", f"sin(2*{v})/(1 + cos(2*{v}))",
            f"sqrt(1 - {s}**2)", f"{t}**2*{c}**2 + {c}**2", f"sec({v})*{c}",
            f"{m}*{s}**2 + {self.n()}*{c}**2", f"sin({v})*cos(y) + cos({v})*sin(y)",
            f"({s}**2 - 1)/({s} - 1)", f"sin({v})**{m}/cos({v})**{m}",
            f"cosh({v})**2 - sinh({v})**2", f"(exp({v}) + exp(-{v}))/2",
            f"cos({v})**4 - 2*{c}**2 + 1", f"sin(pi - {v}) + cos(pi/2 - {v})")

    def logs(self):
        v, m, n = self.v, self.n(), self.n()
        return self.pick(
            f"log({v}**{m})", f"log({v}) + log({v} + {n})", f"log({m}*{v}) - log({v})",
            f"{m}*log({v}) - {n}*log(y)", f"log(exp({m}*{v}))", f"log({m * n}/{m})",
            f"log({v}**2*y)", f"log(8)/log(2)", f"log({m}) + log({n})",
            f"exp(log({v}) + {m})", f"log(sqrt({v}))", f"log({v}/y)",
            f"log({v}**2 - 1) - log({v} - 1)", f"exp({v}*log({m}))",
            f"log(1/{v}) + log({v})", f"log({m}**{v})")

    def function(self):
        """Something to differentiate."""
        v = self.v
        inner = self.pick(v, v, f"{self.n()}*{v}", f"{v}**2", self.linear())
        f = self.pick("sin", "cos", "exp", "log", "sqrt", "tan", "atan")
        g = self.pick("sin", "cos", "exp", "log")
        return self.pick(
            f"{f}({inner})", f"{v}**{self.n(1, 4)}*{f}({v})", f"{f}({v})*{g}({v})",
            f"{f}({v})/{v}", f"{v}/{self.poly(2)}", f"{g}({v})**{self.n(2, 4)}",
            f"{self.linear()}**{self.n(2, 5)}*{self.linear()}**2",
            f"{f}({v})/(1 + {g}({v}))", f"{self.poly(1)}/sqrt({v}**2 + {self.n()})")

    def derivative(self):
        return f"diff({self.function()}, {self.v}{self.pick('', '', ', 2')})"

    def quadratic(self):
        """A root of a quadratic equation, or a difference quotient."""
        v, a, b, c = self.v, self.n(1, 4), self.signed(), self.signed()
        return self.pick(
            f"({-b} + sqrt({b * b - 4 * a * c}))/{2 * a}",
            "(-b + sqrt(b**2 - 4*a*c))/(2*a) * (-b - sqrt(b**2 - 4*a*c))/(2*a)",
            f"((({v} + h)**{self.n(2, 4)}) - {v}**{self.n(2, 4)})/h",
            f"(1/({v} + h) - 1/{v})/h", f"(sqrt({v} + h) - sqrt({v}))/h",
            f"{self.linear()}**2 - {self.linear()}**2",
            f"{self.poly(2)} - {self.poly(2)}", f"{self.poly(2)}*{self.linear()}",
            f"Abs({v})**2 + Abs(-{v})", f"factorial(n + {a})/factorial(n)",
            f"binomial(n, {a % 3 + 1})", f"{self.number()}*{v} + {self.number()}*{v}",
            f"{self.number()} + {self.number()}/{self.n()}",
            f"(a**2 - b**2)/(a - b) + {self.n()}*b", f"(a + b)**2 - (a - b)**2")

    # -- one method for each function

    def simplify(self):
        kinds = [self.rational, self.sum_of_fractions, self.powers, self.roots,
                 self.trig, self.trig, self.logs, self.derivative,
                 self.quadratic]
        e = self.rng.choice(kinds)()
        if self.rng.random() < 0.15:
            e = f"({e}) {self.pick('+', '-', '*')} ({self.rng.choice(kinds)()})"
        return e

    def trigsimp(self):
        e = self.trig()
        if self.rng.random() < 0.3:
            e = f"{self.pick('', '2*', 'y*')}({e}) {self.pick('+', '-', '*')} ({self.trig()})"
        return e

    def limit(self):
        v, m, n = self.v, self.n(), self.n()
        a = self.pick(0, 1, 2, 3, -1, -2)
        at = "oo", "oo", "oo", "-oo"
        zero = [
            f"sin({m}*{v})/{v}", f"sin({m}*{v})/sin({n}*{v})", f"(1 - cos({v}))/{v}",
            f"(1 - cos({m}*{v}))/{v}**2", f"tan({v})/{v}", f"(exp({m}*{v}) - 1)/{v}",
            f"log(1 + {m}*{v})/{v}", f"(1 + {m}*{v})**(1/{v})", f"{v}*log({v})",
            f"{v}**{v}", f"({v} - sin({v}))/{v}**3", f"(tan({v}) - sin({v}))/{v}**3",
            f"(sqrt({m * m} + {v}) - {m})/{v}", f"{v}*sin(1/{v})", f"1/{v}",
            f"1/{v}**2", f"exp(-1/{v})", f"Abs({v})/{v}", f"({m}**{v} - 1)/{v}",
            f"1/{v} - 1/sin({v})", f"{v}*cot({m}*{v})", f"asin({m}*{v})/{v}",
            f"(exp({v}) - 1 - {v})/{v}**2", f"cos({v})**(1/{v}**2)",
            f"(exp({v}) - exp(-{v}))/sin({v})", f"log({v})", f"atan({v})/{v}",
            f"(1/({m} + {v}) - 1/{m})/{v}", f"sqrt({v})*log({v})", f"sin({v})**{v}"]
        infinite = [
            self.rational(), f"{self.poly(2)}/{self.poly(2)}",
            f"{self.poly(3)}/{self.poly(3)}", f"{self.poly(1)}/{self.poly(2)}",
            f"(1 + {m}/{v})**{v}", f"(1 + 1/{v})**({n}*{v})", f"log({v})/{v}",
            f"{v}**{n}*exp(-{v})", f"exp({v})/{v}**{n}", f"sqrt({v}**2 + {m}*{v}) - {v}",
            f"sin({v})/{v}", f"atan({v})", f"exp(-{v})", f"{v}*sin({m}/{v})",
            f"log({v} + {m}) - log({v})", f"(({v} + {m})/({v} - {n}))**{v}",
            f"sqrt({v}**2 + 1)/{v}", f"{v}**(1/{v})", f"{self.poly(2)}",
            f"sqrt({v} + {m}) - sqrt({v})", f"log({v}**2 + 1)/log({v})",
            f"({m}*exp({v}) + 1)/(exp({v}) - {n})", f"{m}**{v}/{n}**{v}",
            f"(2*{v} - cos({v}))/{v}", f"tanh({v})", f"{v}*(exp(1/{v}) - 1)"]
        where = self.pick("zero", "zero", "infinite", "infinite", "point")
        if where == "zero":
            return f"{self.rng.choice(zero)}, {v}, 0{self.pick('', '', ', + ', ', -')}"
        if where == "infinite":
            return f"{self.rng.choice(infinite)}, {v}, {self.pick(*at)}"
        b = self.signed(4)
        e = self.pick(
            f"{self.expanded([a, b])}/({v} - ({a}))", f"{self.poly(2)}",
            f"{self.expanded([a, b])}/{self.expanded([a, self.signed(4)])}",
            f"({v}**{n} - ({a})**{n})/({v} - ({a}))", f"1/({v} - ({a}))",
            f"(sqrt({v} + {5 - a}) - sqrt(5))/({v} - ({a}))",
            f"Abs({v} - ({a}))/({v} - ({a}))", f"log({v} + {1 - a})/({v} - ({a}))",
            f"sin(pi*{v})/({v} - ({a}))", f"1/({v} - ({a}))**2",
            f"(1/{v} - 1/({a + 7}))/({v} - ({a + 7}))", f"{self.function()}",
            f"cos({v})/({v} - pi/2)", f"tan({v})")
        return f"{e}, {v}, {self.pick(a, a, a, a + 7, 'pi/2', 'a')}{self.pick('', '', ', -')}"

    def series(self):
        v, m = self.v, self.n(2, 4)
        e = self.pick(
            f"sin({v})", f"cos({m}*{v})", f"exp({v})", f"exp(-{v}**2)",
            f"log(1 + {v})", f"1/(1 - {v})", f"1/(1 + {v}**2)", f"sqrt(1 + {v})",
            f"tan({v})", f"atan({v})", f"sin({v})/{v}", f"exp({v})*sin({v})",
            f"exp({m}*{v})", f"(1 + {v})**{self.pick('(1/3)', '(-2)', 'a')}",
            f"log(cos({v}))", f"{v}/(exp({v}) - 1)", f"cosh({v})", f"asin({v})",
            f"1/{self.poly(2)}", f"exp(sin({v}))", f"sin({v})**{m}", f"sec({v})",
            f"log({v})", f"1/{v}", f"sqrt({v})", f"cot({v})", f"1/sin({v})",
            f"cos({v})/(1 + {v})", f"{v}*exp(-{v})", f"{v}**{m}*cos({v})",
            f"exp(1/{v})", f"log(1 + {v})/{v}", f"tanh({v})", f"{m}**{v}",
            f"{self.poly(3)}", self.function(), f"exp({v})/cos({v})",
            f"1/({v}*(1 - {v}))", f"log((1 + {v})/(1 - {v}))", f"acos({v})",
            f"sqrt({m * m} + {v})", f"sin({v}**2)", f"exp({v})/{v}**2")
        at = self.pick("0", "0", "0", "0", "0", "1", str(m), "pi", "pi/2", "oo")
        return f"{e}, {v}, {at}, {self.n(2, 6)}"

    def collect(self):
        v, k = self.v, [self.pick("a", "b", "y", 2, 3, -1) for _ in range(5)]
        return self.pick(
            f"{k[0]}*{v}**2 + {k[1]}*{v}**2 + {k[2]}*{v} - {k[3]}*{v} + {k[4]}, {v}",
            f"expand(({v} + {k[0]})*({v} + a)*({v} - b)), {v}",
            f"{v}*y + {v} - {self.n()} + 2*{v}**2 - z*{v}**2 + {v}**3, {v}",
            f"{k[0]}*sin({v}) + b*sin({v}) + {k[1]}*cos({v}), sin({v})",
            f"a*exp({v}) + {k[2]}*exp({v}) + {k[3]}*exp(2*{v}), exp({v})",
            f"a*{v}*log({v}) - b*({v}*log({v})), {v}*log({v})",
            f"a*{v} + b*{v} + a*y + b*y, [{v}, y]", f"{v}**2*y + {v}*y**2 + {v}*y, {v}*y",
            f"expand((a*{v} + b*y)**{self.n(2, 3)}), {v}",
            f"a*sqrt({v}) + b*sqrt({v}) + {k[0]}*{v}, sqrt({v})",
            f"{k[0]}/{v} + b/{v} + {k[1]}*{v}, {v}")

    def cancel(self):
        return self.pick(self.rational, self.sum_of_fractions)()

    def factor(self):
        r = [self.signed(5) for _ in range(3)]
        return self.pick(
            self.expanded(r[:2]), self.expanded(r), f"{self.v}**2 - {self.n()**2}",
            f"{self.v}**3 - {self.n(1, 3)**3}", f"{self.v}**4 - 1", self.poly(2),
            f"expand({self.linear()}**2)", f"expand({self.linear()}*{self.linear()})",
            f"expand((x + {r[0]}*y)*(x - y))", f"a*{self.v} + a*y",
            f"{self.v}**4 + {self.n()}*{self.v}**2 + {self.n()}", self.rational(),
            f"sin({self.v})**2 - 2*sin({self.v}) + 1", f"exp(2*{self.v}) - 1",
            f"{self.v}**2/2 - {self.v} + 1/2", f"x**2*y - y**3")

    def together(self):
        return self.pick(self.sum_of_fractions, self.sum_of_fractions, self.derivative)()

    def apart(self):
        r = [self.signed(5) for _ in range(3)]
        return self.pick(
            f"{self.poly(1)}/({self.factored(r[:2])})", f"1/({self.factored(r)})",
            f"{self.poly(3)}/{self.expanded(r[:2])}", f"1/({self.v}**2 - {self.n()**2})",
            f"{self.poly(1)}/({self.linear()}*({self.v}**2 + {self.n()}))",
            f"1/({self.linear()}**2*{self.linear()})", f"1/({self.v}**3 + {self.v})",
            f"1/({self.v}**4 - 1)", self.rational()) + f", {self.v}"

    def radsimp(self):
        return self.roots()

    def powsimp(self):
        return self.powers()

    def logcombine(self):
        p, q = "Symbol('p', positive=True)", "Symbol('q', positive=True)"
        m, n = self.n(), self.n()
        return self.pick(
            f"{m}*log({p}) + log({q})", f"log({p}) - {n}*log({q})", self.logs(),
            f"log({p})/2 + log({p} + {n}) - log({q})", f"{self.logs()}, force=True")

    def expand_log(self):
        p, q = "Symbol('p', positive=True)", "Symbol('q', positive=True)"
        return self.pick(
            f"log({p}**{self.n()}*{q})", f"log(sqrt({p})/{q}**2)", self.logs(),
            f"{self.logs()}, force=True", f"log({p}*({q} + 1)**{self.n()})")

    def periodicity(self):
        v, m, n = self.v, self.n(), self.n(1, 6)
        f, g = self.pick("sin", "cos", "tan"), self.pick("sin", "cos", "sec")
        return self.pick(
            f"{f}({m}*{v})", f"{m}*{f}({v}/{n + 1} + pi/{m}) - {n}",
            f"{f}({m}*{v}) + {g}({n}*{v})", f"{f}(pi*{v}/{m})", f"{f}({v})**{n}",
            f"Abs({f}({m}*{v}))", f"{f}({v})*{g}({n}*{v})", f"exp({f}({v}))",
            f"{v}*{f}({v})", f"{f}({v})/{g}({v})", f"{f}({v}**2)", self.poly(2),
            f"{f}(2*pi*{v}/{m}) + {g}(2*pi*{v}/{n + 1})",
            f"1/(2 + {f}({m}*{v}))", f"sqrt(1 + {f}({v}))", f"log({v})") + f", {v}"

    def fourier_series(self):
        v, m, n = self.v, self.n(1, 4), self.n(2, 5)
        e = self.pick(
            f"sin({v})**{n}", f"cos({v})**2 + {m}*sin({v})", f"sin({m}*{v})*cos({v})",
            f"{m} + {n}*cos({v}) - sin({n}*{v})", f"cos({m}*{v})**2",
            v, f"{v}**2", f"Abs({v})")
        return f"{e}, ({v}, -pi, pi)"

    def fps(self):
        v, m = self.v, self.n(2, 4)
        return self.pick(
            f"exp({v})", f"sin({v})", f"cos({m}*{v})", f"1/(1 - {v})",
            f"log(1 + {v})", f"atan({v})", f"exp({m}*{v})", f"{v}*exp({v})",
            f"1/(1 + {v}**2)", f"1/{self.linear()}", f"sinh({v})", f"cosh({v})",
            f"sin({v}) + cos({v})", f"{v}**2*sin({v})", f"exp({v}**2)",
            f"1/(1 - {v})**2", f"{self.poly(2)}", f"log(1 - {v}**2)")

    # -- the rest: values, derivatives, sums, complex numbers, surds, ...

    def angle(self):
        return f"{self.signed(11)}*pi/{self.pick(2, 3, 4, 5, 6, 8, 10, 12)}"

    def complex(self):
        return f"({self.signed(6)} + {self.signed(6)}*I)"

    def question(self):
        k, m = self.n(), self.n()
        trig = self.pick("sin", "cos", "tan")
        point = self.pick(0, 1, self.signed(4), "pi", "pi/3", "E", "1/2", "a + 1")
        term = self.pick("k", "k**2", "k**3", f"{k}*k + {m}", f"{k}**k", f"1/{k}**k",
                         f"({k}/{m + 9})**k", "x**k", "(-1)**k*k")
        return self.pick(
            f"diff({self.function()}, x{self.pick('', ', 2', ', 3')})",
            f"factor({self.derivative()})", f"({self.function()}).subs(x, {point})",
            f"{self.poly(3)}.subs(x, {point})",
            f"diff({self.pick('x**2*y + sin(x*y)', 'exp(x*y)/y', 'log(x**2 + y**2)')},"
            f" {self.pick('x', 'y')}{self.pick('', ', x', ', y')})",
            f"summation({term}, (k, {self.pick(0, 1, 2)}, {self.pick('n', 'n', k + m)}))",
            f"product({self.pick('k', '2*k', 'x', '2**k')}, (k, 1, {self.pick('n', m)}))",
            f"nsimplify({self.pick(f'0.{k}{m}', f'{k}.{m}', '0.333333333333', f'sqrt({m}).n()')}"
            f"{self.pick('', ', rational=True')})",
            f"N({self.pick(f'sqrt({m})', f'pi**{m}', f'sin({k})', self.angle(), f'log({k}, 10)')}"
            f"{self.pick('', ', 5', ', 30')})",
            f"{trig}({self.angle()})", f"a{trig}({self.pick(1, 0, -1, 'sqrt(3)', '1/2')})",
            f"a{trig}({trig}({self.angle()}))",
            f"simplify({trig}({self.angle()})*cos({self.angle()}))",
            f"expand_trig({trig}({self.pick('x + y', '2*x', '3*x', 'x - pi/4')}))",
            f"{self.pick('expand', 'simplify', 're', 'im', 'Abs', 'arg', 'conjugate')}"
            f"({self.complex()}{self.pick('*', '/')}{self.complex()})",
            f"expand({self.complex()}**{k % 3 + 2})", f"exp(I*{self.angle()})",
            f"sqrtdenest(sqrt({m} {self.pick('+', '-')} {k}*sqrt({self.pick(2, 3, 5)})))",
            f"expand(({k} + sqrt({m}))*({self.signed()} - sqrt({m})))",
            f"{self.pick('quo', 'rem', 'gcd', 'lcm')}({self.poly(3)}, {self.poly(1)}, x)",
            f"simplify(Eq({self.poly(2)}, {self.poly(1)}))",
            f"simplify({self.pick('And', 'Or')}(x < {self.signed()}, x >= {self.signed()}))",
            f"limit(Piecewise(({self.poly(2)}, x < 1), ({self.poly(1)}, True)), x, 1, "
            f"dir={self.pick('+', '-')!r})",
            f"expand({self.linear()}**{k % 4 + 2})", f"log({k}**{m})", f"({k}/{m})**(-3/2)")


def calls(student, name):
    """Endless code that calls `name`."""
    while True:
        body = getattr(student, name)()
        if name == "limit":
            # (a direction is a string)
            parts = [p.strip() for p in body.split(", ")]
            if parts[-1] in "+-":
                parts[-1] = f"dir='{parts[-1]}'"
            body = ", ".join(parts)
        code = body if name == "question" else f"{name}({body})"
        yield f"{code}.truncate({student.n(3, 5)})" if name in SERIES else code


def evaluate(code):
    answer = sympify(code)
    return None if answer is None else (answer, str(answer), latex(answer))


def main():
    warnings.simplefilter("ignore")
    vectors, seen = [], set()
    for i, (name, count) in enumerate(COUNTS.items()):
        made = 0
        for code in calls(Student(100 + i), name):
            if code in seen:
                continue
            seen.add(code)
            v = vector(name, [code], evaluate)
            vectors.append(v)
            made += 1
            if made == count:
                break
    vectors += [vector("found", [code], evaluate) for code in FOUND]
    write("student", vectors, __doc__.split("\n")[0])


if __name__ == "__main__":
    main()
