"""Mistakes of SymPy 1.14 that rsympy copies, each with a proof that does not ask SymPy.

    python oracle/sympy_mistakes.py            # is each one still there, in SymPy and in rsympy?
    python oracle/sympy_mistakes.py --write    # and write docs/SYMPY_MISTAKES.md
    python oracle/sympy_mistakes.py NAME ..    # only these

A mistake is a call, the answer that SymPy gives, and a function that works the right value out with
mpmath or with plain Python from the definition: an integral by quadrature, a residue by a circle, a
resultant by its product. The answer's text is then read by mpmath too, so SymPy has no part in the
verdict. `python` needs the pinned SymPy and mpmath; rsympy is asked through the example `ask`
(RSYMPY_ASK, or target/release/examples/ask).

A new one: add it to MISTAKES below, run with --write, commit both files.
"""

import json
import os
import pathlib
import re
import signal
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field

import mpmath as mp

mp.mp.dps = 30
ROOT = pathlib.Path(__file__).parent.parent
ASK = os.environ.get("RSYMPY_ASK", ROOT / "target/release/examples/ask")


# --- reading an answer with mpmath ------------------------------------------------------------


def piecewise(*pieces):
    for value, holds in pieces:
        if holds:
            return value
    raise ArithmeticError("no piece")


NAMES = {
    n: getattr(mp, n)
    for n in [
        "sin",
        "cos",
        "tan",
        "sec",
        "csc",
        "cot",
        "sinh",
        "cosh",
        "tanh",
        "sech",
        "csch",
        "coth",
        "asin",
        "acos",
        "atan",
        "acot",
        "asec",
        "acsc",
        "asinh",
        "acosh",
        "atanh",
        "acoth",
        "exp",
        "log",
        "sqrt",
        "gamma",
        "polylog",
        "erf",
        "erfc",
        "expint",
        "pi",
    ]
}
NAMES |= {
    "E": mp.e, "I": mp.mpc(0, 1), "Abs": abs, "Ei": mp.ei, "Si": mp.si, "Piecewise": piecewise,
    "mpf": mp.mpf, "sinc": mp.sinc, "expint": mp.expint, "besselj": mp.besselj, "meijerg": mp.meijerg, "uppergamma": mp.gammainc,
    "Heaviside": lambda x: mp.mpf(x > 0), "EulerGamma": mp.euler,
}  # fmt: skip


def root_sum(p, e):
    """RootSum(p, Lambda(t, e)): the sum of e at the roots of p, found numerically."""
    c = [mp.re(a) for a in mp.taylor(p, 0, 8)]
    while abs(c[-1]) < 1e-9:
        c.pop()
    roots = mp.polyroots(c[::-1], maxsteps=200, extraprec=100)
    return mp.fsum(e(r) for r in roots)


def read(text, **at):
    """The value of an answer's text, with exact whole numbers."""
    text = re.sub(
        r"RootSum\((.*?), Lambda\((\w+), ",
        r"root_sum(lambda \2: \1, (lambda \2: ",
        text,
    )
    text = re.sub(r" \+ O\([^()]*(\([^()]*\))*\)$|^O\([^()]*\)$", "", text) or "0"
    text = re.sub(r"(?<![\w.])(\d+)(?![\w.(])", r"mpf(\1)", text)
    at = {k: mp.mpmathify(v) for k, v in at.items()}
    return mp.mpmathify(eval(text, NAMES | {"root_sum": root_sum} | at))


# --- how the right value is found -------------------------------------------------------------


def integrates(e, x, **at):
    """An antiderivative: its slope at x (found) against the integrand there (right)."""

    def judge(text):
        found = mp.diff(lambda t: read(text, x=t, **at), mp.mpf(x))
        return e(mp.mpf(x)), found

    how = f"the answer's slope at x = {x}, against what was integrated"
    return judge, how


def area(e, *points):
    """A definite integral, by quadrature."""
    return lambda text: (mp.quad(e, points), read(text)), "the area, by quadrature"


def laplace(e, s="2.7"):
    """A Laplace transform, by its definition."""
    s = mp.mpf(s)

    def judge(text):
        ends = [0, 0.5, 1, 2, 4, 8, 16, 32]
        return mp.quad(lambda t: e(t) * mp.exp(-s * t), ends), read(text, s=s)

    return judge, f"the defining integral at s = {s}, by quadrature"


def value(right, how, **at):
    return lambda text: (mp.mpmathify(right()), read(text, **at)), how


def residue(e, radius=0.5):
    """By Cauchy: the mean of e(z)*z on a circle round 0."""
    around = lambda a: e(radius * mp.expj(a)) * radius * mp.expj(a)
    turn = [2 * mp.pi * k / 4 for k in range(5)]
    return value(
        lambda: mp.quad(around, turn) / (2 * mp.pi), "the integral round a small circle"
    )


def leads(e, x="1e-7"):
    """The leading term of a series at 0 with a pole there: times x, near 0."""
    x = mp.mpf(x)
    judge = lambda text: (mp.nint(e(x) * x), mp.nint(read(text, x=x) * x))
    return judge, "the function times x near 0"


def roots_counted(f, low, high):
    """How many of the answers there are, against the roots found by looking for them."""

    def judge(text):
        found = []
        for k in range(200):
            try:
                r = mp.findroot(f, low + (high - low) * (k + 0.5) / 200, tol=1e-20)
            except (ValueError, ZeroDivisionError):
                continue
            inside = low - 1e-9 <= r < high - 1e-9
            if inside and all(abs(r - other) > 1e-3 for other in found):
                found.append(mp.mpf(r))
        return mp.mpf(len(found)), mp.mpf(len(text.strip("{}").split(",")))

    return judge, "the roots, counted with Newton's method from 200 places"


def resultant(f_roots, g):
    """res(f, g) of a monic f is the product of g at the roots of f."""
    return value(
        lambda: mp.fprod(g(mp.mpf(r)) for r in f_roots),
        "the product of g at the roots of f",
    )


def solves(residual, x):
    """A solution of a differential equation with C1 = 3/7, put into the equation."""

    def judge(text):
        y = lambda t: read(text.removeprefix("Eq(f(x), ")[:-1], x=t, C1=mp.mpf(3) / 7)
        x_ = mp.mpf(x)
        return mp.mpf(0), residual(x_, y(x_), mp.diff(y, x_))

    return (
        judge,
        f"the answer with C1 = 3/7 put into the equation at x = {x}: 0 is right",
    )


def distance(p, q):
    """Between convex polygons that do not meet: a corner of one and a side of the other."""

    def to_side(c, a, b):
        (cx, cy), (ax, ay), (bx, by) = c, a, b
        dx, dy = bx - ax, by - ay
        t = min(
            1, max(0, mp.mpf((cx - ax) * dx + (cy - ay) * dy) / (dx * dx + dy * dy))
        )
        return mp.hypot(cx - ax - t * dx, cy - ay - t * dy)

    def least():
        sides = lambda r: list(zip(r, r[1:] + r[:1], strict=True))
        return min(
            to_side(c, *s) for u, v in ((p, q), (q, p)) for c in u for s in sides(v)
        )

    return value(least, "the smallest distance of a corner from a side, over all pairs")


def fails(text_of_error, right, how):
    """Not a wrong answer but an error where there is an answer."""
    return (lambda text: (right, text if text_of_error in text else None)), how


# --- the mistakes -----------------------------------------------------------------------------


@dataclass
class Mistake:
    name: str
    area: str
    call: str
    judge: tuple
    say: str
    cause: str = ""
    also: list = field(default_factory=list)
    """Other calls that go wrong in the same way, each with its own judge."""
    before: list = field(default_factory=list)
    """Lines to run first."""
    fixed: bool = True
    """Whether rsympy gives the right answer if it may."""


def root(q):
    return mp.sqrt(mp.mpmathify(q))


M = Mistake
mpf = mp.mpf
two_pi = 2 * mp.pi
MISTAKES = [
    # integrals
    M(
        "integral-inverse",
        "Integrals",
        "integrate(sqrt(x**2 + 1)/x, x)",
        integrates(lambda x: root(x * x + 1) / x, "-0.5"),
        "right for positive x, wrong sign for negative x",
        "the search with Meijer's G functions takes sqrt(x**2) for x",
        [
            (
                "integrate(1/(x*sqrt(x**2 + 1)), x)",
                integrates(lambda x: 1 / (x * root(x * x + 1)), "-0.5"),
            )
        ],
    ),
    M(
        "integral-root-sign",
        "Integrals",
        "integrate(x*sqrt(4 - 3*x), x)",
        integrates(lambda x: x * root(4 - 3 * x), "-2"),
        "right for -4/3 < x < 4/3, wrong sign below",
        "the piece for `Abs(x) > 4/3` is meant for x > 4/3 only",
        [
            (
                "integrate(exp(3*x + 3)*sqrt(-3*x - 3), x)",
                integrates(lambda x: mp.exp(3 * x + 3) * root(-3 * x - 3), "-2.5"),
            ),
            (
                "integrate(sqrt(2 - 3*x)/(5 - 2*x), x)",
                integrates(lambda x: root(2 - 3 * x) / (5 - 2 * x), "-4"),
            ),
            (
                "integrate(sqrt(1 - x)*log(4 - x), x)",
                integrates(lambda x: root(1 - x) * mp.log(4 - x), "-3.3"),
            ),
        ],
    ),
    M(
        "integral-cubic",
        "Integrals",
        "integrate(x/(-3*x**3 + 4*x**2 + x + 4), x)",
        integrates(lambda x: x / (-3 * x**3 + 4 * x * x + x + 4), "2.613"),
        "wrong everywhere: of the three logarithms for the cubic only one is there",
        "whether a pair of complex roots belongs to the cubic is read off 15 digits, and "
        "rounding leaves something like 1e-14 in place of 0",
        [
            (
                "integrate(1/((-x**2 - x - 2)*(-2*x**3 - x**2 + x + 3)), x)",
                integrates(
                    lambda x: 1 / ((-x * x - x - 2) * (-2 * x**3 - x * x + x + 3)),
                    "0.317",
                ),
            )
        ],
    ),
    M(
        "integral-log-branch",
        "Integrals",
        "integrate(log(4*x + 2)/(x + 3), (x, 0, 2*pi))",
        area(lambda x: mp.log(4 * x + 2) / (x + 3), 0, 1, 3, 2 * mp.pi),
        "a real area comes out complex",
        "the antiderivative jumps where polylog has its cut, and only its ends are used",
        [
            (
                "integrate(log(5*x + 2)/(-3*x - 3), (x, 1, 2))",
                area(lambda x: mp.log(5 * x + 2) / (-3 * x - 3), 1, 2),
            ),
            (
                "integrate(log(x)/(x + 4), (x, 1, 4))",
                area(lambda x: mp.log(x) / (x + 4), 1, 4),
            ),
        ],
    ),
    M(
        "integral-definite-root",
        "Integrals",
        "integrate(sqrt(5 - x)*log(x), (x, 1, 4))",
        area(lambda x: root(5 - x) * mp.log(x), 1, 2, 3, 4),
        "a negative area under a positive function",
    ),
    M(
        "integral-tangent-jump",
        "Integrals",
        "integrate(Abs(x - 1)/(1 + sin(x)), (x, 1, 4))",
        area(lambda x: abs(x - 1) / (1 + mp.sin(x)), 1, 2, 3, 4),
        "2*pi*I too much",
        "log(tan(x/2) + 1) is complex behind x = pi, and only the ends are used",
        [
            (
                "integrate(x/(1 + sin(x)), (x, 1, 4))",
                area(lambda x: x / (1 + mp.sin(x)), 1, 2, 3, 4),
            ),
            (
                "integrate(x/(1 - cos(x)), (x, 1, 4))",
                area(lambda x: x / (1 - mp.cos(x)), 1, 2, 3, 4),
            ),
        ],
    ),
    # Laplace transforms
    M(
        "laplace-shifted-inverse",
        "Laplace transforms",
        "laplace_transform(1/(x + 1), x, s, noconds=True)",
        laplace(lambda t: 1 / (t + 1)),
        "far too small",
        "the table says exp(-b*s/a) where exp(b*s/a) belongs",
        [
            (
                "laplace_transform(1/(2*x + 3), x, s, noconds=True)",
                laplace(lambda t: 1 / (2 * t + 3)),
            )
        ],
    ),
    M(
        "laplace-shifted-power",
        "Laplace transforms",
        "laplace_transform(sqrt(x + 1), x, s, noconds=True)",
        laplace(lambda t: root(t + 1)),
        "far too small",
        "the same sign in the row for (a*t + b)**n, and 1/a where a**n belongs",
        [
            (
                "laplace_transform((x + 1)**(S(5)/2), x, s, noconds=True)",
                laplace(lambda t: (t + 1) ** mpf(2.5)),
            )
        ],
    ),
    M(
        "laplace-power-over-sum",
        "Laplace transforms",
        "laplace_transform(x/(x + 2), x, s, noconds=True)",
        laplace(lambda t: t / (t + 2)),
        "far too small",
        "the row for t**n/(t + a) lacks the factor exp(a*s)",
        [
            (
                "laplace_transform(x**2/(x + 1), x, s, noconds=True)",
                laplace(lambda t: t * t / (t + 1)),
            )
        ],
    ),
    M(
        "laplace-three-halves",
        "Laplace transforms",
        "laplace_transform((3*x + 1)**(-S(3)/2), x, s, noconds=True)",
        laplace(lambda t: (3 * t + 1) ** mp.mpf("-1.5")),
        "too large, right only for a = 1",
        "the row for (a*t + b)**(-3/2) forgets to divide 2/sqrt(b) by a",
    ),
    M(
        "laplace-gauss",
        "Laplace transforms",
        "laplace_transform(x*exp(-2*x**2), x, s, noconds=True)",
        laplace(lambda t: t * mp.exp(-2 * t * t)),
        "too large",
        "the row for t*exp(-a*t**2) lacks the factor exp(s**2/(4*a)) and divides by sqrt(pi) "
        "in place of multiplying",
    ),
    M(
        "laplace-log",
        "Laplace transforms",
        "laplace_transform(log(3*x + 5), x, s, noconds=True)",
        laplace(lambda t: mp.log(3 * t + 5)),
        "wrong unless a = b = 1",
        "the row for log(a*t + b) has s/(a*b) and s/b where b*s/a belongs, and a factor a**2",
        [
            (
                "laplace_transform(log(x + 3), x, s, noconds=True)",
                laplace(lambda t: mp.log(t + 3)),
            )
        ],
    ),
    M(
        "laplace-bessel",
        "Laplace transforms",
        "laplace_transform(besselj(0, sqrt(x**2 + 2*x)), x, s, noconds=True)",
        laplace(lambda t: mp.besselj(0, root(t * t + 2 * t))),
        "too small",
        "the row for besselj(0, a*sqrt(t**2 + b*t)) uses b where b/2 belongs",
    ),
    M(
        "laplace-delta-argument",
        "Laplace transforms",
        "laplace_transform(DiracDelta(x**2 - 4)*exp(3*x)*sin(x), x, s, noconds=True)",
        value(
            lambda: mp.exp(6 - 2 * mp.mpf("2.7")) * mp.sin(2) / 4,
            "delta(x**2 - 4) is delta(x - 2)/4 for x > 0, so the rest counts at x = 2",
            s="2.7",
        ),
        "the other factor is taken at s in place of 2",
    ),
    M(
        "laplace-delta-sign",
        "Laplace transforms",
        "laplace_transform(DiracDelta(4 - x**2), x, s, noconds=True)",
        value(
            lambda: mp.exp(-2 * mp.mpf("2.7")) / 4,
            "delta(4 - x**2) is delta(x - 2)/4 for x > 0, as delta is even",
            s="2.7",
        ),
        "wrong sign",
        "the slope at the root is taken without its absolute value",
        [
            (
                "laplace_transform(DiracDelta(4 - 2*x)*sin(x), x, s, noconds=True)",
                value(
                    lambda: mp.exp(-2 * mp.mpf("2.7")) * mp.sin(2) / 2,
                    "directly",
                    s="2.7",
                ),
            )
        ],
    ),
    M(
        "inverse-laplace-roots",
        "Laplace transforms",
        "inverse_laplace_transform((x + 2)/(2*x**2 - 3*x + 3)**2, x, t)",
        value(
            lambda: mp.invertlaplace(
                lambda s: (s + 2) / (2 * s * s - 3 * s + 3) ** 2, 2.37
            ),
            "mpmath's numeric inversion at t = 2.37 (Talbot; Stehfest gives the same)",
            t=2.37,
        ),
        "right only for small t",
        "exp(I*b*t/4) is written as (cos(b*t) + I*sin(b*t))**(1/4), which jumps",
    ),
    # differential equations
    M(
        "dsolve-linear-root",
        "Differential equations",
        "dsolve(x*f(x).diff(x) + 2*f(x) - sqrt(4 - 3*x), f(x))",
        solves(lambda x, y, dy: x * dy + 2 * y - root(4 - 3 * x), "0.733"),
        "the denominator is x**2 written with 3*x - 4, with a wrong constant; "
        "SymPy's own `checkodesol` says so too",
        "two antiderivatives of one function are mixed that differ by a constant",
        [
            (
                "dsolve(x*f(x).diff(x) + 4*f(x) - sqrt(2*x + 5), f(x))",
                solves(lambda x, y, d: x * d + 4 * y - root(2 * x + 5), "0.733"),
            )
        ],
    ),
    # series and residues
    M(
        "residue-coth",
        "Series and residues",
        "residue(coth(x), x, 0)",
        residue(mp.coth),
        "coth(x) is 1/x + x/3 - ...",
        "the series of coth and csch with few terms loses the pole",
        [
            ("residue(csch(x), x, 0)", residue(mp.csch)),
            (
                "residue(exp(-x)*csch(x), x, 0)",
                residue(lambda x: mp.exp(-x) * mp.csch(x)),
            ),
        ],
    ),
    M(
        "series-coth",
        "Series and residues",
        "series(coth(x**2)*atan(2*x), x, 0, 1)",
        leads(lambda x: mp.coth(x * x) * mp.atan(2 * x)),
        "O(x) says that it goes to 0, but it is 2/x near 0",
        "the lost pole of coth, as above",
    ),
    # equations
    M(
        "solveset-periodic",
        "Equations",
        "solveset(2*sin(x)**2 - sin(x) - 1, x, Interval.Ropen(0, 2*pi))",
        roots_counted(lambda x: 2 * mp.sin(x) ** 2 - mp.sin(x) - 1, 0, 2 * mp.pi),
        "7*pi/6 and 11*pi/6 are missing; over all real numbers SymPy finds them",
        "",
        [
            (
                "solveset(sin(x) - sin(x)**3, x, Interval.Ropen(0, 2*pi))",
                roots_counted(lambda x: mp.sin(x) - mp.sin(x) ** 3, 0, two_pi),
            ),
            (
                "solveset(2*cos(x)**2 + cos(x) - 1, x, Interval.Ropen(0, 2*pi))",
                roots_counted(lambda x: 2 * mp.cos(x) ** 2 + mp.cos(x) - 1, 0, two_pi),
            ),
            (
                "solveset(2*sin(x)**2 + sin(x) - 1, x, Interval.Ropen(0, 2*pi))",
                roots_counted(lambda x: 2 * mp.sin(x) ** 2 + mp.sin(x) - 1, 0, two_pi),
            ),
        ],
    ),
    # algebra
    M(
        "resultant-sign",
        "Algebra",
        "resultant(x + 1, x**3 + 2, x)",
        resultant([-1], lambda x: x**3 + 2),
        "wrong sign if both degrees are odd and the first is smaller",
        "the two are swapped without the factor (-1)**(m*n)",
        [("resultant(x - 3, x**5 + x, x)", resultant([3], lambda x: x**5 + x))],
    ),
    M(
        "asec-csc",
        "Algebra",
        "asec(-csc(S(1)/5))",
        value(lambda: mp.asec(-mp.csc(mp.mpf(1) / 5)), "mpmath's asec and csc"),
        "the minus is dropped",
        "an `if minus:` without its `return`",
        [
            (
                "asec(csc(-S(1)/3))",
                value(lambda: mp.asec(mp.csc(-mpf(1) / 3)), "directly"),
            )
        ],
    ),
    M(
        "floor-near-integer",
        "Algebra",
        "floor((7*pi - S(1)/10**9)/pi)",
        value(
            lambda: mp.floor((7 * mp.pi - mpf(10) ** -9) / mp.pi),
            "mpmath's floor, at 20 digits",
        ),
        "a number just below 7 is rounded to 7 first",
        "`get_integer_part` evaluates it again with as many bits as are needed behind the point, "
        "and forgets those before it",
        [
            (
                "ceiling((99*sqrt(2) + S(1)/10**10)/sqrt(2))",
                value(lambda: mp.ceil(99 + mpf(10) ** -10 / mp.sqrt(2)), "directly"),
            ),
            (
                "integrate(1/(2 + cos(x)), x).subs(x, 199*pi - S(1)/10**9) - "
                "integrate(1/(2 + cos(x)), x).subs(x, 0)",
                value(
                    lambda: (
                        mp.quad(lambda x: 1 / (2 + mp.cos(x)), [0, 1, 2, 3, mp.pi])
                        * 199
                        - mpf(10) ** -9
                    ),
                    "the area from 0",
                ),
            ),
        ],
    ),
    M(
        "even-zero",
        "Algebra",
        "Mul(Symbol('p', integer=True), 0, evaluate=False).is_even",
        (
            lambda text: (mp.mpf(0 % 2 == 0), mp.mpf(text == "True")),
            "p*0 is 0, and 0 is even",
        ),
        "says that 0 is not even",
    ),
    M(
        "weyl-e8",
        "Algebra",
        "WeylGroup('E8').matrix_form('r1').det()",
        value(lambda: -1, "a reflection has the determinant -1"),
        "a reflection that squashes space",
        "",
        [("WeylGroup('E6').matrix_form('r1').det()", value(lambda: -1, "directly"))],
    ),
    # geometry and statistics
    M(
        "polygon-distance",
        "Geometry and statistics",
        "Polygon((2, -4), (5, 0), (5, 5)).distance(Polygon((11, -1), (9, 4), (13, -3)))",
        distance([(2, -4), (5, 0), (5, 5)], [(11, -1), (9, 4), (13, -3)]),
        "about every fifth pair of convex polygons gets a distance that is too large",
        "`(a < b) is True` is never true for values of SymPy, so it goes round one way only",
    ),
    M(
        "normal-marginal",
        "Geometry and statistics",
        "marginal_distribution(X, X[2], X[3])(3, 4)",
        value(
            lambda: mp.npdf(3, 3, 3) * mp.npdf(4, 4, 4),
            "independent parts: the product of the two densities",
        ),
        "the parts X[1] and X[3] in place of X[2] and X[3]",
        "rows are deleted one after the other, each by its old number",
        before=["X = MultivariateNormal('X', [1, 2, 3, 4], diag(1, 4, 9, 16))"],
    ),
    # errors where there is an answer
    M(
        "poly-minus-zero",
        "Errors where there is an answer",
        "Poly(x + 1, x).sub_ground(0)",
        fails("TypeError", "Poly(x + 1, x, domain='ZZ')", "p - 0 is p"),
        "",
        "`dmp_ground(0, -1)` is a list",
    ),
    M(
        "bernoulli-float",
        "Errors where there is an answer",
        "bernoulli(Float(3))",
        fails("KeyError", "0", "all odd ones after the first are 0"),
        "",
        "a table without odd numbers",
    ),
    M(
        "eigenvects-simplify",
        "Errors where there is an answer",
        "Matrix([[1, 2], [3, 4]]).eigenvects(simplify=cancel)",
        fails(
            "NameError", "the eigenvectors", "without `simplify=` there is an answer"
        ),
        "",
        "a name that is only given a value if `simplify` is no function",
    ),
    M(
        "vector-division",
        "Errors where there is an answer",
        "type(1/CoordSys3D('N').i).__name__",
        (lambda text: ("an error", text), "nothing can be divided by a vector"),
        "gives the error back as the value, in place of raising it",
        "`return` for `raise`",
    ),
]


# --- asking -----------------------------------------------------------------------------------


PRELUDE = [
    "from sympy import *",
    "from sympy.stats import *",
    "from sympy.vector import CoordSys3D",
    "from sympy.liealgebras.weyl_group import WeylGroup",
    "x, s, t = symbols('x s t')",
    "f = Function('f')",
]


def ask_rsympy(mistakes, fixes=False):
    given = [
        json.dumps([["run", line] for line in [*PRELUDE, *m.before, m.call]]) + "\n"
        for m in mistakes
    ]
    env = os.environ | {
        "PYTHONHASHSEED": "0",
        "RSYMPY_ASK_MESSAGES": "1",
        "RSYMPY_ASK_LIMIT": os.environ.get("RSYMPY_ASK_LIMIT", "20"),
    }
    env |= {"RSYMPY_ASK_FIXES": "1"} if fixes else {}
    got = []
    while len(got) < len(given):
        rest = "".join(given[len(got) :])
        out = subprocess.run(
            [ASK], input=rest, capture_output=True, text=True, env=env, check=False
        )
        lines = [json.loads(line) for line in out.stdout.splitlines()]
        for o in lines:
            o = o[-1] if isinstance(o, list) else o
            if isinstance(o, dict):
                o = (
                    o.get("str")
                    or o.get("error")
                    or "not ported: " + o.get("unported", str(o))
                )
            got.append(str(o))
        if len(got) < len(given) and lines[-1:] != ["timeout"]:
            got.append("the process ended")
    return got


def ask_sympy(mistakes):
    import warnings

    import sympy

    assert sympy.__version__ == "1.14.0"
    warnings.simplefilter("ignore")

    def too_long(*_):
        raise TimeoutError

    signal.signal(signal.SIGALRM, too_long)
    got = []
    for m in mistakes:
        names = {}
        exec("\n".join(PRELUDE + m.before), names)  # noqa: S102
        signal.alarm(100)
        try:
            got.append(str(eval(m.call, names)))
        except Exception as e:  # noqa: BLE001
            got.append(f"{type(e).__name__}: {e}")
        signal.alarm(0)
    return got


# --- what the wrong rows of the Laplace table should say ----------------------------------------

RIGHT_ROWS = [
    ("1/(a*t + b)", "-exp(b*s/a)*Ei(-b*s/a)/a", lambda t, a, b: 1 / (a * t + b)),
    (
        "(a*t + b)**(-3/2)",
        "2/(a*sqrt(b)) - 2*sqrt(pi*s/a)*exp(b*s/a)*erfc(sqrt(b*s/a))/a",
        lambda t, a, b: (a * t + b) ** mpf("-1.5"),
    ),
    (
        "(a*t + b)**n, n = 1/2",
        "a**n*uppergamma(n + 1, b*s/a)*exp(b*s/a)/s**(n + 1)",
        lambda t, a, b: root(a * t + b),
    ),
    (
        "t**n/(t + a), n = 1/2",
        "a**n*gamma(n + 1)*uppergamma(-n, a*s)*exp(a*s)",
        lambda t, a, b: root(t) / (t + a),
    ),
    (
        "t*exp(-a*t**2)",
        "1/(2*a) - sqrt(pi)*s*exp(s**2/(4*a))*erfc(s/sqrt(4*a))/(4*a**(mpf(3)/2))",
        lambda t, a, b: t * mp.exp(-a * t * t),
    ),
    (
        "log(a*t + b)",
        "(log(b) - exp(b*s/a)*Ei(-b*s/a))/s",
        lambda t, a, b: mp.log(a * t + b),
    ),
    (
        "besselj(0, a*sqrt(t**2 + b*t))",
        "exp(b*(s - sqrt(s**2 + a**2))/2)/sqrt(s**2 + a**2)",
        lambda t, a, b: mp.besselj(0, a * root(t * t + b * t)),
    ),
]


def check_rows():
    """Each row that we would put in place of SymPy's, at 4 choices of a, b and s."""
    bad = 0
    for name, row, function in RIGHT_ROWS:
        for a, b, s in ((1, 1, 1), (3, 5, 2), (0.4, 2.5, 1.7), (2.2, 0.3, 3.1)):
            a, b, s = mpf(a), mpf(b), mpf(s)
            judge, _ = laplace(lambda t, f=function, a=a, b=b: f(t, a, b), s)
            right = judge("0")[0]
            found = read(row, a=a, b=b, s=s, n=mpf(1) / 2)
            if abs(found - right) > 1e-6 * abs(right):
                bad += 1
                print(
                    f"the new row for {name} is wrong: {show(found)}, not {show(right)}"
                )
    return bad


def show(v):
    if isinstance(v, str):
        return v
    v = mp.chop(v, 1e-12)
    return mp.nstr(v, 8, strip_zeros=True).removesuffix(".0")


def verdict(m, text):
    """(is it wrong, the right value, what was found)"""
    right, found = m.judge[0](text)
    if found is None:
        return False, right, text
    if isinstance(found, str):
        return True, right, found
    off = abs(right - found)
    return off > 1e-6 * max(abs(right), abs(found), mp.mpf("1e-6")), right, found


def repaired(m, text, main_one):
    """Whether the answer with the fixes on is what it should be."""
    if "Errors" in main_one.area:
        right = m.judge[0](text)[0]
        good = text == right or right == "an error" and text.startswith("TypeError")
        good = good or right == "the eigenvectors" and "Error" not in text
    else:
        try:
            good = verdict(m, text)[0] is False
        except Exception:  # noqa: BLE001
            good = False
    if good != main_one.fixed:
        print(f"{'':26} {'REPAIRED?' if good else 'NOT REPAIRED'}: {text[:200]}")
    return good == main_one.fixed


def main():
    write = "--write" in sys.argv
    chosen = [a for a in sys.argv[1:] if not a.startswith("--")]
    todo = []
    for m in MISTAKES:
        if not chosen or m.name in chosen:
            todo.append(m)
            todo += [
                M(f"  also {k + 1}", "", c, judge, "")
                for k, (c, judge) in enumerate(m.also)
            ]
    with ThreadPoolExecutor() as at_once:
        ours, new = (at_once.submit(ask_rsympy, todo, fixes) for fixes in (False, True))
        theirs, ours, new = ask_sympy(todo), ours.result(), new.result()
    rows, gone, main_one = [], 0, None
    for m, a, b, c in zip(todo, theirs, ours, new, strict=True):
        try:
            wrong, right, found = verdict(m, a)
        except Exception as e:  # noqa: BLE001
            wrong, right, found = None, f"{type(e).__name__}: {e}", ""
        same = a.split(":")[0] == b.split(":")[0] if "Error" in a else a == b
        says = "the same" if same else b
        gone += not wrong
        main_one = m if m.area else main_one
        state = {True: "wrong", False: "RIGHT NOW?", None: "NO VERDICT"}[wrong]
        print(f"{m.name:26} {state:10} right {show(right):>26}  SymPy {show(found):>26}  "
              f"rsympy {says[:120]}")  # fmt: skip
        gone += not repaired(m, c, main_one)
        if m.area:
            rows.append((m, a, right, found, says, c))
    gone += check_rows()
    print(f"{len(rows)} mistakes ({len(todo)} calls), {gone} problems with the proofs")
    if write and not chosen:
        document(rows)
    return gone


HEAD = """# Mistakes of SymPy

Where SymPy 1.14 gives a wrong answer. rsympy gives the right one to those marked **Fixed**, unless
`rsympy::set_like_sympy(true)` asks for SymPy's. Written by `oracle/sympy_mistakes.py --write`:
change it there. Run without `--write`, the script asks both programs again, with the fixes off and
on, and repeats each proof.

A mistake is on this list only if a calculation without SymPy shows it: quadrature, a sum, a product
or a definition, in mpmath or plain Python. The answer's text is read by mpmath too. Conventions,
such as which branch `asin` has, are no mistakes.

"""

TAIL = """## Fixing them

**One switch for a whole calculation.** Mistakes feed each other (a wrong resultant can end in a
wrong integral), so either all fixes are on or none is. They are on by default (Paul, 2026-12-31);
`rsympy::set_like_sympy(true)` turns them off for the calls of a thread. In the code a fix stands
behind `rsympy_num::fixes::on()`, which is off in everything that compares with SymPy. The functions
of `rsympy::raw` start with it off too.

**When a fix may go in:**

1. The mistake is on this list, with its proof.
2. The new answer passes the same proof, and holds on many random cases against mpmath, never
   against SymPy. A right formula alone is not enough.
3. Old against new on the random problems and on all of SymPy's tests: only answers that were wrong
   may change. Each change is looked at.
4. It gets an entry here with the old answer, the new one, the cause and the tests of SymPy that
   expect the wrong one.
5. In doubt it stays out, and the answer stays as SymPy gives it.

**The comparison with SymPy** (`suite`, `direct`, `docs`, `api`) always runs with fixes off, and its
score must not move. `RSYMPY_ASK_FIXES=1` turns the fixes on in the example `ask`, to compare the
answers with and without them. `oracle/fixes_random.py SEED N` tries each fix on random cases.

**How the integrals are fixed.** An antiderivative found with Meijer's G functions is tested before it
is believed: its slope against the integrand, at ten places and on every piece of it. If they differ, other methods get their
turn, and what they find is tested too. If nothing passes, the integral stays unevaluated. This
covers integrals with numbers only: with a letter such as `a` in `sqrt(a - x)` there is nothing to
compare, and the answer stays SymPy's.

## SymPy's tests that fail with the fixes on

`RSYMPY_ASK_FIXES=1 python oracle/direct.py` runs the source of SymPy's tests with the fixes on. These
five fail, and no others should:

- `integrals/tests/test_laplace.py`, `test_laplace_transform`: expects the wrong `-b*exp(-a*s)*Ei(-a*s)`
  for `b/(t + a)` (laplace-shifted-inverse).
- `test_pr_23583`, in `test_integrals.py` and `test_meijerint.py`: its comment says itself that the
  expected integral of `1/sqrt((x - I)**2 - 1)` is wrong. Ours is a logarithm with the right slope.
- `test_beam.py`, `test_variable_moment`: the same deflection, written with
  `SingularityFunction(x, 4, 0)` instead of a `meijerg`.
- `solvers/ode/tests/test_single.py`, `test_Liouville_ODE` (`liouville_08`): contains the integral of
  `exp(-x**3/3)`, which SymPy has on a wrong branch for negative x. Ours has two pieces.

## Misread LaTeX

`parse_latex` takes `x(x+1)` for a function named x, `\\sin^2 5` for `sin()**25`, `3\\frac{1}{2}` for 3/2
and more. `docs/API.md`, "What SymPy misreads", lists them. `Parser::only`, for what students type,
does not follow it there.

## Noted, but not proved here yet

- `equals`: `(expand((cbrt(3) - sqrt(3)*I)**3)**Rational(1, 3) - cbrt(3) + sqrt(3)*I).equals(0)` is
  False, after up to 21 minutes, and the number is 0. `crates/rsympy/tests/sessions.rs`,
  `sums_of_roots_where_sympy_is_wrong`.
- `Matrix.exp` of `x*Matrix([[-3, 4, 0], [0, 0, 2], [3, 0, 0]])`: a cube root on the wrong branch.
- `(a < b) is True` and `(a < b) is not False` in other places than `Polygon.distance`: `rde.py:412`,
  `gamma_functions.py:1339`, `repmatrix.py:990`, `hyperexpand.py:2386`, a condition in `meijerint`.
- `_solve_system` can drop solutions that it has already found.
- Slips that the port copies, with a comment in the source: `truss.rs` (a label's loads), `arch.rs`
  (an equation with one side), `quantum/cg.rs` (a rule left out), `autolev/commands.rs` (a missing
  plus), `implicitregion.rs` (a point with a whole number), `diagram_drawing.rs` and `plot.rs` (width
  and height, ranges the wrong way round).
- A `Beam.max_deflection` with a distributed load, and `is_convex(cot(x), x, domain=Interval(1, 2))`,
  do not end.
"""


def document(rows):
    code = lambda t: "`" + (t if len(t) < 130 else t[:120] + " ...") + "`"
    out, area = [HEAD], None
    for m, answer, right, found, says, new in rows:
        if m.area != area:
            area = m.area
            out.append(f"## {area}\n\n")
        shown = f"{show(found)} where {show(right)} is right"
        if "Errors" in area:
            shown = f"right is {show(right)}"
        out.append(f"### {m.name}\n\n{code('; '.join([*m.before, m.call]))}\n\n")
        out.append(
            f"- **SymPy:** {code(answer)}\n- **Proof:** {m.judge[1]}: {shown}.\n"
        )
        if says != "the same":
            out.append(f"- **rsympy** does not copy it: {code(says)}\n")
        if m.say:
            out.append(f"- **What is wrong:** {m.say}.\n")
        out.append(f"- **Cause:** {m.cause or 'not found yet'}.\n")
        new = new.partition(":")[0] if "Error" in new else new
        out.append(f"- **Fixed:** {code(new) if m.fixed else 'not yet'}.\n")
        if m.also:
            out.append(f"- **Also:** {', '.join(code(c) for c, _ in m.also)}\n")
        out.append("\n")
    out.append(
        "## The right rows for the Laplace table\n\nEach tried against the integral at four "
    )
    out.append(
        "choices of a, b and s.\n\n| Function of t | Transform |\n| --- | --- |\n"
    )
    out += [
        f"| `{name}` | `{row.replace('mpf(3)', '3')}` |\n"
        for name, row, _ in RIGHT_ROWS
    ]
    out.append("\n")
    (ROOT / "docs/SYMPY_MISTAKES.md").write_text("".join(out) + TAIL)


if __name__ == "__main__":
    sys.exit(bool(main()))
