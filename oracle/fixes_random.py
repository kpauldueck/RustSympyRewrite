"""Tries each fix of a mistake of SymPy on random cases, without asking SymPy.

    python oracle/fixes_random.py SEED N [NAME ..]

Each case is asked of rsympy with the fixes off and on, and both answers are judged as in
`sympy_mistakes.py`: with mpmath, from the definition. It prints each answer with the fixes on that
is wrong, each right answer that a fix changed, and a table: the fix, the verdicts without and with
it, whether the two texts are the same, and how often that happened.
"""

import collections
import random
import sys

import sympy_mistakes as known
from sympy_mistakes import area, distance, integrates, laplace, residue, solves, value

mp, mpf = known.mp, known.mpf
mp.mp.dps = 20
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
pick, whole = rng.choice, rng.randint


def transform(e, f):
    call = f"laplace_transform({e}, x, s, noconds=True)"
    return call, laplace(f, str(pick([0.9, 1.7, 2.7])))


def small():
    return whole(1, 7), whole(1, 7)


def shifted_inverse():
    a, b = small()
    return transform(f"{b}/({a}*x+{b})", lambda t: mpf(b) / (a * t + b))


def three_halves():
    a, b = small()
    return transform(f"({a}*x+{b})**(-S(3)/2)", lambda t: (a * t + mpf(b)) ** mpf(-1.5))


def shifted_power():
    (a, b), n = small(), pick([1, 3, 5, -1])
    return transform(
        f"({a}*x+{b})**(S({n})/2)", lambda t: (a * t + mpf(b)) ** (mpf(n) / 2)
    )


def power_over_sum():
    (a, b), n = small(), pick([1, 2, 3])
    return transform(f"x**{n}/({a}*x+{b})", lambda t: mpf(t) ** n / (a * t + b))


def gauss():
    a, b = small()
    return transform(f"x*exp(-{a}*x**2/{b})", lambda t: t * mp.exp(-mpf(a) * t * t / b))


def logarithm():
    a, b = small()
    return transform(f"{b}*log({a}*x+{b})", lambda t: b * mp.log(a * t + mpf(b)))


def bessel():
    a, b = small()
    e = f"besselj(0, {a}*sqrt(x**2+{b}*x))"
    return transform(e, lambda t: mp.besselj(0, a * mp.sqrt(t * t + b * mpf(t))))


def delta():
    a, b = small()
    s, sign = mpf("1.7"), pick([1, -1])
    e, f = pick(
        [
            ("sin(x)", mp.sin),
            ("exp(-x)*cos(x)", lambda t: mp.exp(-t) * mp.cos(t)),
            ("x**2", lambda t: mpf(t) ** 2),
            ("1/(x+1)", lambda t: 1 / (mpf(t) + 1)),
        ]
    )
    if pick([True, False]):
        inside, at, slope = f"{sign * a}*x-({sign * b})", mpf(b) / a, a
    else:
        inside, at, slope = f"{sign}*(x**2-{b * b})", mpf(b), 2 * b
    call = f"laplace_transform(DiracDelta({inside})*{e}, x, s, noconds=True)"
    return call, value(lambda: mp.exp(-s * at) * f(at) / slope, "", s=s)


def close_to_whole():
    """floor and ceiling of numbers that are nearly whole."""
    n, k, sign = nonzero(5000), whole(4, 15), pick([1, -1])
    name, f = pick([("floor", mp.floor), ("ceiling", mp.ceil)])
    text, c = pick([("pi", mp.pi), ("sqrt(2)", mp.sqrt(2)), ("sqrt(7)", mp.sqrt(7))])
    near = (n * c + sign * mpf(10) ** -k) / c
    return (
        f"{name}(({n}*{text} + ({sign})*S(1)/10**{k})/{text})",
        value(lambda: f(near), "mpmath"),
    )


def inverse_secant():
    top, below = pick([-1, 1]) * whole(1, 7), whole(8, 14)
    minus, name = pick(["", "-"]), pick(["csc", "sec"])
    inner = getattr(mp, name)(mpf(top) / below) * (-1 if minus else 1)
    return f"asec({minus}{name}(S({top})/{below}))", value(lambda: mp.asec(inner), "")


def resultant():
    def poly(degree):
        return [pick([-3, -2, -1, 1, 2, 3])] + [whole(-4, 4) for _ in range(degree)]

    f, g = poly(whole(0, 5)), poly(whole(1, 5))
    n, m = len(f) - 1, len(g) - 1

    def sylvester():
        rows = mp.matrix(n + m, n + m)
        for i in range(m):
            for j, c in enumerate(f):
                rows[i, i + j] = c
        for i in range(n):
            for j, c in enumerate(g):
                rows[m + i, i + j] = c
        return mp.nint(mp.det(rows))

    def text(p):
        return "+".join(f"({c})*x**{len(p) - 1 - i}" for i, c in enumerate(p))

    return f"resultant({text(f)}, {text(g)}, x)", value(sylvester, "")


def periodic():
    name = pick(["sin", "cos", "tan"])
    a, b, c = pick([1, 2, 3, 4]), whole(-4, 4), whole(-4, 4)
    low, high = pick([(0, 2), (0, 1), (-1, 1), (0, 4), (1, 3)])
    tiny = mpf(10) ** -12

    def short(t):
        return mp.nstr(mp.chop(mp.re(t), 1e-12), 10)

    def expected():
        d = b * b - 4 * a * c
        for v in (
            {(-b + sign * mp.sqrt(d)) / (2 * a) for sign in (1, -1)} if d >= 0 else ()
        ):
            if name == "tan":
                first, period = [mp.atan(v)], mp.pi
            elif abs(v) > 1:
                continue
            else:
                first = [mp.acos(v), -mp.acos(v)]
                if name == "sin":
                    first = [mp.asin(v), mp.pi - mp.asin(v)]
                period = 2 * mp.pi
            for t in (t + k * period for t in first for k in range(-6, 7)):
                if low * mp.pi - tiny <= t < high * mp.pi - tiny:
                    yield short(t)

    def judge(text):
        if text == "EmptySet":
            found = set()
        elif text.startswith("{"):
            # (commas also stand between the arguments of a function)
            depth, parts = 0, [""]
            for c in text[1:-1]:
                depth += (c in "([") - (c in ")]")
                parts = (
                    [*parts, ""]
                    if c == "," and not depth
                    else [*parts[:-1], parts[-1] + c]
                )
            found = {short(known.read(part.strip())) for part in parts}
        else:
            return mpf(0), None
        return mpf(0), mpf(found != set(expected()))

    f = f"{a}*{name}(x)**2+({b})*{name}(x)+({c})"
    return f"solveset({f}, x, Interval.Ropen({low}*pi, {high}*pi))", (judge, "")


def hull(shift):
    def half(points):
        h = []
        for p in points:
            while len(h) > 1:
                (ax, ay), (bx, by) = h[-2:]
                if (bx - ax) * (p[1] - ay) - (by - ay) * (p[0] - ax) > 0:
                    break
                h.pop()
            h.append(p)
        return h[:-1]

    while True:
        x, y = whole(-4, 4) + shift, whole(-4, 4)
        points = sorted({(x + whole(-4, 4), y + whole(-4, 4)) for _ in range(7)})
        corners = half(points) + half(points[::-1])
        if len(corners) > 2:
            return corners


def polygons():
    p, q = hull(0), hull(pick([17, 20, -18]))
    a, b = (f"Polygon({', '.join(map(str, corners))})" for corners in (p, q))
    return f"{a}.distance({b})", distance(p, q)


def bernoulli():
    n = whole(0, 40)
    return f"bernoulli(Float({n}))", value(
        lambda: mp.bernoulli(n) if n != 1 else mpf(0.5), ""
    )


def normal():
    n = whole(3, 5)
    mean, deviation = ([whole(low, 4) for _ in range(n)] for low in (-3, 1))
    at, point = sorted(rng.sample(range(n), 2)), [whole(-2, 2), whole(-2, 2)]
    variances = ", ".join(str(d * d) for d in deviation)
    lines = [
        f"X = MultivariateNormal('X', {mean}, diag({variances}))",
        f"marginal_distribution(X, X[{at[0]}], X[{at[1]}])({point[0]}, {point[1]})",
    ]
    parts = list(zip(at, point, strict=True))
    return lines, value(
        lambda: mp.fprod(mp.npdf(t, mean[i], deviation[i]) for i, t in parts), ""
    )


def pole():
    name, f = pick([("coth", mp.coth), ("csch", mp.csch)])
    other, g = pick(
        [
            ("1", lambda z: 1),
            ("exp(x)", mp.exp),
            ("1/x", lambda z: 1 / z),
            ("cos(2*x)", lambda z: mp.cos(2 * z)),
            ("csch(x)", mp.csch),
            ("1/(x+2)", lambda z: 1 / (z + 2)),
            ("coth(3*x)", lambda z: mp.coth(3 * z)),
        ]
    )
    a, p = whole(1, 7), pick([1, 2])
    return f"residue({name}({a}*x**{p})*{other}, x, 0)", residue(
        lambda z: f(a * z**p) * g(z), 0.3
    )


def real_place(f, *places):
    """One of the places where f is real, a random one else."""
    for _ in range(50):
        x = pick(places) if places else mpf(whole(-400, 400)) / 97
        try:
            y = f(x)
        except (ZeroDivisionError, ValueError):
            continue
        if abs(mp.im(y)) < 1e-15 and 1e-6 < abs(y) < 1e6:
            return mp.nstr(x, 15)
    return "0.3"


def sloped(text, f):
    return f"integrate({text}, x)", integrates(f, real_place(f))


def nonzero(n):
    return pick([-1, 1]) * whole(1, n)


def polynomial(degree):
    c = [nonzero(5), *(whole(-5, 5) for _ in range(degree))]
    text = "+".join(f"({a})*x**{degree - k}" for k, a in enumerate(c))
    return f"({text})", lambda x: mp.polyval(c, x)


def cubic():
    (p, f), (q, g), (r, h) = (
        polynomial(whole(0, 2)),
        polynomial(3),
        pick([("1", lambda x: 1), polynomial(2)]),
    )
    return sloped(f"{p}/({q}*{r})", lambda x: f(x) / (g(x) * h(x)))


def root_of_square():
    (a, b), n, m = small(), whole(-4, 3), pick([-3, -1, 1, 3])
    return sloped(
        f"x**{n}*({a}*x**2+{b})**(S({m})/2)",
        lambda x: x**n * (a * x * x + b) ** (mpf(m) / 2),
    )


def root_of_line():
    a, b, c, d = nonzero(5), whole(-5, 5), nonzero(5), whole(-5, 5)
    line, root = f"({a}*x+{b})", lambda x: mp.sqrt(a * x + mpf(b))
    other, g = pick(
        [
            (f"x**{(n := whole(1, 3))}", lambda x: x**n),
            (f"log({c}*x+{d})", lambda x: mp.log(c * x + mpf(d))),
            (f"exp({a}*x+{b})", lambda x: mp.exp(a * x + b)),
            (f"1/({c}*x+{d})", lambda x: 1 / (c * x + mpf(d))),
        ]
    )
    return sloped(f"sqrt{line}*{other}", lambda x: root(x) * g(x))


def ends(f):
    low = whole(-3, 4)
    high = low + whole(1, 4)
    halves = [mpf(k) / 2 for k in range(2 * low, 2 * high + 1)]
    return f"(x, {low}, {high})", area(f, *halves), low, high


def far_numbers():
    """Numbers up to 100: the pieces of an answer change far out."""
    a, b, n = nonzero(3), whole(-100, 100), whole(1, 3)
    c, d = pick([1, 1, 2]), whole(-100, 100)
    line = lambda x: a * x + mpf(b)
    text, f = pick(
        [
            (f"x**{n}*sqrt({a}*x+{b})", lambda x: x**n * mp.sqrt(line(x))),
            (f"x**{n}/sqrt({a}*x+{b})", lambda x: x**n / mp.sqrt(line(x))),
            (f"x*({a}*x+{b})**(-S(1)/3)", lambda x: x * line(x) ** (-mpf(1) / 3)),
            (
                f"sqrt({a}*x+{b})/({c}*x+{d})",
                lambda x: mp.sqrt(line(x)) / (c * x + mpf(d)),
            ),
            (
                f"sqrt({a}*x+{b})*log({c}*x+{d})",
                lambda x: mp.sqrt(line(x)) * mp.log(c * x + mpf(d)),
            ),
            (f"sqrt(x**2+{b * b + 1})/x", lambda x: mp.sqrt(x * x + b * b + 1) / x),
        ]
    )
    if pick([0, 1]):
        return f"integrate({text}, x)", integrates(
            f, real_place(f, *(mpf(k) * 1.0137 for k in range(-250, 251, 7)))
        )
    low = whole(-120, 90)
    high = low + whole(5, 60)
    try:
        inside = [f(low + (high - low) * mpf(k) / 200) for k in range(201)]
    except ZeroDivisionError:
        return far_numbers()
    if any(abs(mp.im(y)) > 0 or abs(y) > 1e7 for y in inside):
        return far_numbers()
    pieces = [low + (high - low) * mpf(k) / 8 for k in range(9)]
    return f"integrate({text}, (x, {low}, {high}))", area(f, *pieces)


def faint_tangent():
    """As area_of_tangent, over more poles and with a small or large factor."""
    size, c = pick([1, 1000, 10**5]), whole(-5, 5)
    over = pick([True, False])
    low = whole(-3, 2)
    high = low + whole(2, 12)
    if pick([0, 1]):
        f = lambda x: 1 / (mpf(3) + 2 * mp.sin(x))
        text = "1/(3+2*sin(x))"
    else:
        low = pick([-3, 1, 2]) if c else 1
        low, high = (-2, 3) if low < 0 else (low, pick([4, 5, 6]))
        f = lambda x: (
            (x - c) / (1 - mp.cos(x)) if low > 0 else (x - c) / (1 + mp.cos(x))
        )
        text = f"(x-({c}))/(1{'-' if low > 0 else '+'}cos(x))"
    g = lambda x: f(x) / size if over else f(x) * size
    halves = [mpf(k) / 2 for k in range(2 * low, 2 * high + 1)]
    return f"integrate({text}{'/' if over else '*'}{size}, (x, {low}, {high}))", area(
        g, *halves
    )


def log_over_line():
    a, b, c, d = whole(1, 5), whole(0, 5), nonzero(5), whole(-5, 5)
    f = lambda x: mp.log(a * x + mpf(b)) / (c * x + mpf(d))
    limits, judge, low, high = ends(f)
    if a * low + b < 0 or low <= -mpf(d) / c <= high:
        return log_over_line()
    return f"integrate(log({a}*x+{b})/({c}*x+{d}), {limits})", judge


def area_of_root():
    a, b, c, d = nonzero(3), whole(-9, 9), whole(1, 5), whole(0, 5)
    f = lambda x: mp.sqrt(a * x + mpf(b)) * mp.log(c * x + mpf(d))
    limits, judge, low, high = ends(f)
    if min(a * low + b, a * high + b, c * low + d) < 0:
        return area_of_root()
    return f"integrate(sqrt({a}*x+{b})*log({c}*x+{d}), {limits})", judge


def area_of_tangent():
    c, sign = whole(-2, 4), pick([1, -1])
    name, trig = pick([("sin", mp.sin), ("cos", mp.cos)])
    bars, size = pick([("", lambda x: x), ("Abs", abs)])
    f = lambda x: size(x - c) / (1 + sign * trig(x))
    limits, judge, low, high = ends(f)
    if (
        min(1 + sign * trig(low + (high - low) * mpf(k) / 400) for k in range(401))
        < 0.005
    ):
        return area_of_tangent()
    return f"integrate({bars}(x-({c}))/(1+({sign})*{name}(x)), {limits})", judge


def inverse_of_square():
    (a, b, c), k = (whole(1, 4), whole(-4, 4), nonzero(5)), pick([2, 2, 2, 3])
    l, m = whole(-3, 3), nonzero(4)
    t = pick([0.6, 1.9, 2.9])
    poles = lambda s: (l * s + m) / (a * s * s + b * s + c) ** k
    return (
        f"inverse_laplace_transform(({l}*x+{m})/({a}*x**2+{b}*x+{c})**{k}, x, t)",
        value(
            lambda: (
                mp.re(
                    mp.quad(
                        lambda u: (
                            poles(7 * mp.expj(u))
                            * mp.exp(7 * mp.expj(u) * t)
                            * 7
                            * mp.expj(u)
                        ),
                        [k * mp.pi / 12 for k in range(25)],
                    )
                )
                / (2 * mp.pi)
            ),
            "the integral round all poles",
            t=t,
        ),
    )


def equation_with_root():
    a, b, n = nonzero(5), whole(1, 6), whole(1, 4)
    x = mpf(whole(5, 95)) / 100 * (mpf(b) / abs(a))
    return (
        f"dsolve(x*f(x).diff(x) + {n}*f(x) - sqrt({a}*x + {b}), f(x))",
        solves(lambda x, y, dy: x * dy + n * y - mp.sqrt(a * x + b), x),
    )


CASES = [
    cubic, root_of_square, root_of_line, far_numbers, faint_tangent, log_over_line, area_of_root, area_of_tangent,
    inverse_of_square, equation_with_root,
    shifted_inverse, three_halves, shifted_power, power_over_sum, gauss, logarithm, bessel, delta,
    inverse_secant, close_to_whole, resultant, periodic, polygons, bernoulli, normal, pole,
]  # fmt: skip


def verdict(m, text):
    try:
        wrong, _, found = known.verdict(m, text)
    except Exception:  # noqa: BLE001
        return "no verdict"
    return "no verdict" if isinstance(found, str) else "wrong" if wrong else "right"


def main():
    count, chosen = int(sys.argv[2]), sys.argv[3:]
    cases = [c for c in CASES if not chosen or c.__name__ in chosen]
    todo = []
    for k in range(count):
        case = cases[k % len(cases)]
        call, judge = case()
        *before, call = [call] if isinstance(call, str) else call
        todo.append(known.Mistake(case.__name__, "", call, judge, "", before=before))
    table, bad = collections.Counter(), 0
    for m, old, new in zip(
        todo, *(known.ask_rsympy(todo, on) for on in (False, True)), strict=True
    ):
        a, b = verdict(m, old), verdict(m, new)
        table[m.name, a, b, "same" if old == new else "changed"] += 1
        if b == "wrong" or a == "right" and b != "right":
            bad += 1
            print("WRONG", *m.before, m.call, "=>", new[:300], "| before:", old[:300])
        elif a == "right" and old != new or b == "no verdict" and a != b:
            print("look at", *m.before, m.call, "=>", new[:300], "| before:", old[:300])
    for row, n in sorted(table.items()):
        print(f"{row[0]:16} {row[1]:10} -> {row[2]:10} {row[3]:8} {n}")
    return bad


if __name__ == "__main__":
    sys.exit(bool(main()))
