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
from sympy_mistakes import distance, laplace, residue, value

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


CASES = [
    shifted_inverse, three_halves, shifted_power, power_over_sum, gauss, logarithm, bessel, delta,
    inverse_secant, resultant, periodic, polygons, bernoulli, normal, pole,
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
