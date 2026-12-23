"""Vectors for sympy.holonomic and sympy.integrals.intpoly.

Every vector is one call of a SymPy function, a method (`f` is `.name`) or an
operator (`f` is its sign) on random arguments, written with the texts of
oracle/suite/codec.py: `a` are the arguments, `k` those by keyword and `r`
is the result. Before each call SymPy is in a fresh state, and the arguments
are read back from their texts, as Rust reads them.

By hand, for a throwaway comparison with other arguments:
    ... gen_diff_holonomic.py --seed 7 --times 10 --out /tmp/x.json
    RSYMPY_HOLONOMIC=/tmp/x.json cargo test -p rsympy-core --test diff_holonomic
"""

import argparse
import json
import operator
import pathlib
import random
import signal
import sys
import warnings

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "suite"))

import codec  # noqa: E402
import exprenc  # noqa: E402
from sympy import (  # noqa: E402
    QQ, RR, ZZ, Ci, Float, I, Integer, Point, Polygon, Rational, Segment2D, Shi, Si, asinh, besselj, cos, cosh, erf, erfc,
    erfi, exp, hyper, log, meijerg, pi, sin, sinc, sinh, sqrt, symbols, tan)
from sympy.holonomic.holonomic import (  # noqa: E402
    DifferentialOperators, HolonomicFunction, expr_to_holonomic)
from sympy.holonomic.recurrence import HolonomicSequence, RecurrenceOperators  # noqa: E402
from sympy.polys.rings import PolyElement  # noqa: E402

H = "sympy.holonomic.holonomic."
N = "sympy.holonomic.recurrence."
P = "sympy.integrals.intpoly."
SIGNS = {"+": operator.add, "-": operator.sub, "*": operator.mul, "/": operator.truediv,
         "**": operator.pow, "==": operator.eq, "neg": operator.neg}
R = random.Random()
x, y, z, a = symbols("x y z a")
n = symbols("n", integer=True)


class TooSlow(BaseException):
    pass


_plain = codec._structured


def _sorted(v, p):
    """As `codec._structured`; the terms of a PolyElement, a dict, in sorted order."""
    if isinstance(v, PolyElement):
        terms = sorted(dict.items(v), key=lambda t: t[0])
        terms = codec._tuple(f"({tuple(m)!r}, {codec._elem_text(c, p)})" for m, c in terms)
        return f"PolyElement_({codec._ring_text(v.ring, p)}, {terms})"
    return _plain(v, p)


codec._structured = _sorted


def expire(*_):
    raise TooSlow


class Out:
    def __init__(self, limit, longest):
        self.vectors, self.seen, self.left_out = [], set(), {}
        self.limit, self.longest = limit, longest

    def add(self, f, *args, **kw):
        c = codec.Codec()
        texts = [c.text(v) for v in args]
        keywords = {k: c.text(v) for k, v in kw.items()}
        key = json.dumps([f, texts, keywords])
        if key in self.seen:
            return
        self.seen.add(key)
        read = lambda t: codec.decode({"expr": t})  # noqa: E731
        codec.OBJECTS.clear()
        exprenc.fresh_state()
        args = [read(t) for t in texts]
        kw = {k: read(t) for k, t in keywords.items()}
        exprenc.fresh_state()
        v = {"f": f, "a": texts}
        if keywords:
            v["k"] = keywords
        signal.setitimer(signal.ITIMER_PROF, self.limit)
        try:
            if f in SIGNS:
                func = SIGNS[f]
            else:
                func = getattr(args.pop(0), f[1:]) if f[0] == "." else codec.resolve(f)
            r = func(*args, **kw)
            signal.setitimer(signal.ITIMER_PROF, 0)
            v["r"] = codec.Codec().text(r)
        except TooSlow:
            return
        except codec.Unencodable as exc:
            self.left_out[f, str(exc)] = 1
            return
        except Exception as exc:  # noqa: BLE001: the exception is the answer
            v["r"] = {"error": type(exc).__name__}
        finally:
            signal.setitimer(signal.ITIMER_PROF, 0)
        if len(json.dumps(v)) < self.longest:
            self.vectors.append(v)


# ---------------------------------------------------------------------------

def number(k=QQ):
    p = R.choice([0, 0, 1, 1, 1, 2, 3, -1, -2, 5])
    return Integer(p) if k is ZZ or R.random() < 0.7 else Rational(p, R.choice([2, 3, 4]))


def polynomial(k, x, degree=2):
    if k.is_Composite and R.random() < 0.4:
        return a*x**R.randint(0, degree) + number()
    return sum(number(k)*x**i for i in range(R.randint(0, degree) + 1))


def base():
    return R.choice([QQ, QQ, QQ, ZZ, QQ.frac_field(a)])


def operator_in(d, k, x, order=2):
    """A random operator with the shift or derivative `d`."""
    while True:
        r = sum((polynomial(k, x)*d**i for i in range(R.randint(1, order) + 1)), 0*d)
        if any(r.listofpoly[1:]):
            break
    # (without zeros at the end)
    while not r.listofpoly[-1]:
        r = type(r)(r.listofpoly[:-1], r.parent)
    return r


def differential(order=2, k=None):
    k = k or base()
    return operator_in(DifferentialOperators(k.old_poly_ring(x), "Dx")[1], k, x, order), k


def value():
    return R.choice([0, 1, 1, 2, -1, Integer(3), Rational(1, 2), Rational(-2, 3), sqrt(2), Integer(0)])


def function(k=None, conditions=True, regular=False):
    d, k = differential(k=k)
    if regular and d.is_singular(0):
        return function(k, conditions, regular)
    if not conditions or R.random() < 0.15:
        return HolonomicFunction(d, x), k
    n = d.order + R.choice([0, 0, 0, 1, -1])
    y0 = [value() for _ in range(max(1, n))]
    return HolonomicFunction(d, x, R.choice([0, 0, 0, 1]), y0), k


def operators(o):
    d, k = differential()
    e, _ = differential(k=k)
    for f in "+", "-", "*":
        o.add(f, d, e)
    o.add("==", d, e)
    o.add("==", d, d)
    c = R.choice([polynomial(k, x), number(k), R.randint(-3, 3), x])
    for f in "+", "-", "*":
        o.add(f, d, c)
        o.add(f, c, d)
    o.add("**", d, R.randint(0, 3))
    o.add("/", d, R.choice([Integer(2), Rational(2, 3), x, 3]))
    o.add("neg", d)
    o.add(".is_singular", d, R.choice([0, 1, Integer(0), Rational(1, 2), -1]))
    o.add("sympy.printing.str.sstr", d)


def recurrences(o):
    k = base()
    s = RecurrenceOperators(k.old_poly_ring(n), "Sn")[1]
    d, e = operator_in(s, k, n), operator_in(s, k, n)
    for f in "+", "-", "*":
        o.add(f, d, e)
        o.add(f, d, polynomial(k, n))
        o.add(f, R.choice([polynomial(k, n), 2]), d)
    o.add("**", d, R.randint(0, 3))
    o.add("**", s, R.randint(0, 3))
    o.add("==", d, d)
    o.add("sympy.printing.str.sstr", d)
    u0 = [value() for _ in range(R.randint(0, 3))]
    q = HolonomicSequence(d, u0)
    o.add(N + "HolonomicSequence", d, u0)
    o.add("==", q, HolonomicSequence(d, u0[:1]))
    o.add("sympy.printing.str.sstr", q)


def functions(o):
    f, k = function()
    g, _ = function(k)
    for s in "+", "-", "*":
        o.add(s, f, g)
    o.add("*", f, R.choice([x, x + 1, Integer(3), 2, x**2]))
    o.add("==", f, g)
    o.add("neg", f)
    o.add("**", f, R.randint(0, 2))
    o.add(".diff", f)
    o.add(".integrate", f, x)
    o.add(".integrate", f, (x, 0, 1), initcond=True)
    o.add(".composition", f, R.choice([x**2, 2*x, x + 1, sqrt(x), 1/x]))
    o.add(".composition", f, x**2 + x, 1, [1, 2])
    o.add(".change_x", f, y)
    o.add(".shift_x", f, R.choice([1, -1, Integer(2)]))
    for m in "degree", "is_singularics", "_have_init_cond", "_indicial":
        o.add("." + m, f)
    o.add("sympy.printing.str.sstr", f)


def series(o):
    f, _ = function(R.choice([QQ, QQ, ZZ]))
    o.add(".to_sequence", f)
    o.add(".to_sequence", f, lb=False)
    o.add(".series", f)
    o.add(".series", f, n=R.randint(2, 9), coefficient=True)
    o.add(".to_hyper", f)
    o.add(".to_meijerg", f)
    g, _ = function(QQ, regular=True)
    o.add(".series", g, n=8)
    o.add(".evalf", g, R.choice([1, Rational(1, 3), Float(0.4), -1]))
    o.add(".evalf", g, [Rational(1, 10), Rational(1, 5)], derivatives=True)
    o.add(".evalf", g, R.choice([[1, 2], [0.1, 0.3]]), method="Euler")
    o.add(".evalf", g, Rational(1, 2), h=R.choice([0.1, 0.01]))
    o.add(".change_ics", g, 1)


KNOWN = [sin, cos, exp, log, erf, erfc, erfi, sinh, cosh, sinc, Si, Ci, Shi]


def expression():
    c = R.choice([Integer(1), Integer(2), Rational(1, 2), Integer(-3)])
    kind = R.randint(0, 9)
    if kind < 3:
        return R.choice(KNOWN)(R.choice([x, c*x, x**2, x + 1]))
    if kind == 3:
        return sum(number()*x**i for i in range(4)) + x
    if kind == 4:
        return (x + number())/(x**2 + c)
    if kind == 5:
        return (x*R.choice([1, x, x + 1]) + number())**Rational(R.choice([1, -1, 3]), R.choice([2, 3]))
    if kind == 6:
        return R.choice(KNOWN)(x)*R.choice(KNOWN)(x)
    if kind == 7:
        return R.choice(KNOWN)(x) + c*R.choice([x, x**2, exp(x), sqrt(x), 1/x])
    if kind == 8:
        return R.choice([besselj(0, x), asinh(x), sqrt(x)*sin(x), tan(x), exp(x)/x, sin(x)**2, exp(-x**2)*x])
    return R.choice([a*x + 1, x**2 + a, sin(a*x), exp(x)*a, x/a, 1.5*x + 2, 0.5*exp(x), x**0.5, I*x, pi + x])


def conversions(o):
    e = expression()
    o.add(H + "expr_to_holonomic", e, x)
    o.add(H + "expr_to_holonomic", expression(), x, x0=R.choice([1, 2, Rational(1, 2)]))
    o.add(H + "expr_to_holonomic", expression(), x, initcond=False)
    o.add(H + "expr_to_holonomic", expression(), x, lenics=R.randint(1, 4))
    o.add(H + "expr_to_holonomic", expression(), x, x0=1, y0=[1, 2])
    o.add(H + "expr_to_holonomic", expression(), x, domain=R.choice([QQ, ZZ, RR]))
    p = [R.choice([1, 2, Rational(1, 2), Rational(3, 2), Rational(1, 3)]) for _ in range(3)]
    q = R.randint(0, 2)
    o.add(H + "from_hyper", hyper(p[:R.randint(0, q + 1)], p[:q], R.choice([x, x**2, -x/2])))
    o.add(H + "from_meijerg", meijerg(((), p[:1]), ([0], [R.choice([0, Rational(1, 2)])]), x), initcond=False)
    o.add(H + "from_meijerg", meijerg(((), ()), ([0], R.choice([[], [Rational(1, 2)]])), R.choice([x, x**2/4])))
    try:
        h = expr_to_holonomic(e, x)
    except Exception:  # noqa: BLE001
        return
    for m in "to_sequence", "to_hyper", "to_meijerg", "series":
        o.add("." + m, h)
    o.add(".evalf", h, R.choice([Rational(3, 2), 1]))
    o.add(".integrate", h, x)
    o.add(".diff", h)


def corner(big=4):
    return R.choice([R.randint(-big, big), R.randint(-big, big), Rational(R.randint(-5, 5), 2)])


def monomials(gens):
    c = R.choice([1, 1, 2, -3, Rational(1, 2)])
    return c*x**R.randint(0, 2)*y**R.randint(0, 2)*(z**R.randint(0, 2) if z in gens else 1)


def polytopes(o):
    while True:
        poly = Polygon(*[(corner(), corner()) for _ in range(R.choice([3, 3, 4, 5]))])
        if isinstance(poly, Polygon):
            break
    e = sum(monomials((x, y)) for _ in range(R.randint(1, 3)))
    o.add(P + "polytope_integrate", poly, e)
    o.add(P + "polytope_integrate", poly, R.choice([1, Integer(1), 0]))
    o.add(P + "polytope_integrate", poly, monomials((x, y)), clockwise=True)
    o.add(P + "polytope_integrate", poly, [x, x*y, e, Integer(1)], max_degree=R.randint(1, 3))
    o.add(P + "polytope_integrate", poly, max_degree=2)
    o.add(P + "hyperplane_parameters", poly)
    o.add(P + "point_sort", poly)
    o.add(P + "point_sort", list(poly.vertices), clockwise=False)
    planes = [((R.randint(-3, 3), R.randint(-3, 3)), R.randint(-3, 3)) for _ in range(3)]
    o.add(P + "polytope_integrate", planes, monomials((x, y)))
    o.add(P + "intersection", planes[0], planes[1], "plane2D")
    s, t = poly.sides[:2]
    o.add(P + "intersection", s, t, "segment2D")
    o.add(P + "best_origin", planes[0][0], planes[0][1], s, e)
    for f in e, monomials((x, y, z)), 3:
        o.add(P + "decompose", f)
        o.add(P + "decompose", f, separate=True)
    o.add(P + "strip", monomials((x, y)) + 0*x)
    o.add(P + "norm", R.choice([(corner(), corner()), [1, 2, 3], Point(corner(), corner())]))
    o.add(P + "gradient_terms", R.randint(0, 3), R.choice([2, 3]))
    # a box that was sheared, or a tetrahedron
    k, m, n = R.randint(1, 3), R.randint(1, 4), R.randint(-1, 2)
    if R.random() < 0.5:
        v = [(i*k + n*l, j*m, l*2) for i in (0, 1) for j in (0, 1) for l in (0, 1)]
        solid = [v, [2, 6, 7, 3], [3, 7, 5, 1], [7, 6, 4, 5], [1, 5, 4, 0], [3, 1, 0, 2], [0, 4, 6, 2]]
    else:
        solid = [[(0, 0, 0), (k, 0, n), (0, m, 0), (0, 0, 3)], [0, 2, 1], [0, 1, 3], [0, 3, 2], [1, 2, 3]]
    o.add(P + "polytope_integrate", solid, monomials((x, y, z)))
    o.add(P + "polytope_integrate", solid, 1)
    o.add(P + "polytope_integrate", solid, max_degree=R.randint(1, 2))
    o.add(P + "hyperplane_parameters", solid[1:], solid[0])


AREAS = [(operators, 7), (recurrences, 5), (functions, 8), (series, 8), (conversions, 14), (polytopes, 7)]


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--times", type=int, default=1)
    p.add_argument("--out", default=str(HERE / "diff" / "core_holonomic.json"))
    p.add_argument("--only")
    args = p.parse_args()
    warnings.simplefilter("ignore")
    signal.signal(signal.SIGPROF, expire)
    codec._global_names()
    o = Out(1.0, 7000)
    for area, times in AREAS:
        if args.only and area.__name__ not in args.only.split(","):
            continue
        for i in range(times*args.times):
            R.seed(f"{area.__name__} {args.seed} {i}")
            area(o)
    for (f, why) in o.left_out:
        print("left out", f, why, file=sys.stderr)
    body = [json.dumps(v, ensure_ascii=False) for v in o.vectors]
    pathlib.Path(args.out).write_text("[\n" + ",\n".join(body) + "\n]\n")
    print(f"wrote {args.out} ({len(body)} vectors)")


if __name__ == "__main__":
    main()
