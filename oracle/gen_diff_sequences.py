"""Differential vectors for rsympy-core's `sympy.discrete`,
`sympy.series.sequences`, `sympy.series.fourier` and `sympy.series.formal`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_sequences.py

Writes oracle/diff/core_sequences.json, replayed by
crates/rsympy-core/tests/diff_sequences.rs. A series or sequence is never an
argument: the vectors hold what to build it from (`sequence(seq, limits)`,
the parts of a FourierSeries, the function of an fps), as these classes keep
state beside their args. Answers are recorded as text, the encoding of
exprenc.py and `str`, with Dummies renumbered by first appearance.

Most calls of `fps` need `cancel` or `apart`, so what a FormalPowerSeries does
is tested on series made from their parts.
"""

import re

from sympy import (E, Eq, Function, I, Mod, Piecewise, Rational, S, Symbol,
                   Tuple, atan, cos, cosh, exp, factorial, log, oo, pi, sin,
                   sinh, sqrt, sstr, symbols)
from sympy.discrete.convolutions import (convolution, convolution_fft,
                                         convolution_fwht, convolution_ntt,
                                         convolution_subset, covering_product,
                                         intersecting_product)
from sympy.discrete.recurrences import linrec
from sympy.discrete.transforms import (fft, fwht, ifft, ifwht, intt,
                                       inverse_mobius_transform,
                                       mobius_transform, ntt)
from sympy.series.formal import (FormalPowerSeries, exp_re, fps, hyper_re,
                                 rational_algorithm, rational_independent,
                                 simpleDE)
from sympy.series.fourier import FourierSeries, fourier_series
from sympy.series.sequences import (RecursiveSeq, SeqAdd, SeqFormula, SeqMul,
                                    SeqPer, sequence)

from exprenc import _Encoder, vector, write

x, y, z, a, b, n, k, m = symbols("x y z a b n k m")
i = Symbol("i", integer=True)
f, r = Function("f"), Function("r")
half = Rational(1, 2)

_DUMMY = re.compile(r"Dummy\(('(?:[^'\\]|\\.)*')(.*?), dummy_index=(\d+)\)")


def canon(text):
    """Renumbers the Dummies in `text` by first appearance."""
    seen = {}

    def sub(match):
        name, rest, index = match.groups()
        number = seen.setdefault((name, index), len(seen))
        return f"Dummy({name}{rest}, dummy_index={number})"

    return _DUMMY.sub(sub, text)


def render(v):
    """The text of an answer."""
    if isinstance(v, (list, tuple)):
        return "[" + "; ".join(map(render, v)) + "]"
    if v is None or isinstance(v, (int, str)):
        return str(v)
    return _Encoder({"order": "none"}).doprint(v) + " ~ " + sstr(v)


def main():
    vectors = []

    def add(op, args, fn, **params):
        vectors.append(vector(op, args, lambda *v: canon(render(fn(*v))),
                              **params))

    # -- discrete -----------------------------------------------------------
    lists = [
        [], [3], [1, 2, 3], [5, -7, 0, 2, 9], [S.Half, Rational(2, 3), 4],
        [x, y, z], [x + 1, 2 * y, x * z, -3], [1 + 2 * I, 3 - I, I],
        [sqrt(2), pi, 1, 0, 2, 7],
    ]
    for op, fn in [("fft", fft), ("ifft", ifft), ("fwht", fwht),
                   ("ifwht", ifwht)]:
        for seq in lists:
            add(op, [Tuple(*seq)], lambda s, g=fn: g(list(s)))
    for op, fn in [("fft", fft), ("ifft", ifft)]:
        for seq in lists[1:5]:
            add(op, [Tuple(*seq)], lambda s, g=fn: g(list(s), 7), dps=7)
    for op, fn in [("ntt", ntt), ("intt", intt)]:
        for seq in ([], [4], [1, 2, 3], [5, -7, 100, 2, 9]):
            for prime in (3 * 2**8 + 1, 19 * 2**10 + 1, 7, 15):
                add(op, [Tuple(*seq), prime],
                    lambda s, p, g=fn: g([int(t) for t in s], p))
    for op, fn in [("mobius_transform", mobius_transform),
                   ("inverse_mobius_transform", inverse_mobius_transform)]:
        for seq in lists:
            for subset in (True, False):
                add(op, [Tuple(*seq)],
                    lambda s, g=fn, u=subset: g(list(s), subset=u),
                    subset=subset)
    pairs = [([], []), ([2], [3, 4]), ([1, 2, 3], [4, 5, 6, 7]),
             ([half, 3], [x, Rational(5, 3), 1]), ([x, y], [z, a, b]),
             ([1 + I, 2], [I, 3, 4 - I])]
    for op, fn in [("convolution_fft", convolution_fft),
                   ("convolution_fwht", convolution_fwht),
                   ("convolution_subset", convolution_subset),
                   ("covering_product", covering_product),
                   ("intersecting_product", intersecting_product)]:
        for u, v in pairs:
            add(op, [Tuple(*u), Tuple(*v)],
                lambda s, t, g=fn: g(list(s), list(t)))
    for u, v in pairs[:3]:
        add("convolution_ntt", [Tuple(*u), Tuple(*v), 19 * 2**10 + 1],
            lambda s, t, p: convolution_ntt([int(w) for w in s],
                                            [int(w) for w in t], p))
    for u, v in pairs:
        for opts in ({}, {"cycle": 2}, {"cycle": 3}, {"cycle": -1},
                     {"dyadic": True}, {"subset": True}, {"dps": 5},
                     {"dyadic": True, "subset": True},
                     {"dyadic": True, "cycle": 2}):
            add("convolution", [Tuple(*u), Tuple(*v)],
                lambda s, t, o=opts: convolution(list(s), list(t), **o),
                **opts)
    for coeffs, init in [([1, 1], [0, 1]), ([2, -1, half], [1, x, 3]),
                         ([x, y], [a, b]), ([1, 2, 3], [1]), ([], [])]:
        for at in (0, 1, 2, 5, 11):
            add("linrec", [Tuple(*coeffs), Tuple(*init), at],
                lambda c, s, w: linrec(list(c), list(s), w))

    # -- sequences ------------------------------------------------------------
    seqs = [
        (Tuple(1, 2, 3), Tuple(n, 0, oo)),
        (Tuple(x, y), Tuple(n, 0, 5)),
        (Tuple(1, 2), Tuple(n, 2, oo)),
        (Tuple(a, n, 3), Tuple(n, -oo, 4)),
        (n**2, Tuple(n, 0, oo)),
        (n**2, Tuple(n, 1, 6)),
        (n**2, Tuple(n, -oo, 3)),
        (x * n + y, Tuple(n, 0, 10)),
        (k**2, Tuple(k, 0, oo)),
        (Tuple(1, 2), Tuple(n, 8, 9)),
        (S.Zero, Tuple(n, 0, oo)),
    ]
    odd = [
        (n**2, Tuple(0, 5)), (Tuple(1, 2), Tuple(0, 5)), (x * n, Tuple(0, 5)),
        (n**2, Tuple(n, 5, 0)), (n**2, Tuple(n, -oo, oo)),
        (n**2, Tuple(2, 0, 3)), (n**2, Tuple(n)), (n**2, Tuple(n, m, m + 3)),
        (Tuple(1, x, 2), Tuple(1, 1)), (Tuple(), Tuple(n, 0, 3)),
        (n**2, Tuple(n, half, 4)), (i**2, Tuple(i, 0, 5)),
    ]
    for args in seqs + odd:
        add("sequence", list(args), sequence)
        for name in ("gen", "interval", "start", "stop", "length",
                     "variables"):
            add("property", list(args),
                lambda s, t, w=name: getattr(sequence(s, t), w), name=name)
        for at in (0, 1, 4, -3, 100, half, x):
            add("coeff", [*args, S(at)],
                lambda s, t, w: sequence(s, t).coeff(w))
            add("_ith_point", [*args, S(at)],
                lambda s, t, w: sequence(s, t)._ith_point(w))
        for c in (S(2), x, S.Zero):
            add("coeff_mul", [*args, c],
                lambda s, t, w: sequence(s, t).coeff_mul(w))
        add("neg", list(args), lambda s, t: -sequence(s, t))
        for lo, hi, step in ((None, 4, None), (1, 5, 2), (3, 0, -1)):
            add("slice", list(args),
                lambda s, t, w=slice(lo, hi, step): sequence(s, t)[w],
                lo=lo, hi=hi, step=step)
    for u in seqs:
        for v in seqs:
            args = [*u, *v]
            for op, fn in (("+", lambda p, q: p + q), ("-", lambda p, q: p - q),
                           ("*", lambda p, q: p * q)):
                add("binary", args,
                    lambda s, t, u, v, g=fn: g(sequence(s, t), sequence(u, v)),
                    symbol=op)
    for cls in (SeqAdd, SeqMul):
        for u, v, w in zip(seqs, seqs[4:], seqs[3:]):
            for evaluate in (True, False):
                def build(*p, c=cls, e=evaluate):
                    s = c(sequence(*p[:2]), sequence(*p[2:4]),
                          sequence(*p[4:]), evaluate=e)
                    return [s, s.interval, s[:4]]
                add(cls.__name__, [*u, *v, *w], build, evaluate=evaluate)
    recurrences = [
        (f(n - 1) + f(n - 2), (0, 1), 0), (f(n - 1) + f(n - 2), (), 0),
        (n * f(n - 1) + x, (1,), 3), (2 * f(n - 2) - n, (a, b), 1),
        (f(n - 1), (1, 2), 0), (f(n + 1), (1,), 0), (f(2 * n), (1,), 0),
        (f(n - k), (1,), 0), (f(n - 3) * f(n - 1), (1, 1, 2), 0),
    ]
    for rec, initial, start in recurrences:
        def build(rec, yn, var, init, start):
            init = tuple(init) or None
            s = RecursiveSeq(rec, yn, var, init, start)
            # (the terms a sequence has worked out can change later ones)
            fresh = RecursiveSeq(rec, yn, var, s.initial, start)
            return [s, s.initial, s.recurrence, s.interval, s[:7],
                    fresh.coeff(9)]
        add("recursive", [rec, f(n), n, Tuple(*initial), S(start)], build)
    for bad in ([f(n - 1), n, n], [f(n - 1), f(n), S(2)], [f(n - 1), f(k), n]):
        add("recursive", [*bad, Tuple(1), S.Zero],
            lambda rec, yn, var, init, start:
            [RecursiveSeq(rec, yn, var, tuple(init), start)])

    # -- fourier ----------------------------------------------------------------
    parts = [
        (x, Tuple(x, -pi, pi), S.Zero, S.Zero, 2 * (-1)**(n + 1) / n),
        (x**2, Tuple(x, -pi, pi), pi**2 / 3, 4 * (-1)**n / n**2, S.Zero),
        (y * x, Tuple(x, 0, 2), y, 1 / n, y / n**2),
    ]
    fourier_ops = {
        "truncate": lambda s: [s.truncate(w) for w in (1, 3, 5)],
        "sigma_approximation": lambda s: [s.sigma_approximation(w)
                                          for w in (1, 3)],
        "shift": lambda s: s.shift(3),
        "shift_y": lambda s: s.shift(y),
        "shift_x": lambda s: s.shift(x),
        "shiftx": lambda s: s.shiftx(half),
        "shiftx_x": lambda s: s.shiftx(x + 1),
        "scale": lambda s: s.scale(2),
        "scalex": lambda s: s.scalex(3),
        "neg": lambda s: -s,
        "properties": lambda s: [s.function, s.x, *s.period, s.a0,
                                 s.interval, s.start, s.stop, s.length, s.L],
        "terms": lambda s: [s[w] for w in range(4)],
        "add_x": lambda s: s + x,
        "add_y": lambda s: s + y,
    }
    for expr, limits, a0, an, bn in parts:
        for op, fn in fourier_ops.items():
            def build(expr, limits, a0, an, bn, g=fn):
                an, bn = (SeqFormula(w, (n, 1, oo)) for w in (an, bn))
                return g(FourierSeries(expr, limits, (a0, an, bn)))
            add("fourier", [expr, limits, a0, an, bn], build, name=op)
    finite = [
        (sin(x), Tuple(x, -pi, pi)), (sin(x) + 3 * cos(2 * x), Tuple(x, -pi, pi)),
        (y * cos(3 * x) + 2, Tuple(x, 0, 2 * pi)),
        (cos(pi * x) - sin(3 * pi * x) / 2, Tuple(x, -1, 1)),
    ]
    add("finite_fourier", [y, Tuple(x, -pi, pi)],
        lambda e, w: fourier_series(e, tuple(w)), name="self")
    for expr, limits in finite:
        for op in ("truncate", "shift", "shiftx", "scale", "scalex",
                   "properties"):
            add("finite_fourier", [expr, limits],
                lambda e, w, g=fourier_ops[op]: g(fourier_series(e, tuple(w))),
                name=op)
    for expr, limits in [(sin(x), Tuple(x, 0)), (sin(x), Tuple(x, 0, oo)),
                         (sin(x), Tuple(2, 0, 3))]:
        add("finite_fourier", [expr, limits],
            lambda e, w: fourier_series(e, tuple(w)), name="self")

    # -- formal -----------------------------------------------------------------
    functions = [
        exp(x), exp(2 * x), exp(x**2), x * exp(x), sin(x), cos(x), sin(x**2),
        sinh(x), cosh(x), log(1 + x), log(1 - x), atan(x), exp(x) + cos(x),
        x**2 + 1, x**3 * sin(x), 1 / (1 - x), 1 / x, x**2, y * exp(x),
        sin(x + y), 2 * x**2 * exp(x), S(3), y, x + exp(-x), sqrt(1 + x),
    ]
    formal_ops = {
        "self": lambda s: s,
        "truncate": lambda s: [s.truncate(), s.truncate(3)],
        "polynomial": lambda s: [s.polynomial(w) for w in (1, 4, 7)],
        "terms": lambda s: [s[w] for w in range(6)],
        "properties": lambda s: [s.function, s.x, s.x0, s.dir, s.interval,
                                 s.start, s.stop, s.length, s.infinite],
        "diff": lambda s: s.diff(x),
        "diff_y": lambda s: s.diff(y),
        "integrate": lambda s: s.integrate(x),
        "neg": lambda s: -s,
        "mul": lambda s: s * 3,
        "mul_y": lambda s: y * s,
        "add_x": lambda s: s + x**2,
        "coeff_bell": lambda s: s.coeff_bell(3),
        "leading": lambda s: s.as_leading_term(x),
    }
    # (function, x0, dir, ak, xk, ind), over k from 0
    odd_k = 2 * k + 1
    series = [
        (exp(x), S.Zero, S.One, 1 / factorial(k), x**k, S.Zero),
        (sin(x), S.Zero, S.One, (-1)**k / factorial(odd_k), x**odd_k, S.Zero),
        (cos(x), S.Zero, S.One, (-1)**k / factorial(2 * k), x**(2 * k),
         S.Zero),
        (x + y * exp(2 * x), S.Zero, S.One, y * 2**k / factorial(k), x**k, x),
        (log(1 + x), S.Zero, S.One,
         Piecewise((0, Eq(k, 0)), ((-1)**(k + 1) / k, True)), x**k, S.Zero),
        (exp(x), S.One, S.One, E / factorial(k), (x - 1)**k, S.Zero),
        (1 / (1 - x) + 1, S.Zero, S.NegativeOne, S.One, x**k, S.One),
        (1 / x + exp(x), S.Zero, S.One, 1 / factorial(k), x**k, 1 / x),
        (exp(1 / x), oo, S.One, 1 / factorial(k), x**(-k), S.Zero),
        (cosh(x**2), S.Zero, S.One,
         Piecewise((1 / factorial(k / 2), Eq(Mod(k, 2), 0)), (0, True)),
         x**k, S.Zero),
    ]

    def make(function, x0, direction, ak, xk, ind):
        ak, xk = (SeqFormula(w, (k, 0, oo)) for w in (ak, xk))
        return FormalPowerSeries(function, x, x0, direction, (ak, xk, ind))

    for part in series:
        for op, fn in formal_ops.items():
            add("formal", list(part), lambda *w, g=fn: g(make(*w)), name=op)
    for u in series:
        for v in series:
            for op, fn in (("+", lambda p, q: p + q), ("-", lambda p, q: p - q)):
                add("formal_binary", [*u, *v],
                    lambda *w, g=fn: g(make(*w[:6]), make(*w[6:])), symbol=op)
            for op in ("product", "compose"):
                def build(*w, name=op):
                    s = getattr(make(*w[:6]), name)(make(*w[6:]), x, 6)
                    return [s, s.truncate(4), s.f, s.g, s.interval, s.ind]
                add("formal_pair", [*u, *v], build, name=op)

        def build(*w):
            s = make(*w).inverse(x, 6)
            return [s, s.truncate(4), s.f, s.g, s.interval, s.ind]
        add("formal_inverse", list(u), build)
    add("formal_inverse_term", list(series[0]),
        lambda *w: make(*w).inverse(x, 6)[2])
    for e in functions:
        add("fps", [e, x, S.Zero, S.One], fps, name="self")
    for e in functions[:12]:
        for x0, direction in ((S.One, 1), (S.Zero, -1), (oo, 1), (-oo, 1)):
            add("fps", [e, x, x0, S(direction)],
                lambda *w: (lambda s: [s, s.truncate(4)]
                            if hasattr(s, "ak") else s)(fps(*w)),
                name="self_truncate")
    for terms in ([x, x**2, 2 * x], [sin(x), cos(x), 3 * sin(x)], [],
                  [x * exp(x), exp(x), y * exp(x), S.One, S(4)]):
        add("rational_independent", [Tuple(*terms)],
            lambda t: rational_independent(list(t), x))
    for e in functions[:11]:
        add("simpleDE", [e], lambda e: [list(w) for w in simpleDE(e, x, f)
                                        if w is not None][:2])
    for e in (sin(x), y, exp(x), x**2 + x):
        add("rational_algorithm", [e],
            lambda e: rational_algorithm(e, x, k, 3))
    for de in (-f(x) + f(x).diff(x), f(x) + f(x).diff(x, 2),
               x * f(x) + f(x).diff(x), x**2 * f(x).diff(x, 3) - y * f(x)):
        add("exp_re", [de], lambda w: exp_re(w, r, k))
        add("hyper_re", [de], lambda w: hyper_re(w, r, k))

    write("sequences", vectors,
          "sympy.discrete, sympy.series.sequences, .fourier and .formal")


if __name__ == "__main__":
    main()
