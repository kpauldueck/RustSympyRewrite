"""Generate the differential vectors of sympy/functions/special.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python .venv/bin/python oracle/gen_diff_special.py

Writes oracle/diff/mpf_special.json (mpmath's special functions, replayed by
crates/rsympy-mpf/tests/diff_special.rs).

An mpf vector is {"f": name, "a": args, "p": prec, "o": result}: the value
of mpmath's function `name`, with a `derivative` as the last argument, from a
fresh state; "hyper" takes [ap, bq, z] and "meijerg" [an, ap, bm, bq, z, r].
An mpf is [sign, "man", exp, bc], an mpc {"c": [mpf, mpf]}, an int
{"i": "n"} and an exception {"e": "ClassName"}.
"""

import json
import pathlib
import random

from mpmath import mp
from mpmath.libmp import from_man_exp

import exprenc

DIFF = pathlib.Path(__file__).parent / "diff"


# ---------------------------------------------------------------------------
# mpmath
# ---------------------------------------------------------------------------


def enc_mpf(t):
    return [t[0], str(int(t[1])), t[2], t[3]]


def enc_num(x):
    if isinstance(x, int):
        return {"i": str(x)}
    x = mp.convert(x)
    if hasattr(x, "_mpc_"):
        return {"c": [enc_mpf(t) for t in x._mpc_]}
    return enc_mpf(x._mpf_)


MPF = {
    "Li": lambda z: mp.li(z, offset=True),
    "gammainc_regularized": lambda z, a, b: mp.gammainc(z, a, b, regularized=True),
    "betainc_regularized": lambda *a: mp.betainc(*a, regularized=True),
    "hyper": lambda ap, bq, z: mp.hyper(ap, bq, z),
    "meijerg": lambda an, ap, bm, bq, z, r: mp.meijerg([an, ap], [bm, bq], z, r),
}
DERIVATIVE = {"besselj": 2, "bessely": 2, "airyai": 1, "airybi": 1}


def mpf_call(name, args):
    f = MPF.get(name) or getattr(mp, name)
    if name in DERIVATIVE and len(args) > DERIVATIVE[name]:
        return f(*args[:-1], derivative=args[-1])
    return f(*args)


def mpf_vec(name, args, prec):
    """Run mpmath's function from a fresh state."""
    exprenc.reset_mpmath()
    mp.prec = prec
    v = {
        "f": name,
        "a": [[enc_num(y) for y in x] if isinstance(x, list) else enc_num(x) for x in args],
        "p": prec,
    }
    try:
        v["o"] = enc_num(mpf_call(name, args))
    except Exception as e:  # noqa: BLE001 - the class name is the answer
        v["o"] = {"e": type(e).__name__}
    finally:
        mp.prec = 53
    return v


class Args:
    """Random arguments of the special functions."""

    def __init__(self, rng):
        self.rng = rng

    def real(self, hi=4):
        """A dyadic number below about 2**hi."""
        bits = self.rng.choice([1, 2, 3, 5, 8, 20, 53, 80])
        man = self.rng.getrandbits(bits) | (1 << (bits - 1))
        x = from_man_exp(man, self.rng.randint(-3, hi) - bits)
        return mp.make_mpf(x) * self.rng.choice([1, 1, -1])

    def third(self):
        """A rational at 53 or 80 bits."""
        r = self.rng
        with mp.workprec(r.choice([53, 80])):
            return mp.mpf(r.randint(-9, 9)) / r.choice([2, 3, 4, 5, 7])

    def int(self, lo=-5, hi=9):
        return mp.mpf(self.rng.randint(lo, hi))

    def comp(self, hi=3):
        r = self.rng
        re = r.choice([mp.zero, self.real(hi), self.real(hi), self.int(-3, 3)])
        im = r.choice([mp.zero, self.real(hi), self.real(hi), self.int(-3, 3)])
        return mp.mpc(re, im)

    def any(self, hi=4):
        """An argument: mostly finite reals."""
        r = self.rng.random()
        if r < 0.05:
            return self.rng.choice([mp.inf, -mp.inf, mp.nan])
        if r < 0.25:
            return self.comp(hi)
        if r < 0.45:
            return self.int()
        if r < 0.6:
            return self.third()
        return self.real(hi)

    def param(self):
        """A parameter: mostly small rationals and ints."""
        r = self.rng.random()
        if r < 0.4:
            return self.int(-3, 5)
        if r < 0.7:
            return self.third()
        if r < 0.8:
            return self.comp(1)
        return self.real(2)


# name: how many vectors, and what draws the arguments
MPF_ARGS = {
    "erf": (12, lambda a: [a.any()]),
    "erfc": (12, lambda a: [a.any()]),
    "erfi": (12, lambda a: [a.any(3)]),
    "erfinv": (10, lambda a: [a.real(0)]),
    "ei": (12, lambda a: [a.any(6)]),
    "e1": (12, lambda a: [a.any(6)]),
    "expint": (25, lambda a: [a.param(), a.any()]),
    "li": (10, lambda a: [a.any()]),
    "Li": (6, lambda a: [a.any()]),
    "ci": (12, lambda a: [a.any(6)]),
    "si": (12, lambda a: [a.any(6)]),
    "chi": (12, lambda a: [a.any()]),
    "shi": (12, lambda a: [a.any()]),
    "fresnels": (12, lambda a: [a.any(3)]),
    "fresnelc": (12, lambda a: [a.any(3)]),
    "gammainc": (30, lambda a: [a.param(), a.any()] + ([a.any()] if a.rng.random() < 0.5 else [])),
    "gammainc_regularized": (12, lambda a: [a.param(), a.any(), a.any()]),
    "betainc": (14, lambda a: [a.param(), a.param(), a.any(1), a.any(1)]),
    "betainc_regularized": (10, lambda a: [a.param(), a.param(), a.real(0), a.real(0)]),
    "beta": (10, lambda a: [a.param(), a.param()]),
    "besselj": (30, lambda a: [a.param(), a.any(5)] + ([a.rng.randint(0, 2)] if a.rng.random() < 0.2 else [])),
    "bessely": (25, lambda a: [a.param(), a.any(5)]),
    "besseli": (20, lambda a: [a.param(), a.any(5)]),
    "besselk": (20, lambda a: [a.param(), a.any(5)]),
    "hankel1": (12, lambda a: [a.param(), a.any(4)]),
    "hankel2": (12, lambda a: [a.param(), a.any(4)]),
    "airyai": (20, lambda a: [a.any(4), a.rng.randint(0, 1)]),
    "airybi": (20, lambda a: [a.any(4), a.rng.randint(0, 1)]),
    "besseljzero": (4, lambda a: [abs(a.third()), a.rng.randint(1, 5)]),
    "besselyzero": (4, lambda a: [abs(a.third()), a.rng.randint(1, 5)]),
    "hyp0f1": (12, lambda a: [a.param(), a.any(5)]),
    "hyp1f1": (20, lambda a: [a.param(), a.param(), a.any(5)]),
    "hyp2f1": (40, lambda a: [a.param(), a.param(), a.param(), a.any(2)]),
    "hyperu": (20, lambda a: [a.param(), a.param(), a.any(4)]),
    "appellf1": (8, lambda a: [a.param(), a.param(), a.param(), a.param(), a.real(-1), a.real(-1)]),
    "bernpoly": (16, lambda a: [a.rng.randint(0, 20), a.any(4)]),
    "eulerpoly": (16, lambda a: [a.rng.randint(0, 20), a.any(4)]),
    "bell": (14, lambda a: [a.rng.choice([a.param(), a.int(0, 9)]), a.any(2)]),
    "zeta": (40, lambda a: [a.any(4)] + ([a.param()] + ([a.rng.randint(0, 3)] if a.rng.random() < 0.3 else []) if a.rng.random() < 0.7 else [])),
    "altzeta": (14, lambda a: [a.any(4)]),
    "polylog": (30, lambda a: [a.param(), a.any(2)]),
    "lerchphi": (12, lambda a: [a.real(0), a.param(), a.param()]),
    "stieltjes": (6, lambda a: [a.rng.randint(0, 6)] + ([abs(a.third()) + 1] if a.rng.random() < 0.5 else [])),
    "ellipk": (12, lambda a: [a.any(3)]),
    "ellipe": (30, lambda a: [a.any(3)] + ([a.any(1)] if a.rng.random() < 0.6 else [])),
    "ellipf": (16, lambda a: [a.any(3), a.any(1)]),
    "ellippi": (24, lambda a: [a.real(1), a.real(2), a.real(0)] if a.rng.random() < 0.6 else [a.any(0), a.any(0)]),
    "hermite": (12, lambda a: [a.param(), a.any(3)]),
    "gegenbauer": (14, lambda a: [a.param(), a.param(), a.any(2)]),
    "jacobi": (14, lambda a: [a.param(), a.param(), a.param(), a.any(2)]),
    "laguerre": (12, lambda a: [a.param(), a.param(), a.any(3)]),
    "legendre": (12, lambda a: [a.param(), a.any(2)]),
    "legenp": (12, lambda a: [a.param(), a.param(), a.any(1)]),
    "chebyt": (12, lambda a: [a.param(), a.any(2)]),
    "chebyu": (12, lambda a: [a.param(), a.any(2)]),
    "spherharm": (14, lambda a: [a.int(0, 4), a.int(-4, 4), a.real(2), a.real(2)]),
    "hyper": (40, lambda a: [[a.param() for _ in range(a.rng.randint(0, 3))], [a.param() for _ in range(a.rng.randint(0, 3))], a.any(1)]),
    "meijerg": (24, lambda a: [[a.param() for _ in range(a.rng.randint(0, 1))], [a.param() for _ in range(a.rng.randint(0, 1))], [a.param() for _ in range(a.rng.randint(1, 2))], [a.param() for _ in range(a.rng.randint(0, 1))], a.any(1), mp.one]),
}


# The draws (name, index) that take mpmath seconds, or forever
MPF_SLOW = {
    ("gammainc", 6), ("polylog", 15), ("ellippi", 14), ("hyper", 14),
    ("hyper", 31), ("meijerg", 6), ("meijerg", 19),
}


def mpf_vectors():
    rng = random.Random(20251223)
    args = Args(rng)
    out = []
    for name, (n, draw) in MPF_ARGS.items():
        for i in range(n):
            mp.prec = 53
            a = draw(args)
            prec = rng.choice([53, 53, 53, 15, 80, 113, 200])
            if (name, i) not in MPF_SLOW:
                out.append(mpf_vec(name, a, prec))
    return out


def dump(name, vectors):
    text = "[\n" + ",\n".join(json.dumps(v, separators=(",", ":")) for v in vectors) + "\n]\n"
    (DIFF / name).write_text(text)
    print(f"{name}: {len(vectors)} vectors")


if __name__ == "__main__":
    dump("mpf_special.json", mpf_vectors())
