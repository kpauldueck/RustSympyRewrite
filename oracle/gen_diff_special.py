"""Generate the differential vectors of sympy/functions/special.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python .venv/bin/python oracle/gen_diff_special.py

Writes oracle/diff/mpf_special.json (mpmath's special functions, replayed by
crates/rsympy-mpf/tests/diff_special.rs) and oracle/diff/core_special.json
(the classes of sympy.functions.special, replayed by
crates/rsympy-core/tests/diff_special.rs).

An mpf vector is {"f": name, "a": args, "p": prec, "o": result}: the value
of mpmath's function `name`, with a `derivative` as the last argument, from a
fresh state; "hyper" takes [ap, bq, z] and "meijerg" [an, ap, bm, bq, z, r].
An mpf is [sign, "man", exp, bc], an mpc {"c": [mpf, mpf]}, an int
{"i": "n"} and an exception {"e": "ClassName"}.

The core vectors are written through oracle/exprenc.py: the calls SymPy's own
tests make, random draws of each operation of OPS on each class with arguments
that suit it, and assumption facts. An outcome with Dummies in it is recorded
as text in which these are numbered by appearance ("text"). With arguments

    gen_diff_special.py --stress SEED COUNT DIR

it writes only COUNT random core vectors, to DIR/core_special.json (run the
test with RSYMPY_DIFF_DIR=DIR).
"""

import json
import os
import pathlib
import random
import re
import signal
import sys
import warnings

import sympy as sp
from mpmath import mp
from mpmath.libmp import from_man_exp
from sympy import (E, Float, Function, I, Integer, Rational, S, Symbol, exp,
                   exp_polar, log, oo, pi, polar_lift, sqrt, symbols, zoo)
from sympy.functions.special import (bessel, beta_functions, bsplines,
                                     elliptic_integrals, error_functions,
                                     hyper as hyper_module, mathieu_functions,
                                     polynomials, singularity_functions,
                                     spherical_harmonics, zeta_functions)

import exprenc
import gen_diff_elementary as el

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


# ---------------------------------------------------------------------------
# the classes
# ---------------------------------------------------------------------------

MODULES = (bessel, beta_functions, elliptic_integrals, error_functions, hyper_module,
           mathieu_functions, polynomials, singularity_functions, spherical_harmonics,
           zeta_functions)
HEADS = {
    name: c for mod in MODULES for name, c in sorted(vars(mod).items())
    if isinstance(c, type) and issubclass(c, sp.Function) and c.__module__ == mod.__name__
    and name not in ("HyperRep", "TupleParametersBase", "BesselBase", "SphericalBesselBase",
                     "SphericalHankelBase", "AiryBase", "FresnelIntegral", "TrigonometricIntegral",
                     "MathieuBase", "OrthogonalPolynomial")}
# what these functions gave the gamma functions and the Bernoulli numbers
HEADS |= {c.__name__: c for c in (
    sp.lowergamma, sp.uppergamma, sp.polygamma, sp.loggamma, sp.bernoulli, sp.harmonic, sp.euler,
    sp.functions.combinatorial.numbers.andre, sp.genocchi)}
# exprenc knows `from sympy import *` only
_OTHER = {c.__name__: c for c in HEADS.values()} | {"TupleArg": hyper_module.TupleArg}
exprenc._NS.update({k: c for k, c in _OTHER.items() if k not in exprenc._NS})
exprenc._RAW_NS.update({k: exprenc._raw(c) for k, c in _OTHER.items()
                        if k not in exprenc._RAW_NS})

DUMMY = re.compile(r"dummy_index=(-?\d+)")


def text(e):
    """`e`, or its encoding with the Dummies numbered by appearance."""
    if isinstance(e, tuple):
        return tuple(map(text, e))
    if isinstance(e, int) or e in (sp.true, sp.false):
        # some properties are Python bools or ints
        return bool(e) if isinstance(e, (bool, sp.Basic)) else Integer(e)
    if not isinstance(e, sp.Basic) or not e.atoms(sp.Dummy):
        return e
    seen = {}
    out = DUMMY.sub(lambda m: f"dummy_index={seen.setdefault(m[1], len(seen) + 1)}",
                    exprenc._Encoder({"order": "none"}).doprint(e))
    # classes outside `from sympy import *` with their module, as rsympy does
    return re.sub(r"(?<![\w.])(\w+)\(", lambda m: (
        f"{_OTHER[m[1]].__module__}.{m[0]}" if m[1] in _OTHER and not hasattr(sp, m[1])
        else m[0]), out)


def rewrite(e, target):
    f = getattr(e, "_eval_rewrite_as_" + target, None)
    return None if f is None else text(f(*e.args))


PROPERTIES = ("eta", "radius_of_convergence", "convergence_statement", "nu", "delta")
OPS = {
    **{k: el.OPS[k] for k in ("subs", "pow")},
    "call": lambda *a, cls, **kw: text(HEADS[cls](*a, **kw)),
    "conjugate": lambda e: text(e.conjugate()),
    "as_real_imag": lambda e, deep=True: text(e.as_real_imag(deep=deep)),
    "fdiff": lambda e, i: text(e.fdiff(int(i))),
    "diff": lambda e, v: text(e.diff(v)),
    "doit": lambda e: text(e.doit()),
    "inverse": lambda e: e.inverse().__name__,
    "rewrite": rewrite,
    "expand": lambda e, how, **hints: text(sp.sympify(el.EXPANDERS[how](e, **hints))),
    "expand_func": lambda e: text(sp.expand_func(e)),
    "evalf": lambda e, n: e.evalf(n),
    "property": lambda e, name: text(getattr(e, name)),
    "get_period": lambda e: e.get_period(),
    "integrand": lambda e, v: e.integrand(v),
    "bspline": lambda t, v, d, n: bsplines.bspline_basis(d, tuple(t), n, v),
    "spline": lambda xs, ys, v, d: bsplines.interpolating_spline(d, v, tuple(xs), tuple(ys)),
    "random_complex_number": lambda _: sp.core.random.random_complex_number(),
    "verify_numerically": sp.core.random.verify_numerically,
    "test_derivative_numerically": sp.core.random.test_derivative_numerically,
    "doit_numerically": lambda e, v, z0: sp.Derivative(e, v).doit_numerically(z0),
    "taylor_term": lambda e, *previous, cls, n: HEADS[cls].taylor_term(n, e, *previous),
    "comp": sp.core.numbers.comp,
    "jn_zeros": lambda e, n: sp.Tuple(*sp.jn_zeros(e, n)),
}
# SymPy's methods that return None where there is nothing to expand or
# differentiate: rsympy has no expression for that
_OPS = dict(OPS)


def _expression(op):
    def run(*args, **params):
        rv = _OPS[op](*args, **params)
        if rv is None:
            raise LookupError  # (left out)
        return rv
    return run


OPS |= {op: _expression(op) for op in ("fdiff", "expand", "expand_func")}
UNKNOWN = {sp.AccumBounds, sp.Range, sp.Order, sp.WildFunction}
TEST_FILES = ["special.tests.test_" + t for t in (
    "bessel", "beta_functions", "bsplines", "elliptic_integrals", "error_functions", "hyper",
    "mathieu", "singularity_functions", "spec_polynomials", "spherical_harmonics", "zeta_functions")]
# series, limits, integrals and simplification, or slow
SLOW = ("series", "leading_term", "limits", "limit", "integra", "simplify", "expand_func", "besselsimp",
        "meromorphic", "10_dimensions", "bspline", "eval_nseries", "hyperrep", "derivatives", "expint",
        "lerchphi_expansion", "hyper_unpolarify")

x, y, z = symbols("x y z")
p = Symbol("p", positive=True)
q = Symbol("q", negative=True)
r = Symbol("r", real=True)
t = Symbol("t", imaginary=True)
n = Symbol("n", integer=True)
k = Symbol("k", integer=True, nonnegative=True)
m = Symbol("m", integer=True, positive=True)
w = Symbol("w", polar=True)
nn = Symbol("nn", nonnegative=True)
f = Function("f")
half = Rational(1, 2)

INTEGERS = [Integer(v) for v in (0, 0, 1, 1, 2, 2, 3, 4, 5, -1, -1, -2, -3)]
NUMBERS = INTEGERS + [half, -half, Rational(3, 2), Rational(-3, 2), Rational(5, 2), Rational(1, 3),
                      Rational(-7, 3), Rational(11, 4), Float("0.5"), Float("1.25"), Float("-2.5")]
BIG = [oo, -oo, zoo, S.NaN, I*oo]
ARGUMENTS = NUMBERS + [
    I, -I, 2*I, 1 + I, 2 - 3*I, pi, -pi/2, E, sqrt(2), I*pi, x, -x, 2*x, I*x, -I*x, x + 1, x - 2, x**2, 1/x,
    x*y, x + y, 3*x - y, p, q, r, t, n, k, m, nn, w, -p, I*r, p + r, r + I, x + I*y, f(x), sqrt(x), exp(x), log(x),
    x**3, sqrt(x**2), polar_lift(x), polar_lift(-1), polar_lift(I), exp_polar(I*pi)*x, exp_polar(2*I*pi)*x,
    exp_polar(-I*pi)*p, exp_polar(4*I*pi)*z, -exp_polar(I*pi/2)*x, exp_polar(I*pi), 2*x**3, (2*x**2)**3,
    -2*x**half, sp.cos(x)]
ORDERS = NUMBERS + [x, y, n, n, k, k, m, -n, -m, n + 1, n - 1, k + half, n + half, x + 1, -x, 2*n, p, q, r, t, I, w]
PARAMETERS = NUMBERS + [x, y, p, r, n, k, x + 1, y - 1, half + n, 2*x, I, sqrt(2)]
KINDS = {"n": ORDERS, "z": ARGUMENTS, "a": PARAMETERS}
SHAPES = {
    **{c: ("nz",) for c in ("besselj", "bessely", "besseli", "besselk", "hankel1", "hankel2", "jn", "yn", "hn1",
                            "hn2", "_besseli", "_besselk", "expint", "polylog", "legendre", "hermite",
                            "hermite_prob", "laguerre", "chebyshevt", "chebyshevu", "chebyshevt_root", "chebyshevu_root", "HyperRep_power1",
                            "HyperRep_power2", "HyperRep_sqrts1", "HyperRep_sqrts2", "HyperRep_cosasin",
                            "HyperRep_sinasin")},
    **{c: ("z",) for c in ("airyai", "airybi", "airyaiprime", "airybiprime", "erf", "erfc", "erfi", "erfinv",
                           "erfcinv", "Ei", "li", "Li", "Si", "Ci", "Shi", "Chi", "fresnels", "fresnelc", "_erfs",
                           "_eis", "elliptic_k", "riemann_xi", "HyperRep_log1", "HyperRep_atanh", "HyperRep_asin1",
                           "HyperRep_asin2", "HyperRep_log2")},
    "erf2": ("zz",), "erf2inv": ("zz",), "elliptic_f": ("zz",), "elliptic_e": ("z", "zz"),
    "elliptic_pi": ("zz", "zzz"), "beta": ("a", "aa", "aa"), "betainc": ("aazz",),
    "betainc_regularized": ("aazz",), "marcumq": ("naz", "nzz"), "assoc_legendre": ("nnz",),
    "assoc_laguerre": ("naz",), "gegenbauer": ("naz",), "jacobi": ("naaz",), "Ynm": ("nnzz",), "Znm": ("nnzz",),
    "zeta": ("n", "na"), "dirichlet_eta": ("n", "na"), "lerchphi": ("zna",), "stieltjes": ("n", "na"),
    "lowergamma": ("nz",), "uppergamma": ("nz",), "polygamma": ("na",), "loggamma": ("a",),
    **{c: ("n", "na") for c in ("bernoulli", "harmonic", "euler", "genocchi")}, "andre": ("n",),
    "SingularityFunction": ("zan",), "appellf1": ("aaaazz",),
    "mathieus": ("aaz",), "mathieuc": ("aaz",), "mathieusprime": ("aaz",), "mathieucprime": ("aaz",),
}
TARGETS = {
    name: sorted({a[17:] for a in dir(c) if a.startswith("_eval_rewrite_as_")})
    for name, c in HEADS.items()}


class Draw:
    """Random operations on random expressions of these classes."""

    def __init__(self, seed):
        self.rng = random.Random(seed)

    def args(self, name):
        rng = self.rng
        if name == "hyper":
            tup = [sp.Tuple(*(rng.choice(PARAMETERS) for _ in range(rng.randint(0, 3)))) for _ in range(2)]
            return (*tup, rng.choice(ARGUMENTS))
        if name == "meijerg":
            tup = [sp.Tuple(*(rng.choice(PARAMETERS) for _ in range(rng.randint(0, 2)))) for _ in range(4)]
            return (*tup, rng.choice(ARGUMENTS))
        plain = rng.random() < 0.35  # numbers only, for evalf and eval
        pool = {c: NUMBERS if plain else KINDS[c] for c in "nza"}
        return tuple(rng.choice(BIG if rng.random() < 0.04 else pool[c])
                     for c in rng.choice(SHAPES[name]))

    def vector(self, vs, name):
        """Adds one or two vectors for the class `name`."""
        rng = self.rng
        args = self.args(name)
        cls = HEADS[name]
        vs.add("call", *args, cls=name)
        exprenc.fresh_state()
        try:
            e = cls(*args, evaluate=False) if rng.random() < 0.6 else cls(*args)
        except Exception:  # noqa: BLE001: recorded above
            return
        if not isinstance(e, sp.Expr) or e.has(S.NaN):
            return
        ops = ["expand_func", "expand", "fdiff", "diff", "conjugate", "as_real_imag", "doit", "subs", "evalf"]
        ops += ["rewrite"] * 5 * bool(TARGETS[name]) + ["evalf"] * 3 * (not e.free_symbols)
        if name in ("hyper", "meijerg"):
            ops += ["property"] * 3 + ["get_period", "integrand"] * (name == "meijerg")
        op = rng.choice(ops)
        if op == "rewrite" and type(e) is cls:
            vs.add(op, e, target=rng.choice(TARGETS[name]))
        elif op == "expand":
            vs.add(op, e, how="expand", **{rng.choice(["complex", "func", "power_base", "mul"]): True})
        elif op == "fdiff" and type(e) is cls:
            vs.add(op, e, rng.randint(1, len(e.args) + (rng.random() < 0.1)))
        elif op == "diff":
            vs.add(op, e, rng.choice(sorted(e.free_symbols, key=str) or [x]))
        elif op == "subs":
            v = rng.choice(sorted(e.free_symbols, key=str) or [x])
            vs.add(op, e, v, rng.choice(NUMBERS + [y, 2*y, -y, I]))
        elif op == "evalf":
            vs.add(op, e, n=rng.choice([15, 15, 15, 5, 30, 50]))
        elif op == "property" and type(e) is cls:
            vs.add(op, e, name=rng.choice(PROPERTIES[:3] if name == "hyper" else PROPERTIES[3:]))
        elif op == "get_period":
            vs.add(op, e)
        elif op == "integrand" and type(e) is cls:
            vs.add(op, e, rng.choice([x, Symbol("s")]))
        elif op in ("expand_func", "conjugate", "as_real_imag", "doit"):
            vs.add(op, e)

    def spline(self, vs):
        rng = self.rng
        d = rng.randint(0, 3)
        knots = sorted(rng.sample(range(-4, 9), d + rng.randint(2, 4)))
        vs.add("bspline", sp.Tuple(*knots), rng.choice([x, r]), d, rng.randint(-1, len(knots) - d - 1))
        xs = sorted(rng.sample(range(-4, 9), rng.randint(2, 5)))
        ys = [rng.choice(NUMBERS[:20]) for _ in xs]
        vs.add("spline", sp.Tuple(*xs), sp.Tuple(*ys), x, sp.Integer(rng.randint(1, 3)))


ONLY = os.environ.get("ONLY", "").split()  # classes, for a closer look


class Late(BaseException):
    """An operation takes SymPy too long."""


def late(*_):
    raise Late


def stress(seed, count, where):
    """COUNT random vectors, without those SymPy takes over two seconds for."""
    warnings.simplefilter("ignore")
    signal.signal(signal.SIGVTALRM, late)
    vs = el.Vectors(OPS, UNKNOWN)
    draw = Draw(seed)
    names = [c for c in sorted(HEADS) if not ONLY or c in ONLY]
    while len(vs.out) < count:
        signal.setitimer(signal.ITIMER_VIRTUAL, 2)
        try:
            draw.vector(vs, draw.rng.choice(names))
        except Late:
            pass
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)
    exprenc.DIFF = pathlib.Path(where)
    exprenc.write("special", vs.out, "a throwaway comparison")


FACT_ARGS = [x, p, r, n, k, m, q, w, k + half, Integer(3), Integer(-2), half, I*r, Float("1.25")]


def fact_exprs(rng):
    """Two expressions of each class, mostly unevaluated."""
    out = []
    for name in sorted(HEADS):
        if name in ("hyper", "meijerg"):
            continue
        for _ in range(2):
            args = [rng.choice(FACT_ARGS) for _ in rng.choice(SHAPES[name])]
            exprenc.fresh_state()
            try:
                out.append(HEADS[name](*args, evaluate=False))
            except Exception:  # noqa: BLE001
                pass
    return [e for i, e in enumerate(out) if e not in out[:i]]


def taylor_vectors(vs):
    for cls in ("erf", "erfc", "erfi", "fresnels", "fresnelc", "airyai", "airybi"):
        for n in (-1, 0, 1, 2, 3, 4, 7):
            for e in (x, 2 * y, Integer(3), sp.I * x):
                vs.add("taylor_term", e, cls=cls, n=n)
            if n >= 0:
                vs.add("taylor_term", x, y, x**2, 3 * x, cls=cls, n=n)
                vs.add("taylor_term", x, y, x**2, cls=cls, n=n)


def bessel_vectors(vs):
    """The elementary functions in terms of Bessel functions, and `euler`
    at Floats with an imaginary part."""
    for name in ("sin", "cos", "tan", "cot", "sec", "csc", "sinc"):
        target = "jn" if name == "sinc" else "besselj"
        for e in (x, 2 * p, x + y, Integer(3), Rational(1, 2), I * r, sqrt(2) * x):
            vs.add("rewrite", getattr(sp, name)(e, evaluate=False), target=target)
    for n in (0, 1, 2, 3, 4, 12, 13, 30):
        for e in (0.1 + 0.2 * I, 1 + 0.5 * I, 2.5 * I, Float("1.5", 30) + Float(2, 10) * I, 1e30 * I):
            vs.add("call", Integer(n), e, cls="euler")


def numerical_vectors(vs):
    """The number checks of `sympy.core.random`, and `comp`."""
    x, y = sp.symbols("x y")
    vs.add("random_complex_number", Integer(0))
    same = [
        (sp.sin(x) ** 2 + sp.cos(x) ** 2, Integer(1)),
        (sp.gamma(x + 1), x * sp.gamma(x)),
        (sp.erf(x), 1 - sp.erfc(x)),
        (sp.besselj(Rational(1, 2), x), sp.sqrt(2 / (sp.pi * x)) * sp.sin(x)),
        (sp.zeta(x), sp.dirichlet_eta(x)),
        (sp.hyper([1, 2], [3], x), sp.exp(x)),
        (sp.exp(x + y), sp.exp(x) * sp.exp(y)),
        (sp.sqrt(x**2), x),
    ]
    for f, g in same:
        vs.add("verify_numerically", f, g)
        vs.add("comp", f.subs(x, 2).subs(y, 1), g.subs(x, 2).subs(y, 1).n())
    for f in (
        sp.sin(x),
        x**x,
        sp.log(x) / x,
        sp.erf(x),
        sp.gamma(x),
        sp.besselj(2, x),
        sp.fresnels(x),
        sp.polylog(2, x / 4),
        sp.Ei(x),
        sp.elliptic_k(x / 9),
    ):
        vs.add("test_derivative_numerically", f, x)
        for z0 in (Rational(1, 3), Float(0.7), sp.pi / 4 + sp.I / 5):
            vs.add("doit_numerically", f, x, z0)
    vs.add("doit_numerically", x * y, x, Integer(1))
    for a, b in (
        (Float("0.1"), Rational(1, 10)),
        (Float("0.1"), Float("0.1000001")),
        (sp.pi, Float("3.14159265358979")),
        (sp.pi, Float("3.1415")),
        (sp.pi, sp.pi),
        (sp.pi, Rational(22, 7)),
        (1 + sp.I * Float(2), 1 + 2 * sp.I),
        (Integer(0), Float(0)),
        (x, Float(1)),
        (sp.sqrt(2) + sp.I, Float(1.4142135623730951) + sp.I),
    ):
        vs.add("comp", a, b)
        vs.add("comp", b, a)


# The random draws that take SymPy more than a second
CORE_SLOW = {135, 1595}


def renumbered(args):
    """The arguments with their Dummies counted from 1: the numbers of a
    process start at random."""
    dummies = {d for a in args if isinstance(a, sp.Basic) for d in a.atoms(sp.Dummy)}
    if not dummies:
        return args
    rule = {
        d: sp.Dummy(re.sub(r"^Dummy_\d+$", "Dummy", d.name), dummy_index=i, **d._assumptions_orig)
        for i, d in enumerate(sorted(dummies, key=lambda d: d.dummy_index), 1)}
    return tuple(a.xreplace(rule) if isinstance(a, sp.Basic) else a for a in args)


def core_vectors(find_slow=False):
    warnings.simplefilter("ignore")
    vs = el.Vectors(OPS, UNKNOWN)
    sp.core.random.seed(1)
    random.seed(1)
    calls = el.traced_calls(HEADS, TEST_FILES, SLOW)
    el.test_vectors(vs, [(op, renumbered(args), params) for op, args, params in calls])
    print(f"{len(vs.out)} vectors from SymPy's tests")
    draw = Draw(20251223)
    names = sorted(HEADS)
    for i in range(2000):
        if i in CORE_SLOW:
            draw.rng.seed(i)
            continue
        if find_slow:
            signal.signal(signal.SIGVTALRM, late)
            signal.setitimer(signal.ITIMER_VIRTUAL, 1)
        try:
            draw.vector(vs, names[i % len(names)])
        except Late:
            print(f"slow: {i}")
            draw.rng.seed(i)
        if find_slow:
            signal.setitimer(signal.ITIMER_VIRTUAL, 0)
    for _ in range(40):
        draw.spline(vs)
    for e in (Integer(0), Integer(2), Rational(7, 2)):
        vs.add("jn_zeros", e, 3)
    print(f"{len(vs.out)} with the random draws")
    numerical_vectors(vs)
    bessel_vectors(vs)
    taylor_vectors(vs)
    el.fact_vectors(vs, fact_exprs(draw.rng))
    print(f"left out {vs.skipped} vectors rsympy or exprenc cannot encode")
    exprenc.write("special", vs.out, "Differential vectors of sympy/functions/special.")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--stress"]:
        stress(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    else:
        dump("mpf_special.json", mpf_vectors())
        core_vectors(find_slow="--slow" in sys.argv)
