"""Differential vectors for `sympy.functions.elementary.exponential` and
`sympy.functions.elementary.complexes` (and the parts of `trigonometric`,
`hyperbolic`, `integers`, `core.function`'s `expand` and `as_real_imag` they run on).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_elementary.py

Writes oracle/diff/core_elementary.json, replayed by
crates/rsympy-core/tests/diff_elementary.rs. Three sources:

- SymPy's own tests: test_exponential.py, test_complexes.py (and the `sin`,
  `cos`, `atan`, `atan2`, `floor`, `ceiling` calls of test_trigonometric.py
  and test_integers.py) are run with the operations below traced, and every
  call a test makes itself becomes a vector;
- a matrix: each class applied to each argument of ARGS (numbers, constants,
  symbols with assumptions, sums, products, powers and nested functions), the
  two-argument classes on pairs, and each operation on the applied
  expressions, evaluated and not;
- the assumption facts of applied expressions, recorded the way
  oracle/gen_diff_arith_facts.py records them.

Operations are the entries of OPS: `op`'s `args` are its SymPy arguments and
`params` its settings. Vectors whose arguments or outcome hold a Dummy (its
index is random), a class rsympy does not have or an AccumBounds, a set or a
Matrix are left out.
"""

import importlib
import itertools
import random
import sys
import warnings

import sympy as sp
from sympy import (Abs, Add, E, EulerGamma, Float, Function, I, Integer,
                   LambertW, Mul, Pow, Rational, S, Symbol, adjoint, arg, atan,
                   atan2, ceiling, conjugate, cos, exp, exp_polar, expand_log,
                   floor, im, log, oo, periodic_argument, pi, polar_lift,
                   polarify, principal_branch, re, sign, sin, sqrt, symbols,
                   tanh, transpose, unpolarify, zoo)
from sympy.core.assumptions import _assume_defined
from sympy.core.parameters import global_parameters
from sympy.functions.elementary.exponential import match_real_imag
from sympy.simplify.simplify import logcombine, signsimp

import gen_diff_arith_facts as facts_gen
from exprenc import dec, enc, vector, write
from gen_core_tables import CORE_CLASSES

HEADS = {c.__name__: c for c in (
    exp, exp_polar, log, LambertW, re, im, sign, Abs, arg, conjugate,
    transpose, adjoint, polar_lift, periodic_argument, principal_branch,
    sin, cos, atan, atan2, floor, ceiling, sp.sinh, sp.cosh, sp.tanh, sp.atanh)}

EXPANDERS = {
    "expand": lambda e, **h: e.expand(**h),
    "expand_mul": sp.expand_mul,
    "expand_log": sp.expand_log,
    "expand_multinomial": sp.expand_multinomial,
    "expand_complex": sp.expand_complex,
    "expand_power_exp": sp.expand_power_exp,
    "expand_power_base": sp.expand_power_base,
}


def optional(name):
    """`getattr(e, name)()` when `e` has the method, else None."""
    return lambda e: getattr(e, name)() if hasattr(e, name) else None


OPS = {
    "call": lambda *a, cls, **kw: HEADS[cls](*a, **kw),
    "conjugate": optional("_eval_conjugate"),
    "transpose": optional("_eval_transpose"),
    "adjoint": optional("_eval_adjoint"),
    "eval_Abs": optional("_eval_Abs"),
    "as_base_exp": lambda e: e.as_base_exp(),
    "as_numer_denom": lambda e: e.as_numer_denom(),
    "as_real_imag": lambda e, deep=True: e.as_real_imag(deep=deep),
    "fdiff": lambda e, i: e.fdiff(int(i)),
    "inverse": lambda e: e.inverse().__name__,
    "pow": lambda a, b: a**b,
    "subs": lambda e, old, new: e.subs(old, new),
    "rewrite": lambda e, target: getattr(e, "_eval_rewrite_as_" + target)(*e.args),
    # (sympify: expand_log(log(1), factor=True) is the int 0)
    "expand": lambda e, how, **hints: sp.sympify(EXPANDERS[how](e, **hints)),
    "match_real_imag": match_real_imag,
    "logcombine": lambda e, force=False: logcombine(e, force=force),
    "signsimp": lambda e, evaluate=None: signsimp(e, evaluate=evaluate),
    "count_ops": lambda e: e.count_ops(),
    "polarify": lambda e, lift=False: polarify(e, subs=False, lift=lift),
    "unpolarify": lambda e, exponents_only=False:
        unpolarify(e, exponents_only=exponents_only),
    "taylor_term": lambda x, cls, n: HEADS[cls].taylor_term(n, x),
}

# (what `exprenc.dec` can rebuild: a Poly or matrix sets attributes in its __new__)
KNOWN = {cls for _, cls in CORE_CLASSES if not issubclass(cls, (sp.Poly, sp.MatrixBase))}
UNKNOWN = {sp.AccumBounds, sp.Interval, sp.FiniteSet, sp.Union, sp.Range,
           sp.Dummy, sp.Order, sp.WildFunction,
           sp.Heaviside, sp.Piecewise}  # (srepr leaves out its default argument)


def encodable(v, unknown=UNKNOWN):
    """Whether rsympy can hold every node of `v` (see the module docs)."""
    if isinstance(v, (tuple, list)):
        return all(encodable(a, unknown) for a in v)
    if v is None or isinstance(v, (bool, int, str)):
        return True
    if not isinstance(v, sp.Basic):
        return False
    return all((type(n) in KNOWN or isinstance(n, sp.core.function.AppliedUndef))
               and type(n) not in unknown
               # (too long for Python to print)
               and not (n.is_Integer and n.p.bit_length() > 14000) for n in sp.preorder_traversal(v))


class Vectors:
    """The vectors so far, without repeats."""

    def __init__(self, ops=OPS, unknown=UNKNOWN):
        self.out, self.seen, self.skipped = [], set(), 0
        self.ops, self.unknown = ops, unknown

    def add(self, op, *args, **params):
        """Records `ops[op](*args, **params)`."""
        if not encodable(args, self.unknown):
            self.skipped += 1
            return
        key = (op, tuple(enc(a) if isinstance(a, sp.Basic) else a for a in args),
               tuple(sorted(params.items())))
        if key in self.seen:
            return
        self.seen.add(key)
        result = []

        def run(*a):
            rv = self.ops[op](*a, **params)
            if not encodable(rv, self.unknown):
                raise LookupError
            result.append(rv)
            return rv

        try:
            vec = vector(op, list(args), run, **params)
        except AssertionError:  # exprenc cannot encode the outcome
            self.skipped += 1
            return
        if vec["out"] == {"error": "LookupError"}:
            self.skipped += 1
            return
        self.out.append(vec)


# ---------------------------------------------------------------------------
# SymPy's own tests, traced

TEST_FILES = ["elementary.tests.test_" + t
              for t in ("exponential", "complexes", "trigonometric", "integers")]
# series, limits, integrals and simplification: nothing of this area's
SLOW = ("series", "leading_term", "aseries", "integrals", "limits", "period",
        "real_shifted_sinc", "sincos_rewrite_sqrt", "tancot_rewrite_sqrt",
        "issue_8866", "summation", "product", "cot_expansion", "nested",
        "rewrite_slow", "issue_14355")


def traced_calls(heads=HEADS, tests=TEST_FILES, slow=SLOW):
    """(op, args, params) of every traced call made by a test function of
    the modules `tests` of `sympy.functions`."""
    calls = []

    def from_test(files):
        # the first frame outside the machinery that dispatches the call
        fr = sys._getframe(2)
        while fr is not None:
            name = fr.f_code.co_filename.replace("\\", "/")
            if not name.endswith(("sympy/core/function.py", "sympy/core/cache.py",
                                  "sympy/core/basic.py", "sympy/core/expr.py",
                                  "sympy/core/decorators.py")):
                return name.endswith(files)
            fr = fr.f_back
        return False

    files = tuple(t.rsplit(".", 1)[1] + ".py" for t in tests)

    def record(op, args, params):
        if not global_parameters.exp_is_pow and global_parameters.evaluate:
            calls.append((op, args, params))

    undo = []

    def patch(owner, name, new):
        undo.append((owner, name, owner.__dict__.get(name)))
        setattr(owner, name, new)

    def patch_eval(cls):
        old = cls.eval.__func__

        def traced(c, *args):
            if from_test(files):
                record("call", args, {"cls": c.__name__})
            return old(c, *args)
        patch(cls, "eval", classmethod(traced))

    def patch_method(owner, name, op, params=lambda kw: {}, convert=lambda a: a):
        old = getattr(owner, name)

        def traced(self, *args, **kw):
            if from_test(files):
                settings = params(kw)
                extra = convert(args)
                if settings is not None and extra is not None:
                    record(op, (self,) + tuple(extra), settings)
            return old(self, *args, **kw)
        patch(owner, name, traced)

    def hints(kw):
        if all(isinstance(v, bool) for v in kw.values()):
            return {"how": "expand", **kw}
        return None

    def exprs(args):
        return args if all(isinstance(a, sp.Basic) for a in args) else None

    def pair(args):
        args = tuple(sp.sympify(a) if isinstance(a, (int, float)) else a for a in args)
        return args if len(args) == 2 and exprs(args) else None

    for cls in heads.values():
        if "eval" in cls.__dict__:
            patch_eval(cls)
    patch_method(sp.Expr, "expand", "expand", hints)
    patch_method(sp.Basic, "subs", "subs", lambda kw: None if kw else {}, pair)
    for cls in (sp.Expr, Add, Mul, Pow, exp, log, re, im, sin, cos):
        patch_method(cls, "as_real_imag", "as_real_imag",
                     lambda kw: kw if set(kw) <= {"deep"} else None,
                     lambda a: () if not a else None)

    class Quiet:
        def write(self, _):
            pass

        def flush(self):
            pass

    stdout, sys.stdout = sys.stdout, Quiet()
    try:
        for t in tests:
            mod = importlib.import_module(f"sympy.functions.{t}")
            for name, test in list(vars(mod).items()):
                if not name.startswith("test_") or any(s in name for s in slow):
                    continue
                sp.core.cache.clear_cache()
                try:
                    test()
                except BaseException as exc:  # noqa: BLE001
                    if isinstance(exc, KeyboardInterrupt):
                        raise
    finally:
        sys.stdout = stdout
        for owner, name, old in reversed(undo):
            if old is None:
                delattr(owner, name)
            else:
                setattr(owner, name, old)
    sp.core.cache.clear_cache()
    return calls


def test_vectors(vs, calls):
    keyed = []
    for op, args, params in calls:
        if encodable(args, vs.unknown):
            text = tuple(enc(a) if isinstance(a, sp.Basic) else repr(a) for a in args)
            keyed.append(((op, sorted(params.items()), text), op, args, params))
    # in a fixed order: some tests iterate over sets
    keyed.sort(key=lambda t: repr(t[0]))
    for _, op, args, params in keyed:
        if sum(1 for a in args for _ in sp.preorder_traversal(a)) <= 60:
            vs.add(op, *args, **params)


# ---------------------------------------------------------------------------
# the matrix

x, y, z = symbols("x y z")
p = Symbol("p", positive=True)
q = Symbol("q", negative=True)
r = Symbol("r", real=True)
t = Symbol("t", imaginary=True)
n = Symbol("n", integer=True)
m = Symbol("m", even=True)
o = Symbol("o", odd=True)
e0 = Symbol("e0", extended_real=True)
c = Symbol("c", complex=True)
nn = Symbol("nn", nonnegative=True)
nz = Symbol("nz", nonzero=True)
w = Symbol("w", polar=True)
A = Symbol("A", commutative=False)
H = Symbol("H", hermitian=True, commutative=False)
f = Function("f")
g = Function("g", real=True)
fp = Function("fp", positive=True)
half = Rational(1, 2)


def raw(cls, *args):
    return cls(*args, evaluate=False)


NUMBERS = [
    S.Zero, S.One, S.NegativeOne, Integer(2), Integer(-3), Integer(8), Integer(12),
    Integer(-36), half, -half, Rational(4, 9), Rational(-7, 3), Rational(3, 2),
    Float("1.5"), Float("-0.25"), Float("2.0"), oo, -oo, zoo, S.NaN, I, -I, 2*I,
    -3*I/2, pi, -pi, E, EulerGamma, 2*pi, pi/2, -pi/3, pi*Rational(7, 5), I*pi,
    I*pi/2, -I*pi/2, I*pi/3, 5*I*pi/4, I*pi*Rational(19, 7), -4*I*pi, 3*I*pi,
    1 + I, 1 - I, -2 + 2*I, 3 + 4*I, 1 + sqrt(3)*I, -sqrt(3) + I,
    Rational(1, 2) - I/3, sqrt(2), -sqrt(2), sqrt(2) - 1, 1 - sqrt(3), sqrt(2)*I,
    sqrt(3)/3, 2 + sqrt(3), sqrt(5 - 2*sqrt(5)), cbrt := Integer(2)**Rational(1, 3),
    Integer(-2)**Rational(1, 3), sqrt(1 + I), (1 + I)**3, (2 + I)**-2, pi + I,
    pi*I + 1, 2 + I*pi, log(2), log(3)*2, log(2) + I*pi, -log(2)/2, 2*log(2),
    exp(2), exp(-2), exp(I), exp(1 + I), exp(I/2)*2, -1/E, -2*exp(-2), exp(1 + E),
    I*oo, oo*(1 + I), sin(1), cos(3), atan(2), sqrt(2)*pi, 1/pi, E**pi, pi**2 + 1,
    1/(1 + I), I*sqrt(2 - sqrt(2)), 5 + 5*I, sqrt(2) + sqrt(6),
]
SYMBOLS = [x, p, q, r, t, n, m, o, e0, c, nn, nz, w, A, H]
COMPOSITES = [
    -x, 2*x, -3*p, x*y, p*x, q*r, p*q, I*x, I*r, -I*p, 2*I*t, I*n, x + 1, x - 1,
    1 - x, x - y, y - x, r + 1, r + I, r + I*p, x + I*y, r + 2*I*r, n + 1, 2*n, 2*n + 1,
    n/2, x/y, 1/x, -1/p, x**2, r**2, r**3, p**half, q**half, x**half, r**half, x**y,
    p**r, p**x, r**x, 2**x, 2**r, (-2)**x, (-p)**half, (x*y)**half, (r**2)**half, t**2,
    t**3, (1 + x)**2, (r + I)**2, (x + y)**half, 1/(x + 1), A*H, A + H, A**2, x*A, 2*w,
    w**2, w*x, x*pi, n*pi, 2*n*pi, n*pi*I, 2*n*pi*I, (2*n + 1)*pi*I, m*pi*I, o*pi*I,
    n*pi*I/2, r*pi*I, x*pi*I, I*pi*(n + half), r*I*pi/2, x + I*pi, x + 2*I*pi, r - I*pi/2,
    x + pi, x + pi/2, r + 2*pi, x*oo, p*oo, r + oo, x + zoo, Float("1.5")*x,
    f(x), g(x), fp(x), -f(x), I*g(x), f(x)*x, f(x) + 1, x*g(x), f(r)**2,
    exp(x), exp(r), exp(I*r), exp(x + y), exp(t), exp(r + I*p), 2*exp(x), exp(-x),
    exp(x)*exp(I*y), exp(2*x), exp(x)*x, log(x), log(p), log(r), -log(x), 2*log(x),
    r*log(p), x*log(y), log(x)*log(y), log(x) + log(y), log(x) + 1, I*log(p),
    3*log(x) + 2, log(x)/2, x*log(2), log(p)*log(2)*x, log(p) + log(q), log(2)*log(3),
    re(x), im(x), re(x) + I*im(x), I*re(x), re(x)*x, Abs(x), Abs(r), -Abs(x), Abs(x)**2,
    Abs(x)*x, Abs(x)**-1, I*Abs(x), Abs(x + 1), Abs(x) + x, sign(x), sign(r), sign(x)*x,
    x/Abs(x), sign(x)**2, arg(x), arg(x) + pi, I*arg(x), conjugate(x), conjugate(x)*x,
    x + conjugate(x), x - conjugate(x), conjugate(x*A), transpose(A), adjoint(A),
    adjoint(A)*A, conjugate(A), sin(x), cos(r), sin(x)*cos(x), sin(I*r), atan(x),
    atan(r), atan2(y, x), atan2(r, p), floor(x), ceiling(r), floor(r) + half,
    exp_polar(x), exp_polar(I*pi), exp_polar(3*I*pi), exp_polar(0), exp_polar(I*pi/2)*2,
    exp_polar(x)*y, polar_lift(x), polar_lift(1 + I), polar_lift(x)*2, polar_lift(x*y),
    exp_polar(2*pi*I)*polar_lift(x), principal_branch(x, 2*pi),
    periodic_argument(x, 2*pi), LambertW(x), LambertW(2), tanh(x),
]
UNEVALUATED = [
    raw(exp, log(x)), raw(exp, 3*log(x)), raw(exp, I*pi), raw(exp, S.Zero), raw(exp, -oo),
    raw(exp, oo), raw(log, E), raw(log, Integer(8)), raw(log, Integer(0)), raw(log, Integer(12)),
    raw(log, half), raw(log, exp(x)), raw(log, x, y), raw(log, S.One), raw(Abs, Integer(-3)),
    raw(Abs, p), raw(Abs, S.Zero), raw(re, r), raw(im, x + I), raw(sign, S.Zero),
    raw(sign, Integer(-2)), raw(sign, t), raw(arg, S.NegativeOne), raw(conjugate, I),
    raw(sin, pi), raw(cos, pi), raw(atan, S.One), raw(floor, half), raw(ceiling, pi),
    raw(Mul, 2, x + 1), raw(Mul, -1, x - y), raw(Mul, 1, -1, x - y), raw(Add, 1, 2),
    raw(Pow, E, x), raw(Pow, E, I*pi/2), raw(Pow, E, S(2)), raw(Pow, x*y, S(2)), raw(Pow, x + y, 3),
    raw(Pow, 1 + I, 3), raw(Pow, x*2, half), raw(Pow, 4*p*x, half), raw(Pow, 2, x + 3),
]
# results SymPy itself takes long over, or that say nothing
ARGS = NUMBERS + SYMBOLS + COMPOSITES + UNEVALUATED

ONE_ARG = ["exp", "log", "Abs", "sign", "re", "im", "arg", "conjugate", "transpose",
           "adjoint", "exp_polar", "polar_lift", "LambertW", "sin", "cos", "atan",
           "floor", "ceiling"]


# what sin, cos and atan turn into at complex arguments
HYPERBOLIC = ["sinh", "cosh", "tanh", "atanh"]


def matrix_vectors(vs):
    for cls, a in itertools.product(ONE_ARG, ARGS):
        vs.add("call", a, cls=cls)
    for cls, a in itertools.product(HYPERBOLIC, ARGS[::2]):
        vs.add("call", a, cls=cls)
    for a in ARGS[::7]:
        for cls in ONE_ARG:
            vs.add("call", a, cls=cls, evaluate=False)
    bases = [S.One, Integer(2), Integer(3), Integer(-2), half, Rational(4, 9), E, x, p, pi,
             Integer(10), S.Zero, Float("2.0")]
    values = [S.Zero, S.One, Integer(8), Integer(-8), Integer(12), Rational(8, 3),
              Rational(1, 9), Rational(2, 3), Rational(9, 4), sqrt(2), Float("4.0"), x, x**2, p**3,
              E, exp(x), I, oo, Integer(1000)]
    for a, b in itertools.product(values, bases):
        vs.add("call", a, b, cls="log")
    for a, k in itertools.product([S.Zero, S.One, E, -1/E, -pi/2, -2*exp(-2), -log(2)/2,
                                   2*log(2), oo, x, p, q, Integer(-1), half],
                                  [S.Zero, S.One, S.NegativeOne, Integer(2), n, x, nz]):
        vs.add("call", a, k, cls="LambertW")
    parts = [S.Zero, S.One, S.NegativeOne, sqrt(3), -sqrt(3), I, 2*I, oo, -oo, x, r, p, q, nn,
             -nn, t, 1 + I, sqrt(2) - 1, pi, Float("1.5"), nz, S.NaN]
    for a, b in itertools.product(parts, parts):
        vs.add("call", a, b, cls="atan2")
    polar = NUMBERS[::3] + [x, p, w, r, 2*x, p*x, x*y, I*x, x + 1, w**2, w**I, x**2, f(x),
                            exp(x), exp(I), exp_polar(x), exp_polar(I*pi), exp_polar(5*I*pi),
                            exp_polar(I*pi/2)*2, exp_polar(7*I)*x, exp_polar(I*r)*p,
                            exp_polar(3 + I*pi*Rational(7, 2)), polar_lift(x), polar_lift(I),
                            polar_lift(x*y)*3, polar_lift(1 + I)*w, polar_lift(-1 - I),
                            principal_branch(x, 2*pi), polar_lift(x)**2,
                            exp_polar(4*I*pi)*polar_lift(x)]
    for a, b in itertools.product(polar, [oo, 2*pi, pi, 4*pi, p, S.Zero]):
        for cls in ("periodic_argument", "principal_branch"):
            vs.add("call", a, b, cls=cls)

    applied = [a for a in ARGS if not a.is_Atom]
    with_heads = [raw(HEADS[cls], a) for cls in ONE_ARG + HYPERBOLIC
                  for a in (x, p, r, t, -x, x + y, 2*I, half, I*pi, r + I*p, A, n*pi)]
    pool = applied + with_heads
    for i, e in enumerate(pool):
        for j, op in enumerate(("conjugate", "transpose", "adjoint", "eval_Abs", "as_base_exp",
                                "as_numer_denom", "as_real_imag", "match_real_imag", "signsimp",
                                "count_ops", "logcombine", "polarify", "unpolarify")):
            if (i + j) % 2:
                vs.add(op, e)
        for how in ("expand", "expand_log", "expand_complex", "expand_mul"):
            vs.add("expand", e, how=how)
    for e in applied[::3] + with_heads[::5]:
        vs.add("as_real_imag", e, deep=False)
        vs.add("logcombine", e, force=True)
        vs.add("signsimp", e, evaluate=False)
        vs.add("polarify", e, lift=True)
        vs.add("unpolarify", e, exponents_only=True)
        for how in ("expand_multinomial", "expand_power_exp", "expand_power_base"):
            vs.add("expand", e, how=how)
        vs.add("expand", e, how="expand_log", force=True)
        vs.add("expand", e, how="expand_log", factor=True)
        vs.add("expand", e, how="expand_power_base", force=True)
        vs.add("expand", e, how="expand", complex=True)
        vs.add("expand", e, how="expand_mul", deep=False)
    for e in with_heads:
        vs.add("fdiff", e, 1)
        if isinstance(e, exp) and e.is_Function or hasattr(e, "inverse"):
            vs.add("inverse", e)
    for e in with_heads[::2]:
        for k in (S.NegativeOne, Integer(2), Integer(3), half, -half, Rational(1, 3), n, m, o, x,
                  I, r):
            vs.add("pow", e, k)
    for e in with_heads:
        targets = [name[len("_eval_rewrite_as_"):] for name in sorted(dir(type(e)))
                   if name.startswith("_eval_rewrite_as_")]
        for target in targets:
            if target in REWRITES:
                vs.add("rewrite", e, target=target)
    for e in [raw(exp, x), raw(log, x), raw(Abs, x), raw(LambertW, x), raw(LambertW, x, n),
              raw(atan2, y, x), raw(sin, x), raw(cos, x), raw(atan, x)]:
        for i in (1, 2, 3):
            vs.add("fdiff", e, i)
    for e, old, new in itertools.product(
            [exp(x), exp(2*x), exp(x + 1), exp(x)*exp(y), exp(3*x + y), exp(exp(x)), exp(p/2),
             log(x), log(x*y), raw(exp, 3*log(x)), exp(x*log(2)), x**exp(x), exp(-x) + exp(x),
             Abs(x), sign(x)*x, re(x + I*y), conjugate(x)*x, arg(x), exp(I*x), exp(5*r)],
            [x, E, exp(x), exp(2*x), exp(x/2), x**2, exp(y), exp(3*x), log(x), 2**x, exp(7*r)],
            [y, Integer(2), S.Zero, I]):
        vs.add("subs", e, old, new)
    for b in [exp(x), exp(r), exp(2), exp(I*r), exp(I), exp(1 + I), x**2, r**2, p**x, r**half,
              x**I, p**I, 2**x, (x*y)**half, 1/x, 1/r, 1/q, t**2, t**-2, (1 + I)**x, (-2)**x,
              raw(Pow, 1 + I, 2), raw(Pow, -2, x), raw(Pow, x, 1 + I), raw(Pow, I, r),
              2*I*sqrt(2), 2*I, -8*I, I*r, 3 + 4*I, -3 + 4*I, 5 - 12*I, 1 + 2*I, exp_polar(x),
              polar_lift(x), w, Abs(x), Abs(r), sign(x), sign(nz), raw(Pow, -3 - I, 4),
              raw(Pow, x, 3), raw(Pow, -p, 3), q**3, raw(Pow, I*r, 4), raw(Pow, exp(x), 2)]:
        for k in [half, -half, Rational(3, 2), Rational(1, 3), S(2), -S.One, n, n/2, m, o, x, r, p, I,
                  Float("0.5"), 1 + I]:
            vs.add("pow", b, k)
    for k in range(-1, 5):
        for cls in ("exp", "log"):
            for a in (x, Integer(2), I*r):
                vs.add("taylor_term", a, cls=cls, n=k)


# the rewrites among the ported classes
REWRITES = ("sin", "cos", "sinh", "cosh", "tanh", "sqrt", "Pow", "im", "re", "Piecewise", "Heaviside", "Abs",
            "sign", "conjugate", "atan2", "exp", "log", "arg", "ceiling", "floor")


# ---------------------------------------------------------------------------
# facts

def fact_exprs():
    args = [x, p, q, r, t, n, e0, c, nz, -oo, half, S.Zero, I*pi, r + I*p, Integer(2)]
    out = [raw(HEADS[cls], a) for cls in ONE_ARG for a in args[::4]]
    out += [raw(HEADS[cls], a) for cls in ("exp", "log", "Abs", "sign", "re", "im") for a in args]
    out += [raw(HEADS[cls], a) for cls in HYPERBOLIC
            for a in (x, p, t, S.Zero, 2*I*pi, I*n*pi, r + I*p)]
    out += [raw(exp, a) for a in (oo, I*n*pi, 2*I*n*pi, r*I, x + 1, -p)]
    out += [raw(log, a) for a in (S.One, p + 1, p + 2, Rational(1, 3), 1 - p, exp(r))]
    out += [raw(cos, a) for a in (pi/2, n*pi, n*pi/2, pi/7)]
    out += [raw(sin, a) for a in (pi, n*pi, r*pi, pi/7)]
    out += [raw(LambertW, a, k) for a in (S.One, Integer(-1), p, r) for k in (S.Zero, -S.One, S.One)]
    out += [raw(atan2, a, b) for a in (p, r, x) for b in (q, r)]
    out += [raw(periodic_argument, x, oo), raw(principal_branch, x, 2*pi)]
    seen = set()
    return [e for e in out if not (enc(e) in seen or seen.add(enc(e)))]


def fact_vectors(vs, exprs):
    # (`sympy.core.assumptions` is a function: the module is shadowed)
    module = sys.modules["sympy.core.assumptions"]
    shuffle = module.shuffle
    module.shuffle = facts_gen._visit_order
    dropped = 0
    try:
        for e, fact in itertools.product(exprs, sorted(_assume_defined)):
            facts_gen._chose = False
            vec = vector("is", [e, fact], facts_gen.is_)
            if facts_gen._chose and any(
                    facts_gen.answer(enc(e), fact, random.Random(i)) != vec["out"]
                    for i in range(2)):
                dropped += 1
                continue
            vs.out.append(vec)
    finally:
        module.shuffle = shuffle
    print(f"dropped {dropped} fact vectors whose answer depends on the order "
          f"_ask visits facts in")


def main():
    warnings.simplefilter("ignore")
    vs = Vectors()
    test_vectors(vs, traced_calls())
    print(f"{len(vs.out)} vectors from SymPy's tests")
    matrix_vectors(vs)
    fact_vectors(vs, fact_exprs())
    print(f"left out {vs.skipped} vectors rsympy or exprenc cannot encode")
    write("elementary", vs.out, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
