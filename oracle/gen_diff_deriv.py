"""Differential vectors for `Derivative`, `diff`, `Function.fdiff` and
`Subs` (sympy/core/function.py), and for the unevaluated containers
`Integral`, `Sum`, `Product` (sympy/concrete, sympy/integrals), `Limit` and
`Order` (sympy/series).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_deriv.py

Writes oracle/diff/core_deriv.json, replayed by
crates/rsympy-core/tests/diff_deriv.rs. Covers `diff` and `Derivative`
(evaluate True and False) of nested functions, products, powers with
symbolic exponents, non-commutative factors and the containers, by symbols,
undefined functions and Derivatives, repeated, mixed and with symbolic
counts, with every ValueError/TypeError path; `_sort_variable_count`,
`canonical`, `variables`, `doit`, `subs` (also simultaneous) into all of
them; the constructors with every form of limit; the assumptions they
answer; and `as_finite_difference`.

Results travel as `enc()` text. The Dummies SymPy makes on the way have
random indices (or indices that hash strings), so `norm` numbers them in
the order they appear; the Rust side does the same to its result.
"""

import os
import pathlib
import random
import re as regex
import warnings

from sympy import (Abs, Add, Derivative, DiracDelta, Dummy, E, Eq, Float,
                   Function, I, Integer, Integral, Interval, Lambda, Limit,
                   Mul, Order, Piecewise, Pow, Product, Range, Rational, S,
                   Subs, Sum, Symbol, Tuple, adjoint, arg, atan, conjugate, cos,
                   cosh, exp, im, log, nan, oo, pi, re, sign, sin, sinh, sqrt,
                   symbols, tanh, transpose, true, zoo, And, Ne, FiniteSet,
                   Union, atan2, Idx, Indexed, IndexedBase)
from sympy.core.function import AppliedUndef, diff
from sympy.core.sorting import default_sort_key
from sympy.parsing.sympy_parser import parse_expr

import exprenc
from exprenc import dec, enc, vector, write

warnings.simplefilter("ignore")

x, y, z, t, a, b, c, h = symbols("x y z t a b c h")
r = Symbol("r", real=True)
im_ = Symbol("im_", imaginary=True)
p = Symbol("p", positive=True)
k = Symbol("k", integer=True)
n = Symbol("n", integer=True, positive=True)
m = Symbol("m", integer=True, nonnegative=True)
neg = Symbol("neg", integer=True, negative=True)
i, j = symbols("i j", integer=True)
A, B = symbols("A B", commutative=False)
f, g, u = Function("f"), Function("g"), Function("u")
fr = Function("fr", real=True)
F = Function("F", commutative=False)
half = Rational(1, 2)

# The lists below cross every expression with every variable and make far
# more cases than a vector file should hold, so a random share of each
# operation is kept. A throwaway run can take another part or all of them:
#   DERIV_SEED=7 DERIV_SHARE=1 DERIV_OUT=/tmp/x python oracle/gen_diff_deriv.py
SHARE = {"*": 0.3, "diff_wrt": 1, "fdiff": 1, "Subs": 1, "func": 1, "is": 0.15,
         "new": 0.5, "Limit": 1, "simultaneous": 0.6}
if "DERIV_SHARE" in os.environ:
    SHARE = {"*": float(os.environ["DERIV_SHARE"])}
if "DERIV_OUT" in os.environ:
    exprenc.DIFF = pathlib.Path(os.environ["DERIV_OUT"])
SEED = int(os.environ.get("DERIV_SEED", "20251223"))
R = random.Random(SEED)
PICK = random.Random(SEED + 1)
TRIED = {}

V = []
SEEN = set()


class Unencodable(BaseException):
    """The result does not come back from its `enc` text."""


def norm(text):
    """Numbers the Dummies of `enc` text in order of appearance. An unnamed
    Dummy's name counts the Dummies made so far; that goes too. A Dummy xi
    is bound by the Subs that Derivative makes for it, and SymPy's cache may
    answer with an equal Subs made earlier with another one, so they all get
    the number 0."""
    seen = {}

    def sub(m_):
        return "dummy_index=%d" % seen.setdefault(m_.group(1), len(seen) + 1)
    text = regex.sub(r"Dummy\('Dummy_\d+'", "Dummy('Dummy_0'", text)
    text = regex.sub(r"Dummy\('xi', dummy_index=\d+", "Dummy('xi', dummy_index=0",
                     text)
    return regex.sub(r"dummy_index=(-?\d{2,}|[1-9])", sub, text)


def out(v):
    if isinstance(v, (bool, int, str)) or v is None:
        return v
    if isinstance(v, (list, tuple)):
        return [out(x_) for x_ in v]
    try:
        return norm(enc(v))
    except Exception as exc:  # noqa: BLE001
        raise Unencodable from exc


def add(op, args, fn, **params):
    """One vector, unless an argument or the result cannot be built from
    its `enc` text (a Subs with a repeated variable, say), or it is not among the
    `SHARE` that is kept."""
    TRIED[op] = TRIED.get(op, 0) + 1
    if PICK.random() >= SHARE.get(op, SHARE["*"]):
        return
    try:
        args = encode(args)
    except Exception:  # noqa: BLE001
        return
    key = repr((op, args, sorted(params.items())))
    if key in SEEN:
        return
    SEEN.add(key)

    def run(*texts):
        def back(v):
            if isinstance(v, list):
                return [back(w) for w in v]
            if isinstance(v, str) and "(" in v or v in CONSTS:
                return dec(v)
            return v
        return out(fn(*[back(v) for v in texts]))
    try:
        V.append(vector(op, args, run, **params))
    except Unencodable:
        pass


def encode(args):
    return [enc(v) if isinstance(v, sp_basic) else
            [None if w is None else
             [None if q is None else enc(S(q)) for q in w] if isinstance(w, (list, tuple))
             else enc(S(w)) for w in v] if isinstance(v, (list, tuple))
            else v for v in args]


CONSTS = {"oo", "-oo", "zoo", "nan", "I", "E", "pi", "true", "false", "EmptySet"}
from sympy import Basic as sp_basic  # noqa: E402


# ---------------------------------------------------------------------------
# operations

def d_diff(e, *vs):
    add("diff", [e, list(vs)], lambda e_, v: diff(e_, *v))


def d_deriv(e, *vs, evaluate=False, simplify=True):
    add("derivative", [e, list(vs)],
        lambda e_, v: Derivative(e_, *v, evaluate=evaluate, simplify=simplify),
        evaluate=evaluate, simplify=simplify)


def d_fdiff(e, ix):
    add("fdiff", [e, ix], lambda e_, i_: e_.fdiff(i_))


def d_subs(e, old, new):
    add("subs", [e, old, new], lambda e_, o, w: e_.subs(o, w))


def d_simul(e, pairs):
    olds, news = zip(*pairs)
    add("simultaneous", [e, list(olds), list(news)],
        lambda e_, o, w: e_.subs(list(zip(o, w)), simultaneous=True))


def d_doit(e, **hints):
    add("doit", [e], lambda e_: e_.doit(**hints), hints=hints)


def d_new(cls, fn, *limits):
    add("new", [cls.__name__, fn, list(limits)],
        lambda _, f_, ls: cls(f_, *[tuple(l) if isinstance(l, list) else l
                                    for l in ls]))


def d_Subs(e, vs, ps):
    add("Subs", [e, list(vs), list(ps)], lambda e_, v, q: Subs(e_, tuple(v), tuple(q)))


def method(name, *es):
    fns = {
        "canonical": lambda e: e.canonical,
        "variables": lambda e: list(e.variables),
        "derivative_count": lambda e: S(e.derivative_count),
        "func": lambda e: e.func(*e.args),
        "free_symbols": lambda e: sorted(e.free_symbols, key=default_sort_key),
        "bound_symbols": lambda e: list(e.bound_symbols),
        "has_finite_limits": lambda e: e.has_finite_limits,
        "has_reversed_limits": lambda e: e.has_reversed_limits,
        "has_empty_sequence": lambda e: e.has_empty_sequence,
        "diff_wrt": lambda e: e._diff_wrt,
        "conjugate": conjugate, "adjoint": adjoint, "transpose": transpose,
        "expand": lambda e: e.expand(),
        "is_number": lambda e: e.is_number,
        "as_dummy": lambda e: e.as_dummy(),
    }
    for e in es:
        add(name, [e], fns[name])


FACTS = ["zero", "commutative", "positive", "negative", "finite", "real",
         "extended_real", "nonnegative", "extended_nonnegative",
         "extended_nonpositive", "integer", "complex", "nonzero"]


def facts(e, names=FACTS):
    for name in names:
        add("is", [e, name], lambda e_, n_: getattr(e_, "is_" + n_))


def tryit(fn):
    """`fn()`, or None where SymPy cannot build it."""
    try:
        return fn()
    except Exception:  # noqa: BLE001
        return None


# ---------------------------------------------------------------------------
# diff

ATOMS = [x, y, z, a, r, p, k, n, Integer(2), Integer(-3), half, pi, I, E,
         Float("1.5"), S.Zero, S.One, oo, nan]
fx, fy, gx = f(x), f(y), g(x)
FUNS = [fx, f(2*x), f(x**2), f(x + y), f(f(x)), f(g(x)), f(x, y), f(x, x),
        f(y, x), f(x + 1, x), f(x, f(x)), f(g(x), g(y)), f(g(x), x*y), f(3),
        fr(r), fr(x), f(g(x, y), x), F(x), F(x*y), f(exp(x)), f(x, 2*x),
        f(r), f(p*x, y), f(x, g(x), y), f(Derivative(g(x), x)), f(A), F(A)]
ELEM = [exp(x), exp(x*y), exp(-x**2), exp(f(x)), exp(exp(x)), log(x),
        log(f(x)), log(x*y), log(x)**2, log(log(x)), sin(x), sin(2*x + y),
        sin(f(x)), cos(x), cos(x)**2, sin(cos(x)), sin(x)*cos(y),
        Abs(x), Abs(r), Abs(f(x)), Abs(fr(x)), Abs(im_), Abs(x*r), Abs(r**2 - 1),
        sign(x), re(x), re(r), re(f(r)), re(f(x)), re(x*im_), re(f(im_)),
        im(x), im(f(r)), im(f(im_)), im(I*fr(x) + f(x)),
        re(x**2 + r), arg(x), arg(r), arg(f(r)), arg(x + I*r), arg(im_ + r),
        conjugate(x), conjugate(f(r)), conjugate(f(im_)), conjugate(x*r),
        conjugate(exp(I*r)), sinh(x), cosh(2*x), tanh(x), atan(x),
        atan(f(x)), atan2(y, x), sqrt(x), sqrt(x**2 + 1), sqrt(exp(x) + y)]
POWS = [x**2, x**3, x**y, y**x, x**x, 2**x, (-1)**x, E**x, x**(-1), x**half,
        x**a, (x + y)**3, (x*y)**a, f(x)**2, f(x)**g(x), 2**f(x), x**f(x),
        (1 + x**2)**(-half), x**(2*x), (x + 1)**n, x**n, x**(n + 1),
        exp(x)**2, (x**a)**b, sqrt(x)*x**2, 0**x, x**(1/x), pi**(x*y)]
PRODS = [x*y, 2*x, x*y*z, x*f(x), f(x)*g(x), f(x)*g(x)*u(x), x*exp(x),
         x*sin(x)*cos(x), x**2*exp(-x)*log(x), x*(x + y)*(x - y), x*A*B, A*x*B,
         A*f(x)*B*x, F(x)*A, A*F(x)*B*F(x), F(x)**2, x*F(x)*x**2, 3*x/(x + 1),
         f(x)/g(x), x*y*f(x*y), exp(x)*sin(y)*x, x*(1 + x), 2*(x + y),
         sin(x)/x, (x + 1)/(x + 2)/(x + 3)]
SUMS = [x + y, x**2 + x + 1, x + f(x) + 1, x*A + B*x**2, sin(x) + cos(x) + x,
        x*(y + z) + y, f(x) + g(y), exp(x) + exp(-x), 1/x + log(x)]
DERS = [Derivative(f(x), x), Derivative(f(x), (x, 2)), Derivative(f(x), (x, n)),
        Derivative(f(x, y), x), Derivative(f(x, y), y, x),
        Derivative(f(x, y), x, y), Derivative(f(x, y), (x, 2), y),
        Derivative(x**2, x), Derivative(x*y, x), Derivative(sin(x), x),
        Derivative(f(x)*x, x), Derivative(f(g(x)), g(x)),
        Derivative(f(g(x)), x), Derivative(f(x), (x, k)),
        Derivative(f(x + y), x), Derivative(f(x, g(x)), g(x), x),
        Derivative(f(x, g(x)), x, g(x)), Derivative(f(g(x), g(y)), g(y)),
        Derivative(F(x), x), x*Derivative(f(x), x)**2,
        Derivative(f(Derivative(g(x), x)), Derivative(g(x), x)),
        Derivative(f(x), x) + Derivative(f(x), x, x)]
SUBSS = [Subs(f(x), x, 0), Subs(f(x), x, y), Subs(f(x), x, y**2),
         Subs(f(x, y), (x, y), (y, x)), Subs(f(x, y), x, z*y),
         Subs(Derivative(f(x), x), x, 0), Subs(Derivative(f(x), x), x, y),
         Subs(Derivative(f(x), x), x, 2*y), Subs(Derivative(f(x, y), y), y, x),
         Subs(x**2 + y, x, z), Subs(x*y*z, (x, y), (1, 2)),
         Subs(f(x), x, g(y)), Subs(f(x), f(x), y), Subs(x, x, x),
         Subs(f(x)*y, y, y + 1), Subs(Derivative(f(x, y), x, y), (x, y), (a, b)),
         Subs(F(x)*A, x, 1), Subs(f(x + y), y, x), Subs(1, x, 0),
         Subs(Derivative(f(x), (x, 2)), x, 3)]
CONT = [Integral(f(x), x), Integral(f(x), (x, y)), Integral(f(x), (x, 0, y)),
        Integral(x*y, (x, 0, 1)), Integral(x*y, x), Integral(x*y, (x, y, y**2)),
        Integral(f(x, y), (x, a, b), (y, x, z)), Integral(x + y, y, (y, 1, x)),
        Integral(exp(-x*y), (x, 0, oo)), Integral(f(x), (x, g(y), y)),
        Integral(x*y, x, y), Integral(x*y, (x, 1, 1)), Integral(0, x),
        Integral(f(x)*A, (x, 0, r)), Integral(2, (x, 0, y)),
        Integral(x, (x, y), (y, 0, z)), Integral(F(x), (x, a, b)),
        Integral(x**y, (y, -oo, x), x), Integral(f(x), f(x)),
        Integral(f(x)**2*y, (f(x), 0, y)), Integral(sin(x), (x, x, 2*x)),
        Sum(x*k, (k, 1, 3)), Sum(x*k, (k, 1, n)), Sum(f(k), (k, 1, n)),
        Sum(x**k, (k, 0, oo)), Sum(x*y, (x, 1, y)), Sum(k*j, (k, 1, j), (j, 1, n)),
        Sum(0, (k, 1, n)), Sum(k, (k, 1, 0)), Sum(k, (k, n + 1, n)),
        Sum(k, (k, 3, 1)), Sum(p, (k, 1, n)), Sum(A*x**k, (k, 0, n)),
        Sum(y*f(k, x), (k, a, b)), Sum(1/k**2, (k, 1, oo)),
        Product(k, (k, 1, n)), Product(x*k, (k, 1, 3)), Product(f(k), (k, 1, m)),
        Product(x + k, (k, 1, n)), Product(k, (k, 1, 0)), Product(0, (k, 1, 5)),
        Product(x**k, (k, a, b)), Product(n, (k, 1, oo)), Product(p, (k, 2, 3)),
        Product(f(x, k), (k, 1, x)), Product(k*j, (k, 1, j), (j, 1, n)),
        Limit(f(x), x, 0), Limit(sin(x)/x, x, 0, "-"), Limit(f(x, y), x, y),
        Limit(1/x, x, oo), Limit(x*y, y, -oo), Limit(f(x), x, a, "+-"),
        Order(x), Order(1, x), Order(x**2), Order(x*y), Order(x**2, (x, oo)),
        Order(x**n, x), Order(0), Order(5), Order(3*x**2*y, x), Order(x*y, (x, 0), (y, 0)),
        Integral(Sum(x*k, (k, 1, n)), (x, 0, 1)),
        Integral(Derivative(f(x), x), x), Sum(Integral(x**k, x), (k, 1, 2)),
        Derivative(Integral(f(x, y), x), y), Lambda(x, x**2)*x]
ib = IndexedBase("M")
INDEXED = [ib[i], ib[i]*ib[j], ib[i]**2*x, f(ib[i]), Sum(ib[i], (i, 1, 3)), ib[i, j]]
BOOL = [Lambda(x, x*y), Tuple(x, y), true, Eq(x, y), And(Eq(x, 1), y > 2), x > y]

ALL = ATOMS + FUNS + ELEM + POWS + PRODS + SUMS + DERS + SUBSS + CONT + INDEXED
for e in ALL:
    d_diff(e, x)
    d_diff(e, y)
    d_diff(e)
    d_deriv(e, x)
for e in FUNS + ELEM + POWS + PRODS + SUMS + DERS + SUBSS + CONT:
    d_diff(e, x, 2)
    d_diff(e, x, y)
    d_diff(e, r)
    d_diff(e, im_)
for e in FUNS + POWS + PRODS + SUMS + DERS:
    d_diff(e, y, x)
    d_diff(e, x, 3)
    d_diff(e, x, x, y, 2)
    d_diff(e, (x, n))
    d_diff(e, (x, k), y)
    d_deriv(e, x, 2, evaluate=True, simplify=False)
    d_deriv(e, y, x, (x, 2))
    d_deriv(e, (x, n), x)
WRTS = [fx, gx, g(y), f(x, y), Derivative(f(x), x), Derivative(g(x), x),
        Derivative(f(x), (x, 2)), Derivative(f(x, y), y, x), Derivative(f(g(x)), x)]
for e in FUNS + DERS + PRODS + SUMS + SUBSS + CONT + [exp(f(x)), sin(f(x)*g(x)), f(x)**g(x)]:
    for w in WRTS:
        d_diff(e, w)
    d_diff(e, fx, x)
    d_diff(e, x, fx)
    d_diff(e, fx, 2)
    d_deriv(e, fx)
    d_deriv(e, Derivative(f(x), x), x, fx)
for w in WRTS + [Subs(f(x), x, 0), f(x) + 1, 2*x, x**2, sin(x), pi, I, S(2), half,
                 x + y, Derivative(x, x), Derivative(sin(x), x), ib[i], ib[j], x*y,
                 Lambda(x, x), Integral(x, x), Dummy("d", dummy_index=1001)]:
    made = [tryit(q) for q in (lambda: f(w), lambda: w**2, lambda: 2*w*x)]
    for e in [x, w, f(f(x)), ib[i], S(3)] + [q for q in made if q is not None]:
        d_diff(e, w)
        d_deriv(e, w)
    method("diff_wrt", w)
for e in BOOL:
    d_diff(e, x)
    d_deriv(e, x)
    d_deriv(e, y, evaluate=True)
    d_deriv(e)
for v in [(), (2,), (x, -1), (x, 0), (x, 0, 2), (x, 2, 3), (x, 2, 2), (x, y, 0), (x, x, 0),
          ((x, 0),), ((x, 2), 3), ((x, 1), 3), ((x, n), 1), ((x, n), (x, k)), ((x, n), (x, -n)),
          ((x, neg),), ((x, 2), (y, 1), x), (x, y, x), (y, x, y), ((x, 1, 2),), ((x,),), (Tuple(),),
          (Tuple(), x), (x, half), ((x, half),), (true,), (x, Tuple(y, 2)), ((x, Float(2)),),
          (x, S(2), y, S(3)), ((x, m),), ((x, m), (y, k)), ((x, Float(0)), y),
          ((x, x),), ((x, y), y), (x, 1), (x, 1, 1), (x, oo), ((x, oo),), (x, z, y, a)]:
    for e in [f(x), f(x, y), x**2*y, S(5), x + y, Derivative(f(x, y), x), sin(x)*exp(y), y**3]:
        d_diff(e, *v)
        d_deriv(e, *v)
        d_deriv(e, *v, evaluate=True)

for e in FUNS + ELEM + [f(x*y, x + y), f(1, x), f(x, x*f(x)), F(A*x)]:
    for ix in range(0, 4) if e.is_Function else ():
        d_fdiff(e, ix)

# ---------------------------------------------------------------------------
# variable order

VARS = [x, y, z, fx, fy, gx, f(x, y), Derivative(f(x), x), Derivative(g(y), y),
        Derivative(f(x), (x, 2)), f(g(x)), Derivative(f(g(x)), g(x)), ib[i], i,
        Derivative(g(x), x)]
for _ in range(250):
    vs = [R.choice(VARS) for _ in range(R.randint(2, 5))]
    vs = [(v, R.choice([S.One, S(2), n])) if R.random() < 0.4 else v for v in vs]
    e = R.choice([u(*VARS[:9]), u(x, y, fx, Derivative(f(x), x)), u(f(g(x)), gx, x, i, ib[i])])
    d_deriv(e, *vs)
    d_diff(e, *vs)
    dd = tryit(lambda: Derivative(e, *vs))
    if isinstance(dd, Derivative):
        method("canonical", dd)
        method("variables", dd)
        method("derivative_count", dd)
        d_doit(dd)
method("variables", *[d for d in DERS if d.is_Derivative])
method("canonical", *[d for d in DERS if d.is_Derivative])

# ---------------------------------------------------------------------------
# Subs

d_Subs(f(x), [], [])
for e, vs, ps in [
        (f(x), [x, x], [1, 2]), (f(x), [x], [1, 2]), (f(x), [x, y], [1]),
        (f(x, y), [x, y], [1, 2]), (f(x, y), [y, x], [2, 1]), (x, [y], [z]),
        (Subs(f(x, y), x, 1), [y], [2]), (Subs(f(x), x, y), [y], [2]),
        (Subs(f(x), x, y), [x], [2]), (Symbol("_0") + Symbol("_1"), symbols("_0 _1"), [1, 0]),
        (f(x), [f(x)], [0]), (f(x), [2], [x]), (f(x), [x], [Float("0.5")]),
        (f(x), [x], [Dummy("q", dummy_index=1002)]), (f(x)*x, [x], [sqrt(2)*y + Dummy("q", dummy_index=1002)]), (x, [x], [Tuple(1, 2)])]:
    d_Subs(e, vs, ps)
EQ = SUBSS + [Subs(x, x, 0), Subs(y, y, 0), Subs(f(x), x, 1), Subs(f(y), y, 1), Subs(f(y), y, 0),
              Subs(f(x, y), (y, x), (x, y)), Subs(f(z), z, y), Subs(x, y, 1), Subs(x, z, 1),
              Subs(x + y, (x, y), (1, 1)), Subs(y + x, (y, x), (1, 1)), Subs(z, (x, y), (1, 2)),
              Subs(z, (y, x), (2, 1)), Subs(f(x), x, Symbol("_0")), Subs(f(z), z, 0)]
for ix, e in enumerate(EQ):
    for q in EQ[ix:]:
        add("eq", [e, q], lambda e_, q_: e_ == q_)
        if R.random() < 0.3:
            add("add", [e, q], lambda e_, q_: e_ + q_)
            add("mul", [e, q], lambda e_, q_: 2*e_*q_)

# ---------------------------------------------------------------------------
# substitution, doit and the methods

TARGETS = DERS + SUBSS + CONT + [
    Derivative(f(x, y), x, y)*x, Derivative(f(x*y), x), Derivative(f(x, g(y)), y),
    Derivative(f(z, g(u(x), y)), y), Derivative(f(x, y), (x, n), (y, 2)),
    Derivative(f(g(x), g(y)), g(x), g(y)), Derivative(f(f(x)), f(x)),
    Derivative(f(x), x, x)*Derivative(g(x), x) + f(x),
    Integral(Derivative(f(x, t), t), (x, 0, t)), Integral(f(x, y), (x, y), (y, 1, x)),
    Integral(f(x)*g(y), (x, f(y), 1), y), Integral(x*y, (x, y, z), (y, 0, x))]
OLDNEW = [(x, y), (x, 2), (x, y**2), (x, y + 1), (x, fx), (x, gx), (x, -x), (x, t),
          (y, x), (y, 2), (y, x*y), (y, t), (y, gx), (n, 2), (n, k), (n, x), (k, 1), (z, x),
          (a, x), (a, 0), (fx, gx), (fx, x), (fx, 1), (fx, sin(x)), (fx, f(y)), (fx, x*y),
          (gx, x), (gx, y), (gx, g(y)), (gx, x**2), (g(y), gx), (f(x, y), x*y), (f(x, y), f(y, x)),
          (f(x, y), gx), (Derivative(f(x), x), x), (Derivative(f(x), x), gx),
          (Derivative(f(x), x), Derivative(g(x), x)), (Derivative(f(x), x), 5),
          (Derivative(f(x, y), x), gx), (Derivative(f(x, y), y), x), (Derivative(f(x), (x, 2)), y),
          (Derivative(f(x, y), y, x), z), (sin(x), cos(x)), (x, oo), (y, oo), (x, I), (x, r),
          (x, A), (y, true), (x, Tuple(1, 2)), (x, ib[i])]
for e in TARGETS:
    for o, w in OLDNEW:
        if e.has(*[s_ for s_ in o.free_symbols]) or R.random() < 0.05:
            d_subs(e, S(o), S(w))
    d_simul(e, [(x, y), (y, x)])
    d_simul(e, [(x, 2*y), (y, S(3))])
    d_simul(e, [(fx, gx), (x, z)])
    method("func", e)
    if not e.has(Integral, Sum, Product, Limit) or R.random() < 0.3:
        d_doit(e)
        d_doit(e, deep=False)
    method("free_symbols", e)
    method("is_number", e)
    facts(e)
    if e.has(Integral, Sum, Product, Subs, Lambda):
        method("as_dummy", e)
d_doit(Derivative(f(x)*x, x, x), simplify=False)
d_doit(Derivative(x**2*exp(x), x, x), simplify=False)
for e in [Integral(x, x), Integral(x*(y + 1), (x, 1, 1)), 2*Integral(0, x) + x]:
    d_doit(e, integrals=False)
    d_doit(e)
for e in FUNS + ELEM + PRODS + SUMS:
    dd = Derivative(e, x)
    d_doit(dd)
    d_subs(dd, x, S(1))
    d_subs(dd, x, y)
    d_subs(dd, fx, S(3)*x)
    d_doit(Derivative(e, x, y) + Subs(e, x, 2))
    for pt in [S.Zero, y, x + 1]:
        d_doit(Subs(Derivative(e, x), x, pt))
        d_diff(Subs(e, x, pt), x)
        d_diff(Subs(e, x, pt*z), z)

# ---------------------------------------------------------------------------
# the containers' constructors

FNS = [x, x*y, f(x), S.One, S.Zero, nan, x + 1, A*x, Integral(x, (x, 0, 1)), Integral(x*y, y),
       Sum(x, (x, 1, y)), Product(x, (x, 1, y)), Eq(x, y), Piecewise((y, z > 1), (0, True)),
       Piecewise((x, z > 1), (0, True)), S(3), ib[i]*x]
LIMS = [(), (x,), (y,), ([x],), ([x, y],), ([x, 0, 1],), ([x, None],), ([x, 1, None],), ([x, None, 1],),
        ([x, None, None],), ([x, 0, y], [y, 1, 2]), (x, y), (x, [y, 0, x]), ([x, 0, 1], [x, 1, None]),
        ([x, 1, None], [y, 2, None]), ([x, 1, 2, 3],), ([x, 1, 2, 3, 4],), ([2, 0, 1],), (S(2),),
        (x + 1,), (f(x),), ([f(x), 0, 1],), ([f(x)],), ([x, Interval(0, 1)],),
        ([x, Interval.open(a, oo)],), ([x, Range(1, 5)],), ([x, Range(1, 10, 2)],),
        ([x, Range(10, 1, -3)],), ([x, Range(0, oo, 2)],), ([x, Range(-oo, 1, 3)],),
        ([x, Range(-oo, 1)],), ([x, FiniteSet(1, 2)],), ([x, S.EmptySet],), ([],),
        (Tuple(x, 0, 1),), (Tuple(x),), ([x, Tuple(0, 1)],), ([Tuple(x, 0), 1],), (true,),
        (Derivative(f(x), x),), ([ib[i], 0, 1],), ([x, x, x],), ([x, y, y],), ([x, oo, -oo],),
        ([x, 0, sin(y)], z), ([x, 1, n],), ([x, a, b], [y, a, b], [z, a, b]), ([A, 0, 1],),
        (Idx("w", 3),), ([Idx("w", 3), 1, 2],), ([Idx("w", 3), 0, 5],), ([Idx("w", 3), -1, 2],),
        ([Idx("w", 3), 1],), (Idx("w"),), ([Idx("w"), 0, y],), ([Idx("w", (a, b)), 0, 1],)]
for cls in (Integral, Sum, Product):
    for e in FNS:
        for ls in LIMS:
            d_new(cls, e, *ls)
for d_ in ["+", "-", "+-", "x", ""]:
    for z0 in [S.Zero, oo, -oo, I*oo, -I*oo, zoo, x, x + 1, y, nan]:
        add("Limit", [x*f(x), x, z0, d_], lambda e_, z_, q, w: Limit(e_, z_, q, w))
ORD = [x, x**2, 3*x**2, x*y, x**3*y**2, 1/x, sqrt(x), x**a, x**n*y, S.One, S.Zero, S(7), pi*x, y,
       2**y*x, x**Rational(3, 2)*z, Order(x), Order(x, (x, oo)), Order(x*y), nan, -x, -x**2*a]
OARGS = [(), (x,), (y,), (x, y), (y, x), ([x, 0],), ([x, oo],), ([x, -oo],), ([x, 0], [y, 0]),
         ([x, 0], [y, 1]), (x, x), (2,), (x + 1,), ([x, y],), ([x, x],), ([x, oo], [y, oo]),
         ([x, I*oo],), ([x, 1],), ([x, 1, 2],)]
for e in ORD:
    for ls in OARGS:
        add("Order", [e, list(ls)],
            lambda e_, l_: Order(e_, *[tuple(q) if isinstance(q, list) else q for q in l_]))
OS = [o for o in (tryit(lambda: Order(e, *ls)) for e in
                  [x, x**2, x**3, 1/x, S.One, x*y, x**2*y, sqrt(x), x**n, S.Zero]
                  for ls in [(), (x,), (x, y), ((x, oo),)])
      if o is not None and o.is_Order]
for o in OS:
    for e in OS + [x, x**2, 2*x**3, S.One, S.Zero, y, x*y, 1/x, nan, x**n]:
        if R.random() < 0.6:
            add("contains", [o, e], lambda o_, e_: o_.contains(e_))
        if R.random() < 0.6:
            add("add", [o, e], lambda o_, e_: o_ + e_)
            add("mul", [o, e], lambda o_, e_: 2*o_*e_)
    for q in [S.Zero, S.One, S(2), half, S(-1), x, Order(1)]:
        add("pow", [o, q], lambda o_, q_: o_**q_)
    for w in [y, S.Zero, S(2), 2*x, x**2, -x, y**2, x*y, x + 1, 1/x, x + y]:
        d_subs(o, x, w)
    method("conjugate", o)
    method("transpose", o)
    d_diff(o, x)

LIMC = [e for e in CONT if isinstance(e, (Integral, Sum, Product))]
LIMC += [q for q in (tryit(lambda: cls(e, ls)) for cls in (Integral, Sum, Product)
                     for e in [p, neg, r, k*x, f(k), S.Zero, 1/k, I*r, x + y, A*k, fr(k), p*(r + 1)]
                     for ls in [(k, 1, 3), (k, 3, 1), (k, 1, n), (k, 0, oo), (k, n, m), (r, 1, p),
                                (p, 0, 1), (x, y, z), (k, neg, n), (k, n, n)]) if q is not None]
for e in LIMC:
    facts(e)
    method("conjugate", e)
    method("adjoint", e)
    method("transpose", e)
    method("expand", e)
    method("has_finite_limits", e)
    method("has_reversed_limits", e)
    method("bound_symbols", e)
    if not isinstance(e, Integral):
        method("has_empty_sequence", e)

# ---------------------------------------------------------------------------
# finite differences

for e in [Derivative(f(x), x), Derivative(f(x), (x, 2)), Derivative(f(x), (x, 3)),
          Derivative(f(x, y), x, y), Derivative(f(x), x)*2 + x, Derivative(f(x), (x, n)), x, f(x),
          Derivative(f(x)*x, x), Derivative(f(x, y), (x, 2), y)]:
    for pts in [S.One, h, [x, x + h, x + 2*h], [x - h, x + h], [x], g(x), S(2), [S.Zero, S.One, S(2)], []]:
        for x0, w in [(None, None), (x + h, None), (S.Zero, x), (None, x), (None, y)]:
            add("finite_difference",
                [e, pts, x0 if x0 is None else enc(x0), w if w is None else enc(w)],
                lambda e_, p_, x_, w_: e_.as_finite_difference(p_, x_, w_)
                if e_.is_Derivative else __import__(
                    "sympy.calculus.finite_diff", fromlist=["_"])._as_finite_diff(e_, p_, x_, w_))

# ---------------------------------------------------------------------------
# the constructors in parsed code

for text in [
        "Derivative(f(x), x)", "Derivative(f(x), x, 2)", "Derivative(f(x), (x, 2))",
        "Derivative(x**2, x, evaluate=True)", "Derivative(x**2, x, evaluate=False)",
        "Derivative(f(x, y), x, y, x)", "Derivative(2, x)", "Derivative(x + y)", "Derivative()",
        "Derivative(f(x), 2)", "Derivative(x**2)", "Derivative(f(x), (x, n))", "Derivative(f(x), (x, 0))",
        "Integral(x, x)", "Integral(x, (x, 0, 1))", "Integral(x, (x, 1))", "Integral(x)",
        "Integral(x*y)", "Integral(f(x), (x, a, b), (y, 0, x))", "Integral(x, 2)", "Integral()",
        "Integral(x, (x,))", "Integral(x, x, y)", "Integral(Integral(x, x), y)",
        "Sum(k, (k, 1, 3))", "Sum(k**2, (k, 1, n))", "Sum(k, k)", "Sum(k)", "Sum(1/k, (k, 1, oo))",
        "Product(k, (k, 1, n))", "Product(k, k)", "Product(x, (k, 1, 3)) + 1",
        "Limit(sin(x)/x, x, 0)", "Limit(1/x, x, 0, '-')", "Limit(1/x, x, 0, dir='-')",
        "Limit(1/x, x, oo)", "Limit(1/x, x, 0, dir='z')", "Limit(x, x)", "Limit(1/x, x, x)",
        "Limit(1/x, x, 0, '+-')", "Limit(1/x, x, 0, dir=Symbol('-'))", "Limit(1/x, x, 0, foo=1)",
        "Order(x)", "Order(x**2, x)", "Order(x**2, (x, oo))", "O(x**2)", "x + O(x**2)", "x**3 + O(x**2)",
        "O(x)*x", "O(1)", "2*O(x**2)", "Derivative(Integral(f(x), x), y)", "Order(x, 2)"]:
    V.append(vector("parse", [text], lambda s_: out(parse_expr(s_))))

# ---------------------------------------------------------------------------
# random expressions

LEAVES = [x, x, y, r, a, Integer(2), half, Integer(-1), fx, gx, f(x, y), n]


def rexpr(depth):
    q = R.random()
    if depth == 0 or q < 0.15:
        return R.choice(LEAVES)
    if q < 0.35:
        return Add(*[rexpr(depth - 1) for _ in range(R.randint(2, 3))])
    if q < 0.6:
        return Mul(*[rexpr(depth - 1) for _ in range(R.randint(2, 3))])
    if q < 0.75:
        return Pow(rexpr(depth - 1), R.choice([S(2), S(-1), half, a, x, S(3)]))
    fn = R.choice([exp, log, sin, cos, f, g, f, atan, sinh, Abs, re, conjugate,
                   lambda q_: f(q_, R.choice([x, y])), lambda q_: Derivative(q_, x),
                   lambda q_: Integral(q_, (x, 0, y)), lambda q_: Subs(q_, x, R.choice([y, S.Zero, 2*x]))])
    return fn(rexpr(depth - 1))


count = 0
while count < 1400:
    e = tryit(lambda: rexpr(3))
    if e is None or not tryit(
            lambda: not (e.is_number or len(str(e)) > 90 or e.has(nan, zoo))):
        continue
    count += 1
    d_diff(e, R.choice([x, y, r, fx, a]))
    if len(str(e)) < 50:
        d_diff(e, x, R.choice([x, y, 2]))
        d_diff(e, R.choice([fx, gx, x]), R.choice([x, y, fx]))
    d_deriv(e, *R.choice([(x,), (y, x), (x, 2), (fx,), (x, y, x)]))
    o, w = R.choice(OLDNEW[:40])
    if o in e.free_symbols or not o.is_Symbol:
        d_subs(Derivative(e, R.choice([x, y])), S(o), S(w))
    if len(str(e)) < 40 and not e.has(Integral):
        d_doit(Derivative(e, x))
        inner = tryit(lambda: Subs(e, x, y))
        if inner is not None:
            d_doit(inner)

write("deriv", V, "Derivative, diff, fdiff, Subs, and the unevaluated Integral, Sum, "
      "Product, Limit and Order; see oracle/gen_diff_deriv.py")
