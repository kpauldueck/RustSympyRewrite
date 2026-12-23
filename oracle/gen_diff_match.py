"""Differential vectors for rsympy-core's pattern matching: `Basic.match`
and every core `matches` method, `replace`, `find`, `count`,
`Add._combine_inverse`, `Mul._combine_inverse`, and the helpers they call
(`signsimp`, `collect`, `count_ops`, `as_coeff_mul(*deps)`, ...).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_match.py

Writes oracle/diff/core_match.json, replayed by
crates/rsympy-core/tests/diff_match.rs. The vectors come from

- SymPy's own tests: their functions are run with `match`, `matches`,
  `find`, `count`, `replace`, `signsimp`, `collect`, `count_ops` and
  `_combine_inverse` recording what they are called with (test_match.py
  first of all, and the other files in `HARVEST`);
- random sums against patterns with symbolic coefficients (`polynomials`);
- a matrix of patterns by expressions, for commutative, non-commutative,
  and Boolean, relational and Tuple objects;
- hand-picked cases for `repl_dict`, `old=True`, `replace`'s options and
  Wild's `exclude` and `properties`.

Hash seeds. `AssocOp._matches_commutative` passes a *set* of symbols to
`collect`, which is greedy in the order it gets them, so some matches have a
different answer under each PYTHONHASHSEED. The generator hands `collect`
those symbols sorted by name instead, notes which vectors had a set of two
or more, reruns those with every other order, and keeps only the vectors
whose answer never changes; so nothing here depends on the seed. The number
dropped is printed and recorded in the file's `doc`. (`find` returns a set;
the vectors have `find(group=True)`, a dict in preorder.)
"""

import hashlib
import importlib
import inspect
import itertools
import json
import random
import re

import sympy as sp
from sympy import (Abs, Add, And, Basic, Derivative, E, Eq, Float, Function,
                   Ge, Gt, I, Integer, Lt, Max, Mul, Ne, Not, Or, Pow,
                   Rational, S, Symbol, Tuple, Wild, cos, exp, log, nan, oo,
                   pi, sin, sqrt, symbols, zoo)
from sympy.core.function import AppliedUndef, UndefinedFunction, WildFunction

from exprenc import PROPERTIES, enc, vector, write

# ---------------------------------------------------------------------------
# what each op calls


def op_match(e, pat, old):
    return e.match(pat, old=old)


def op_matches(pat, e, d):
    return pat.matches(e, d)


def op_find(e, q):
    found = e.find(q, group=True)
    assert e.find(q) == set(found)
    return found


def op_count(e, q):
    return e.count(q)


CLASSES = {"Add": Add, "Mul": Mul, "Pow": Pow, "Symbol": Symbol,
           "Integer": Integer, "Rational": Rational, "sin": sin, "cos": cos,
           "exp": exp, "log": log, "AppliedUndef": AppliedUndef,
           "Tuple": Tuple, "Wild": Wild}
QUERIES = {
    "is_Pow": lambda e: e.is_Pow,
    "is_Add": lambda e: e.is_Add,
    "is_Mul": lambda e: e.is_Mul,
    "is_Symbol": lambda e: e.is_Symbol,
    "is_Rational": lambda e: e.is_Rational,
    "all": lambda e: True,
}
VALUES = {
    "neg": lambda e: -e,
    "double": lambda e: 2*e,
    "square": lambda e: e**2,
    "first_arg": lambda e: e.args[0] if e.args else e,
    "one": lambda e: S.One,
    "none": lambda e: None,
}
ARGS = {
    "sum": lambda *a: Add(*a),
    "product": lambda *a: Mul(*a),
    "last": lambda *a: a[-1],
    "none": lambda *a: None,
}
KEYWORDS = {
    "sum": lambda **k: Add(*k.values()),
    "names": lambda **k: Mul(*[Symbol(n)**v for n, v in k.items()]),
    "none": lambda **k: None,
}


def op_find_class(e, name):
    return e.find(CLASSES[name], group=True)


def op_find_call(e, name):
    return e.find(QUERIES[name], group=True)


def op_count_class(e, name):
    return e.count(CLASSES[name])


def replace_with(q, v):
    """`e.replace(q, v, map=True, ...)`, checked against map=False."""
    def fn(e, *a):
        *_, exact, simultaneous = a
        kw = {"exact": exact, "simultaneous": simultaneous}
        query, value = q(*a), v(*a)
        rv, mapping = e.replace(query, value, map=True, **kw)
        assert e.replace(query, value, **kw) == rv
        return (rv, mapping)
    return fn


OPS = {
    "match": op_match,
    "matches": op_matches,
    "find": op_find,
    "find_class": op_find_class,
    "find_call": op_find_call,
    "count": op_count,
    "count_class": op_count_class,
    "replace_expr": replace_with(lambda q, v, *_: q, lambda q, v, *_: v),
    "replace_keywords": replace_with(lambda q, v, *_: q,
                                     lambda q, v, *_: KEYWORDS[v]),
    "replace_class": replace_with(lambda q, v, *_: CLASSES[q],
                                  lambda q, v, *_: CLASSES[v]),
    "replace_args": replace_with(lambda q, v, *_: CLASSES[q],
                                 lambda q, v, *_: ARGS[v]),
    "replace_call": replace_with(lambda q, v, *_: QUERIES[q],
                                 lambda q, v, *_: VALUES[v]),
    # the TypeErrors for a value that does not fit the query
    "replace_class_expr": replace_with(lambda q, v, *_: CLASSES[q],
                                       lambda q, v, *_: v),
    "replace_call_expr": replace_with(lambda q, v, *_: QUERIES[q],
                                      lambda q, v, *_: v),
    "add_combine_inverse": Add._combine_inverse,
    "mul_combine_inverse": Mul._combine_inverse,
    "signsimp": lambda e, ev: sp.signsimp(e, evaluate=ev),
    "count_ops": lambda e: sp.count_ops(e),
    "count_ops_visual": lambda e: sp.count_ops(e, visual=True),
    "collect": lambda e, syms, exact: sp.collect(e, syms, exact=exact),
    "collect_dict": lambda e, syms, exact: sp.collect(
        e, syms, evaluate=False, exact=exact),
    "as_coeff_mul": lambda e, deps: e.as_coeff_mul(*deps),
    "as_coeff_add": lambda e, deps: e.as_coeff_add(*deps),
    "as_coefficient": lambda e, x: e.as_coefficient(x),
    "as_coefficients_dict": lambda e, syms: dict(
        e.as_coefficients_dict(*syms)),
    "as_coeff_exponent": lambda e, x: e.as_coeff_exponent(x),
    "extract_multiplicatively": lambda e, c: e.extract_multiplicatively(c),
    "extract_additively": lambda e, c: e.extract_additively(c),
    "extract_branch_factor": lambda e, half: e.extract_branch_factor(
        allow_half=half),
}

# ---------------------------------------------------------------------------
# collecting (op, args)

CASES = []
_seen = set()
SKIPPED = []


def plain(a):
    """The part of `a` that identifies it, or an exception if it cannot be
    encoded."""
    if isinstance(a, type) or not isinstance(
            a, (Basic, bool, int, str, type(None), list, dict)):
        raise TypeError(f"cannot encode {a!r}")
    if isinstance(a, Basic):
        return enc(a)
    if isinstance(a, list):
        return [plain(x) for x in a]
    if isinstance(a, dict):
        return [[plain(k), plain(v)] for k, v in a.items()]
    return a


# classes rsympy-core has no node for
UNMODELLED = ("Poly(", "meijerg(", "MatrixSymbol(", "hyper(", "Dict(",
              "ImmutableDenseMatrix(", "MutableDenseMatrix(", "Basic(")


# The helpers have far more cases than the file needs: keep one in n.
ONE_IN = {
    "replace_keywords": 10, "replace_expr": 9, "replace_call": 5,
    "replace_args": 3, "collect": 7, "collect_dict": 3,
    "add_combine_inverse": 8, "mul_combine_inverse": 7, "as_coefficient": 12,
    "extract_multiplicatively": 9, "extract_additively": 8,
    "as_coeff_mul": 10, "as_coeff_add": 10, "as_coefficients_dict": 6,
    "as_coeff_exponent": 3, "signsimp": 2,
}


def sampled(op, key):
    n = ONE_IN.get(op, 1)
    return int(hashlib.sha256(key.encode()).hexdigest(), 16) % n == 0


def case(op, *args, harvested=False):
    try:
        key = json.dumps([op, [plain(a) for a in args]])
    except Exception as exc:  # noqa: BLE001: not encodable
        SKIPPED.append((op, type(exc).__name__))
        return
    if any(c in key for c in UNMODELLED) or "Dummy(" in key:
        SKIPPED.append((op, "unmodelled"))
        return
    if key not in _seen and (harvested or sampled(op, key)):
        _seen.add(key)
        CASES.append((op, args))


# ---------------------------------------------------------------------------
# SymPy's own tests

HARVEST = [
    "sympy.core.tests.test_match",
    "sympy.core.tests.test_symbol",
    "sympy.core.tests.test_basic",
    "sympy.core.tests.test_expr",
    "sympy.core.tests.test_function",
    "sympy.core.tests.test_subs",
    "sympy.core.tests.test_count_ops",
    "sympy.simplify.tests.test_radsimp",
    "sympy.simplify.tests.test_simplify",
]


class Recorder:
    """Records the outermost calls to the functions under test."""

    def __init__(self):
        self.depth = 0
        self.undo = []

    def wrap(self, owner, name, record):
        old = owner.__dict__[name]
        fn = old.__func__ if isinstance(old, staticmethod) else old

        def new(*args, **kw):
            if self.depth == 0:
                self.depth += 1
                try:
                    record(*args, **kw)
                except Exception:  # noqa: BLE001: a call we don't model
                    SKIPPED.append((name, "call"))
                finally:
                    self.depth -= 1
            self.depth += 1
            try:
                return fn(*args, **kw)
            finally:
                self.depth -= 1

        setattr(owner, name, staticmethod(new)
                if isinstance(old, staticmethod) else new)
        self.undo.append((owner, name, old))

    def restore(self):
        for owner, name, old in reversed(self.undo):
            setattr(owner, name, old)


def harvest():
    r = Recorder()

    def case(*args):
        globals()["case"](*args, harvested=True)

    def rec_match(e, pat, old=False):
        case("match", e, sp.sympify(pat), old)

    def rec_matches(pat, e, repl_dict=None, old=False):
        assert not old
        case("matches", pat, sp.sympify(e), repl_dict)

    def rec_find(e, q, group=False):
        case("find", e, sp.sympify(q))

    def rec_count(e, q):
        case("count", e, sp.sympify(q))

    def rec_replace(e, q, v, map=False, simultaneous=True, exact=None):
        q, v = sp.sympify(q), sp.sympify(v)
        assert isinstance(q, Basic) and isinstance(v, Basic)
        case("replace_expr", e, q, v, exact, simultaneous)

    def rec_signsimp(e, evaluate=None):
        case("signsimp", sp.sympify(e), evaluate)

    def rec_collect(e, syms, func=None, evaluate=None, exact=False,
                    distribute_order_term=True):
        assert func is None and exact is not None
        syms = list(syms) if sp.iterable(syms) else [syms]
        assert all(sp.sympify(x).is_Symbol for x in syms)
        op = "collect" if evaluate is not False else "collect_dict"
        case(op, sp.sympify(e), [sp.sympify(x) for x in syms], exact)

    def rec_count_ops(e, visual=False):
        assert isinstance(e, Basic)
        case("count_ops_visual" if visual else "count_ops", e)

    from sympy.core.basic import Atom
    mods = [importlib.import_module(m) for m in HARVEST]
    r.wrap(Basic, "match", rec_match)
    r.wrap(Basic, "find", rec_find)
    r.wrap(Basic, "count", rec_count)
    r.wrap(Basic, "replace", rec_replace)
    for cls in (Basic, Atom, Wild, WildFunction, Add, Mul, Pow):
        r.wrap(cls, "matches", rec_matches)
    r.wrap(Add, "_combine_inverse",
           lambda a, b: case("add_combine_inverse", a, b))
    r.wrap(Mul, "_combine_inverse",
           lambda a, b: case("mul_combine_inverse", a, b))
    for mod in mods:
        for name, rec in (("signsimp", rec_signsimp),
                          ("collect", rec_collect),
                          ("count_ops", rec_count_ops)):
            if name in mod.__dict__:
                r.wrap(ModuleDict(mod), name, rec)
    try:
        for mod in mods:
            for name, fn in list(vars(mod).items()):
                if name.startswith("test_") and callable(fn) \
                        and CALLS.search(source(fn)):
                    random.seed(0)
                    try:
                        fn()
                    except Exception:  # noqa: BLE001: an XFAIL
                        SKIPPED.append((name, "test"))
    finally:
        r.restore()


class ModuleDict:
    """Lets Recorder.wrap patch a module's globals like a class's."""

    def __init__(self, mod):
        object.__setattr__(self, "mod", mod)

    @property
    def __dict__(self):
        return self.mod.__dict__

    def __setattr__(self, name, value):
        setattr(self.mod, name, value)


# which test functions to run: those that call what we record
CALLS = re.compile(r"\.match\(|\.matches\(|\.find\(|\.count\(|\.replace\("
                   r"|signsimp\(|count_ops\(|collect\(|_combine_inverse")


def source(fn):
    text = inspect.getsource(inspect.unwrap(fn))
    # simplify's own tests are slow, and record what `simplify` calls
    return "" if re.search(r"[^s]simplify\(|integrate\(", text) else text


# ---------------------------------------------------------------------------
# the matrix

x, y, z, a, b = symbols("x y z a b")
p_ = Symbol("p", positive=True)
n = Symbol("n", integer=True)
A, B, C = symbols("A B C", commutative=False)
f, g = Function("f"), Function("g")
P, Q, R = Wild("P"), Wild("Q"), Wild("R")
Px = Wild("Px", exclude=[x])
Qx = Wild("Qx", exclude=[x])
Pf = Wild("Pf", exclude=[f])
Pfx = Wild("Pfx", exclude=[f(x), sin])
Pi_ = Wild("Pi", properties=[PROPERTIES["prop_is_Integer"]])
Pnz = Wild("Pnz", exclude=[x], properties=[PROPERTIES["prop_nonzero"]])
Psym = Wild("Psym", properties=[PROPERTIES["prop_is_Symbol"]])
P0 = Wild("P0", exclude=[0])
W, V = Wild("W", commutative=False), Wild("V", commutative=False)
F = WildFunction("F")
half = Rational(1, 2)

PATTERNS = [
    P, Px, Pi_, Psym, F, x, S.One,
    P + Q, P + 1, P + x, P - x, x - P, P + 2*Q, 2*P + 3, P + Q + R, 1 - P,
    P*x, P*Q, 2*P, -P, P/x, P/Q, x/P, P*Q*R, P*x*y, -P*x, P*(x + y),
    P**2, x**P, P**Q, P**P, 1/P, sqrt(P), P**half*Q, P*x**Q, P**x, 2**P,
    P**-2, P**Pi_,
    Px*x + Qx, P*x + Q, Px*x**2 + Qx*x + R, P*x**2 + Q*x, P*x + Q*y,
    P*x + Q*y + R, Px*x**Qx, Px*x**Qx + R, P0*x + Q, Pnz*x + Qx,
    P*x + P, P*x + P*y, P*x*y + Q*x, x*(P + Q), (P + Q)**2, (x + P)**Q,
    P/(Q*x + R), Px/(Qx*x + 1), (P*x + 1)*(Q*x + 1), Pi_*P, Pi_*x + Q,
    Pi_ + P, Psym*P, Psym + P, P*a*x + Q*b*y,
    sin(P), P*sin(Q), sin(P)*cos(Q), sin(P)**2 + cos(P)**2, P*sin(x) + Q,
    exp(P), P*exp(Q*x), exp(P*x + Q), log(P) + Q, P*log(x) + Q,
    f(P), P*f(x) + Q, Pf*f(x) + Pfx, f(P, Q), P*F, P + F, F**2, g(P)*Q,
    P*I + Q, P*pi, P*oo, P + oo, Float(0.5)*P, Max(P, x), Abs(P),
]
EXPRS = [
    S.Zero, S.One, S.NegativeOne, Integer(6), half, Float(2.5), pi, I, E,
    oo, -oo, zoo, nan, sqrt(2), 2*I, 1 + I, oo*x, x + oo,
    x, -x, y, p_, 2*x, x/2, 3*x*y, x*y, x*y*z, a*x*y, x/y, 1/x, 2/x, -3*x*y,
    x + 1, x - 1, 1 - x, x + y, x - y, 2*x + 3, 2*x + 3*y, 4*x + 5*y + 6,
    x + y + z, x + sqrt(2) + 3, a*x + b, a*x + b*y, a*x + a*y, a*x + b*x + y,
    x**2, x**3, x**-2, sqrt(x), x**y, x**n, 2**x, p_**half, (2*x)**2, x*2**x,
    x**2 + x, x**2 + 2*x + 1, 3*x**2 - x + 7, a*x**2 + b*x + 1,
    x**3 + x, x*(x + 1), x*(y + 1), 2*(x + 1), (x + 1)**2, (x + y)**2,
    (x - y)**-1, (x + 1)*(y + 1), (2*x + 1)*(3*x + 1), 3/(4*x + 5),
    x**2*y**3, 2*x**2*y, -x**2*y + x*y, x*y + 1, x*y + x, x*y + x*z,
    sin(x), 2*sin(x), sin(2*x), sin(x)*cos(y), sin(x)**2, sin(x)**2 + cos(x)**2,
    sin(x) + cos(y) + 2, x*sin(y) + y*sin(x), exp(x), exp(-x), 3*exp(2*x + 1),
    x*exp(x), log(x), 2*log(x) + 3, log(x*y), f(x), 2*f(x), f(x) + x, f(x)**2,
    f(x, y), f(x + 1), a*f(x) + b, f(x)*g(y), g(f(x)), Max(x, y), Abs(x + 1),
    P, P + x, 2*P, Q*x,
]

NC_PATTERNS = [
    W, W*V, W*A, A*W, W**2, W*B*W, W*W*C, A*B*W, A*W*B, P*W, P*A, P*Q*A*B,
    P*W*V, 2*W, -W, W + V, W + A, P*A + Q, W*A + B, W**P, A**P, A**W,
    P*W*B, (W + A)*B, P + W, A*B*W**-1, W**2*B*W**3, A*P, W*V*W,
    P + Q, P*Q, P, A, W/B, f(W), Px*W*V,
]
NC_EXPRS = [
    A, B, 2*A, x*A, -A, -x*A, A*B, B*A, A*B*C, x*A*B, x*y*A*B, 3*A*B, A*B*A,
    A*C*B*A*C, A*C*B*A*B, A**2, A**3, A**-1, A*B**2, A*B**4*C, A*B/C,
    A**2*B*A**3, A**2*B*A**2, A + B, A + x, 2*A + 3*B, A*B + B, A*B + B*A,
    x*A + y, (A + B)*C, (A + B)*(A + C), A**x, A**n, x, x*y, x + 1, S.One,
    A*B*A*B, f(A), A*(B*C)**-1, x*A + x*B,
]

true, false = S.true, S.false
OTHER_PATTERNS = [
    P < Q, P <= x, x < P, Eq(P, Q), Eq(P, 1), Ne(P, y), P > 1, P >= Q,
    And(P < Q, Eq(R, 1)), Or(P < 1, x > 1), Not(Eq(P, 1), evaluate=False),
    And(P > 0, Q > 0), Tuple(P, Q), Tuple(P, x), Tuple(P, P), Tuple(P + 1, P),
    Tuple(P < 1, P), Tuple(P), Tuple(), true, P, Tuple(Eq(P, 1), Q),
    Tuple(P*x, sin(P)), P + 1, 2*P, P**2, F, W*A,
]
OTHER_EXPRS = [
    x < y, x <= y, y < x, x > 1, 1 > x, Eq(x, y), Eq(x, 1), Ne(x, y),
    And(x < y, Eq(z, 1)), Or(x < 1, y > 1), And(x > 0, y > 0), And(a, b),
    Or(x < 1, x > 1), true, false, Tuple(x, y), Tuple(x, x), Tuple(y, x),
    Tuple(x + 1, x), Tuple(x + 1, y), Tuple(1, 2), Tuple(x < 1, x),
    Tuple(x < 1, y), Tuple(Eq(x, 1), y), Tuple(x), Tuple(), Tuple(2*x, sin(2)),
    Tuple(I < 1, x) if False else Tuple(I, x), x, x + 1, S.One, sin(x),
    Tuple(Tuple(x), y),
]


def matrix():
    for pats, exprs in ((PATTERNS, EXPRS), (NC_PATTERNS, NC_EXPRS),
                        (OTHER_PATTERNS, OTHER_EXPRS)):
        for pat in pats:
            for e in exprs:
                case("match", e, pat, False)


def polynomials():
    """Sums of monomials against patterns with monomial coefficients,
    which is where `_matches_commutative` resorts to `collect` on the
    pattern's symbols, often more than one."""
    r = random.Random(20261223)
    excludes = [[x], [y], [x, y], [], [a], [z, x]]
    factors = [x, y, z, a, b, S(2), S.One, x**2]

    def monomial():
        return Mul(*[r.choice(factors) for _ in range(r.randint(1, 3))])

    for _ in range(250):
        wilds = [Wild(c, exclude=r.choice(excludes)) for c in "PQR"]
        e = Add(*[monomial() for _ in range(r.randint(2, 5))])
        if r.random() < 0.3:
            e += x*(monomial() + monomial())
        pat = Add(*[w*r.choice([x*y, x*y*z, y, x, S.One, x**2*y])
                    for w in wilds[:r.randint(1, 3)]])
        case("match", e, pat, False)


# ---------------------------------------------------------------------------
# hand-picked


def hand_picked():
    # old=True, where the pattern is solved for the wild
    for pat in (P - x, x - P, P*x, P/x, P + x, P*x + Q, P*x*y, Px*x, P*A,
                P + x + y, P*x**2, 2*x + P):
        for e in (x - 2, 2/x, 6/x**2, y, x*y, x + y, -x, 3, 2*x + 1, x*A,
                  (x + 1)*(y + 1), x**2 + 1, sin(x)):
            case("match", sp.sympify(e), pat, True)

    # repl_dict
    dicts = [{}, {P: x}, {Q: S(2)}, {R: y, P: S.One}]
    for pat in (P, Px, P + Q, P*x, P**2, x**P, sin(P), x, F, Tuple(P, Q), x + 1,
                P*W, W*A, 2*P + 1, P**Q):
        for e in (x, S.One, 3*x, x + 1, x**2, sin(x), f(x), Tuple(x, y), x*A, A):
            for d in dicts:
                case("matches", pat, e, dict(d))

    # Wilds with the same name that only differ in exclude/properties
    P2 = Wild("P", exclude=[x])
    P3 = Wild("P", exclude=[y])
    P4 = Wild("P", exclude=[x, y])
    P5 = Wild("P", properties=[PROPERTIES["prop_is_Integer"]])
    P6 = Wild("P", properties=[PROPERTIES["prop_is_positive"]])
    for pat in (P2*x + P2, P*x + P2, P2**P, Tuple(P, P2), Tuple(P2, P4),
                Tuple(P5, P), P2 + P4, P5 + P, P5*x + P2):
        for e in (2*x + 2, x**2 + x, 3*x + y, Tuple(2, y), Tuple(x, x),
                  Tuple(y, 3), x**x, y**x, x + 3, S(6)):
            case("match", e, pat, False)
    for e in (x, y, -x, p_, S(2), S.Zero, half, x + 1, sin(x), f(x), f(y)):
        for w in (P2, P3, P4, P5, P6, Pf, Pfx, Pnz, Psym, P0,
                  Wild("P", properties=[PROPERTIES["prop_is_Add"]]),
                  Wild("P", exclude=[x + 1]), Wild("P", exclude=[sin, 2])):
            case("match", e, w, False)

    # huge coefficients and exponents
    for e in (S(10)**30*x, x**(10**20), A**5, 7*x + 7*y, -6*x*y, S(1000)):
        for pat in (P*x, P*Q, P + Q, P**2*Q, W*V, P**Q, 2*P + 3*Q):
            case("match", e, pat, False)

    trees = [
        x + y, 2*x*y + sin(x*y), f(1) + f(0), log(sin(x)) + tan2(x),
        x**(1 + y), x*(x*y + 1), sin(sin(x)) + cos(x)**2, (x + 1)**2 + x + 1,
        x*(x + 1)*(y + 1)/2, exp(x + 1)*x, sqrt(x)*2 + 3, -x - y, 1/(x*y),
        f(x + y) + f(x), x*A*B + A, Tuple(x + 1, Tuple(x, 2)), 1 + x*y*z,
        And(x > 1, y < 2), x*(1 + x*(2 + x)), S.Zero, x, Float(1.5)*x + 2,
        2*sin(x**3) + sin(x)*sin(y),
    ]
    queries = [P, P + 1, P*Q, 2*P, P**2, P**Q, sin(P), f(P), Px, Pi_, x,
               P + Q, x + 1, x**(1 + P), P*x, S.One, x*y, P*A]
    values = [P, S.Zero, x, P + 1, sin(P), 2*P, Q, P*Q, f(P + 1), x**-P, z]
    for t in trees:
        for q in queries:
            case("find", t, q)
            case("count", t, q)
        for name in CLASSES:
            case("find_class", t, name)
            case("count_class", t, name)
        for name in QUERIES:
            case("find_call", t, name)
            for v in VALUES:
                if name != "all" or v in ("neg", "none", "first_arg"):
                    for sim in (True, False):
                        case("replace_call", t, name, v, None, sim)
        for q in ("Add", "Mul", "sin", "AppliedUndef", "exp", "Symbol", "Pow"):
            for v in ARGS:
                if q != "Symbol" or v == "sum":
                    case("replace_args", t, q, v, None, True)
        for q, v in (("sin", "cos"), ("Add", "Mul"), ("Mul", "Add"),
                     ("exp", "log"), ("log", "sin"), ("AppliedUndef", "sin")):
            case("replace_class", t, q, v, None, True)
            case("replace_class", t, q, v, None, False)
        case("replace_class_expr", t, "sin", x, None, True)
        case("replace_call_expr", t, "is_Pow", x, None, True)
    for t in trees:
        for q in queries:
            for i, v in enumerate(values):
                if (len(enc(t)) + len(enc(q)) + i) % 4 == 0:
                    for exact in (None, True, False):
                        case("replace_expr", t, q, v, exact, i % 3 != 0)
            for v in KEYWORDS:
                for exact in (None, True, False):
                    case("replace_keywords", t, q, v, exact, True)

    # _combine_inverse
    ops = [x, y, 2*x, x*y, x*I*y, x*I, y*I, I, oo, -oo, oo*I*y, oo*I, oo*y,
           x*oo, -x*oo, -oo*y, x**(1 + y), x*x**(1 + y), 1 - exp(x/y),
           exp(x/y) - 1, x - y, y - x, 2*(x - y), S(2), half, Float(2.0),
           Float(0.5), pi, x**2, 1/x, -1/x, (x - y)*z, (y - x)**2, (x - y)**3,
           A, A*B, x*A, oo**2 * x, (x - oo)*(x + oo), 2*sqrt(2), S.NegativeOne,
           S.Zero, S.One, x + oo, oo**x, sin(x)]
    for l in ops:
        for r in ops:
            if l is not nan and r is not nan:
                case("add_combine_inverse", l, r)
                case("mul_combine_inverse", l, r)

    sums = EXPRS + NC_EXPRS + [
        y - x, x - y - z, z - x - y, (y - x)/(z - x), (y - x)**2*(x - y),
        (-x - y)*(x + y), exp(y - x), -(x - y), sin(y - x) + sin(x - y),
        x*(-1 + 1/x) + x*(1 - 1/x), (-1 + 1/x)/x/(1 - 1/x)**2 - 1/(-1 + 1/x)/x,
        Mul(-1, x - y, evaluate=False), Mul(-1, Mul(-1, x, evaluate=False),
                                            evaluate=False),
        Mul(2, x + 1, evaluate=False), f(y - x), (1 - x)**n, x*y**2/z + 1/x,
        a*x*y + b*x*y + x*y*z, x*y + 2*x*y**2 + y, a*x**y + b*x**y,
        a*x**(2*y) + b*x**(2*y), x**2*y + x**2 + x*y + y, (x*y)**2*a + (x*y)**2,
        a*sqrt(x) + b*sqrt(x) + x, x/3 + y*x/2 + 7, (a*x + b*x)*y + x,
        (a*x + b*x)**2 + x**2, A*x + B*x + A*y, x*f(x) + y*f(x),
        a*x**2 + b*x**2 + a*x - b*x + 1, x**2 + y*x**2 + x*y + y + a*y,
        x*exp(x) + x*exp(2*x), 1 + x*(1 + x), -x**2 + 1/x**2 - x,
    ]
    for e in sums:
        for ev in (None, True, False):
            case("signsimp", e, ev)
        case("extract_branch_factor", e, False)
        case("extract_branch_factor", e, True)
        case("count_ops", e)
        case("count_ops_visual", e)
        for syms in ([x], [y], [x, y], [y, x], [x, y, a], [n]):
            case("collect", e, syms, False)
            case("collect", e, syms, True)
        for syms in ([x], [y, x]):
            case("collect_dict", e, syms, False)
        for deps in ([x], [y], [x, y], [2], [x + 1]):
            deps = [sp.sympify(d) for d in deps]
            case("as_coeff_mul", e, deps)
            case("as_coeff_add", e, deps)
            case("as_coefficients_dict", e, deps)
        for deps in ([],):
            case("as_coeff_mul", e, deps)
            case("as_coeff_add", e, deps)
            case("as_coefficients_dict", e, deps)
        for c in (x, y, S(2), S(-1), x*y, x**2, x + 1, I, 2*x, sin(x), S(3)):
            case("as_coefficient", e, c)
            case("extract_multiplicatively", e, c)
            case("extract_additively", e, c)
        for c in (x, y, p_):
            case("as_coeff_exponent", e, c)
    for e in OTHER_EXPRS + OTHER_PATTERNS + [Not(a), sp.Xor(a, b), sp.ITE(a, b, x > 1),
                                             sp.FiniteSet(1, x + 1)]:
        case("count_ops", e)
        case("count_ops_visual", e)
        case("signsimp", e, None)


def tan2(e):
    return sp.tan(e**2)


# ---------------------------------------------------------------------------
# every order of the sets given to collect


class SetOrder:
    """Replaces `collect` where `_matches_commutative` imports it, to put
    the set it is given in a fixed order."""

    def __init__(self):
        radsimp = importlib.import_module("sympy.simplify.radsimp")
        self.collect = radsimp.collect
        self.rank = None
        self.sets = []
        radsimp.collect = self

    def __call__(self, e, syms, *args, **kw):
        if isinstance(syms, set):
            syms = sorted(syms, key=lambda s: s.name)
            if len(syms) > 1:
                self.sets.extend(s for s in syms if s not in self.sets)
                if self.rank:
                    # (a symbol no earlier run put in a set goes last)
                    syms.sort(key=lambda s: self.rank.index(s)
                              if s in self.rank else len(self.rank))
        return self.collect(e, syms, *args, **kw)

    def vector(self, op, args):
        """The vector, or None if it depends on the order of a set."""
        self.rank, self.sets = None, []
        v = vector(op, args, OPS[op])
        tried = None
        while tried != self.sets:
            # every order of the symbols seen so far; a run that meets new
            # ones starts another round
            tried = list(self.sets)
            for rank in itertools.permutations(tried):
                self.rank = rank
                if vector(op, args, OPS[op]) != v:
                    return None
        return v


def main():
    matrix()
    polynomials()
    hand_picked()
    harvest()
    order = SetOrder()
    vectors, unstable, skipped = [], 0, len(SKIPPED)
    for op, args in CASES:
        try:
            v = order.vector(op, list(args))
        except (TypeError, NameError, KeyError, AssertionError):
            skipped += 1  # an answer we cannot encode
            continue
        if v is None:
            unstable += 1
        elif any(c in json.dumps(v) for c in UNMODELLED + ("Dummy(",)) \
                or v["out"].get("error") == "RecursionError":
            skipped += 1
        else:
            vectors.append(v)
    print(f"{unstable} vectors dropped: SymPy's answer depends on the hash "
          f"seed; {skipped} not encodable")
    write("match", vectors,
          "Basic.match and matches, replace, find, count, _combine_inverse, "
          "signsimp, collect, count_ops, as_coeff_* and extract_* "
          f"(oracle/gen_diff_match.py). {unstable} cases whose answer in "
          "SymPy depends on PYTHONHASHSEED are left out.")


if __name__ == "__main__":
    main()
