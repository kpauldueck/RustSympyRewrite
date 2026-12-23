"""Differential vectors for `Min`, `Max`, `Rem`, the roots, `Piecewise` and
the Boolean functions of `sympy.logic.boolalg`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_piece.py

Writes oracle/diff/core_piece.json, replayed by
crates/rsympy-core/tests/diff_piece.rs. Inputs are SymPy's own examples (the
calls its tests of these classes make, written out below), a matrix of each
class over small argument lists, and random nested expressions. Operations
are the entries of OPS: `op`'s `args` are its SymPy arguments and `params`
its settings.

Some of these functions walk Python sets, so SymPy itself answers
differently from run to run. This script therefore computes every vector in
three processes, each with its own PYTHONHASHSEED and its own order for
`_ask` to visit facts in, and keeps the vectors they agree on. (The first
process visits facts in sorted order, as rsympy does.) Vectors with a Dummy
or an unevaluated set in the outcome are left out.
"""

import itertools
import json
import os
import pathlib
import random
import subprocess
import sys
import tempfile
import warnings

import sympy as sp
from sympy import (ITE, Abs, Add, And, Eq, Equivalent, Float, Function, Ge, Gt,
                   Heaviside, I, Implies, Integer, KroneckerDelta, Le, Lt, Max,
                   Min, Mul, Ne, Not, Or, Piecewise, Pow, Rational, Rem, S,
                   Symbol, Tuple, Xor, cos, exp, false, floor, log, nan, oo,
                   pi, re, sign, sin, sqrt, symbols, true, zoo)
from sympy.core.assumptions import _assume_defined
from sympy.core.parameters import evaluate as evaluating
from sympy.functions.elementary.miscellaneous import cbrt, real_root, root
from sympy.functions.elementary.piecewise import (ExprCondPair, _clip,
                                                  piecewise_exclusive,
                                                  piecewise_fold)
from sympy.logic.boolalg import (Exclusive, Nand, Nor, Xnor, bool_map,
                                 simplify_logic, truth_table)
from sympy.solvers.solveset import linear_coeffs

from exprenc import dec, enc, vector, write

SEEDS = 3

# ---------------------------------------------------------------------------
# operations

HEADS = {c.__name__: c for c in (
    Min, Max, Rem, Piecewise, ExprCondPair, And, Or, Not, Xor, Nand, Nor, Xnor,
    Implies, Equivalent, ITE, Exclusive, Add, Mul, Pow, Abs, sign, sp.atan2)}
ROOTS = {"sqrt": sp.sqrt, "cbrt": cbrt, "root": root, "real_root": real_root}
LATTICE = (And, Or, Min, Max)


def fix(e):
    """Gives a decoded lattice node the `_argset` that `LatticeOp.__new__`
    sets; the raw decoder builds it with `Basic.__new__`."""
    if isinstance(e, sp.Basic):
        for a in e.args:
            fix(a)
        if type(e) in LATTICE and not hasattr(e, "_argset"):
            e._argset = frozenset(e.args)
    return e


def optional(name):
    """`getattr(e, name)()` when `e` has the method, else None."""
    return lambda e: getattr(e, name)() if hasattr(e, name) else None


def call(*args, cls, **kw):
    glob = kw.pop("globl", True)
    with evaluating(glob):
        return HEADS[cls](*args, **kw)


def new_root(*args, name, **kw):
    return ROOTS[name](*args, **kw)


def intervals(p, sym, err):
    ok, rv = p._intervals(sym, err_on_Eq=err)
    return list(rv) if ok else None


def evalf(e, n, subs=None):
    subs = None if subs is None else dict([subs])
    return e.evalf(n, subs=subs)


def mapping(a, b):
    rv = bool_map(a, b)
    if isinstance(rv, tuple):
        return (rv[0], dict(sorted(rv[1].items(), key=lambda kv: enc(kv[0]))))
    return rv


OPS = {
    "call": call,
    "root": new_root,
    "is": lambda e, fact: getattr(e, "is_" + fact),
    "fdiff": lambda e, i: e.fdiff(int(i)),
    "derivative": lambda e, s: e._eval_derivative(s),
    "subs": lambda e, old, new: e.subs(old, new),
    "subs2": lambda e, a, b, c, d, simultaneous:
        e.subs([(a, b), (c, d)], simultaneous=simultaneous),
    "subs_class": lambda e, old, new: e.subs(getattr(sp, old), getattr(sp, new)),
    "xreplace": lambda e, old, new: e.xreplace({old: new}),
    "evalf": lambda e, n, *subs: evalf(e, int(n), subs or None),
    "rewrite_as": lambda e, target:
        getattr(e, "_eval_rewrite_as_" + target)(*e.args),
    "rewrite": lambda e, target: e.rewrite(target),
    "conjugate": optional("_eval_conjugate"),
    "transpose": optional("_eval_transpose"),
    "adjoint": optional("_eval_adjoint"),
    "pow": lambda a, b: a**b,
    "add": lambda a, b: a + b,
    "mul": lambda a, b: a * b,
    "rebuild": lambda e: e.func(*e.args),
    "str": str,
    "latex": sp.latex,
    "srepr": sp.srepr,
    "fold": lambda e, evaluate=True: piecewise_fold(e, evaluate=evaluate),
    "exclusive": lambda e, skip_nan, deep:
        piecewise_exclusive(e, skip_nan=skip_nan, deep=deep),
    "intervals": intervals,
    "clip": lambda a, b, c, d, k: _clip((a, b), (c, d), k),
    "simplify": lambda e: e.simplify(),
    "simplify_logic": lambda e, *dc, **kw:
        simplify_logic(e, **kw, **({"dontcare": dc[0]} if dc else {})),
    "to_nnf": lambda e, simplify: e.to_nnf(simplify=simplify),
    "bool_map": mapping,
    # (a literal gives back the int its symbol has)
    "truth_table": lambda e, *v: [(t, sp.sympify(r)) for t, r in truth_table(e, v)],
    "linear_coeffs": lambda e, *v: list(linear_coeffs(e, *v)),
}

LEFT_OUT = (sp.Dummy, sp.Set, sp.Derivative, sp.Integral)


def encodable(v):
    if isinstance(v, (tuple, list)):
        return all(map(encodable, v))
    if isinstance(v, dict):
        return encodable(list(v.items()))
    return not isinstance(v, sp.Basic) or not v.has(*LEFT_OUT)


class Vectors:
    """The vectors so far, without repeats."""

    def __init__(self):
        self.out, self.seen = [], set()

    def add(self, op, *args, **params):
        """Records `OPS[op](*args, **params)`."""
        key = json.dumps([op, [enc(a) if isinstance(a, sp.Basic) else a for a in args],
                          sorted(params.items())])
        if key in self.seen:
            return
        self.seen.add(key)

        def run(*a):
            rv = OPS[op](*[fix(v) for v in a], **params)
            if not encodable(rv):
                raise LookupError
            return rv

        try:
            vec = vector(op, list(args), run, **params)
        except (AssertionError, TypeError):  # exprenc cannot encode the outcome
            vec = None
        else:
            if vec["out"] == {"error": "LookupError"}:
                vec = None
        self.out.append((key, vec))


# ---------------------------------------------------------------------------
# expressions

x, y, z, a, b, c, d = symbols("x y z a b c d")
p = Symbol("p", positive=True)
q = Symbol("q", negative=True)
r = Symbol("r", real=True)
s = Symbol("s", real=True)
n = Symbol("n", integer=True)
m = Symbol("m", integer=True)
nn = Symbol("nn", nonnegative=True)
np = Symbol("np", nonpositive=True)
e0 = Symbol("e0", extended_real=True)
t = Symbol("t", imaginary=True)
k = Symbol("k", complex=True)
A = Symbol("A", commutative=False)
f = Function("f")
half = S.Half

SYMS = [x, y, z, p, q, r, s, n, m, nn, np, e0]
REALS = [p, q, r, s, n, nn, np]
NUMS = [S(0), S(1), S(-1), S(2), S(-3), S(7), half, Rational(-7, 3), pi, sqrt(2),
        1 + sqrt(2), S.Exp1, oo, -oo, Float("0.5"), Float("2.0"), Float("-1.25"),
        Float("3.25", 30)]
ODD = [nan, zoo, I, 1 + I, true, x < 1, A, t, k]


def raw(cls, *args):
    return sp.Basic.__new__(cls, *args)


def rel(cls, lhs, rhs):
    return cls(lhs, rhs, evaluate=False)


class Gen:
    """Random expressions."""

    def __init__(self, seed):
        self.rng = random.Random(seed)

    def pick(self, items):
        return items[self.rng.randrange(len(items))]

    def atom(self):
        i = self.rng.random()
        if i < 0.55:
            return self.pick(SYMS)
        return self.pick(NUMS) if i < 0.97 else self.pick(ODD)

    def few(self, make, lo, hi):
        return [make() for _ in range(self.rng.randint(lo, hi))]

    def expr(self, depth=2):
        """An expression, evaluated as it is built."""
        if depth == 0:
            return self.atom()
        sub = lambda: self.expr(depth - 1)
        i = self.rng.random()
        try:
            if i < 0.25:
                return self.atom()
            if i < 0.42:
                return Add(*self.few(sub, 2, 3))
            if i < 0.55:
                return Mul(*self.few(sub, 2, 2))
            if i < 0.62:
                return sub()**self.pick([S(2), S(-1), half, S(3)])
            if i < 0.70:
                return self.pick([Abs, floor, exp, sign, f, re, cos])(sub())
            if i < 0.88:
                return self.pick([Min, Max])(*self.few(sub, 2, 3))
            return self.piece(depth - 1)
        except (TypeError, ValueError, NotImplementedError, AttributeError):
            return self.atom()

    def linear(self, v):
        """`v`, or something linear in it."""
        i = self.rng.random()
        if i < 0.6:
            return v
        if i < 0.8:
            return self.pick([S(-1), S(2), S(-3), half]) * v
        return v + self.pick([S(1), S(-2), y, half])

    def rel(self, syms=None):
        """A relational."""
        cls = self.pick([Lt, Le, Gt, Ge, Eq, Ne])
        lhs = self.linear(self.pick(syms or [x, x, y, z, r, s, n, p]))
        i = self.rng.random()
        rhs = self.pick([S(0), S(1), S(2), S(3), S(-1), half, sqrt(2)]) if i < 0.75 else \
            self.pick(syms or [x, y, r, s, n]) if i < 0.93 else self.pick(NUMS + [I])
        if self.rng.random() < 0.15:
            lhs, rhs = rhs, lhs
        try:
            return cls(lhs, rhs)
        except TypeError:
            return x < 1

    def cond(self, depth=1, syms=None, booleans=(a, b, c)):
        """A Boolean."""
        i = self.rng.random()
        if depth == 0 or i < 0.3:
            if booleans and self.rng.random() < 0.3:
                v = self.pick(booleans)
                return v if self.rng.random() < 0.7 else ~v
            return self.rel(syms)
        sub = lambda: self.cond(depth - 1, syms, booleans)
        if i < 0.55:
            return And(*self.few(sub, 2, 3))
        if i < 0.8:
            return Or(*self.few(sub, 2, 3))
        if i < 0.87:
            return Not(sub())
        if i < 0.92:
            return Xor(*self.few(sub, 2, 2))
        cls, arity = self.pick([(Implies, 2), (Equivalent, 2), (ITE, 3), (Nand, 2), (Nor, 2)])
        try:
            return cls(*[sub() for _ in range(arity)])
        except TypeError:
            return sub()

    def pairs(self, depth=1, syms=None, booleans=(a,)):
        """The arguments of a Piecewise."""
        out = [Tuple(self.expr(depth), self.cond(self.rng.randint(0, 1), syms, booleans))
               for _ in range(self.rng.randint(1, 3))]
        if self.rng.random() < 0.6:
            out.append(Tuple(self.expr(depth), true))
        return out

    def piece(self, depth=1, syms=None, booleans=(a,)):
        """A Piecewise (or what it evaluates to)."""
        return Piecewise(*[tuple(v) for v in self.pairs(depth, syms, booleans)])

    def raw_minmax(self, depth=1):
        return raw(self.pick([Min, Max]), *self.few(lambda: self.expr(depth), 1, 3))


# ---------------------------------------------------------------------------
# vectors

FACTS = sorted(_assume_defined)
FACTS_MAIN = ["zero", "positive", "negative", "real", "extended_real", "integer",
              "finite", "nonnegative", "commutative", "rational", "irrational"]


def applied():
    """Expressions of the classes, to ask things of."""
    P = Piecewise
    return [
        Min(x, y), Max(x, y), Min(x, 1), Max(r, s, 2), Min(p, x), Max(p, q, x),
        Min(n, m), Max(n, half), Min(nn, r), Max(np, r), Min(r, oo, x),
        Max(x, y, z), Min(Max(x, y), z), Max(Min(x, y), 2), Min(x**2, p),
        Max(sqrt(2) + r, pi), Min(e0, 1), Max(e0, 1), Min(f(x), 0), Max(r, 0),
        Min(r, -1), Max(n, m, 3), Min(p, nn), Max(q, np, r), raw(Min, x),
        raw(Max, S(1), S(2)), raw(Min, p, q), raw(Max, sqrt(2), pi), raw(Min, r, I),
        raw(Max, x, x < 1), raw(Min, t, r), raw(Max, A, x), raw(Min), raw(Max),
        2 * Max(x, y) + Min(r, s)**2, Max(x, y)**-1, exp(Max(r, s)),
        Rem(x, y), Rem(x, 2), Rem(n, 3), raw(Rem, S(7), S(3)), Rem(p, q),
        P((x, x < 1), (y, True)), P((p, x > 0), (q, True)), P((1, x < 1)),
        P((0, x > 0), (0, x < -1)), P((n, r > 0), (m, True)), P((sin(x), a), (x, b)),
        P((x, x < 1), (nan, True)), P((x, Eq(x, 1)), (y, Ne(y, 2)), (z, True)),
        P((P((1, y > 0), (2, True)), x > 0), (3, True)), P((r, r > 0), (-r, True)),
        P((I, x > 0), (r, True)), P((oo, x > 0), (r, True)), P((A, x > 0), (1, True)),
        P((x**2, And(x > 0, x < 2)), (log(x), Or(x > 3, x < -1)), (0, True)),
        P((1, a), (2, True)), P((x < 1, a), (y > 2, True)), P((a, b), (c, True)),
        P((1, And(Eq(x, 1), Eq(y, 2))), (0, True)), P((1, Or(Eq(n, 1), Ne(m, 2))), (0, True)),
        P((KroneckerDelta(n, m), Eq(n, 1)), (0, True)), P((1, Not(And(Eq(x, 1), Ne(y, 2)))), (0, True)),
        raw(Piecewise, raw(ExprCondPair, x, x < 1), raw(ExprCondPair, x, true)),
        raw(Piecewise, raw(ExprCondPair, x, false), raw(ExprCondPair, y, x < 1)),
        raw(Piecewise),
        2 * P((x, x < 1), (y, True)) + 1, P((x, x < 1), (y, True))**2,
        exp(P((x, x < 1), (y, True))), P((x, x < 1), (y, True)) * P((1, y < 1), (z, True)),
    ]


def booleans():
    return [
        a & b, a | b, ~a, a ^ b, a >> b, Equivalent(a, b), ITE(a, b, c), ITE(x < 1, a, b),
        (a & b) | c, (a | b) & c, a ^ b ^ c, Nand(a, b), Nor(a, b), Xnor(a, b),
        Exclusive(a, b, c), a & (x < 1), a | (x < 1) | (y > 2), (x < 1) & (x > -1),
        And(x < 1, y < 1), Or(x < 1, x > 2), (x > 1) & a & b, Xor(x > 1, a),
        And(Eq(x, 1), Eq(y, x)), And(Eq(x, 2), Lt(x, y)), Or(Eq(x, 1), x > 1),
        Xor(a, b, c, d), Equivalent(a, b, c), ITE(a, x < 1, x > 2),
        (a & ~b) | (~a & b), (a & b & c) | (a & b & ~c), raw(Not, x < 1),
        x < 1, Eq(x, 1), Ne(x, y), Eq(2 * x + 1, 3), 2 * x > 4, Eq(a, true), Ne(a, false),
        And(Ne(x, 1), x > 1), And(Eq(x, y), Eq(y, z), Eq(z, 3)), true, false, a,
    ]


def constructors(vs, g):
    small = [x, y, p, q, r, n, S(0), S(1), S(-2), half, pi, oo, -oo, nan, zoo, I, true, x < 1,
             Float("0.5"), r + 1, x + 1, r**2, Max(x, y), Min(x, y), A, sqrt(2)]
    for cls in ("Min", "Max"):
        vs.add("call", cls=cls)
        for v in small + ODD + [Tuple(1, 2)]:
            vs.add("call", v, cls=cls)
        for u, v in itertools.combinations_with_replacement(small, 2):
            vs.add("call", u, v, cls=cls)
        for ev in (True, False):
            for u, v in [(x, x), (1, 2), (r, oo), (x, I), (p, q), (Max(x, y), x), (nan, 1)]:
                vs.add("call", S(u), S(v), cls=cls, evaluate=ev)
                vs.add("call", S(u), S(v), cls=cls, globl=ev)
    # SymPy's docs and tests
    for args in [(x, y, x), (p, q, r), (n, n - 1, n + 1), (x, x + 1, y), (1, x, 2, y),
                 (Max(x, y), Max(y, z)), (Max(x, 1), Max(x, 2)), (Min(x, 1), Min(x, 2)),
                 (Max(x, Min(y, z)), y), (Min(x, Max(y, z)), y), (Max(w := Symbol("w"), x, y),
                 Max(x, y, z)), (Min(w, x, y), Min(x, y, z)), (Max(2, x), Max(3, x), y),
                 (sin(x), cos(x)), (x**2, x**2 + 1), (x, x**2), (n, floor(n + half)),
                 (floor(x), x), (sqrt(r), r), (Abs(r), r), (Abs(r), -1), (exp(r), 0),
                 (p + 1, p), (p + nn, p), (1 / p, 0), (Max(r, 0), -1), (Min(r, 0), 1),
                 (cos(r), 1), (cos(1), sin(1), half), (pi, S(22) / 7, S(355) / 113),
                 (sqrt(2) + sqrt(3), sqrt(5 + 2 * sqrt(6))), (-oo, x), (oo, r), (x, 3, 5, y, -1)]:
        for cls in ("Min", "Max"):
            vs.add("call", *[S(v) for v in args], cls=cls)
    for u, v in itertools.product([S(7), S(-7), S(0), half, x, n, p, 2 * x, nan, oo, zoo, Float("5.5"),
                                   pi, 3 * n, x + 1], repeat=2):
        vs.add("call", u, v, cls="Rem")
    vs.add("call", x, cls="Rem")
    for name in ROOTS:
        vals = [S(4), S(8), S(-8), S(0), S(1), S(-1), half, x, p, q, x**2, p**2, r**2, -p, I, oo,
                nan, Float("2.5"), x**3 * y, sqrt(x), x + 1, 16 * x**2, S(-32), A, true, r]
        for v in vals:
            for ev in (None, True, False):
                kw = {} if ev is None else {"evaluate": ev}
                if name in ("sqrt", "cbrt"):
                    vs.add("root", v, name=name, **kw)
                elif name == "real_root" and ev is None:
                    vs.add("root", v, name=name)
                    vs.add("root", v**Rational(1, 3) if v is not true else v, name=name)
                    vs.add("root", Mul(v, S(-8)**Rational(1, 3), x) if v is not true else v,
                           name=name)
                for i in ((3, 2, -3, half, 0, n) if name in ("root", "real_root") else ()):
                    vs.add("root", v, S(i), name=name, **kw)
                    if name == "root":
                        for j in (1, 2, -1) if ev is None else (1,):
                            vs.add("root", v, S(i), S(j), name=name, **kw)
    # Piecewise
    conds = [true, false, x < 1, x > 2, Eq(x, 1), Ne(x, 1), a, ~a, And(x > 0, x < 3), Or(x < 0, x > 5),
             (x < 1) | True, Eq(x, y), 1 < x, And(a, x < 1), Eq(sin(x), 1), x**2 < 4, I * x < 2
             if False else Eq(x, I), r < oo, Not(And(x > 0, y > 0)), Eq(2 * x, 4), -x < 2]
    for v, w in itertools.product(conds, repeat=2):
        vs.add("call", Tuple(1, v), Tuple(2, w), cls="Piecewise")
        vs.add("call", Tuple(1, v), Tuple(1, w), Tuple(3, true), cls="Piecewise")
        vs.add("call", Tuple(x, v), Tuple(y, w), Tuple(x, true), cls="Piecewise", evaluate=False)
    for v in conds + [S(1), S(0), x, x + 1, S(2), nan, Tuple(1, 2), raw(Piecewise),
                      Piecewise((x < 1, y < 1), (x > 2, True)), Piecewise((true, y < 1), (false, True)),
                      Eq(Piecewise((1, x < 1), (2, True)), 1)]:
        vs.add("call", x, v, cls="ExprCondPair")
        vs.add("call", Tuple(x, v), cls="Piecewise")
        vs.add("call", Tuple(x, v), Tuple(y, true), cls="Piecewise")
        vs.add("call", Tuple(Piecewise((x, v if v.is_Boolean else true), (z, True)), x > 0),
               Tuple(y, true), cls="Piecewise")
    for args in [(), (x,), (Tuple(x),), (Tuple(x, x < 1, 3),), (Tuple(x, true), Tuple(y, true)),
                 (ExprCondPair(x, x < 1), Tuple(y, true)), (Tuple(x < 1, a), Tuple(y, true))]:
        vs.add("call", *args, cls="Piecewise")
    bools = [a, b, true, false, S(1), S(0), x, x < 1, x >= 1, Eq(x, 1), a & b, ~a, x + 1, S(2)]
    for cls in ("And", "Or", "Xor", "Nand", "Nor", "Xnor", "Implies", "Equivalent", "Exclusive"):
        for u, v in itertools.product(bools, repeat=2):
            if g.rng.random() < 0.5:
                vs.add("call", u, v, cls=cls)
    for _ in range(250):
        vs.add("call", *[g.pick(bools) for _ in range(3)], cls="ITE")
    vs.add("call", S(0), I, cls="atan2")
    for v in (pi * I, k, sp.LambertW(-1), exp(I) - exp(I + 1), sin(1) * I + 1, r):
        for u in (S(0), raw(Rem, S(4), S(2))):
            vs.add("call", u, v, cls="atan2")


def queries(vs, g):
    values = [S(0), S(1), S(-1), half, oo, nan, I, y, p, x + 1, pi, Float("0.25"), r, true]
    points = [x, y, r, p, a, x < 1, n, x + 1, Max(x, y), z, s]
    for e in applied():
        for fact in FACTS:
            vs.add("is", e, fact)
        for u in points:
            for v in values:
                if u is not v and g.rng.random() < 0.25:
                    vs.add("subs", e, u, v)
        for op in ("conjugate", "transpose", "adjoint", "str", "latex", "srepr"):
            vs.add(op, e)
        vs.add("rebuild", e)
        for i in (0, 1, 2, 3):
            if isinstance(e, (Min, Max, Rem)):
                vs.add("fdiff", e, i)
        for u in (S(2), S(-1), half, x, n):
            vs.add("pow", e, u)
            vs.add("mul", u, e)
            vs.add("add", u, e)
        for prec in (15, 3, 40):
            vs.add("evalf", e, prec)
            vs.add("evalf", e, prec, x, S(2))
            vs.add("evalf", e, prec, x, Rational(1, 3))
        for target in ("Abs", "Piecewise", "Heaviside", "ITE", "KroneckerDelta", "sign", "exp"):
            if hasattr(e, "_eval_rewrite_as_" + target):
                vs.add("rewrite_as", e, target)
            vs.add("rewrite", e, target)
        for u, v in (("exp", "sin"), ("Max", "Min"), ("sin", "exp"), ("Piecewise", "Max")):
            vs.add("subs_class", e, u, v)
        for u, v in ((x, y), (S(1), S(3)), (x < 1, true), (y, a)):
            vs.add("xreplace", e, u, v)
        vs.add("subs2", e, x, y, y, x, simultaneous=True)
        vs.add("subs2", e, x, y, y, S(1), simultaneous=False)
        for ev in (True, False):
            vs.add("fold", e, evaluate=ev)
            for deep in (True, False):
                vs.add("exclusive", e, skip_nan=ev, deep=deep)
        if isinstance(e, Piecewise):
            for v in (x, y, r):
                vs.add("intervals", e, v, True)
                vs.add("intervals", e, v, False)
    for e in [sign(r), sign(x), Abs(r), Abs(x), Abs(t), sign(p), Abs(n + 1), sign(r - 1)]:
        for target in ("Piecewise", "Abs"):
            vs.add("rewrite", e, target)
            if hasattr(e, "_eval_rewrite_as_" + target):
                vs.add("rewrite_as", e, target)
    for v in itertools.product([S(0), S(1), S(2), S(3), oo, -oo, r], repeat=4):
        if g.rng.random() < 0.25:
            vs.add("clip", *v, 1)


def logic(vs, g):
    exprs = booleans() + [g.cond(2, [x, y], (a, b, c)) for _ in range(60)] \
        + [g.cond(1, [x], ()) for _ in range(60)] + [g.cond(2, [x], (a, b, c, d)) for _ in range(40)]
    for e in exprs:
        vs.add("simplify", e)
        for form in (None, "cnf", "dnf"):
            vs.add("simplify_logic", e, form=form)
        vs.add("simplify_logic", e, deep=False)
        for target in ("Nor", "Nand", "Or", "And", "Piecewise", "ITE", "Xor"):
            if hasattr(e, "_eval_rewrite_as_" + target):
                vs.add("rewrite_as", e, target)
            vs.add("rewrite", e, target)
        if e.is_Boolean and hasattr(e, "to_nnf"):
            vs.add("to_nnf", e, simplify=True)
            vs.add("to_nnf", e, simplify=False)
        for u, v in ((a, b), (a, true), (x, S(1)), (x, y), (a, false), (b, ~a), (a, x < 1),
                     (a, S(1)), (y, S(2))):
            if g.rng.random() < 0.5:
                vs.add("subs", e, u, v)
        if isinstance(e, sp.logic.boolalg.BooleanFunction):
            for v in (a, x, d):
                vs.add("derivative", e, v)
    pool = booleans()[:20] + [g.cond(2, [x], (a, b, c)) for _ in range(60)]
    for _ in range(120):
        e, dc = g.pick(pool), g.pick(pool)
        vs.add("simplify_logic", e, dc)
        vs.add("bool_map", e, dc)
    for e, e2 in [(a & b, c & d), (a | b, c & d), (a & ~b, ~c & d), ((a & b) | c, (b & d) | a),
                  (sp.SOPform([a, b, c], [[1, 0, 1], [0, 0, 1]]),
                   sp.SOPform([x, y, z], [[1, 0, 1], [1, 0, 0]])),
                  (Or(And(~y, a), And(~y, z), And(x, y)), Or(And(~c, a), And(~c, d), And(b, c))),
                  (And(Xor(a, b), c, And(c, d)), And(Xor(a, b), x, And(x, d))),
                  (a, b), (~a, b), (~a, ~b), (true, true), (true, false), (a, true),
                  (And(Or(a, b), Or(c, d)), And(Or(a, c), Or(b, d)))]:
        vs.add("bool_map", e, e2)
    for e in [a, ~a, a & b, a ^ b, x < 1, ITE(a, b, c), true, Eq(a, b), a >> (x < 1)]:
        for v in ((a,), (a, b), (b, a), (a, b, c), (x,), ()):
            vs.add("truth_table", e, *v)
    for e in [x, x + y, 2 * x - 3 * y + 1, x * y, x**2, sin(x), S(3), Eq(x, y), Eq(2 * x + 1, 3 * x),
              x * (y + 1), x * (y + 1) - x * y, (x + 1) * (z + 2), Eq(x * y, x * y + 1), z * x + y / 2,
              x / z, z / x, Eq(x**2, x**2), Mul(2, x + 1, evaluate=False), x * 0 + a, r - x,
              Add(x, -x, evaluate=False), f(x), f(y) * x, Eq(sin(z), x), 2 * (x + y) * (z + 1)]:
        for v in ((x,), (x, y), (y, x), (z,), (x, y, z)):
            vs.add("linear_coeffs", e, *v)


def randoms(vs, g, count, slow_every=1):
    """Random calls, `count` rounds of them; the slow functions run in one
    of `slow_every` rounds."""
    for i in range(count):
        slow = i % slow_every == 0
        cls = g.pick(["Min", "Max"])
        vs.add("call", *g.few(g.expr, 2, 4), cls=cls)
        vs.add("call", *g.few(lambda: g.pick(REALS + NUMS[:12]) + g.pick([S(0), S(0), S(1), r]), 2, 4),
               cls=g.pick(["Min", "Max"]))
        e = g.raw_minmax()
        vs.add("rebuild", e)
        vs.add("is", e, g.pick(FACTS_MAIN))
        e = g.expr(3)
        vs.add("subs", e, g.pick(SYMS), g.atom())
        vs.add("is", e, g.pick(FACTS_MAIN))
        vs.add("fold", e)
        if slow:
            vs.add("exclusive", e, skip_nan=False, deep=True)
        vs.add("rewrite", e, g.pick(["Piecewise", "Abs", "ITE"]))
        pairs = g.pairs()
        vs.add("call", *pairs, cls="Piecewise")
        vs.add("call", *pairs, cls="Piecewise", evaluate=False)
        e = Piecewise(*[tuple(v) for v in pairs], evaluate=False)
        if isinstance(e, Piecewise):
            vs.add("rebuild", e)
        vs.add("subs", e, g.pick([x, y, r, a, z]), g.atom())
        vs.add("fold", e)
        if slow:
            vs.add("exclusive", e, skip_nan=g.rng.random() < 0.3, deep=g.rng.random() < 0.7)
        vs.add("evalf", e, 15, g.pick([x, r, z]), g.pick(NUMS[:12]))
        vs.add("str", e)
        e = g.piece(0, [x], ())
        if isinstance(e, Piecewise):
            vs.add("intervals", e, x, g.rng.random() < 0.5)
            vs.add("rewrite_as", e, "ITE")
        e = Piecewise(*[(g.pick([S(0), S(1), n, x]), g.cond(1, [n, m], ())) for _ in range(2)], (0, True))
        if isinstance(e, Piecewise):
            vs.add("rewrite_as", e, "KroneckerDelta")
        if not slow:
            continue
        e = g.cond(2, None, (a, b))
        vs.add("simplify", e)
        vs.add("simplify_logic", e)
        e = g.cond(2, [x, r], ())
        vs.add("simplify", e)


def worker(seed, path):
    """Computes every vector in this process and writes them to `path`."""
    warnings.simplefilter("ignore")
    order = random.Random(seed)

    def visit(facts):
        facts.sort()
        if seed:
            order.shuffle(facts)

    # (`sympy.core.assumptions` is a function: the module is shadowed)
    sys.modules["sympy.core.assumptions"].shuffle = visit
    vs = Vectors()
    constructors(vs, Gen(1))
    queries(vs, Gen(2))
    logic(vs, Gen(3))
    randoms(vs, Gen(4), 170, slow_every=6)
    pathlib.Path(path).write_text(json.dumps(vs.out))


def run_workers(script, *args):
    """The vectors `script` computes on which all SEEDS processes agree."""
    with tempfile.TemporaryDirectory() as tmp:
        jobs = []
        for seed in range(SEEDS):
            path = pathlib.Path(tmp) / f"{seed}.json"
            env = dict(os.environ, PYTHONHASHSEED=str(seed), SYMPY_GROUND_TYPES="python")
            cmd = [sys.executable, script, "--worker", str(seed), str(path), *args]
            jobs.append((subprocess.Popen(cmd, env=env), path))
        for job, _ in jobs:
            if job.wait():
                raise SystemExit("a worker failed")
        runs = [json.loads(path.read_text()) for _, path in jobs]
    others = [dict(r) for r in runs[1:]]
    kept, unstable, left_out = [], 0, 0
    for key, vec in runs[0]:
        if vec is None:
            left_out += 1
        elif all(o.get(key, vec) == vec and key in o for o in others):
            kept.append(vec)
        else:
            unstable += 1
    print(f"left out {unstable} vectors whose answer depends on set order and "
          f"{left_out} that rsympy or exprenc cannot encode")
    return kept


def main():
    write("piece", run_workers(__file__), __doc__.split("\n\n")[0])


if __name__ == "__main__":
    if sys.argv[1:2] == ["--worker"]:
        worker(int(sys.argv[2]), sys.argv[3])
    else:
        main()
