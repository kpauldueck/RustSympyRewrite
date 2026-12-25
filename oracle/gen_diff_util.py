"""Differential vectors for sympy.utilities, logic.inference, assumptions,
tensor.indexed, calculus and unify.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_util.py

Writes oracle/diff/core_util.json, replayed by
crates/rsympy-core/tests/diff_util.rs through the evaluator's routes
(`parsing::dispatch::call`): each vector is a call of the function named by
its `op`, with the arguments drawn from a fixed random seed.

`python oracle/gen_diff_util.py SEED FACTOR DIR` writes FACTOR times as many
vectors of another seed to DIR/core_util.json, for a throwaway run with
RSYMPY_DIFF_DIR.

`params`: `kw` names the last arguments; `post` is what is compared of the
answer: the `list` of an iterator, whether it is true (`bool`), or the
sorted `indices` that get_indices gives.
"""

import importlib
import itertools
import pathlib
import random
import sys

import sympy as sp
from sympy import (Abs, And, Derivative, Eq, Equivalent, Float, Function, Ge, Gt, I, Implies,
                   ITE, Le, Lt, Ne, Not, Or, Q, Rational, S, Symbol, Tuple, Xor, cos, exp, log,
                   oo, pi, sign, sin, sqrt)
from sympy.tensor import Idx, IndexedBase

import exprenc
from exprenc import enc, write
from slow import Slow, SlowList, text

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "suite"))
import codec  # noqa: E402

STRESS = len(sys.argv) > 1
SEED = int(sys.argv[1]) if STRESS else 0
FACTOR = float(sys.argv[2]) if STRESS else 1
VECTORS = []
SEEN = set()
LIMIT = 3 if STRESS else 10  # seconds for a call; the committed ones are quick

x, y, z = sp.symbols("x y z")
A, B, C, D = sp.symbols("A B C D")
f, g = Function("f"), Function("g")
R = random.Random()


slow = SlowList("util")


def vector(op, args, run, params):
    """As exprenc.vector, for all that oracle/suite/codec.py writes."""
    vec = {"op": op, "args": [codec.Codec().encode(a) for a in args]}
    if params:
        vec["params"] = params
    exprenc.fresh_state()
    args = [codec.decode(a) for a in vec["args"]]
    try:
        out = run(*args)
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
    else:
        vec["out"] = codec.Codec().encode(out)
    return vec


def resolve(op):
    parts = op.split(".")
    for cut in range(len(parts) - 1, 0, -1):
        try:
            v = importlib.import_module(".".join(parts[:cut]))
        except ImportError:
            continue
        for p in parts[cut:]:
            v = getattr(v, p)
        return v
    raise ImportError(op)


def call(op, *args, post=None, **kw):
    """One vector: `op(*args, **kw)`."""
    func = resolve("sympy." + op)
    names = list(kw)

    def run(*args):
        n = len(args) - len(names)
        out = func(*args[:n], **dict(zip(names, args[n:])))
        if post == "bool":
            return bool(out)  # (which model it is depends on hashes)
        if post == "indices":
            return sorted(out[0], key=enc)  # (the symmetries are always {})
        if post == "list":
            # a generator may give the same list each time, changed
            out = [list(v) if isinstance(v, list) else dict(v) if isinstance(v, dict)
                   else v for v in itertools.islice(out, 400)]
        return out

    params = {}
    if names:
        params["kw"] = names
    if post:
        params["post"] = post
    try:
        with slow.limit(text([op, args, kw]), LIMIT):
            v = vector("sympy." + op, [*args, *kw.values()], run, params)
    except Slow:
        return
    key = repr(v)
    if key not in SEEN:
        SEEN.add(key)
        VECTORS.append(v)


def times(n):
    return range(max(1, int(n * FACTOR)))


# ---------------------------------------------------------------------------
# utilities

def a_list(n=6, pool=4, least=0):
    size = R.randint(least, n)
    kind = R.randrange(4)
    if kind == 0:
        return [R.choice("abcd"[:pool]) for _ in range(size)]
    if kind == 1:
        return [R.choice((x, y, z, S(2))[:pool]) for _ in range(size)]
    return [R.randint(0, pool - 1) for _ in range(size)]


def nested(depth=3):
    if depth == 0 or R.random() < 0.4:
        return R.choice([1, 2, x, "a", y + 1, Tuple(x, 3)])
    v = [nested(depth - 1) for _ in range(R.randint(0, 3))]
    return tuple(v) if R.random() < 0.4 else v


def utilities():
    it = "utilities.iterables."
    for _ in times(40):
        v = a_list()
        call(it + "is_palindromic", v)
        call(it + "is_palindromic", v, R.randint(-3, 3), R.randint(-3, 6))
        n = [nested() for _ in range(3)]
        call(it + "flatten", n)
        call(it + "flatten", n, levels=R.randint(-1, 3))
        call(it + "unflatten", v, R.randint(1, 3))
        call(it + "group", v)
        call(it + "group", v, multiple=False)
        call(it + "multiset", v)
        call(it + "has_dups", v)
        call(it + "has_variety", v)
        call(it + "uniq", v, post="list")
        call(it + "take", v, R.randint(0, 7))
        call(it + "rotate_left", v, R.randint(-9, 9))
        call(it + "rotate_right", v, R.randint(-9, 9))
        w = v[:R.randint(0, 4)] + a_list(3)
        call(it + "common_prefix", v, w)
        call(it + "common_suffix", v, w, v)
        call(it + "prefixes", v, post="list")
        call(it + "postfixes", v, post="list")
        call(it + "rotations", v, post="list")
        call(it + "rotations", v, dir=-1, post="list")
        call(it + "roundrobin", v, w, a_list(3), post="list")
        d = {R.choice("abc"): R.randint(0, 9) for _ in range(3)}
        call(it + "dict_merge", d, {R.choice("abc"): x})
    for _ in times(40):
        v = a_list(5, 3)
        k = R.randint(0, 5)
        call(it + "subsets", v, post="list")
        call(it + "subsets", v, k, post="list")
        call(it + "subsets", v[:4], min(k, 3), repetition=True, post="list")
        call(it + "variations", v[:4], min(k, 3), post="list")
        call(it + "variations", v[:3], min(k, 3), repetition=True, post="list")
        call(it + "multiset_permutations", v, post="list")
        call(it + "multiset_permutations", v, k, post="list")
        call(it + "multiset_combinations", v, k, post="list")
        call(it + "multiset_partitions", v, post="list")
        call(it + "multiset_partitions", v, R.randint(1, 5), post="list")
        call(it + "multiset_derangements", v, post="list")
        call(it + "generate_derangements", v, post="list")
        ints = [R.randint(0, 5) for _ in range(R.randint(0, 5))]
        call(it + "minlex", ints)
        call(it + "minlex", ints, directed=False)
        call(it + "least_rotation", ints)
        call(it + "runs", ints)
        call(it + "sequence_partitions", v, R.randint(1, 4), post="list")
        call(it + "sequence_partitions_empty", v, R.randint(1, 3), post="list")
        call(it + "kbins", v[:4], R.randint(1, 4), post="list")
        call(it + "kbins", v[:3], R.randint(1, 3), ordered=R.choice([0, 1, 10, 11]), post="list")
        signs = tuple(R.choice([0, 1, 2, x, Tuple(x)[0] + 1]) for _ in range(R.randint(0, 3)))
        call(it + "permute_signs", signs, post="list")
        call(it + "signed_permutations", signs, post="list")
        n = R.randint(1, 8)
        vertices = list(range(n))
        edges = [(R.randrange(n), R.randrange(n)) for _ in range(R.randint(0, 9))]
        dag = [(min(e), max(e)) for e in edges if e[0] != e[1]]
        call(it + "topological_sort", (vertices, R.choice([edges, dag])))
        call(it + "strongly_connected_components", (vertices, edges))
        call(it + "connected_components", (vertices, edges))
    for n in range(8):
        for m in (None, 1, 2, 4):
            call(it + "partitions", n, m, post="list")
            call(it + "partitions", n, k=m, size=True, post="list")
            call(it + "ordered_partitions", n, m, post="list")
            call(it + "ordered_partitions", n, m, sort=False, post="list")
        call(it + "binary_partitions", n, post="list")
        call(it + "generate_bell", min(n, 5), post="list")
        call(it + "generate_involutions", min(n, 6), post="list")
        call(it + "generate_oriented_forest", n, post="list")
        call(it + "necklaces", n, 2, post="list")
        call(it + "necklaces", min(n, 4), 3, free=True, post="list")
        call(it + "bracelets", n, 2, post="list")
        call(it + "ibin", n * 7)
        call(it + "ibin", n * 3, 5)
        call(it + "ibin", n, 6, str=True)
        call(it + "ibin", n, str=True)
    for _ in times(60):
        n = R.choice([R.randint(-5, 130), R.randint(0, 10**6)])
        call("utilities.misc.ordinal", n)
        call("utilities.misc.as_int", R.choice([
            n, S(n), S(n) / 3, Float(n), Float(n) + 0.5, float(n), x, pi, oo, True, S.true,
            sqrt(4), str(n), sqrt(2) ** 2, None, (1,)]), strict=R.random() < 0.5)
        s = "".join(R.choice("abc dxyz\n") for _ in range(R.randint(0, 90)))
        call("utilities.misc.strlines", s)
        call("utilities.misc.strlines", s, c=R.randint(5, 40))
        call("utilities.misc.strlines", s, short=True)
        call("utilities.misc.rawlines", s)
        call("utilities.misc.replace", s, {"a": "b", "bc": "a", "x": ""})
        call("utilities.misc.replace", s, ("ab", "xy"), ("c", "ab"))
        call("utilities.misc.translate", s, "abc", "xyz")
        call("utilities.misc.translate", s, None, "ab")
        call("utilities.misc.translate", s, {"a": "ab", "bc": "", "d": "b"}, "xy")
    filled = random.Random(5)
    for _ in times(80):
        s = "".join(filled.choice(["a", "bc", "d_1", "-", "--", " ", "  ", "\n", "\n  ", "\t", ",", "!",
                                   "**", "goof-ball", "(x-y)"]) for _ in range(filled.randint(0, 60)))
        call("utilities.misc.filldedent", s)
        call("utilities.misc.filldedent", s, w=filled.randint(1, 30))
        call("utilities.misc.filldedent", "    " + s)
    call("utilities.misc.filldedent", x**2 - y)


# ---------------------------------------------------------------------------
# logic

def proposition(atoms, depth=3):
    if depth == 0 or R.random() < 0.25:
        a = R.choice(atoms)
        return Not(a) if R.random() < 0.4 else a
    op = R.choice([And, And, Or, Or, Not, Implies, Equivalent, Xor, ITE])
    n = {Not: 1, Implies: 2, ITE: 3}.get(op) or R.randint(2, 3)
    return op(*(proposition(atoms, depth - 1) for _ in range(n)))


def cnf(names, clauses, size=3):
    return And(*(Or(*(R.choice([a, Not(a)]) for a in R.sample(names, min(size, len(names)))))
                 for _ in range(clauses)))


def logic():
    inf = "logic.inference."
    for _ in times(60):
        p, q = proposition([A, B, C]), proposition([A, B, C, D], 2)
        call(inf + "satisfiable", p, post="bool")
        call(inf + "satisfiable", p, algorithm="dpll", post="bool")
        call(inf + "valid", p)
        call(inf + "valid", Implies(And(p, q), p))
        call(inf + "entails", p, [q])
        call(inf + "entails", p, [q, p | q, D])
        call("logic.boolalg.is_literal", R.choice([p, A, ~B, S.true, x]))
        call(inf + "literal_symbol", R.choice([A, ~B, S.true, p]))
        names = [Symbol(f"p{i}") for i in range(R.randint(3, 7))]
        call(inf + "satisfiable", cnf(names, R.randint(4, 34)), post="bool")
        call(inf + "pl_true", p, {A: R.choice([True, False]), B: R.choice([True, False])})
        call(inf + "pl_true", p, {A: True}, deep=True)
    for _ in times(20):
        n = R.randint(1, 5)
        lines = [f"p cnf {n} 4", "c words"]
        for _ in range(4):
            lits = R.sample(range(1, n + 1), R.randint(1, n))
            lines.append(" ".join(str(R.choice([i, -i])) for i in lits) + " 0")
        call("logic.utilities.dimacs.load", "\n".join(lines))


# ---------------------------------------------------------------------------
# assumptions

UNARY = [Q.real, Q.positive, Q.negative, Q.zero, Q.nonzero, Q.nonnegative, Q.nonpositive,
         Q.integer, Q.even, Q.odd, Q.rational, Q.irrational, Q.imaginary, Q.complex,
         Q.finite, Q.infinite, Q.prime, Q.composite, Q.algebraic, Q.transcendental,
         Q.extended_real, Q.extended_positive, Q.extended_nonnegative, Q.hermitian,
         Q.antihermitian, Q.commutative, Q.positive_infinite, Q.noninteger
         if hasattr(Q, "noninteger") else Q.real]
NUMBERS = [S(0), S(1), S(-1), S(2), S(3), S(4), S(9), S(-6), S.Half, Rational(-5, 3), pi, S.Exp1,
           I, 2 * I, 1 + I, sqrt(2), oo, -oo, S.ComplexInfinity, S.NaN, Float(1.5),
           S.GoldenRatio, S.EulerGamma]


def value(depth=2):
    if depth == 0 or R.random() < 0.2:
        return R.choice([x, y, z, x, y, R.choice(NUMBERS)])
    a, b = value(depth - 1), value(depth - 1)
    k = R.randrange(10)
    if k < 3:
        return a + b
    if k < 6:
        return a * b
    if k < 8:
        return a ** R.choice([b, S(2), S(3), S(-1), S.Half])
    return R.choice([Abs, exp, log, sin, cos, sign, sp.re, sp.im, sp.conjugate,
                     sp.factorial, sp.asin, sp.acos, sp.atan, sp.acot, sp.tan])(a)


def fact(atoms=(x, y, z)):
    k = R.random()
    if k < 0.8:
        p = R.choice(UNARY)(R.choice(atoms))
    else:
        p = R.choice([Q.gt, Q.lt, Q.ge, Q.le, Q.eq, Q.ne])(R.choice(atoms), R.choice([*atoms, S(0)]))
    return Not(p) if R.random() < 0.25 else p


def facts(n=3):
    v = [fact() for _ in range(R.randint(0, n))]
    v = [Or(p, fact()) if R.random() < 0.12 else p for p in v]
    return And(*v)


def refinable():
    a, b = value(1), value(1)
    n = R.choice([x, y, 2 * x, x + 1, x + y, x + Rational(1, 2), x + y + 1])
    return R.choice([
        Abs(a), Abs(a * b), sqrt(a ** 2), (-1) ** n, (-1) ** (n + y), sign(a), sp.re(a),
        sp.im(a), sp.arg(a), sp.atan2(y, x), Abs(x) ** 2, (x ** 2) ** Rational(1, 2),
        1 + Abs(x), Abs(x) ** n, (-2) ** n, a + Abs(b), Gt(x, 0), Eq(x, 0), Le(y, 0), Q.real(a),
        sin(Abs(x))])


def assumptions():
    # (the first ask of a run must not be about what it leaves behind)
    for p in UNARY:
        for n in NUMBERS:
            call("assumptions.ask.ask", p(n))
    for _ in times(550):
        call("assumptions.ask.ask", R.choice(UNARY)(value()), facts())
    for _ in times(100):
        call("assumptions.ask.ask", fact(), facts(4))
        call("assumptions.satask.satask", R.choice(UNARY)(value(1)), facts())
    for _ in times(250):
        call("assumptions.refine.refine", refinable(), facts())
    for _ in times(60):
        rels = [R.choice([Q.gt, Q.lt, Q.ge, Q.le, Q.eq, Q.ne])(
            R.choice([x, y, x + y, 2 * x, x - z]), R.choice([y, z, S(0), S(1), S(-3)]))
            for _ in range(4)]
        call("assumptions.lra_satask.lra_satask", rels[0], And(*rels[1:]))


# ---------------------------------------------------------------------------
# tensor, calculus, unify

def indexed_term():
    i, j, k = (Idx(n, 4) for n in "ijk")
    base = [IndexedBase(n) for n in "MNv"]
    pick = [i, j, k]
    v = [R.choice([base[0][R.choice(pick), R.choice(pick)], base[1][R.choice(pick), R.choice(pick)],
                   base[2][R.choice(pick)], x, S(2)]) for _ in range(R.randint(1, 3))]
    return sp.Mul(*v)


def tensor():
    for _ in times(120):
        e = indexed_term()
        if R.random() < 0.6:
            e += indexed_term()
        if R.random() < 0.15:
            e = R.choice([exp, sin])(e) * indexed_term()
        call("tensor.index_methods.get_indices", e, post="indices")


def calculus():
    fd = "calculus.finite_diff."
    # (the sum of the second derivatives is simplified as a whole)
    call("calculus.euler.euler_equations",
         f(x).diff(x) ** 2 + 2 * f(x).diff(x) * g(x), [f(x), g(x)], x)
    for _ in times(40):
        points = R.sample([S(-2), S(-1), S(0), S(1), S(2), S.Half, Rational(-3, 2)],
                          R.randint(2, 4))
        order = R.randint(0, 3)
        call(fd + "finite_diff_weights", order, points, R.choice([S(0), S(1), S.Half]))
        call(fd + "apply_finite_diff", min(order, len(points) - 1), points,
             [f(p) for p in points], R.choice([S(0), S(1), x]))
        d = R.choice([f(x).diff(x), f(x).diff(x, 2), f(x, y).diff(x), f(x).diff(x) * g(x),
                      f(x).diff(x) + x, (f(x) * g(x)).diff(x)])
        call(fd + "differentiate_finite", d, x, points=R.choice([1, 2, S.Half, points]))
        L = sum((R.choice([f(x).diff(x) ** 2, f(x) ** 2, g(x) * f(x), g(x).diff(x) ** 2 / 2,
                           cos(f(x)), f(x).diff(x) * g(x), f(x).diff(x, 2) ** 2])
                 for _ in range(R.randint(1, 3))), S(0))
        call("calculus.euler.euler_equations", L, R.choice([f(x), [f(x), g(x)]]), x)


def unify():
    for _ in times(60):
        a, b, c = S(1), R.choice([S(2), z]), R.choice([sin(z), S(3)])
        source = R.choice([x + a, x * y + a, sin(x) + y, x ** y, x + y + c, x * y])
        target = R.choice([a + b, b * c + a, sin(b) + c, b ** c, a + b + c, z * b, sin(z) + 1])
        call("unify.usympy.unify", source, target, {}, variables=[x, y], post="list")


# ---------------------------------------------------------------------------
# codegen

def generated():
    i, j = Idx("i", 4), Idx("j", (0, Symbol("m", integer=True)))
    v = [IndexedBase(n) for n in "pqr"]
    n = Symbol("n", integer=True)

    def expr(depth=2):
        if depth == 0:
            return R.choice([x, y, z, n, S(2), Rational(1, 3), Float(0.5), pi, S.Exp1,
                             S.Catalan])
        a, b = expr(depth - 1), expr(depth - 1)
        return R.choice([a + b, a * b, a - b, a ** R.choice([S(2), b, S(-1), S.Half]), sin(a),
                         exp(b), Abs(a), sp.Piecewise((a, x < 1), (b, True)), sp.gamma(a)])

    for _ in times(150):
        language = R.choice(["C", "C89", "C99", "F95", "Julia", "Octave", "Rust", "c", "f95"])
        names = R.sample("abcdef", 3)
        shape = R.randrange(6)
        if shape == 0:
            e = [Eq(Symbol(k), expr(), evaluate=False) for k in names]
        elif shape == 1:
            e = Eq(v[0][i], R.choice([v[1][i] * x, v[1][i] + v[0][i], x, v[1][j] * v[2][i]]),
                   evaluate=False)
        elif shape == 2:
            e = [expr(1), Eq(Symbol(names[0]), expr(1), evaluate=False)]
        elif shape == 3:
            e = Eq(x, x + expr(), evaluate=False)
        else:
            e = expr()
        kw = {}
        if R.random() < 0.3:
            kw["argument_sequence"] = [*R.sample([x, y, z, n], 4), *map(Symbol, names)]
        if R.random() < 0.2:
            kw["global_vars"] = [R.choice([x, y])]
        if R.random() < 0.3:
            kw["project"] = "a b"
        if R.random() < 0.2:
            kw["prefix"] = "dir/file"
        call("utilities.codegen.codegen", ("name", e), language,
             header=R.random() < 0.3, empty=R.random() < 0.3, **kw)


for number, area in enumerate(
        (utilities, logic, assumptions, tensor, calculus, unify, generated)):
    R.seed(SEED * 100 + number)
    area()
if STRESS:
    exprenc.DIFF = pathlib.Path(sys.argv[3])
write("util", VECTORS, __doc__.split("\n")[0])
