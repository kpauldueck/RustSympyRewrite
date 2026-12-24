"""Differential vectors for sympy.strategies and sympy.unify.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_strategies.py

Writes oracle/diff/core_strategies.json, replayed by
crates/rsympy-core/tests/diff_strategies.rs. SymPy's own tests hand
lambdas to these functions, which the recorder cannot write down. Here each
case is a rule or strategy built from named functions, that both sides
build under the same name; the args of a vector are what it is applied to.
"""

from io import StringIO

import sympy
from sympy import (Add, And, Basic, Derivative, Eq, FiniteSet, Function, Integer,
                   Integral, Intersection, Interval, Lambda, MatAdd, MatMul,
                   MatrixSymbol, Max, Min, Mul, Not, Or, Piecewise, Pow, Q, S, Symbol,
                   SympifyError, Transpose, Tuple, Union, cos, preorder_traversal, sin,
                   symbols)
from sympy.core.symbol import Str
from sympy.strategies import branch, core, rl, tools, traverse, tree
from sympy.strategies.branch import traverse as btraverse
from sympy.strategies.util import assoc as util_assoc
from sympy.strategies.util import expr_fns
from sympy.unify import core as ucore
from sympy.unify import usympy
from sympy.unify.core import Compound, CondVariable, Variable
from sympy.unify.rewrite import rewriterule

from exprenc import vector, write

x, y, z, p, q = symbols("x y z p q")
k = Symbol("k", integer=True)


# rules on ints
def posdec(n):
    return n - 1 if n > 0 else n


def inc(n):
    return n + 1


def dec(n):
    return n - 1


def double(n):
    return 2 * n


def square(n):
    return n**2


def neg(n):
    return -n


def even(n):
    return n % 2 == 0


def one_or_none(n):
    return 2 if n == 1 else None


def bad(n):
    raise ValueError("bad")


def no_expr(n):
    raise SympifyError("bad")


def mod3(n):
    return n % 3


# branching rules on ints
def bposdec(n):
    yield posdec(n)


def branch5(n):
    if 0 < n < 5:
        yield n - 1
    elif 5 < n < 10:
        yield n + 1
    elif n == 5:
        yield n + 1
        yield n - 1
    else:
        yield n


def binc(n):
    yield n + 1


def to_n(n):
    yield from range(n)


def if_even(n):
    if even(n):
        yield n


def bbad(n):
    raise ValueError("bad")
    yield


def logged(strategy, rule):
    def run(n):
        file = StringIO()
        out = strategy(rule, file)(n)
        out = out if isinstance(out, int) else list(out)
        return [out, file.getvalue()]
    return run


def onaction(brule):
    def run(n):
        log = []
        out = list(branch.onaction(brule, lambda f, a, b: log.append((a, b)))(n))
        return [out, log]
    return run


def counted(strategy):
    """The results of the rule for n, n, n + 1 and n, and its calls."""
    def run(n):
        calls = []
        rl = strategy(lambda n: calls.append(n) or posdec(n))
        return [[rl(n), rl(n), rl(n + 1), rl(n)], calls]
    return run


def largest(*rules):
    return lambda n: max(rl(n) for rl in rules)


def total(*args):
    return sum(args)


def product(*args):
    out = 1
    for a in args:
        out *= a
    return out


CHOICES = [inc, dec, [inc, dec, [(inc, inc), (dec, dec)]]]
INTS = {
    "null_safe": core.null_safe(one_or_none),
    "exhaust": core.exhaust(posdec),
    "memoize": core.memoize(posdec),
    "condition": core.condition(even, posdec),
    "chain": core.chain(posdec, double, posdec),
    "chain_empty": core.chain(),
    "tryit": core.tryit(bad, ValueError),
    "tryit_subclass": core.tryit(no_expr, (TypeError, ValueError)),
    "tryit_other": core.tryit(bad, TypeError),
    "do_one": core.do_one(posdec, dec, double),
    "switch": core.switch(mod3, {0: inc, 1: dec}),
    "minimize": core.minimize(inc, dec),
    "minimize_neg": core.minimize(inc, dec, objective=neg),
    "debug": logged(core.debug, posdec),
    "greedy": tree.greedy(CHOICES),
    "greedy_neg": tree.greedy(CHOICES, objective=neg),
    "greedy_chain": tree.greedy([inc, (dec, double)], objective=neg),
    "brute": tree.brute(([inc, dec], square)),
    "brute_neg": tree.brute(([inc, dec], square), neg),
    "identity": core.identity,
    "memoize_calls": counted(core.memoize),
    # rules named by their numbers: 0 is inc, 1 is dec, 2 is double
    "greedy_leaf": tree.greedy([(0, 2), (1, 2, 2)], neg, leaf=[inc, dec, double].__getitem__),
    "brute_leaf": tree.brute(
        [(0, 2), (1, 2, 2)], neg,
        leaf=lambda i: branch.yieldify([inc, dec, double][i])),
    "treeapply_rules": tree.treeapply([(inc, double), dec], {tuple: core.chain, list: largest}),
}
BRANCHES = {
    "b_identity": branch.identity,
    "b_exhaust": branch.exhaust(branch5),
    "b_multiplex": branch.multiplex(bposdec, branch5),
    "b_condition": branch.condition(even, branch5),
    "b_sfilter": branch.sfilter(even, to_n),
    "b_notempty": branch.notempty(if_even),
    "b_do_one": branch.do_one(if_even, branch5, bbad),
    "b_do_one_bad": branch.do_one(if_even, bbad),
    "b_chain": branch.chain(branch5, binc, branch5),
    "b_chain_empty": branch.chain(),
    "b_yieldify": branch.yieldify(inc),
    "allresults": tree.allresults(CHOICES),
    "allresults_chain": tree.allresults([inc, (dec, [double, square])]),
    "allresults_leaf": tree.allresults([(0, 1), 1, (2,)], leaf=[
        branch5, bposdec, to_n].__getitem__),
    "b_debug": logged(branch.debug, branch5),
    "b_onaction": onaction(branch5),
}


# rules on SymPy objects
def is_zero(e):
    return e == 0


def is_one(e):
    return e == 1


def coeff(e):
    return e.as_coeff_Mul()[0]


def term(e):
    return e.as_coeff_Mul()[1]


def times(n, e):
    return n * e


def zero_symbols(e):
    return S.Zero if isinstance(e, Symbol) else e


def add_one(e):
    return e + 1


def ints_down(e):
    return e - 1 if isinstance(e, Integer) and e > 0 else e


def bints_down(e):
    yield ints_down(e)


def bbranch5(e):
    if isinstance(e, Integer):
        yield from branch5(e)


def bbranch5_id(e):
    if isinstance(e, Integer):
        yield from branch5(e)
    else:
        yield e


def call_class(cls, *args):
    return cls(*args)


EXPRS = {
    "rm_id": rl.rm_id(is_zero),
    "glom": rl.glom(term, coeff, times),
    "sort_str": rl.sort(str),
    "distribute": rl.distribute(Mul, Add),
    "rl_subs": rl.subs(x, y),
    "unpack": rl.unpack,
    "flatten": rl.flatten,
    "rebuild": rl.rebuild,
    "tools_subs": tools.subs({x: y, y: x, x + 1: z}),
    "tools_subs_empty": tools.subs({}),
    "canon": tools.canon(rl.rm_id(is_zero), rl.flatten, rl.unpack),
    "typed": tools.typed({Add: rl.rm_id(is_zero), Mul: rl.rm_id(is_one)}),
    "sall": traverse.sall(zero_symbols),
    "top_down": traverse.top_down(zero_symbols),
    "bottom_up": traverse.bottom_up(zero_symbols),
    "top_down_once": traverse.top_down_once(rl.subs(x, y)),
    "bottom_up_once": traverse.bottom_up_once(rl.flatten),
    "bottom_up_expr": traverse.bottom_up(add_one, expr_fns),
    "top_down_ints": traverse.top_down(ints_down),
    # what is not the default
    "rm_id_new": rl.rm_id(is_zero, new=call_class),
    "sort_new": rl.sort(str, new=call_class),
    "flatten_new": lambda e: rl.flatten(e, new=call_class),
    "tools_subs_fns": tools.subs({x: y, y: x, x + 1: z}, fns=expr_fns),
    "canon_fns": tools.canon(rl.rm_id(is_zero), ints_down, fns=expr_fns),
    "sall_fns": traverse.sall(zero_symbols, expr_fns),
    "top_down_fns": traverse.top_down(zero_symbols, expr_fns),
    "top_down_once_fns": traverse.top_down_once(rl.subs(x, y), expr_fns),
    "bottom_up_once_fns": traverse.bottom_up_once(zero_symbols, expr_fns),
}
EXPR_BRANCHES = {
    "b_top_down": btraverse.top_down(bbranch5),
    "b_top_down_id": btraverse.top_down(bbranch5_id),
    "b_sall": btraverse.sall(bbranch5),
    "b_sall_id": btraverse.sall(bbranch5_id),
    "b_top_down_fns": btraverse.top_down(bbranch5_id, expr_fns),
    "b_sall_fns": btraverse.sall(bbranch5_id, expr_fns),
    "b_canon_down": branch.canon(bints_down),
    "b_canon": branch.canon(bbranch5_id),
    "rewrite": rewriterule(p + q, p**q, (p, q)),
    "rewrite_int": rewriterule(p + q, p**q, (p, q), lambda a, b: a.is_integer),
    "rewrite_assume": rewriterule(p + q, p**q, (p, q), assume=Q.integer(p)),
    "rewrite_assume_given": lambda e: rewriterule(
        p + q, p**q, (p, q), assume=Q.integer(p))(e, Q.integer(z)),
    "rewrite_square": rewriterule(p**2, p**3, (p,)),
    "rewrite_free": rewriterule(sin(p)**2 + cos(p)**2, S.One, (p,)),
}
B = Basic
ARGS = [
    x, S(0), S(5), B(), B(S(1)), B(S(0), S(1)), B(S(0), S(0)), B(S(3), S(1), S(2)),
    B(S(2), B(S(5), S(3)), S(8)), B(x, y, B(x, z)), B(x, B(B(y), S(0)), S(0)),
    B(S(1), Str("a"), B(S(2), Str("b"))), B(B(S(5), S(6)), S(1)),
    Add(x, -x, 3 * x, 2, 3, evaluate=False), Add(0, x, 1, evaluate=False),
    Mul(2, Add(x, y), evaluate=False), Mul(1, x, Add(y, z, 0, evaluate=False), evaluate=False),
    Mul(x, Add(y, z), Add(x, 1), evaluate=False), x + 1, x + k, k + 2, x**2,
    Pow(x + 1, 2), sin(x)**2 + cos(x)**2, sin(x)**2 + cos(y)**2,
    B(x, B(y, x)), Add(x, Add(y, z, evaluate=False), evaluate=False),
]


# sympy.unify.core on tuples, strings and ints
def enc_term(t):
    if isinstance(t, CondVariable):
        return ["cv", t.arg]
    if isinstance(t, Variable):
        return ["v", t.arg]
    if isinstance(t, Compound):
        return ["c", t.op, [enc_term(a) for a in t.args], isinstance(t.args, tuple)]
    if isinstance(t, tuple):
        return ["t", [enc_term(a) for a in t]]
    return t


def dec_term(t):
    if not isinstance(t, list):
        return t
    tag, a = t[:2]
    if tag == "v":
        return Variable(a)
    if tag == "cv":
        return CondVariable(a, COND[a])
    if tag == "c":
        args = [dec_term(b) for b in t[2]]
        return Compound(a, tuple(args) if t[3] else args)
    return tuple(dec_term(b) for b in a)


COND = {
    "even": lambda a: isinstance(a, int) and a % 2 == 0,
    "big": lambda a: isinstance(a, int) and a > 3,
}


def assoc(t):
    return isinstance(t, Compound) and t.op in ("Add", "CAdd")


def comm(t):
    return isinstance(t, Compound) and t.op in ("CAdd", "Comm")


def unify(a, b, *pairs):
    s = {dec_term(m): dec_term(v) for m, v in pairs}
    found = ucore.unify(dec_term(a), dec_term(b), s, is_associative=assoc,
                        is_commutative=comm)
    return [[[enc_term(m), enc_term(v)] for m, v in s.items()] for s in found]


V, C = Variable, Compound
vx, vy, vz = V("x"), V("y"), V("z")
PAIRS = [
    ("a", vx), (vx, "a"), (1, vx), ("a", "a"), ("a", "b"), (vx, vx), (vx, vy),
    ((vx, vy), (vz, V("w"))), (vx, ("a", "b")), (("a", "b"), (vx, vx)),
    ((vy, vz), (vx, vx)), (("a", ("b", "c")), ("a", (vx, vy))),
    (("a", "b"), ("a",)), ((), ()), ((), "a"),
    (C("Tree", (vx, "a")), vx), (C("Tree", (1, vx)), C("Tree", (vy, C("Tree", (vy,))))),
    (C("Tree", (1, 2)), C("Tree", (1, vx))), (C("Tree", (1, 2)), C("Other", (1, vx))),
    (C("Tree", (1, 2)), C("Tree", (1,))), (C("Tree", [1, 2]), C("Tree", (1, vx))),
    (C("Add", (1, 2, 3)), C("Add", (vx, vy))), (C("Add", (1, 2, 3, 4)), C("Add", (vx, vy))),
    (C("Add", (vx, vy)), C("Add", (1, 2, 3))), (C("Add", (1, 2)), C("Add", (vx, vy, vz))),
    (C("CAdd", (1, 2, 3)), C("CAdd", (vx, vy))), (C("CAdd", (vx, vy)), C("CAdd", (1, 2, 3))),
    (C("CAdd", (1, 2, 3)), C("CAdd", (vx, vy, 3))), (C("CAdd", (1, 2, 3)), C("CAdd", (vx, 5))),
    (C("Comm", (1, 2)), C("Comm", (vx, vy))), (C("Comm", (1, 2, 3)), C("Comm", (vx, vy))),
    (C("Comm", (1, 2)), C("Comm", (vx, vy, vz))), (C("Comm", (1, 2, 1)), C("Comm", (vx, vy, vx))),
    (C("CAdd", (1, 2)), C("CAdd", (vx, CondVariable("even", COND["even"])))),
    (C("CAdd", (5, 2)), C("CAdd", (CondVariable("big", COND["big"]),
                                   CondVariable("even", COND["even"])))),
    (C("CAdd", (1, 2)), C("CAdd", (CondVariable("big", COND["big"]), vy))),
    (C("Add", (C("Tree", (1, 2)), "b", "c")), C("Add", (vx, vy, "c"))),
    (C("CAdd", (C("CAdd", (1, 2)), 3)), C("CAdd", (C("CAdd", (vx, 2)), vy))),
]
START = [(), ((vx, 10),), ((vx, 1),), ((vx, vy), (vy, 2))]


# terms of sympy.unify.core
TERMS = [
    1, "a", vx, V(1), CondVariable("even", COND["even"]), CondVariable("big", COND["big"]),
    C("f", ()), C("f", (1, "a")), C("f", [1, "a"]), C("g", (1, "a")), C("f", (1,)),
    C("f", (vx, C("g", (CondVariable("big", COND["big"]), vy)))), C("f", [C("g", ("b",))]),
    C("f", ((),)), (), (1, "a"), (vx, C("f", (vy,))),
]


def occurs(a, b):
    return ucore.occur_check(dec_term(a), dec_term(b))


def equal(a, b):
    a, b = dec_term(a), dec_term(b)
    return [a == b, a != b]


# sympy.unify.usympy
X, Y = MatrixSymbol("X", 2, 2), MatrixSymbol("Y", 2, 2)
nc = symbols("A B", commutative=False)
F = Function("f")
OBJECTS = [
    *ARGS, X, X + Y, X * Y, 2 * X * Y, MatAdd(X, Y, X), MatMul(X, Y, MatAdd(X, Y)),
    Transpose(X), X**2, S.EmptySet, FiniteSet(1, 2, x), FiniteSet(FiniteSet(1), 2),
    Interval(0, 1), Interval(0, x, True), Union(Interval(0, 1), Interval(2, 3)),
    Intersection(FiniteSet(x, y), Interval(0, 1)),
    Union(Interval(0, 1), Interval(0, 1), evaluate=False), And(x > 0, y > 0), Or(x > 0, y > 0),
    Not(And(Symbol("a"), Symbol("b"))), Max(x, y), Min(x, y, 2 * z), Max(x, 1), Tuple(x, (y, z)),
    Tuple(), Eq(x, y), F(x), F(x, F(y)), sin(F(x)), nc[0] * nc[1], nc[0] * nc[1] * x,
    Mul(nc[0], nc[0], evaluate=False), nc[0] + nc[1], Piecewise((x, x > 0), (y, True)),
    Lambda(x, x + 1), Integral(x, (x, 0, 1)), Derivative(F(x), x), Pow(2, 3, evaluate=False),
    Pow(Pow(x, 2, evaluate=False), 1, evaluate=False), S.Half * x, -x, S.true, S.Pi, S.Reals,
]
TYPES = {"Add": Add, "Mul": Mul, "Basic": Basic, "Expr": sympy.Expr, "Set": sympy.Set,
         "MatrixExpr": sympy.MatrixExpr, "Symbol": Symbol,
         "AssocOp": sympy.core.operations.AssocOp}


def tree_of(t):
    if isinstance(t, Variable):
        return ["v", t.arg]
    if isinstance(t, Compound):
        return ["c", t.op.__name__, [tree_of(a) for a in t.args]]
    return t


def about(e):
    t = usympy.deconstruct(e)
    return [usympy.is_associative(t), bool(usympy.is_commutative(t)),
            usympy.sympy_associative(type(e)), usympy.sympy_commutative(type(e))]


def whole(f, e):
    """Whether `f(e)` can be written down: sort and flatten make an atom
    anew without its name or value, and no printer takes what is left."""
    try:
        for a in preorder_traversal(f(e)):
            if isinstance(a, (Symbol, Integer)):
                str(a)
    except AttributeError:
        return False
    except Exception:  # noqa: BLE001: the exception is the answer
        return True
    return True


def vectors():
    out = []
    for op, f in INTS.items():
        out += [vector(op, [n], f) for n in range(-2, 8)]
    for op, f in BRANCHES.items():
        out += [vector(op, [n], lambda n, f=f: list(f(n))) for n in range(-1, 11)]
    for op, f in EXPRS.items():
        out += [vector(op, [e], f) for e in ARGS if whole(f, e)]
    for op, f in EXPR_BRANCHES.items():
        out += [vector(op, [e], lambda e, f=f: list(f(e))) for e in ARGS]
    for a, b in PAIRS:
        for start in START if vx in (a, b) or isinstance(b, Compound) else START[:1]:
            pairs = [[enc_term(m), enc_term(v)] for m, v in start]
            out.append(vector("unify", [enc_term(a), enc_term(b), *pairs], unify))
    for mode in (None, "associative", "commutative"):
        for a, b in [((1, 2, 3), ("a", "b")), ((1, 2), (3, 4)), ((1, 2), (3, 4, 5)),
                     ((1,), (2,)), ((1, 2, 3, 4), (5, 6))]:
            out.append(vector("allcombinations", [a, b, mode],
                              lambda a, b, mode: list(ucore.allcombinations(a, b, mode))))
    for t in TERMS:
        if not isinstance(t, tuple):
            out.append(vector("term_str", [enc_term(t)], lambda t: str(dec_term(t))))
        out.append(vector("term_unpack", [enc_term(t)],
                          lambda t: enc_term(ucore.unpack(dec_term(t)))))
        for u in TERMS:
            out.append(vector("term_eq", [enc_term(t), enc_term(u)], equal))
            out.append(vector("occur_check", [enc_term(t), enc_term(u)], occurs))
    # without is_associative and is_commutative
    for t, u in PAIRS:
        out.append(vector("unify_plain", [enc_term(t), enc_term(u)], lambda t, u: [
            [[enc_term(m), enc_term(v)] for m, v in s.items()]
            for s in ucore.unify(dec_term(t), dec_term(u))]))
    for it, part in [((10, 20, 30, 40), [[0, 1, 2], [3]]), ((10, 20, 30), [[2], [], [1, 0]]),
                     ((), []), ((10,), [[0, 0]]), ((10,), [[1]])]:
        out.append(vector("partition", [it, part], ucore.partition))
    out.append(vector("util_assoc", [{1: 2, 3: 4}, 1, 5], util_assoc))
    out.append(vector("util_assoc", [{1: 2, 3: 4}, 0, 5], util_assoc))
    for t in ([(3, 2), (4, 1)], ((3, [2, 5]), [4, 6]), 7):
        out.append(vector("treeapply_max_min", [t],
                          lambda t: tree.treeapply(t, {list: max, tuple: min})))
        out.append(vector("treeapply_mul_add", [t],
                          lambda t: tree.treeapply(t, {list: product, tuple: total})))
        out.append(vector("treeapply_leaf", [t], lambda t: tree.treeapply(
            t, {list: product, tuple: total}, leaf=neg)))
    for e in OBJECTS:
        out.append(vector("deconstruct", [e, x], lambda e, v: tree_of(usympy.deconstruct(e, (v,)))))
        out.append(vector("construct", [e], usympy.rebuild))
        out.append(vector("about", [e], about))
        for name, typ in TYPES.items():
            out.append(vector("matchtype", [e, name], lambda e, name: [
                usympy.mk_matchtype(TYPES[name])(t)
                for t in (e, usympy.deconstruct(e), Variable(e))]))
    a, b, c, d = symbols("a b c d")
    for expr, pattern, variables in [
        (Add(1, 2, 3, evaluate=False), Add(a, c, evaluate=False), (a, c)),
        (Add(1, 2, 3, evaluate=False), Add(a, b, c, evaluate=False), (a, b, c)),
        (x * y * z, a * b, (a, b)), (x**2 + y, a**b + c, (a, b, c)),
        (sin(x) + cos(x)**2, sin(p) + cos(p)**2, (p, q)),
        (sin(3) * sin(4) * sin(5) + 4 * cos(3) * cos(4),
         a * cos(b) * cos(c) + d * sin(b) * sin(c), (a, b, c, d)),
        (B(S(1), B(S(2), x)), B(a, B(S(2), b)), (a, b)),
        (X * Y * X, MatMul(X, Y), (X, Y)), (X + Y, MatAdd(X, Transpose(Y)), (X, Y)),
        (MatAdd(X, Y, Transpose(X)), X + Y, (X, Y)), (FiniteSet(1, 2, 3), FiniteSet(a, 2), (a,)),
        (FiniteSet(1, 2, 3), FiniteSet(a, b, evaluate=False), (a, b)),
        (Union(Interval(0, 1), Interval(2, 3)), Union(Interval(a, 1), Interval(2, b)), (a, b)),
        (nc[0] * nc[1] * nc[0], a * b, (a, b)), (nc[0] * nc[1], a * nc[1], (a,)),
        (nc[0] * nc[1] * x, a * nc[1], (a,)), (And(x > 0, y > 0), And(a > 0, y > 0), (a,)),
        (F(x, y), F(a, a), (a,)), (F(x, x), F(a, a), (a,)), (F(x), sin(a), (a,)),
        (Max(x, y), Max(a, y), (a,)), (Tuple(x, y), Tuple(a, b), (a, b)), (x, a, (a,)),
        (x + a, a, (a,)), (x**2, x**2, ()),
    ]:
        out.append(vector("usympy", [expr, pattern, *variables],
                          lambda e, p, *v: list(usympy.unify(e, p, {}, v))))
    for start in ({a: x}, {a: S(1)}, {a: b}, {b: x, a: y}, {x: a}):
        for expr, pattern in [(x + y, a + b), (B(x, y), B(a, b)), (B(x, y), B(a, a)), (x, a)]:
            out.append(vector("usympy_from", [expr, pattern, start], lambda e, p, s: list(
                usympy.unify(e, p, s, (a, b)))))
    return out


if __name__ == "__main__":
    write("strategies", vectors(), __doc__.split("\n\n")[0])
