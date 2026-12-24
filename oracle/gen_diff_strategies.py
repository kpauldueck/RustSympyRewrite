"""Differential vectors for sympy.strategies and sympy.unify.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_strategies.py

Writes oracle/diff/core_strategies.json, replayed by
crates/rsympy-core/tests/diff_strategies.rs. SymPy's own tests hand
lambdas to these functions, which the recorder cannot write down. Here each
case is a rule or strategy built from named functions, that both sides
build under the same name; the args of a vector are what it is applied to.
"""

from io import StringIO

from sympy import (Add, Basic, Integer, Mul, Pow, Q, S, Symbol,
                   SympifyError, cos, preorder_traversal, sin, symbols)
from sympy.core.symbol import Str
from sympy.strategies import branch, core, rl, tools, traverse, tree
from sympy.strategies.branch import traverse as btraverse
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
}
EXPR_BRANCHES = {
    "b_top_down": btraverse.top_down(bbranch5),
    "b_top_down_id": btraverse.top_down(bbranch5_id),
    "b_sall": btraverse.sall(bbranch5),
    "b_sall_id": btraverse.sall(bbranch5_id),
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
    a, b, c, d = symbols("a b c d")
    for expr, pattern, variables in [
        (Add(1, 2, 3, evaluate=False), Add(a, c, evaluate=False), (a, c)),
        (Add(1, 2, 3, evaluate=False), Add(a, b, c, evaluate=False), (a, b, c)),
        (x * y * z, a * b, (a, b)), (x**2 + y, a**b + c, (a, b, c)),
        (sin(x) + cos(x)**2, sin(p) + cos(p)**2, (p, q)),
        (sin(3) * sin(4) * sin(5) + 4 * cos(3) * cos(4),
         a * cos(b) * cos(c) + d * sin(b) * sin(c), (a, b, c, d)),
        (B(S(1), B(S(2), x)), B(a, B(S(2), b)), (a, b)),
    ]:
        out.append(vector("usympy", [expr, pattern, *variables],
                          lambda e, p, *v: list(usympy.unify(e, p, {}, v))))
    return out


if __name__ == "__main__":
    write("strategies", vectors(), __doc__.split("\n\n")[0])
