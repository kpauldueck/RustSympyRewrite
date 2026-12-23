"""Differential vectors for the SAT solvers and what uses them:
`sympy.logic.algorithms`, `sympy.logic.inference`, `sympy.assumptions.satask`,
`lra_satask` and `refine`, and for the order of Python's sets that their
models depend on (`rsympy_core::pyhash`).

    SYMPY_GROUND_TYPES=python python oracle/gen_diff_sat.py

Writes oracle/diff/core_sat.json, replayed by
crates/rsympy-core/tests/diff_sat.rs. Expressions are Python source over
`LOCALS`, evaluated on both sides.

Which model `satisfiable` finds first, and the order of the symbols in it,
follow the order of sets of propositions, so they change with PYTHONHASHSEED.
rsympy answers as SymPy does under PYTHONHASHSEED=0, and this script always
runs under it (it restarts itself).
"""

import itertools
import json
import os
import random
import sys

if os.environ.get("PYTHONHASHSEED") != "0":
    os.environ["PYTHONHASHSEED"] = "0"
    os.execv(sys.executable, [sys.executable, *sys.argv])

import sympy as sp
from sympy.assumptions.ask import Q
from sympy.assumptions.cnf import CNF, EncodedCNF
from sympy.assumptions.lra_satask import lra_satask
from sympy.assumptions.refine import refine
from sympy.assumptions.satask import satask
from sympy.logic.algorithms.dpll import dpll_int_repr, dpll_satisfiable
from sympy.logic.algorithms.dpll2 import SATSolver
from sympy.logic.inference import entails, satisfiable, valid

from exprenc import value, vector, write

LOCALS = {
    **{name: sp.Symbol(name) for name in "a b c d e x y z".split()},
    "r": sp.Symbol("r", real=True),
    "s": sp.Symbol("s", real=True),
    "p": sp.Symbol("p", positive=True),
    "k": sp.Symbol("k", integer=True),
    "f": sp.Function("f"),
}
NS = {}
exec("from sympy import *", NS)


def ev(text):
    return eval(text, dict(NS), LOCALS)


def as_list(model):
    return [[str(k), v] for k, v in model.items()] if model else False


HASHED = """a|x|r|p|k|Integer(5)|Integer(-1)|Integer(2)**70|Integer(0)
Rational(1,2)|Rational(-7,3)|Float('1.5')|Float('1e300')|Float('0.1')|pi|E|I|oo
-oo|zoo|nan|S.Half|true|false|x+1|x+y|x*y|2*x*y|x**2|sqrt(x)|x**-1|sin(x)
f(x)|f(x,y)|exp(x)|a&b|Or(a,b,c)|Not(a)|Implies(a,b)|Equivalent(a,b)|Xor(a,b)
Eq(x,1)|x<y|x>=2|Ne(x,y)|Tuple(x,y)|FiniteSet(1,2,x)|Interval(0,1)|Reals
Integers|Q.positive|Q.positive(x)|Q.gt(x,1)|Q.positive(x)&Q.gt(x,1)
Abs(x)|re(x)|atan2(y,x)|Piecewise((x,x>1),(y,true))|ITE(a,b,c)|S.EmptySet
Q.eq(x,y)|Symbol('long name with ü')|Symbol('n',integer=True,positive=True)
Naturals|GoldenRatio|EulerGamma|Integer(2)**61-1|-(Integer(2)**61)
""".replace("\n", "|").strip("|").split("|")

RELATIONS = ["Q.gt(r,0)", "Q.lt(r,s)", "Q.ge(s,2)", "Q.le(r+s,3)",
             "Q.eq(r,s)", "Q.ne(r,1)", "Q.gt(2*r-s,1)", "Q.lt(r,0)",
             "Q.le(s,-1)", "Q.eq(r+s,0)", "Q.ge(r,0)", "r>1", "s<=r", "r<0",
             "Eq(s,3)", "Q.gt(r/3,s/2)", "Q.positive(r)", "Q.negative(s)",
             "Q.zero(r)", "Q.nonnegative(s)", "Ne(r,s)"]

PREDICATES = ["Q.positive(x)", "Q.negative(x)", "Q.zero(x)", "Q.real(x)",
              "Q.integer(x)", "Q.even(x)", "Q.odd(x)", "Q.prime(x)",
              "Q.irrational(x)", "Q.imaginary(x)", "Q.nonzero(x)",
              "Q.positive(y)", "Q.negative(y)", "Q.real(y)", "Q.zero(y)",
              "Q.integer(y)", "Q.even(y)", "Q.nonnegative(x)", "Q.finite(x)",
              "Q.extended_real(x)", "Q.composite(x)", "Q.rational(y)"]
COMPOUND = [f"Q.{pred}({arg})"
            for pred in ("positive", "zero", "integer", "even", "real",
                         "nonzero", "negative", "odd", "rational")
            for arg in ("x*y", "x+y", "x**2", "Abs(x)", "-x", "x**y")]

REFINED = """Abs(x)|1+Abs(x)|Abs(x)**2|sqrt(x**2)|(-1)**(x+y)|(-1)**(x+y+z)
(-1)**(x+y+2)|(-1)**(x+3)|(-1)**(x+y+3)|(-1)**(x+y+z+1)|(x**3)**Rational(1,3)
(-x)**y|(-2)**x|Abs(x*y)|Abs(x)*Abs(y)|atan2(y,x)|re(x)|im(x)|re(x+y)|im(x*y)
arg(x)|sign(x)|sign(x)+Abs(y)|re(x+I*y)|exp(pi*I*2*(k+Rational(1,2)))
exp(pi*I*k)|exp(pi*I*2*k)|x+y|Q.positive(x)|x>0|Piecewise((1,x<0),(3,true))
(-1)**((-1)**x/2-Rational(1,2))|(-1)**((-1)**x/2+Rational(1,2))
(-1)**((-1)**x/2+Rational(5,2))|(-1)**((-1)**x/2-Rational(7,2))|sign(r)|sign(I*r)
Eq(x,0)|Abs(Abs(x)+y)|(-1)**(2*x)|(-3)**(x+1)
""".replace("\n", "|").strip("|").split("|")
REFINING = ["True", "Q.positive(x)", "Q.negative(x)", "Q.real(x)",
            "Q.even(x)", "Q.odd(x)", "Q.integer(x)", "Q.zero(x)",
            "Q.imaginary(x)", "Q.even(x)&Q.odd(y)", "Q.odd(x)&Q.odd(y)",
            "Q.real(x)&Q.real(y)", "Q.positive(x)&Q.negative(y)",
            "Q.negative(x)&Q.negative(y)", "Q.odd(x)&Q.odd(z)",
            "Q.positive(r)", "Q.zero(x)&Q.positive(y)"]


def set_trace(trace):
    """Runs the operations of `trace` on two sets and records the order of
    the first one after each."""
    s, t, out = set(), set(), []
    for op, n in trace:
        if op == "add":
            s.add(n)
        elif op == "discard":
            s.discard(n)
        elif op == "pop":
            out.append([s.pop()] if s else [])
        elif op == "other":
            t.add(n)
        elif op == "update":
            s.update(t)
        elif op == "copy":
            s = s.copy()
        elif op == "or":
            s = s | t
        elif op == "and":
            s = s & t
        elif op == "sub":
            s = s - t
        elif op == "isub":
            s -= t
        elif op == "frozen":
            out.append([hash(frozenset(s))])
        out.append(list(s))
    return out


def int_models(clauses, variables):
    # (as EncodedCNF gives them to dpll_satisfiable)
    clauses = [set(c) for c in clauses]
    solver = SATSolver(clauses, range(1, variables + 1), set())
    models = itertools.islice(solver._find_model(), 40)
    return [[int(k) if v else -int(k) for k, v in m.items()] for m in models]


def dpll_int(clauses, variables):
    model = dpll_int_repr([set(c) for c in clauses],
                          set(range(1, variables + 1)), {})
    return model and [[k, v] for k, v in model.items()]


def models(text):
    return [as_list(m) for m in
            itertools.islice(satisfiable(ev(text), all_models=True), 40)]


def cnf(text):
    # (their order depends on how each And and Or was made: `_argset`)
    return sorted(sorted([str(l.lit), l.is_Not] for l in c)
                  for c in CNF.from_prop(ev(text)).clauses)


def lra_models(text):
    enc = EncodedCNF()
    enc.add_prop(ev(text))
    return bool(satisfiable(enc, use_lra_theory=True))


def random_bool(rng, atoms, depth):
    if depth == 0 or rng.random() < 0.15:
        return rng.choice(["", "~"]) + rng.choice(atoms)
    kind = rng.choice(["&", "|", "&", "|", "Implies", "Equivalent", "Xor",
                       "Not", "ITE"])
    sub = [random_bool(rng, atoms, depth - 1) for _ in range(3)]
    if kind in "&|":
        return "(" + kind.join(sub[:rng.choice([2, 3])]) + ")"
    count = {"Not": 1, "ITE": 3}.get(kind, 2)
    return f"{kind}({','.join(sub[:count])})"


def main():
    rng = random.Random(14)
    out = []

    def add(op, args, fn):
        """Lists are written as compact JSON text."""
        def run(*args):
            result = fn(*args)
            if isinstance(result, list):
                return json.dumps(result, separators=(",", ":"))
            return result
        vec = vector(op, [], lambda: run(*args))
        vec["args"] = [value(a if isinstance(a, (str, int)) else
                             json.dumps(a, separators=(",", ":")))
                       for a in args]
        out.append(vec)

    for text in HASHED:
        add("hash", [text], lambda t: hash(ev(t)))

    for n in range(60):
        size = rng.choice([6, 12, 40, 300])
        values = [rng.randint(-size, size) for _ in range(size)]
        ops = ["add"] * 8 + ["other"] * 4 + [
            "discard", "discard", "pop", "update", "copy", "or", "and", "sub",
            "isub", "frozen"]
        trace = [[rng.choice(ops), rng.choice(values)] for _ in range(size)]
        add("set", [trace], set_trace)

    for n in range(150):
        variables = rng.randint(1, 9)
        clauses = [[rng.choice([-1, 1]) * rng.randint(1, variables)
                    for _ in range(rng.choice([1, 2, 2, 3, 3, 3, 4]))]
                   for _ in range(rng.randint(1, 4 * variables))]
        add("int_models", [clauses, variables], int_models)
        add("dpll_int", [clauses, variables], dpll_int)
    for n in range(12):
        # enough conflicts for restarts and the decay of the scores
        clauses = [[rng.choice([-1, 1]) * v
                    for v in rng.sample(range(1, 26), 3)] for _ in range(105)]
        add("int_models", [clauses, 25], int_models)

    letters = list("abcde")
    for n in range(150):
        text = random_bool(rng, letters[:rng.randint(1, 5)], rng.randint(1, 3))
        add("models", [text], models)
        add("dpll", [text], lambda t: as_list(dpll_satisfiable(ev(t))))
        add("cnf", [text], cnf)
        add("valid", [text], lambda t: valid(ev(t)))
        other = random_bool(rng, letters, 1)
        add("entails", [other, text], lambda t, u: entails(ev(t), [ev(u)]))
    for text in ["True", "False", "true", "false", "a&~a", "a|~a", "x>1",
                 "(x>1)&(y<2)", "Eq(x,1)|(y<2)", "Q.positive(x)&Q.gt(x,1)",
                 "Q.positive(x)|~Q.negative(y)",
                 "Q.zero(x*y)&Implies(Q.zero(x*y),Q.zero(x)|Q.zero(y))"]:
        add("models", [text], models)
        add("dpll", [text], lambda t: as_list(dpll_satisfiable(ev(t))))

    for n in range(150):
        text = random_bool(rng, rng.sample(RELATIONS, 4), rng.randint(1, 2))
        add("lra_models", [text], lra_models)
        prop = rng.choice(RELATIONS)
        add("lra_satask", [prop, text],
            lambda t, u: lra_satask(ev(t), ev(u)))
    for prop, a, b in itertools.product(RELATIONS[:12], RELATIONS[:9],
                                        RELATIONS[5:11]):
        if rng.random() < 0.3:
            add("lra_satask", [prop, f"{a}&{b}"],
                lambda t, u: lra_satask(ev(t), ev(u)))

    for n in range(200):
        prop = rng.choice(PREDICATES + COMPOUND)
        given = rng.choice(["&", "|", "&", "&"]).join(
            rng.sample(PREDICATES, rng.randint(1, 3)))
        add("satask", [prop, given], lambda t, u: satask(ev(t), ev(u)))

    for text, given in itertools.product(REFINED, REFINING):
        add("refine", [text, given], lambda t, u: str(refine(ev(t), ev(u))))

    write("sat", out,
          "SAT solvers, satisfiable, satask, lra_satask and refine, under "
          "PYTHONHASHSEED=0")


if __name__ == "__main__":
    main()
