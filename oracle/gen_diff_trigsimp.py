"""Differential vectors for `trigsimp` (its default method, `futrig`).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_trigsimp.py

Writes oracle/diff/core_trigsimp.json, replayed by
crates/rsympy-core/tests/diff_trigsimp.rs. The expressions are random sums
and products of a few trigonometric or hyperbolic functions, some of them
made by expanding an identity. Every one is simplified under several hash
seeds, and only those with one answer are kept.
"""

import builtins
import json
import os
import random
import signal
import subprocess
import sys

from sympy import (Add, Dummy, Function, Integer, Mul, Rational, Symbol, Tuple, cos, cosh,
                   cot, coth, csc, exp, expand_trig, pi, sec, sin, sinh, sqrt, symbols, tan, tanh,
                   trigsimp, Eq)

from exprenc import dec, enc, vector, write

SEEDS = ("0", "1", "2")
COUNT = int(os.environ.get("TRIGSIMP_COUNT", "130"))
R = random.Random(int(os.environ.get("TRIGSIMP_SEED", "20261225")))

x, y, a, b = symbols("x y a b")
t = Symbol("t", real=True)
f = Function("f")
ANGLES = [x, x, x, y, y, a, t, 2*x, x/2, x + y, x - y, 3*x, -x, pi/4 + x, 4*x, pi/7, f(x)]
FEW = [x, x, y]
TRIG = [sin, sin, sin, cos, cos, cos, tan, tan, cot, sec, csc]
HYPER = [sinh, sinh, cosh, cosh, tanh, coth]


def factor(kinds, angles):
    fn = R.choice(kinds)(R.choice(angles))
    return fn**R.choice([1, 1, 1, 1, 2, 2, 2, 3, 4, -1, -2, Rational(1, 2)])


def coefficient():
    return R.choice([1, 1, 1, -1, 2, a, b, Rational(1, 2), sqrt(3), a*b, x])


def term(kinds, angles, most=3):
    return Mul(coefficient(), *[factor(kinds, angles) for _ in range(R.randint(1, most))])


def expression():
    kinds = R.choice([[sin, cos], [sin, cos], TRIG, TRIG, [tan, cot], HYPER, TRIG + HYPER])
    angles = R.choice([[x], FEW, FEW, ANGLES])
    shape = R.random()
    if shape < 0.5:
        e = Add(*[term(kinds, angles, 2) for _ in range(R.randint(2, 4))])
    elif shape < 0.65:
        e = term(kinds, angles, 4)
    elif shape < 0.8:
        # a sum of angles, taken apart
        fn = R.choice(kinds)
        u, v = R.sample([x, y, a, 2*x], 2)
        e = coefficient()*expand_trig(fn(u + v)) + R.choice([0, 0, term(kinds, angles)])
    elif shape < 0.9:
        # 1 with a square put for it
        u = R.choice(angles)
        one = cosh(u)**2 - sinh(u)**2 if kinds is HYPER else sin(u)**2 + cos(u)**2
        e = (term(kinds, angles)*one).expand()
    else:
        e = (1 + term(kinds, angles, 1))*(R.choice([1, -1]) + term(kinds, angles, 1))
    wrap = R.random()
    if wrap < 0.05:
        return Tuple(e, a)
    if wrap < 0.1:
        return exp(e)
    if wrap < 0.13:
        return f(e) + sin(x)**2
    if wrap < 0.15:
        return Eq(e, a, evaluate=False)
    return e


class Late(Exception):
    pass


def late(*_):
    raise Late


def answers():
    """What this process gives for the expressions on stdin."""
    signal.signal(signal.SIGALRM, late)
    out = []
    for text in json.load(sys.stdin):
        signal.setitimer(signal.ITIMER_REAL, 20)
        try:
            e = trigsimp(dec(text))
            out.append(None if e.atoms(Dummy) else enc(e))
        except Late:
            out.append(None)
        except (AttributeError, TypeError) as err:
            out.append(["error", type(err).__name__])
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
    json.dump(out, sys.stdout)


def answer(r):
    if isinstance(r, list):
        raise getattr(builtins, r[1])
    return dec(r)


def main():
    cases = [
        1/tan(x)**2, sinh(x)/tanh(x), sin(x)**2 + cos(x)**2, 3*tanh(x)**7 - 2/coth(x)**7,
        Integer(0), x, sin(x)*cos(x), 2*sin(x)*cos(x), a*sin(x) - a*sin(x)*cos(x)**2,
        cos(x)**2*cos(y) + sin(x)**2*cos(y), sqrt(1 - sin(x)**2), 2*(sin(x) + cos(x)),
        sin(x)*sin(pi/6) + cos(x)*cos(pi/6),
    ]
    while len(cases) < COUNT:
        e = expression()
        if e not in cases:
            cases.append(e)
    texts = json.dumps([enc(e) for e in cases])
    runs = []
    procs = [subprocess.Popen([sys.executable, __file__, "answers"], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, text=True,
                              env={**os.environ, "PYTHONHASHSEED": seed}) for seed in SEEDS]
    for p in procs:
        p.stdin.write(texts)
        p.stdin.close()
    for p in procs:
        runs.append(json.loads(p.stdout.read()))
        assert p.wait() == 0
    vectors = []
    for e, *got in zip(cases, *runs):
        if got[0] is not None and all(g == got[0] for g in got):
            vectors.append(vector("trigsimp", [e], lambda e, r=got[0]: answer(r)))
    print(len(cases) - len(vectors), "left out", file=sys.stderr)
    write("trigsimp", vectors, __doc__.split("\n")[0])


if sys.argv[1:] == ["answers"]:
    answers()
else:
    main()
