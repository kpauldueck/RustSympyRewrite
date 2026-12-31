"""Differential vectors for rsympy-core's numerical evaluation
(`sympy.core.evalf`) and what is built on it.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_evalf.py

Writes oracle/diff/core_evalf.json, replayed by
crates/rsympy-core/tests/diff_evalf.rs. Covers, over numbers, constants,
sums, products, powers, exp, log, sin, cos, tan, atan, Abs, re, im, floor,
ceiling, the other elementary functions mpmath evaluates, symbols and
undefined functions:

- `x.evalf(n, subs=, maxn=, chop=, strict=)` and `x.n(1)`;
- `x._eval_evalf(prec)` and `x._to_mpmath(prec, allow_ints)`;
- `int(x)`, `float(x)`, `complex(x)`, `x.round(n)` and `_mag(x)`;
- `x.is_comparable` and `_n2(a, b)`;
- `x.expand()`, `expand_mul`, `expand_multinomial`, `x.as_real_imag()`
  and `multinomial_coefficients(m, n)`;
- `Float**Float`, `oo**z` and the square roots of `a + b*I` that
  `_eval_power` evaluates.

Function nodes are built unevaluated (`Basic.__new__`), as `exprenc.dec`
builds them: these vectors test evaluation, not the classes' `eval`.
"""

import random
import sys

from sympy import (Abs, Add, Basic, Catalan, Dummy, E, EulerGamma, Float,
                   Function, GoldenRatio, I, Integer, Mul, Pow, Rational, S,
                   Symbol, TribonacciConstant, acos, acosh, acot, asin, asinh,
                   atan, atan2, atanh, ceiling, conjugate, cos, cosh, cot,
                   coth, csc, exp, expand_mul, expand_multinomial, floor, im,
                   log, nan, oo, pi, re, sec, sign, sin, sinh, sqrt, symbols,
                   tan, tanh, zoo)
from sympy import arg as arg_
from sympy.core.expr import _mag
from sympy.core.relational import _n2
from sympy.ntheory.multinomial import multinomial_coefficients

from exprenc import vector, write

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 14
SCALE = float(sys.argv[2]) if len(sys.argv) > 2 else 1
rng = random.Random(SEED)

x, y, z = symbols("x y z")
r = Symbol("r", real=True)
p = Symbol("p", positive=True)
A, B = symbols("A B", commutative=False)
f = Function("f")

R = Rational
CONSTANTS = [pi, E, GoldenRatio, EulerGamma, Catalan, TribonacciConstant]
TABLE = [exp, log, sin, cos, tan, atan, Abs, re, im, floor, ceiling]
OTHER = [cot, sec, csc, asin, acos, acot, sinh, cosh, tanh, coth, asinh,
         acosh, atanh, sign, arg_, conjugate]


def node(cls, *args):
    """`cls(*args)` without evaluation."""
    if cls in (Add, Mul):
        return cls._from_args(args)
    if cls is Pow:
        return Pow(*args, evaluate=False)
    return Basic.__new__(cls, *args)


def rint(big=False):
    k = rng.random()
    if big and k < 0.15:
        return Integer(rng.choice([-1, 1]) * rng.getrandbits(rng.randint(40, 200)))
    return Integer(rng.randint(-12, 12))


def rrat():
    return R(rng.randint(-30, 30), rng.randint(1, 15))


def rfloat():
    digits = rng.choice([1, 2, 3, 10, 15, 15, 15, 20, 30, 50])
    k = rng.random()
    if k < 0.1:
        return Float(rng.randint(-9, 9), digits)
    if k < 0.2:
        return Float(f"{rng.randint(-999, 999)}e{rng.randint(-40, 40)}", digits)
    return Float(R(rng.randint(-10**6, 10**6), rng.randint(1, 10**5)), digits)


def atom():
    k = rng.random()
    if k < 0.3:
        return rint(big=True)
    if k < 0.5:
        return rrat()
    if k < 0.62:
        return rfloat()
    if k < 0.9:
        return rng.choice(CONSTANTS)
    return I


def real_atom():
    while True:
        a = atom()
        if a is not I:
            return a


def tree(depth, funcs=TABLE, leaf=atom, raw=0.3):
    """A random numeric tree; sums, products and powers are built with
    evaluation unless `raw` says otherwise."""
    if depth == 0 or rng.random() < 0.12:
        return leaf()
    k = rng.random()

    def sub():
        return tree(depth - 1, funcs, leaf, raw)

    if k < 0.3 or not funcs and k < 0.45:
        args = [sub() for _ in range(rng.randint(2, 3))]
        return node(Add, *args) if _heavy(args) or rng.random() < raw else Add(*args)
    if k < 0.55 or not funcs and k < 0.8:
        args = [sub() for _ in range(rng.randint(2, 3))]
        return node(Mul, *args) if _heavy(args) or rng.random() < raw else Mul(*args)
    if k < 0.72 or not funcs:
        b = sub()
        e = rng.choice([Integer(2), Integer(-1), Integer(3), Integer(-2),
                        S.Half, -S.Half, R(1, 3), R(-3, 4), R(5, 2), rrat()])
        if rng.random() < 0.15:
            e = sub()
        big = not (e.is_Rational and abs(e) < 50) or b.is_Rational and abs(b) > 10**12
        if b.is_Number and not b.is_Rational and rng.random() < 0.5:
            big = True
        return node(Pow, b, e) if big or _heavy([b]) or rng.random() < raw else _pow(b, e)
    return node(rng.choice(funcs), sub())


def _heavy(args):
    """Whether evaluating on top of `args` could expand an unevaluated
    power with a huge exponent."""
    return any(q.exp.is_Rational and abs(q.exp) > 1000
               for a in args for q in a.atoms(Pow))


def _pow(b, e):
    # E**x is exp(x), whose eval belongs to another area
    return node(exp, e) if b is E else Pow(b, e)


def safe(gen):
    """A tree SymPy can build and compare quickly."""
    while True:
        try:
            t = gen()
        except Exception:  # noqa: BLE001: a random tree that does not exist
            continue
        if t.has(oo, -oo, zoo, nan) and rng.random() < 0.7:
            continue
        if any(q.p.bit_length() > 2000 or q.q.bit_length() > 2000
               for q in t.atoms(Rational)):
            continue
        # e**(e**30) and the like overflow any exponent range
        if any(e.is_number and _large(e) for e in _exponents(t)):
            continue
        return t


def _exponents(t):
    # innermost first: exp(exp(exp(20))) is large before it is evaluated
    for a in reversed(list(_walk(t))):
        if a.is_Pow or isinstance(a, exp):
            yield a.args[-1]
        if isinstance(a, (sinh, cosh, tanh, coth, sin, cos, tan, cot, sec, csc)):
            yield a.args[0]


def _walk(t):
    yield t
    for a in t.args:
        yield from _walk(a)


def _large(e):
    try:
        v = complex(e.evalf(5, maxn=20))
    except Exception:  # noqa: BLE001: not evaluable, so it is not large
        return e.evalf(5, maxn=20) not in (zoo, nan) and e.has(exp, Pow)
    return not abs(v) < 2000


VECTORS = []


def vec(op, args, fn, **params):
    VECTORS.append(vector(op, args, fn, **params))


# ---------------------------------------------------------------------------
# the operations

def do_evalf(e, n=15, **kw):
    params = {"n": n}
    if "subs" in kw:
        # travels as extra arguments: symbols and values, alternating
        flat = [a for kv in kw["subs"].items() for a in kv]
        params["subs"] = True
    else:
        flat = []
    for k in ("maxn", "strict"):
        if k in kw:
            params[k] = kw[k]
    if "chop" in kw:
        params["chop"] = kw["chop"] if isinstance(kw["chop"], bool) else repr(kw["chop"])

    def run(e, *flat):
        opts = dict(kw)
        if "subs" in opts:
            opts["subs"] = dict(zip(flat[::2], flat[1::2]))
        return e.evalf(n, **opts)

    vec("evalf", [e, *flat], run, **params)


def do_mp(e, prec, allow_ints):
    def run(e):
        m = e._to_mpmath(prec, allow_ints=allow_ints)
        if isinstance(m, int):
            return m
        parts = m._mpc_ if hasattr(m, "_mpc_") else (m._mpf_,)
        return [str(tuple(map(int, q))) for q in parts]

    vec("to_mpmath", [e], run, prec=prec, allow_ints=allow_ints)


def do_all(e, digits=(15,)):
    for n in digits:
        do_evalf(e, n)


def times(n):
    return range(max(1, int(n * SCALE)))


def number_vectors():
    atoms = [S.Zero, S.One, S.NegativeOne, S.Half, Integer(2), Integer(-7),
             Integer(10)**40 + 1, R(1, 3), R(-22, 7), R(1, 10**30), *CONSTANTS,
             I, oo, -oo, zoo, nan, Float(0), Float("0.1", 3), Float("1e-400"),
             Float("-3.5e400", 20), Float(2, 1), x, r, f(x)]
    for e in atoms:
        for n in (0, 1, 2, 3, 15, 16, 30, 100, 300):
            do_evalf(e, n)
        vec("n", [e], lambda e: e.n(1), n=1)
        vec("n", [e], lambda e: e.n(15), n=15)
        for prec in (1, 2, 53, 57, 200):
            vec("eval_evalf", [e], lambda e: e._eval_evalf(prec), prec=prec)
            for ints in (True, False):
                do_mp(e, prec, ints)
        conversions(e)
    for _ in times(150):
        e = rng.choice([rint(True), rrat(), rfloat()])
        for n in (1, 2, rng.randint(3, 60)):
            do_evalf(e, n)
        vec("n", [e], lambda e: e.n(1), n=1)


def conversions(e, round_to=(None, 0, 2)):
    vec("int", [e], int)
    vec("float", [e], float)
    vec("complex", [e], lambda e: _pair(complex(e)))
    for n in round_to:
        if n is None:
            vec("round", [e], lambda e: e.round())
        else:
            vec("round", [e], lambda e: e.round(n), n=n)
    vec("is_comparable", [e], lambda e: e.is_comparable)


def _pair(c):
    return (c.real, c.imag)


def tree_vectors():
    for depth, count in ((1, 700), (2, 900), (3, 350)):
        for _ in times(count):
            e = safe(lambda: tree(depth))
            do_evalf(e, rng.choice([2, 5, 15, 15, 15, 20, 40, 80]))
            k = rng.random()
            if k < 0.25:
                prec = rng.choice([2, 10, 53, 57, 100])
                vec("eval_evalf", [e], lambda e: e._eval_evalf(prec), prec=prec)
            elif k < 0.45:
                do_mp(e, rng.choice([2, 53, 58, 120]), rng.random() < 0.5)
            elif k < 0.6:
                do_evalf(e, 15, strict=True)
            elif k < 0.75:
                do_evalf(e, 15, chop=rng.choice([True, 1e-4, 1e-10, 0.01, 3, 1]))
            elif k < 0.85:
                do_evalf(e, 15, maxn=rng.choice([1, 15, 30, 200]))
    # each table entry, over real, imaginary and complex arguments
    for cls in TABLE + OTHER:
        for _ in times(45 if cls in TABLE else 25):
            a = safe(lambda: tree(rng.randint(0, 1), []))
            if not (a.is_number and not _large(a)) and cls not in (Abs, re, im):
                a = rrat()
            e = node(cls, a)
            do_evalf(e, rng.choice([2, 15, 15, 30]))
            prec = rng.choice([2, 53, 100])
            vec("eval_evalf", [e], lambda e: e._eval_evalf(prec), prec=prec)
    for _ in times(60):
        e = node(atan2, real_atom(), real_atom())
        do_evalf(e, rng.choice([2, 15, 30]))


def special_vectors():
    """Cancellation, accuracy and the entries' special cases."""
    s2, s3 = sqrt(2), sqrt(3)
    es = [
        s2**2 - 2, (s2 + 1)**2 - 3 - 2*s2, node(Add, s2, s3, -sqrt(5 + 2*sqrt(6))),
        node(sin, pi), node(cos, pi/2), node(sin, 10**20*pi), node(sin, Integer(10)**50),
        node(tan, Integer(10)**50), node(cos, Integer(22)), node(sin, R(355, 113)),
        node(sin, node(Add, pi, R(1, 10**30))), node(tan, pi/2),
        node(log, node(Add, S.One, R(1, 10**40))), node(log, S.One), node(log, S.Zero),
        node(log, Integer(-3)), node(log, 2 + 3*I), node(log, I), node(log, zoo),
        node(log, node(Add, S.One, Float("1e-20"))), node(log, Float("1.0000001")),
        node(log, node(Mul, Integer(-1), node(Add, S.One, R(1, 10**20)))),
        node(exp, node(Add, pi*I, S.One)), node(exp, zoo), node(exp, S.Zero),
        node(exp, 1000 + I), node(exp, Integer(-1000)), node(exp, log(3)),
        node(Pow, S.Zero, S.Zero), node(Pow, S.Zero, -S.Half), node(Pow, S.Zero, I),
        node(Pow, S.Zero, pi), node(Pow, S.Zero, -pi), node(Pow, zoo, S.Half),
        node(Pow, zoo, -S.Half), node(Pow, zoo, pi), node(Pow, zoo, Integer(-2)),
        node(Pow, zoo, Integer(3)), node(Pow, pi, zoo), node(Pow, S.Zero, Integer(-2)),
        node(Pow, I, I), node(Pow, 1 + I, 1 - I), node(Pow, 1 + I, Integer(100)),
        node(Pow, 1 + I, Integer(-7)), node(Pow, Integer(-2), R(1, 3)),
        node(Pow, Integer(-2), pi), node(Pow, I, Integer(5)), node(Pow, 2*I, Integer(-3)),
        node(Pow, 2*I, Integer(6)), node(Pow, 3*I, Integer(-4)), node(Pow, E, 1 + I),
        node(Pow, E, Integer(5)), node(Pow, E, pi), node(Pow, Integer(-5), S.Half),
        node(Pow, 3 + 4*I, S.Half), node(Pow, 3 + 4*I, -S.Half), node(Pow, pi, Integer(10)**6),
        node(Pow, pi, Integer(10)**10), node(Pow, 1 + I*pi, Integer(2)**40),
        node(Pow, R(3, 2), Integer(10)**12), node(Pow, 2 + Float(1), R(1, 7)),
        node(Add, zoo, zoo), node(Add, zoo, oo), node(Add, zoo, S.One),
        node(Add, oo, pi), node(Add, oo, -oo), node(Add, nan, pi), node(Add, oo, I),
        node(Mul, zoo, S.Zero), node(Mul, oo, S.Zero), node(Mul, oo, pi), node(Mul, oo, I),
        node(Mul, -oo, pi, zoo), node(Mul, nan, pi), node(Mul, S.Zero, pi),
        node(Mul, 1 + I, 2 - I), node(Mul, 1 + I, 2 - I, pi), node(Mul, I, I),
        node(Mul, I, I, I, pi), node(Mul, pi + I, pi - I), node(Mul, 1 + I*pi, I, -E),
        node(Mul, R(1, 3) + Float("0.1", 5)*I, Float("2.5") - I/7),
        node(Abs, 3 + 4*I), node(Abs, -pi), node(Abs, pi*I), node(Abs, zoo), node(Abs, S.Zero),
        node(re, zoo), node(im, zoo), node(re, pi + I*E), node(im, pi + I*E), node(re, I*pi),
        node(im, pi), node(re, node(Pow, 1 + I, Integer(2))),
        node(floor, zoo), node(floor, pi), node(ceiling, pi), node(floor, -pi),
        node(ceiling, -pi), node(floor, S.Zero), node(floor, S.Half), node(ceiling, -S.Half),
        node(floor, pi*10**40), node(ceiling, pi*10**40), node(floor, pi + I*E),
        node(ceiling, 3*I + E), node(floor, I*pi), node(floor, Float("2.5")),
        node(floor, node(Add, Integer(3), R(1, 10**30))), node(ceiling, node(Add, Integer(3), R(1, 10**30))),
        node(floor, node(Add, Integer(3), -R(1, 10**30))), node(floor, node(Add, Integer(3), pi*R(1, 10**12))),
        node(ceiling, node(Add, Integer(3), -pi*R(1, 10**12))), node(floor, s2*10**30),
        node(floor, Integer(3)), node(ceiling, node(Mul, Integer(3), R(1, 3))),
        node(Add, node(floor, pi), node(floor, -E)), node(Add, node(floor, pi), Integer(-3)),
        node(Add, node(floor, pi), node(Mul, S.NegativeOne, node(ceiling, E))),
        node(Mul, node(floor, S.Half), pi), node(Mul, node(floor, pi), pi),
        node(exp, node(floor, pi)), node(Pow, node(floor, pi), S.Half),
        node(Pow, node(floor, S.Half), Integer(-1)), node(Pow, node(floor, S.Half), S.Half),
        node(cos, node(floor, S.Half)), node(cos, 1 + I), node(tan, 2*I), node(sin, zoo),
        node(atan, I/2), node(atan, zoo), node(atan, S.Zero), node(atan, oo),
        node(asin, Integer(2)), node(acos, Integer(-3)), node(atanh, Integer(2)),
        node(acosh, S.Half), node(cot, S.Zero), node(coth, S.Zero), node(acot, S.Zero),
        node(sign, 1 + I), node(sign, S.Zero), node(arg_, S.Zero), node(arg_, Integer(-1)),
        node(conjugate, 1 + I*pi), node(csc, S.Zero), node(sec, pi/2),
        node(atan2, S.One, I), node(atan2, S.Zero, S.NegativeOne), node(atan2, S.Zero, S.Zero),
        2**pi*(1 + 2**pi) - expand_mul(2**pi*(1 + 2**pi)), 1/node(Add, pi, -R(22, 7)),
        node(Add, *[node(Mul, R(1, k), node(Pow, pi, Integer(k))) for k in range(1, 12)]),
        node(Add, Integer(10)**60, pi, -Integer(10)**60), node(Add, Float("1e16"), S.One, -Float("1e16")),
        node(Add, Float("0.1"), Float("0.2"), -Float("0.3")), node(Add, pi, node(Mul, S.NegativeOne, pi)),
        GoldenRatio**2 - GoldenRatio - 1, f(pi), f(Float(1)), f(x) + pi, node(f, pi)*sqrt(2),
    ]
    for e in es:
        for n in (2, 15, 40):
            do_evalf(e, n)
        do_evalf(e, 15, chop=True)
        do_evalf(e, 15, strict=True)
        do_evalf(e, 15, maxn=400)
        vec("eval_evalf", [e], lambda e: e._eval_evalf(53), prec=53)
        do_mp(e, 53, True)
        # (rounding pi**(10**6) to an int takes SymPy a very long time)
        if not any(q.is_Pow and q.exp.is_Integer and abs(q.exp) > 10**4 for q in _walk(e)):
            conversions(e)


def symbol_vectors():
    leaves = [x, y, r, p, x, y]

    def leaf():
        return rng.choice(leaves) if rng.random() < 0.5 else atom()

    def value():
        k = rng.random()
        if k < 0.7:
            return atom()
        if k < 0.85:
            return safe(lambda: tree(1, []))
        return rng.choice([y, z, S.Zero, Integer(3), Float(2)])

    for _ in times(900):
        e = safe(lambda: tree(rng.randint(1, 2), rng.choice([TABLE, []]), leaf))
        k = rng.random()
        n = rng.choice([2, 15, 15, 30])
        if k < 0.3:
            do_evalf(e, n)
        elif k < 0.4:
            vec("eval_evalf", [e], lambda e: e._eval_evalf(53), prec=53)
        elif k < 0.45:
            do_mp(e, 53, True)
        else:
            subs = {s: value() for s in rng.choice([[x], [x, y], [x, y, r, p], [r, p, y, x]])}
            kw = {}
            if rng.random() < 0.15:
                kw["chop"] = rng.choice([True, 1e-5])
            if rng.random() < 0.1:
                kw["strict"] = True
            do_evalf(e, n, subs=subs, **kw)
    big = {x: Float(1e16), y: S.One, z: Float(1e16)}
    do_evalf(x + y - z, 15, subs=big)
    do_evalf(f(x) + y, 15, subs={x: pi, y: Integer(2)})
    do_evalf(node(floor, x), 15, subs={x: pi})
    do_evalf(node(floor, x*y), 15, subs={x: Integer(3), y: Integer(4)})
    do_evalf(node(ceiling, x/y), 15, subs={x: Integer(12), y: Integer(4)})
    do_evalf(node(floor, x + I*y), 15, subs={x: Integer(3), y: Integer(4)})
    do_evalf(node(sin, x), 15, subs={x: 1 + I})
    do_evalf(node(Abs, x), 15, subs={x: 3 + pi*I})
    do_evalf(x, 15, subs={})
    do_evalf(x, 15, subs={y: pi})


def conversion_vectors():
    for _ in times(500):
        e = safe(lambda: tree(rng.randint(1, 2), rng.choice([TABLE, [], []]),
                              rng.choice([atom, real_atom])))
        conversions(e, rng.sample([None, 0, 1, 2, 5, -1, -3, 14, 20], 2))
    for _ in times(400):
        e = rng.choice([rint(True), rrat(), rfloat(), rfloat(), rng.choice(CONSTANTS)*rrat(),
                        rfloat() + rfloat()*I, rrat() + rrat()*I])
        for n in rng.sample([None, 0, 1, 2, 3, 5, -1, -2, 15, 18, 30], 4):
            if n is None:
                vec("round", [e], lambda e: e.round())
            else:
                vec("round", [e], lambda e: e.round(n), n=n)
        if e.is_real:
            vec("mag", [e], lambda e: int(_mag(e)))
    ties = ["0.5", "1.5", "2.5", "-0.5", "-2.5", "0.575", "1.005", "2.675", "0.125", "12.5", "99.5", "999.95"]
    for t in ties:
        for d in (2, 3, 15, 16, 30):
            e = Float(t, d)
            for n in (None, 0, 1, 2, -1):
                if n is None:
                    vec("round", [e], lambda e: e.round())
                else:
                    vec("round", [e], lambda e: e.round(n), n=n)
    for i in [5, 15, 25, -5, -15, 149, 150, 151, 10**30 + 5]:
        for n in (None, 1, -1, -2, -3, -40):
            if n is None:
                vec("round", [Integer(i)], lambda e: e.round())
            else:
                vec("round", [Integer(i)], lambda e: e.round(n), n=n)
    for _ in times(300):
        a = safe(lambda: tree(1, [], real_atom))
        b = a if rng.random() < 0.1 else safe(lambda: tree(1, [], real_atom))
        vec("n2", [a, b], _n2)


def expand_vectors():
    def leaf():
        k = rng.random()
        if k < 0.35:
            return rng.choice([x, y, z, r, p])
        if k < 0.4:
            return rng.choice([A, B])
        return atom()

    def product():
        """A product or power of sums: what expand has work to do on."""
        def term():
            return Mul(leaf(), leaf()) if rng.random() < 0.5 else leaf()

        def factor():
            s = Add(*[term() for _ in range(rng.randint(2, 3))])
            e = rng.choice([1, 1, 2, 3, -1, -2, R(3, 2), R(5, 2), -R(5, 2)])
            return Pow(s, e)

        t = Mul(*[factor() if rng.random() < 0.8 else leaf()
                  for _ in range(rng.randint(1, 3))])
        if rng.random() < 0.2:
            t = Add(t, factor())
        if rng.random() < 0.15:
            t = Pow(rng.choice([x, p, Integer(2), A]), t)
        return t

    for _ in times(900):
        e = safe(product)
        vec("expand", [e], lambda e: e.expand())
        k = rng.random()
        if k < 0.3:
            deep = rng.random() < 0.5
            vec("expand_mul", [e], lambda e: expand_mul(e, deep=deep), deep=deep)
        elif k < 0.6:
            deep = rng.random() < 0.5
            vec("expand_multinomial", [e], lambda e: expand_multinomial(e, deep=deep), deep=deep)
    for _ in times(300):
        z_ = rng.choice([rint(), rrat(), rfloat()]) + rng.choice([rint(), rrat(), rfloat()])*I
        w = rng.choice([rint(), rrat(), rfloat()]) + rng.choice([rint(), rrat(), rfloat()])*I
        for e in (node(Mul, z_, w), node(Pow, z_, Integer(rng.randint(-5, 9))), node(Mul, z_, w, pi)):
            vec("expand", [e], lambda e: e.expand())
            vec("as_real_imag", [e], lambda e: e.as_real_imag())
    for _ in times(500):
        e = safe(lambda: tree(rng.randint(1, 2), [], rng.choice([atom, leaf])))
        vec("as_real_imag", [e], lambda e: e.as_real_imag())
    for m in range(0, 6):
        for n in range(0, 7):
            vec("multinomial", [m, n], lambda m, n: [
                (list(k), v) for k, v in multinomial_coefficients(m, n).items()])
    for m, n in ((9, 2), (10, 3), (8, 4), (7, 3)):
        vec("multinomial", [m, n], lambda m, n: [
            (list(k), v) for k, v in multinomial_coefficients(m, n).items()])


def power_vectors():
    for _ in times(400):
        b, e = rfloat(), rng.choice([rfloat, rrat])()
        if e.is_Float and abs(e) > 1000:
            e = Float(R(rng.randint(-999, 999), 100), rng.choice([2, 15, 30]))
        vec("pow", [b, e], lambda b, e: b**e)
        q = rng.choice([rint(), rrat()])
        if e.is_Float:
            vec("pow", [q, e], lambda b, e: b**e)
    for a in (1 + I, -1 + I, I, 2*I - 3, pi*I, -pi + I, pi - I*E):
        vec("pow", [oo, a], lambda b, e: b**e)
    for a in range(-12, 13):
        for b in (-8, -5, -4, -3, 0, 3, 4, 5, 8, 12, R(3, 4), R(-4, 3)):
            for e in (S.Half, -S.Half, R(3, 2), R(5, 2)):
                w = a + b*I
                vec("pow", [w, e], lambda b, e: b**e)


if __name__ == "__main__":
    number_vectors()
    tree_vectors()
    special_vectors()
    symbol_vectors()
    conversion_vectors()
    expand_vectors()
    power_vectors()
    write("evalf", VECTORS, "core.evalf, Expr.round and number conversions, "
          "expand, as_real_imag (oracle/gen_diff_evalf.py)")
