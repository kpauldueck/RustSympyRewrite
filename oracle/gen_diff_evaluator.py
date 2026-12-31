"""Differential vectors for the Python evaluator behind `parse_expr`, and for the calls the golden runner makes.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_evaluator.py

Writes oracle/diff/core_evaluator.json, replayed by
crates/rsympy-core/tests/diff_evaluator.rs. Ops:

- `eval`: `parse_expr(code, LOCALS, transformations=())`: attributes and
  methods, set and dict displays, `sympify` with options, `Float` with a
  precision, `factorint`;
- `text`: `sympify(text, **options)` as (`srepr`, `sstr`, `latex`);
- `powdenest`: `powdenest(e)`, whose `_denest_pow` takes logarithms apart;
- `logcombine`, `expand_log`: with `force` False and True.
"""

import itertools
import random
import warnings

import sympy as sp
from sympy.parsing.sympy_parser import parse_expr

from exprenc import enc, fresh_state, value, write
from gen_diff_parser import EVAL_LOCALS, Unencodable, encodable

# (diff_evaluator.rs has its own copy)
LOCALS = dict(EVAL_LOCALS)

ATTRIBUTES = [
    "args", "free_symbols", "is_number", "is_positive", "is_real", "is_zero", "is_integer",
    "is_commutative", "is_even", "is_finite", "p", "q", "name", "lhs", "rhs", "nope", "y",
]
METHODS = [
    "n()", "n(5)", "n(n=3)", "n(1)", "evalf()", "evalf(30)", "evalf(3, maxn=20)", "evalf(chop=True)",
    "expand()", "expand(deep=False)", "expand(power_base=False)", "expand(force=True)",
    "conjugate()", "as_numer_denom()", "as_real_imag()", "has(x)", "has(x, y)", "has(pi)",
    "nope()", "conjugate(1)", "n(1, 2, 3, 4, 5, 6, 7, 8)", "n(foo=1)",
]
OBJECTS = [
    "x", "p", "n", "x + 1", "2*x*y", "(x + y)**2", "x**2", "(2*p)**x", "f(x)", "Integer(2)",
    "Integer(0)", "Rational(-7, 3)", "Float(0.5)", "Float('1.25', 5)", "oo", "-oo", "zoo", "nan",
    "pi", "I", "2 + 3*I", "sqrt(2)", "exp(x*(y + 1))", "log(p*n)", "x/(y + 1)", "(x > y)",
    "S.true", "sqrt(2) + pi*I",
]
CODES = [
    # numbers
    "(3).real", "(3).imag", "(3).numerator", "(3).denominator", "(2.5).real", "(2.5).imag",
    "(1+2j).real", "(1+2j).imag", "True.real", "(1+2j)/2", "(1+2j)/(3-4j)", "1/2j", "(1+2j)/0",
    "2.5/(1+1j)", "(1+2j)/0j",
    # sets and dicts
    "{1}", "{1, 1, x}", "{x, y, x}", "{1, True, 1.0}", "{[1]}", "{(1, 2), (1, 2)} == {(1, 2)}", "{([],)}",
    "{x: 1, y: 2}", "{1: 2, 1: 3}", "{1: 2, True: 3}", "{[1]: 2}", "{}", "{1: 2}[1]", "{1: 2}[x]",
    "{x: y}[x]", "{1: 2}[[1]]", "1 in {1, 2}", "x in {1, 2}", "[1] in {1}", "x in {x}",
    "{1, 2} == {2, 1}", "{1, 2} == {1}", "{1} == 1", "{1, 2} == [1, 2]", "not {1}", "not {}",
    "{1: 2, **x}", "{*x}", "3.2*10**{4}", "Float('3.2')*Integer(10)**{Integer(4)}",
    "Integer(10)**{-Integer(3)}", "2**{1}", "{1}**2", "2 + {1}", "{1} * 2", "[1] + {1}", "-{1}",
    "{1}[0]", "abs({1})", "{1}(2)", "sin({1: 2})", "{x}.foo",
    # strings and classes
    "'abc' % ()", "'abc' % x", "'abc' % (1,)", "'abc' % [1]", "'abc' % {}", "'abc' % 'd'",
    "'abc' % None", "'abc' % S", "Symbol | 2", "Symbol | 'x'", "2 | Symbol", "x in Symbol",
    "Symbol[0]", "Add[x]", "f | 2", "S.Nope", "S.nope",
    "Lambda(x, 'x')", "Lambda((x,), 'x')", "Lambda(y, 'y + 1')",
    "f(None)", "f(x, None)", "f([x])", "f(None, foo=1)", "f([x], y)",
    "Function()", "Function('g', 2)", "Function('g', None)", "Function(2, 2)",
    "Function('g', [x])", "Function('g', (), 'x')", "Function('g', 2, 'x')", "Function('g', 2, 0)",
    "Function('g', 2, {})", "Function(2, foo=3)", "Symbol(2, foo=3)", "Symbol(x, real=True)",
    "Number([1])", "Rational([1], 2)", "Rational(f)", "Rational(Symbol)", "Rational(2, S)",
    "Integer('1_000')", "Integer('1__0')", "Integer('_1')", "Integer(' - 5')", "Integer('- 5')",
    "Integer('+7')", "Integer('0x1F')", "Integer('')", "Integer('-')",
    # subs with pairs, attributes of Python numbers, complex powers
    "(x + y).subs({x: y, y: x})", "(x*y).subs({'x': 2, y: '1 + 1'})", "(x + y).subs([(x, y), (y, 3)])",
    "(x + y).subs(((y, 3), [x, y]))", "x.subs([])", "x.subs({})", "x.subs([(x,)])", "x.subs([(x, 1, 2)])",
    "(x**2 + x).subs({x: 0, x**2: y})", "(x + y).subs({x: oo, y: 1})", "x.subs(x + y, 2)", "x.subs(2)",
    "x.subs({x: [1]})", "(2).subs(x, 1)", "(2.5).expand()", "(1j).foo", "True.nope", "(2).is_positive",
    "(-7)**0.5", "(-2.5)**0.75", "(-8)**(1/3)", "(-2.0)**-1.5", "(-1e300)**1.5", "x + (-4)**0.5",
    # factorint
    "factorint(12)", "factorint(1)", "factorint(0)", "factorint(-12)", "factorint(Integer(360))",
    "factorint(12, visual=True)", "factorint(-12, visual=True)", "factorint(1, visual=True)",
    "factorint(-1, visual=True)", "factorint(97, visual=True)", "factorint(12, multiple=True)",
    "factorint(-12, multiple=True)", "factorint(2.5)", "factorint(x)", "factorint('12')",
    "factorint(True)", "factorint(None)", "factorint()", "factorint(12, foo=1)",
    "factorint(1407633717262338957430697921446883, limit=10000)", "factorint(3*101**7, limit=5)",
    "factorint(2**64 + 1)", "factorint(600851475143)[71]", "factorint(12, None, True)",
    # sympify with options
    "sympify('x^2')", "sympify('x^2', convert_xor=False)", "sympify('2^3', convert_xor=False)",
    "sympify('2^3', convert_xor=0)", "sympify('0.1', rational=True)", "sympify('1.5*x', rational=True)",
    "sympify('0.1 + x^2', rational=True, convert_xor=False)", "sympify('2*3', evaluate=False)",
    "sympify('0.5*2', rational=True, evaluate=False)", "sympify(['x^2', 0.5], rational=True)",
    "sympify(['0.5', ['0.25', x]], rational=True)", "sympify(['1 + 1', 2], evaluate=False)",
    "sympify([None, 'x'])", "sympify('x', None)", "sympify('x + z', {'x': y, 'z': 3})",
    "sympify('x + z', {'x': p})", "sympify('f(2)', {'f': f})", "sympify('x', {})", "sympify('x', 2)",
    "sympify([1, x], 'abc')", "sympify(['1', ['x**{1}']])", "[f(['x**{1}'])]", "sympify(['x'], 'abc')", "sympify(2, 'abc')", "sympify('x', strict=True)",
    "sympify([1], strict=True)", "sympify(None)", "sympify(None, strict=True)", "sympify('1, 2')",
    "sympify('(1, x)')", "sympify('[1, x]')", "sympify('None')", "sympify('1 < 2')", "S('x^2')",
    "S('x^2', convert_xor=False)", "S(['1', '2'])", "S('1, x')", "S('S(3).n(n=3)')",
    "sympify('x', evaluate=x > y)", "sympify('x +')", "sympify('x', rational=x > y)",
]

FLOATS = ["'1.25'", "'123'", "'1e30'", "'12.e3'", "'0.00'", "'.5'", "'-.5'", "'1_0.5'", "'1 0.5'", "''",
          "'abc'", "'oo'", "'inf'", "'-inf'", "'nan'", "1", "-7", "10**20", "True", "0.1", "0.0", "-2.5",
          "x", "x + 1", "oo", "nan", "pi", "E", "I", "sqrt(2)", "Rational(1, 3)", "Integer(3)",
          "Float(1.1)", "Float('1.1', 30)", "zoo", "None", "[1]", "(1, 2)", "(3, -1)", "()", "(1,)",
          "1j", "f", "Symbol", "S", "b"]
PRECISIONS = ["5", "15", "30", "1", "0", "-3", "''", "'5'", "'x'", "' 7 '", "2.7", "x", "Rational(7, 2)",
              "Integer(20)", "True", "None", "1j", "b", "[2]", "oo"]

TEXTS = [
    "x**2/2 + 3*x - 1", "sqrt(x)/(x + 1)", "-3*x*y/4", "exp(-x)*log(x)", "(x - 2)*(x - 3)",
    "x - (y - 1)", "2^10", "-x^2", "x^-y", "2^3^2", "1/(2*(x - 1))", "(1/x)/(1 + 1/x)", "6/8",
    "(2*x)**2 + 4*x + 1", "16**(1/3)", "sqrt(1/2)", "Eq(y, 0.5*x + 2)", "Eq(y - 1, 2*(x - 3))",
    "x > 3", "3 < x", "Ne(x, 0)", "And(x > -1, x < 3)", "Or(x < 1, y > 2)", "Not(x > 1)", "~x",
    "x & y | z", "1,200", "-1,234.5", "0.1", "0.1*x + 1.50", "3.2e-4", "3.2*10^4", "1e30", "1e-30",
    ".5", "5.", "1_000", "0x1F", "--5", "nan", "inf", "oo - oo", "1/0", "0/0", "1.0/0", "x/0",
    "100 % 7", "x % 3", "7 // 2", "x // 2", "Abs(-5 + 12*I)", "(1 + I)*(2 - 3*I)", "I**3", "E**x",
    "exp(2*log(x))", "log(8, 2)", "log(x, 10)", "log(0.5)", "x!", "x!!", "0.[3]", "0.1[6]",
    "lambda x: x**2", "f(x, y)", "f(g(x))", "Symbol('x', positive=True)", "x_1 + alpha", "Delta_x",
    "400*(3/4)**t", "x*sqrt(3)", "3 + x**2 + x", "sin(x)**2 + cos(x)**2", "1.0*x", "x**1.0", "x**0.5",
    "-(x + 1)/2", "2/(1 + sqrt(3))", "(x + 1)*(x + 1)", "x*(y + 1)*x", "a*b*c/d", "-a/-b", "a/b/c",
    "(-1)**x", "(-8)**(1/3)", "2**(1/2)*2**(1/3)", "x**(1/3)*x**(2/3)", "(x**2)**(1/2)", "(x*y)**(1/2)",
    "10^{-3}", "{1, x}", "{x: 1}", "[1, x^2]", "", "   ", "45%", "3.2e", "1 1/2", "4 2", "2 x 3",
    "x y", "1.2.3", "x +", "(x", "3.2×10^4", "−0.5",
]
OPTIONS = [{}, {"evaluate": False}, {"rational": True}, {"convert_xor": False}]


def run(op, args, params, fn):
    vec = {"op": op, "args": args, "params": params}
    fresh_state()
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            vec["out"] = result(fn())
    except Unencodable:
        return None
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
    return vec


def result(r):
    """A result, with a set as the sorted encodings of its items."""
    if isinstance(r, (set, frozenset)):
        return {"str": "set " + "; ".join(sorted(str(encodable(x)) for x in r))}
    if isinstance(r, dict):
        return {"dict": [[encodable(k), encodable(v)] for k, v in r.items()]}
    if isinstance(r, complex):
        return {"str": f"complex {r.real!r} {r.imag!r}"}
    return encodable(r)


def printed(r):
    """srepr, sstr and latex of what a text reads as. (A set prints in an
    order rsympy cannot know, unless it has one item.)"""
    if isinstance(r, set) and len(r) > 1:
        raise Unencodable
    return {"list": [{"str": f(r)} for f in (sp.srepr, sp.sstr, sp.latex)]}


def powers():
    """Products of powers, which _denest_pow takes apart."""
    x, y, z = sp.symbols("x y z")
    a, b = sp.symbols("a b", positive=True)
    i, r = sp.Symbol("i", integer=True), sp.Symbol("r", real=True)
    rng = random.Random(7)
    exps = [i, 2*i, 6*i, x, 2*x, 3*x/2, r, sp.Rational(2, 3)*r, i*r, 2*x*y, sp.S(2), sp.Rational(3, 2)]
    bases = [a, b, x, a + 1, x + 1, sp.S(2), sp.S(6)]
    outer = [sp.S.Half, sp.Rational(1, 3), x, i, sp.S(2), 1/x]
    out = []
    for b1, b2 in itertools.combinations(bases, 2):
        for _ in range(12):
            e1, e2 = rng.choice(exps), rng.choice(exps)
            e = sp.Mul(sp.Pow(b1, e1), sp.Pow(b2, e2))
            if rng.random() < 0.3:
                e *= rng.choice([sp.Pow(a + b, rng.choice(exps)), sp.exp(rng.choice(exps)), sp.S(3)])
            out.append(sp.Pow(e, rng.choice(outer)))
    logs = [sp.log(a), sp.log(b), sp.log(x), sp.log(a) + sp.log(b), sp.log(x) + sp.log(y)]
    for l in logs:
        for c in [x, 2*x, i, r, sp.S(3), x + 1, sp.I, z*sp.log(b)]:
            out.append(sp.exp(c*l, evaluate=False))
            out.append(sp.Pow(sp.exp(c*l), sp.S.Half))
    out += [sp.sqrt(x**(2*i)*y**(6*i)), (a**(2*i)*b**(6*i))**sp.S.Half, ((a**x*b**x)**2*x)**z,
            sp.exp(x*sp.log(a) + y)]
    return list(dict.fromkeys(out))


def logs():
    x, y, z = sp.symbols("x y z")
    a, b = sp.symbols("a b", positive=True)
    r = sp.Symbol("r", real=True)
    log = sp.log
    return [
        log(x) + log(y), 2*log(x) - log(y), log(a) + log(b), log(a) - log(b), r*log(a) + log(b) - log(x),
        x*log(a) + x*log(b), log(a)*log(b), 2*log(a)*log(b), -log(a) - log(b), z*log(x)*log(y) + log(a),
        (2 + 3*sp.I)*log(x), (2*log(x) + 3*sp.I*log(x)), log(x*y), log(a*b), log(x**2/y), log(a**2/b),
        log(a**r), log(a**x), log(x**r), log(6), log(12*a), log(sp.Rational(3, 4)), log(a*x), log((x*y)**2),
        log(a)/2 + log(b)/2, r*log(a) - r*log(b), log(log(a*b)), 3*log(2) + log(5), log(a*(x + 1)),
        log(a) + 1, x*log(a), log(x), x + y, sp.S(3), log(a)*(log(b) + log(x)), sp.sin(log(a) + log(b)),
    ]


def main():
    vectors = []

    def add(v):
        if v is not None:
            vectors.append(v)

    codes = [f"({o}).{a}" for o in OBJECTS for a in ATTRIBUTES + METHODS] + CODES
    codes += [f"Float({n})" for n in FLOATS]
    codes += [f"Float({n}, {p})" for n in FLOATS for p in PRECISIONS]
    # (mpmath does not terminate for precisions below 1)
    codes += [f"Float({n}, precision={p})" for n in FLOATS for p in PRECISIONS if p not in ("0", "-3")]
    codes += [f"Float({n}, {p}, {q})" for n in FLOATS[::5] for p in PRECISIONS[::4] for q in ("3", "''", "None")]
    for c in dict.fromkeys(codes):
        add(run("eval", [value(c)], {}, lambda c=c: parse_expr(c, dict(LOCALS), transformations=())))
    for t in TEXTS:
        for o in OPTIONS:
            add(run("text", [value(t)], o, lambda t=t, o=o: printed(sp.sympify(t, **o))))
    for e in powers():
        add(run("powdenest", [{"expr": enc(e)}], {}, lambda e=e: sp.powdenest(e)))
    for e in logs():
        for force in (False, True):
            p = {"force": force}
            add(run("logcombine", [{"expr": enc(e)}], p, lambda e=e, p=p: sp.logcombine(e, **p)))
            add(run("expand_log", [{"expr": enc(e)}], p, lambda e=e, p=p: sp.expand_log(e, **p)))
    write("evaluator", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
