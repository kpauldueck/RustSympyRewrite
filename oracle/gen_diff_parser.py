"""Differential vectors for rsympy-core's parser (`sympy.parsing.sympy_parser`).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_parser.py

Writes oracle/diff/core_parser.json, replayed by
crates/rsympy-core/tests/diff_parser.rs. Four kinds of vector:

- `tokens`: `generate_tokens(StringIO(s).readline)` as `(type, string)`
  pairs, or the exception it raises;
- `stringify`: `stringify_expr(s, local_dict, global_dict, transformations)`
  (the code `parse_expr` evaluates);
- `evaluate_false`: `ast.dump(evaluateFalse(code))`;
- `parse_expr`: the result of `parse_expr` with `evaluate` True and False.

The inputs are those of SymPy's parser tests, plus generated odd strings
that reach the tokenizer's and the transformations' corner cases. Params
name the transformations by their SymPy function names; `local` and
`global` dicts map names to {"expr": enc}, {"function": name} (an
undefined function), {"entry": name} (the default namespace's object),
{"null": true} (`''`, a neutral definition) or a plain value tag.
"""

import ast
import builtins
import io
import itertools
import random
import types
import warnings
from tokenize import generate_tokens

import sympy as sp
from sympy import Function, Symbol
from sympy.core.function import UndefinedFunction
from sympy.parsing import sympy_parser as P

import gen_core_tables
from exprenc import enc, fresh_state, value, write

MODELLED = {cls for _, cls in gen_core_tables.CLASSES}

NAMES = {
    "lambda_notation": P.lambda_notation,
    "auto_symbol": P.auto_symbol,
    "repeated_decimals": P.repeated_decimals,
    "auto_number": P.auto_number,
    "factorial_notation": P.factorial_notation,
    "implicit_multiplication_application": P.implicit_multiplication_application,
    "convert_xor": P.convert_xor,
    "implicit_application": P.implicit_application,
    "implicit_multiplication": P.implicit_multiplication,
    "convert_equals_signs": P.convert_equals_signs,
    "function_exponentiation": P.function_exponentiation,
    "rationalize": P.rationalize,
    "split_symbols": P.split_symbols,
}


def can_split(symbol):
    if symbol not in ('unsplittable', 'names'):
        return P._token_splittable(symbol)
    return False


CUSTOM = P.split_symbols_custom(can_split)
NAMES["split_symbols_custom"] = CUSTOM

STD = ["lambda_notation", "auto_symbol", "repeated_decimals", "auto_number",
       "factorial_notation"]
ALL = ["lambda_notation", "auto_symbol", "repeated_decimals", "auto_number",
       "factorial_notation", "implicit_multiplication_application",
       "convert_xor", "implicit_application", "implicit_multiplication",
       "convert_equals_signs", "function_exponentiation", "rationalize"]

# The transformation sets the tests and sympify use.
MAIN_SETS = [
    STD,
    STD + ["convert_xor"],
    STD + ["rationalize", "convert_xor"],
    STD + ["implicit_multiplication_application"],
    STD + ["convert_xor", "implicit_multiplication_application"],
    STD + ["convert_xor", "split_symbols", "implicit_multiplication"],
    STD + ["convert_xor", "implicit_application"],
    STD + ["convert_xor", "function_exponentiation"],
    STD + ["split_symbols"],
    STD + ["split_symbols_custom", "implicit_multiplication"],
    STD + ["convert_equals_signs"],
    ALL,
    ALL[:6],
    [],
]
# Each transformation alone, and some odd orders.
EXTRA_SETS = [[t] for t in NAMES] + [
    list(reversed(STD)),
    ["auto_number", "repeated_decimals"],
    ["auto_symbol", "auto_symbol"],
    ["auto_symbol", "implicit_multiplication", "implicit_application"],
    ["implicit_application", "implicit_multiplication"],
    ["auto_symbol", "split_symbols", "implicit_multiplication_application"],
    ["auto_number", "rationalize"],
    ["convert_equals_signs", "auto_symbol"],
]


def default_globals():
    """`parse_expr`'s default global_dict, built as it builds it."""
    g = {}
    exec("from sympy import *", g)
    for name, obj in vars(builtins).items():
        if isinstance(obj, types.BuiltinFunctionType):
            g[name] = obj
    g["max"] = sp.Max
    g["min"] = sp.Min
    return g


DEFAULT_GLOBALS = default_globals()


def spec(v):
    """A local/global dict value, as the Rust side decodes it."""
    if isinstance(v, Ref):
        return {"entry": v.name}
    if isinstance(v, UndefinedFunction):
        assert not v._kwargs, v
        return {"function": v.__name__}
    if v == "" and isinstance(v, str):
        return {"null": True}
    return value(v)


class Ref:
    """The default namespace's object called `name`."""

    def __init__(self, name):
        self.name = name

    def obj(self):
        return DEFAULT_GLOBALS[self.name]


def build(d):
    if d is None:
        return None
    return {k: (v.obj() if isinstance(v, Ref) else v) for k, v in d.items()}


# Short codes for the transformations in params: the `_transformation`
# index (10 and 11 as 'a' and 'b'), and 's'/'c' for split_symbols and the
# custom splitter.
CODES = {name: "0123456789ab"[i] for i, name in enumerate(ALL)}
CODES.update(split_symbols="s", split_symbols_custom="c")


def params_for(t, local, glob):
    p = {"t": "".join(CODES[n] for n in t)}
    if local is not None:
        p["local"] = [[k, spec(v)] for k, v in local.items()]
    if glob is not None:
        p["global"] = [[k, spec(v)] for k, v in glob.items()]
    return p


def run(op, args, params, fn):
    vec = {"op": op, "args": [value(a) for a in args], "params": params}
    fresh_state()
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            out = fn()
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
        return vec
    try:
        vec["out"] = encodable(out)
    except Unencodable:
        return None
    return vec


class Unencodable(Exception):
    pass


def encodable(out):
    """value(out), when the Rust side can decode it."""
    if isinstance(out, sp.Basic) and not isinstance(out, type):
        if not all(type(a) in MODELLED for a in sp.preorder_traversal(out)):
            raise Unencodable
        try:
            return value(out)
        except Exception:  # noqa: BLE001
            raise Unencodable from None
    if isinstance(out, (bool, int, float, str, type(None))):
        return value(out)
    if isinstance(out, (tuple, list)):
        tag = "tuple" if isinstance(out, tuple) else "list"
        return {tag: [encodable(x) for x in out]}
    raise Unencodable


def tokens(s):
    """The token stream as one str: `type string` per token, joined by
    NUL (which no token contains)."""
    return "\0".join(f"{t.type} {t.string}"
                     for t in generate_tokens(io.StringIO(s).readline))


# ---------------------------------------------------------------------------
# inputs

# SymPy's tests (test_sympy_parser.py, test_implicit_multiplication_application.py).
TEST_INPUTS = [
    '2*x', '3.00', '22/7', '2+3j', 'exp(x)', 'x!', 'x!!', '(x + 1)! - 1',
    '3.[3]', '.0[3]', '3.2[3]', '1.3[12]', '1 + 3.[3]', '1 + .0[3]',
    '1 + 3.2[3]', '.[0011]', '0.1[00102] + 1', '1.[0191]', '10!', '-(2)',
    '[-1, -2, 3]', 'Symbol("x").free_symbols', "S('S(3).n(n=3)')",
    'factorint(12, visual=True)', 'Limit(sin(x), x, 0, dir="-")', 'Q.even(x)',
    '0.123', 'x!!!', 'x!!!!', '(!)', '1[1]', '.1e1[1]', '0x1[1]', '1.1j[1]',
    '1.1[1 + 1]', '0.1[[1]]', '0x1.1[1]', '0.1[', '0.1[1', '0.1[]', '.[1]',
    '1 + .[1]', 'my_function(2)', 'yx', 'foo(x)', 'Q & S', '(()', '"""',
    '2*(x+1)', '4*-3', '-4*3', '-2*x*y', '(-4)*3', '(-2)*x*y', 'x*-4*x',
    'x*(-4)*x', 'Abs(0)', 'im(0)', 're(0)', 'sign(0)', 'arg(0)',
    'conjugate(0)', 'acos(0)', 'acot(0)', 'acsc(0)', 'asec(0)', 'asin(0)',
    'atan(0)', 'acosh(0)', 'acoth(0)', 'acsch(0)', 'asech(0)', 'asinh(0)',
    'atanh(0)', 'cos(0)', 'cot(0)', 'csc(0)', 'sec(0)', 'sin(0)', 'tan(0)',
    'cosh(0)', 'coth(0)', 'csch(0)', 'sech(0)', 'sinh(0)', 'tanh(0)',
    'exp(0)', 'log(0)', 'sqrt(0)', 'ln(0)', 'cbrt(0)', '-10/5', '(-10)/5',
    '-10/-5', '(-10)/(-5)', 'xy', 'ay(x+1)', 'af(x+1)', 'sin^2(x)',
    'sin^y(x)', 'exp^y(x)', 'E^y(x)', 'a^y(x)', '(1,2),(3,4]', '1*2=x',
    'y = x', '(2*y = x) = False', 'f(x)', '1 < 2', '1 <= 2', '1 > 2',
    '1 >= 2', '1 != 2', '1 == 2', '1 < 2 < 3', '1 <= 2 <= 3',
    '1 < 2 <= 3 < 4', '1 in 2', '1 is 2', '1 not in 2', '1 is not 2',
    '2**n * 3**n', '2**n3**n', 'n12n34', 'α', '123_456', '1.2[3_4]',
    '1.2[34]', '1.2[012_012]', '1.2[012012]', '.[3_4]', '.[34]', '.1[3_4]',
    '.1[34]', '123_123.123_123[3_4]', '123123.123123[34]', 'E**x(1+x)',
    '0.3x^2', 'sin 3x', 'abs(x)', 'Abs(x)', 'max(x, y)', 'Max(x, y)',
    'min(x, y)', 'Min(x, y)', 'pow(x, y)', 'Pow(x, y)', 'pow(38, -1, 97)',
    'x', 'some_parameter is None',
    '5x', 'abc', '3sin(x)', '(x+1)(x+2)', '(5 x**2)sin(x)', '2 sin(x) cos(x)',
    'pi x', 'x pi', 'E x', 'EulerGamma y', 'E pi', 'pi (x + 2)', '(x + 2) pi',
    'pi sin(x)', '5*x', 'a*b*c', '3*sin(x)', '(x+1)*(x+2)', '(5*x**2)*sin(x)',
    '2*sin(x)*cos(x)', 'pi*x', 'x*pi', 'E*x', 'EulerGamma*y', 'E*pi',
    'pi*(x+2)', '(x+2)*pi', 'pi*sin(x)', 'sin x', 'cos 2*x', 'sin cos x',
    'sin**2(x)', 'factorial', 'tan y**3', '(cot)', 'sin cos tan x', 'sin(x)',
    'tan(y**3)', 'cos(2*x)', 'cot', 'sin(cos(tan(x)))', 'x y', 'x sin x',
    '2x', 'sin(x)**2', 'exp^y(z)', 'exp(z)^y', 'sin**2(E^(x))',
    'sin(E^(x))**2', 'x**2', 'alpha', 'beta', 'gamma', 'delta', 'epsilon',
    'zeta', 'eta', 'theta', 'iota', 'kappa', 'mu', 'nu', 'xi', 'omicron',
    'pi', 'rho', 'sigma', 'tau', 'upsilon', 'phi', 'chi', 'psi', 'omega',
    'xe', 'Iy', 'ee', 'E*x', 'I*y', 'E*E', 'unsplittable', 'names', 'x*y',
    '2*x', 'sin(x)', '2sin x', '2*sin(x)', 'x y z', 'x*y*z', 'sin(2 * 3x)',
    'sin(2 * 3 * x)', 'sin(x) (1 + cos(x))', 'sin(x) * (1 + cos(x))',
    '(x + 2) sin(x)', '(x + 2) * sin(x)', '(x + 2) sin x', 'sin(sin x)',
    'sin(sin(x))', 'sin x!', 'sin(factorial(x))', 'sin x!!',
    'sin(factorial2(x))', 'x * sin(x)', 'xy sin x', 'x * y * sin(x)',
    '(x+2)(x+3)', '(x + 2) * (x+3)', 'x**2 + 2xy + y**2',
    'x**2 + 2 * x * y + y**2', 'None', 'ln sin x', 'ln(sin(x))', 'sin x**2',
    'sin(x**2)', 'Symbol("alpha")', 'x_2', 'Symbol("x_2")', 'sin^2 x**2',
    'sin(x**2)**2', 'sin**3(x)', 'sin(x)**3', '(factorial)', 'tan 3x',
    'tan(3*x)', 'sin^2(3*E^(x))', 'sin(3*E**(x))**2', 'sin**2(E^(3x))',
    'sin(E**(3*x))**2', 'sin^2 (3x*E^(x))', 'sin(3*x*E^x)**2', 'pi sin x',
    'pi*sin(x)', 'x.is_polynomial(x)', '(exp(x) / (1 + exp(2x))).subs(exp(x), u)',
]

# Strings for the tokenizer's corner cases.
TOKEN_INPUTS = [
    "", " ", "  x", "\tx", "x ", "x\n", "x\n\n", "\n", "\n\n", "\r", "\r\n",
    "x\r\ny", "x\ry", "x\r", "1e5", "0x1F", "1_000", ".5", "5.", "1j", "1J",
    "'a'", "'abc", '"""', '"""abc"""', "'''a\nb'''", "x!", "2x", "x^2", "a b",
    "a\\\nb", "a\\", "a\\ b", "\\", "\\\n", "\\\nx", "\\\n  x", "x\n  y",
    "x\ny", "$", "?", "`", "€", "α", "αβ", "xα", "x\u00a0y", "x\u2028y",
    "x\u3000y", "x\x00", "\x00", "1_", "1__0", "0x", "0x_1", "1e", "1e+",
    "1e+5", "1E-5", "0777", "09", "00", "0_0", "0b12", "0o8", "0b", "0o", "0O7",
    "0B1", "(", ")", "[", "]", "{", "}", "(]", "[)", "{)", "(((", ")))",
    "x\n y\nz", "x\n\ty\n        z", "x\n  y\n z", "x\n    y\n  z",
    "if x:\n  y\n z", "  x\ny", "\tx\n        y", "x\n\t\ty\n  \tz",
    "f'a{b}c'", "f'a", "f'{x!r:>{w}}'", "f'{'", "f'}'", "f'{{}}'",
    "f'{x}' f'{y}'", "f\"{x=}\"", "f'{x:{y}}'", "rf'{x}\\n'", "F'x'",
    "fr'a{b}'", "f'''{x}\n{y}'''", "f'{x!s}'", "f'{lambda x: x}'",
    "f'{1:{2:{3}}}'", "f'{x!}'", "f'{'a'}'", "f'{\"a\"}'", "f'\\{x}'",
    "f'{x}}'", "f'{{{x}}}'", "f'\\N{DASH}'", "x # c", "#c", "# c\nx",
    "x # c\n", "x\\ y", "a\r\nb", "\x0cx", "x\x0cy", "1.2.3", "1..2", "...",
    "..", "....", "!=", "<>", "->", ":=", "x y", "1if x else 2", "1or 2",
    "1and 2", "1in x", "1is x", "1not in x", "1else", "1for", "1abc",
    "0x1g", "1.e5", "1.5j", "1e5j", "1_5.2_5e1_0j", "rb'x'", "Rb'x'", "bR'x'",
    "u'x'", "ur'x'", "br'x'", "b'\\x00'", "'\\''", "'a\\\nb'", "x\x1fy",
    "x\x7fy", "x\x01y", "\x01", "x\x0by", "x\x1by", "**=", "//=", ">>=",
    "<<=", "@=", "@", "->x", "~x", "x:=1", "a.b.c", "a..b", "a...b",
    "1 if 2 else 3", "lambda: 0", "lambda x: x", "lambda *x: x", "x = 1",
    "x += 1", "x; y", "x;", ";", "x\n;", "del x", "import os", "pass",
    "\"abc\\\"\"", "'x' 'y'", "'x''y'", "(x\n+y)", "[x,\n y]", "{\n}",
    "(\n", "x\\\n", "x \\\n y", "  ", "\t", "\t\t x", " \tx", "\t x",
    "x\n\t y\n        z", "x\n \t y\n\t  z", "\f", "\fx", "x\n\fy",
    "\u00e9", "e\u0301", "\u2126", "\U0001d465", "x\u200by", "\u00b2",
    "x\u00b2", "\u0661", "1\u0661", "\uff11", "\u2167", "\u00bd",
    "x\ud7ff", "'\u2028'", "\u0085", "x\u0085y", "x\u001cy",
    "x\u000by", "\u00ad", "x\u00ady", "\u0100", "\u02b0", "a\u0300b",
    "\u0300", "x" * 50, "(" * 199 + ")" * 199, "(" * 200, "(" * 201,
    "1" * 100, "x\n" + " " * 4 + "y\n" + " " * 8 + "z",
]

# Fragments combined into odd inputs.
FRAGMENTS = [
    "x", "y", "2", "2.5", ".5", "5.", "1e3", "0x1f", "3j", "(", ")", "[",
    "]", "!", "!!", "^", "**", "*", "/", "+", "-", " ", "=", "==", "<",
    "sin", "cos", "exp", "lambda", ":", ",", ".", "pi", "E", "I", "Function",
    "Symbol", "f", "ab", "xyz", "theta", "x_1", "α", "'", '"', "#", "\\",
    "\n", "\t", "$", "?", "1[2]", "0.[1]", "_", "None", "True", "if",
    "and", "not", "%", "//", "&", "|", "~", "@", "{", "}", ";", "123",
    "007", "x2", "2x",
]


def odd_inputs():
    out = []
    for a, b in itertools.product(FRAGMENTS, repeat=2):
        out.append(a + b)
    rng = random.Random(1234)
    for _ in range(1500):
        n = rng.randint(3, 7)
        out.append("".join(rng.choice(FRAGMENTS) for _ in range(n)))
    seen = set()
    uniq = []
    for s in out:
        if s not in seen:
            seen.add(s)
            uniq.append(s)
    return uniq


ODD = odd_inputs()

# Dicts the tests pass, and some more that reach the namespace branches.
x, y, w = Symbol("x"), Symbol("y"), Symbol("w", real=True)
DICT_CASES = [
    ("yx", {"x": w}, None, STD + ["split_symbols", "implicit_multiplication"]),
    ("foo(x)", {"foo": Function("bar")}, None, STD),
    ("foo(x)", {"foo": Symbol("baz")}, None, STD),
    ("Q & S", None, {"Symbol": Ref("Symbol")}, STD),
    ("af(x+1)", {"f": Function("f")}, None,
     STD + ["split_symbols", "implicit_multiplication"]),
    ("xe", {"e": sp.E}, None, STD + ["split_symbols", "implicit_multiplication"]),
    ("Iy", {"e": sp.E}, None, STD + ["split_symbols", "implicit_multiplication"]),
    ("ee", {"e": sp.E}, None, STD + ["split_symbols", "implicit_multiplication"]),
    ("E**x(1+x)", {"x": x}, None, STD + ["implicit_multiplication_application"]),
    ("x**2", {"x": x}, None, STD + ["convert_xor", "function_exponentiation"]),
    ("some_parameter is None", {"some_parameter": None}, None, STD),
    ("x", {"": 1}, None, STD),
    ("x + y", {"x": ""}, None, STD),
    ("x(y) + x", {"x": ""}, None, STD),
    ("x(y) + x", {"x": "", "y": ""}, None, STD),
    ("f x", {"f": ""}, None, STD + ["implicit_application"]),
    ("f x", {"f": Function("f")}, None, STD + ["implicit_application"]),
    ("f x", {"f": Function("f")}, None, STD + ["implicit_multiplication"]),
    ("f x", {"f": Symbol("f")}, None, STD + ["implicit_multiplication"]),
    ("f x", {"f": 0}, None, STD + ["implicit_multiplication"]),
    ("sin x", {"sin": 0}, None, STD + ["implicit_application"]),
    ("sin x", {"sin": Symbol("s")}, None, STD + ["implicit_application"]),
    ("sin x", {"sin": Ref("cos")}, None, STD + ["implicit_application"]),
    ("sin x", None, {"Symbol": Ref("Symbol")}, STD + ["implicit_application"]),
    ("sin x", None, {"Symbol": Ref("Symbol"), "sin": Ref("sin")},
     STD + ["implicit_application"]),
    ("Integer(2) + x", None, {"Symbol": Ref("Symbol"), "Integer": Ref("Integer")},
     STD),
    ("x + 1", None, {}, STD),
    ("x + 1", None, {"Symbol": Ref("Symbol")}, STD),
    ("x + 1", None, {"Symbol": Ref("Symbol"), "Integer": Ref("Integer")}, STD),
    ("x + 1", None, {"Symbol": Ref("Symbol"), "Integer": Ref("Integer")}, []),
    ("x + y", {"x": 2}, None, STD),
    ("x * y", {"x": 2, "y": 3}, None, []),
    ("x / y", {"x": 2, "y": 3}, None, []),
    ("x ** y", {"x": 2, "y": -1}, None, []),
    ("xy", {"x": x}, None, STD + ["split_symbols"]),
    ("xyz", {"y": ""}, None, STD + ["split_symbols", "implicit_multiplication"]),
    ("x1y2", {"y": ""}, None, STD + ["split_symbols", "implicit_multiplication"]),
    ("lambda x: x", {"x": ""}, None, STD),
    ("S.Half", None, None, STD),
    ("Symbol('x', positive=True)", None, None, STD),
    ("x.y", {"x": x}, None, STD),
]


def main():
    vectors = []
    seen_codes = []

    def add(v):
        if v is not None:
            vectors.append(v)

    # tokens
    for s in dict.fromkeys(TOKEN_INPUTS + TEST_INPUTS + ODD):
        add(run("tokens", [s], {}, lambda s=s: tokens(s)))

    def stringify(s, t, local=None, glob=None):
        def fn():
            ld = {} if local is None else build(local)
            gd = dict(DEFAULT_GLOBALS) if glob is None else build(glob)
            code = P.stringify_expr(s, ld, gd, tuple(NAMES[n] for n in t))
            seen_codes.append(code)
            return code
        add(run("stringify", [s], params_for(t, local, glob), fn))

    tests = list(dict.fromkeys(TEST_INPUTS))
    for t in MAIN_SETS + EXTRA_SETS:
        for s in tests:
            stringify(s, t)
    for t in MAIN_SETS[:5]:
        for s in TOKEN_INPUTS:
            stringify(s, t)
    odd = random.Random(99).sample(ODD, 1500)
    for t in [STD + ["convert_xor"], STD + ["implicit_multiplication_application"],
              ALL, []]:
        for s in odd:
            stringify(s, t)
    for s, local, glob, t in DICT_CASES:
        stringify(s, t, local, glob)

    # evaluate_false, on the code stringify_expr made and on raw strings
    codes = list(dict.fromkeys(seen_codes + TEST_INPUTS + TOKEN_INPUTS + odd))
    for code in codes:
        add(run("evaluate_false", [code], {},
                lambda code=code: ast.dump(P.evaluateFalse(code))))

    # parse_expr, end to end
    def parse(s, t, evaluate, local=None, glob=None):
        p = params_for(t, local, glob)
        p["evaluate"] = evaluate

        def fn():
            return P.parse_expr(s, local_dict=build(local),
                                transformations=tuple(NAMES[n] for n in t),
                                global_dict=build(glob), evaluate=evaluate)
        add(run("parse_expr", [s], p, fn))

    for evaluate in (True, False):
        for t in MAIN_SETS:
            for s in TEST_INPUTS:
                parse(s, t, evaluate)
        for s, local, glob, t in DICT_CASES:
            parse(s, t, evaluate, local, glob)

    write("parser", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
