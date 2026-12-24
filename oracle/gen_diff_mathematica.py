"""Differential vectors for the small parsers of sympy.parsing (mathematica, maxima, ast_parser,
sym_expr) and for what callers can give to sympy_parser.parse_expr.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_mathematica.py

Writes oracle/diff/core_mathematica.json, replayed by
crates/rsympy-core/tests/diff_mathematica.rs. Ops:

- `chain`: the nested lists that `MathematicaParser` makes of a text;
- `mma`: `parse_mathematica(s)`; `old`: `mathematica(s, translations)`;
- `list`, `form`, `forms`: a `FullForm` text as nested lists, as functions
  of the same names, and with SymPy's functions;
- `maxima`: `parse_maxima(s, None, names)`, and `assign`: the dict of globals after it;
- `ast`: `ast_parser.parse_expr(s, locals)`;
- `expr`: `parse_expr(s, locals, transformations, globals, evaluate)`. A transformation is
  the name of a function, or the source of one; the globals are names of `from sympy import *`;
- `pick`: the names of `T[index]`; an index is a list of ints and `(start, stop, step)`;
- `convert`: `SymPyExpression` with these expressions, printed in the three languages, and
  `source`: `SymPyExpression(source, mode)`.

An answer with Dummies is its text, with the Dummies numbered in order.
`python oracle/gen_diff_mathematica.py SEED FACTOR DIR` writes FACTOR times as many
vectors of another seed to DIR, for a throwaway run with RSYMPY_DIFF_DIR.
"""

import pathlib
import random
import re
import signal
import sys
import warnings

import sympy as sp
from sympy import Function, Symbol
from sympy.parsing import sympy_parser as P
from sympy.parsing.ast_parser import parse_expr as ast_parse
from sympy.parsing.mathematica import MathematicaParser, mathematica, parse_mathematica
from sympy.parsing.maxima import parse_maxima
from sympy.parsing.sym_expr import SymPyExpression

import exprenc
from exprenc import enc, value, write

warnings.simplefilter("ignore")
STRESS = len(sys.argv) > 1
SEED = int(sys.argv[1]) if STRESS else 0
FACTOR = float(sys.argv[2]) if STRESS else 1
VECTORS, SEEN = [], set()
R = random.Random(SEED)


class Slow(BaseException):
    pass


class Unwritable(Exception):
    """An answer no vector can hold"""


def alarm(*_):
    raise Slow


signal.signal(signal.SIGALRM, alarm)


def answer(v):
    if isinstance(v, (list, tuple)):
        out = [answer(x) for x in v]
        return {"tuple" if type(v) is tuple else "list": out}
    if type(v) is dict:
        return {"dict": [[answer(k), answer(x)] for k, x in v.items()]}
    if isinstance(v, sp.Basic) and not isinstance(v, type) and v.atoms(sp.Dummy):
        seen = {}
        text = re.sub(r"dummy_index=(\d+)",
                      lambda m: f"dummy_index={seen.setdefault(m[1], len(seen))}", enc(v))
        return {"str": "dummies " + text}
    if isinstance(v, (sp.Basic, int, str, float, type(None))) and not isinstance(v, type):
        return value(v)
    if isinstance(v, complex):
        return {"str": f"complex {v.real!r} {v.imag!r}"}
    if isinstance(v, set):
        return {"str": "a set"}
    if isinstance(v, sp.core.function.UndefinedFunction):
        return {"str": f"function {v.__name__}"}
    if callable(v) and hasattr(v, "__name__"):
        return {"str": f"global {v.__name__}"}
    raise Unwritable


def chain(s):
    p = MathematicaParser()
    return p._from_tokens_to_fullformlist(p._from_mathematica_to_tokens(s))


def form(s):
    p = MathematicaParser()
    return p._from_fullformlist_to_fullformsympy(p._from_fullform_to_fullformlist(s))


DEFAULT = {}
exec("from sympy import *", DEFAULT)


def transformation(t):
    if t.startswith(("lambda ", "lambda:", "(")):
        return eval(t)  # noqa: S307
    if t.startswith("split:"):
        words = tuple(t[6:].split())
        return P.split_symbols_custom(lambda s: s not in words and P._token_splittable(s))
    return getattr(P, t)


def parse(s, local, transformations, names, evaluate):
    ts = tuple(map(transformation, transformations))
    if names is not None:
        names = {n: DEFAULT[n] for n in names}
    # parse_expr writes to the dict it is given
    return P.parse_expr(s, None if local is None else dict(local), ts, names, evaluate)


def pick(index):
    index = tuple(slice(*i) if isinstance(i, tuple) else i for i in index)
    return tuple(f.__name__ for f in P.T[index if len(index) != 1 else index[0]])


def convert(*exprs):
    p = SymPyExpression()
    p.return_expr().extend(exprs)
    return p.convert_to_python(), p.convert_to_c(), p.convert_to_fortran()


def assign(s, given):
    given = dict(given)
    parse_maxima(s, given)
    return given


OPS = {
    "chain": chain, "mma": parse_mathematica,
    "old": lambda s, t: mathematica(s, t),
    "list": lambda s: MathematicaParser()._from_fullform_to_fullformlist(s),
    "form": form, "forms": lambda s: MathematicaParser()._from_fullformsympy_to_sympy(form(s)),
    "maxima": lambda s, names: parse_maxima(s, None, names), "assign": assign,
    "ast": ast_parse, "expr": parse, "pick": pick, "convert": convert,
    "source": lambda *a: SymPyExpression(*a).return_expr(),
}


def add(op, *args):
    vec = {"op": op, "args": [value(a) for a in args]}
    key = repr(vec)
    if key in SEEN:
        return
    SEEN.add(key)
    exprenc.fresh_state()
    signal.setitimer(signal.ITIMER_REAL, 2)
    try:
        out = answer(OPS[op](*args))
    except (Slow, RecursionError, Unwritable):
        return
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        out = {"error": type(exc).__name__}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    VECTORS.append(vec | {"out": out})


def times(n):
    return range(max(1, int(n * FACTOR)))


# ---------------------------------------------------------------------------
# Mathematica

TOKENS = [k for _, _, ops in MathematicaParser._mathematica_op_precedence for k in ops]
NODES = list(MathematicaParser._node_conversions)
PLAIN = ["Sin", "Cos", "Log", "Exp", "Sqrt", "Max", "Min", "f", "g", "Foo", "List", "Plus",
         "Times", "Power", "Function", "Null", "ArcTan", "Mod", "Equal", "Less", "Slot"]
# (these need simplify or are slow)
HEADS = [n for n in NODES if n not in ("Simplify", "Cancel", "Polylog", "Prime", "PrimePi")]


def atom():
    return R.choice(["x", "y", "z", "a1", "2", "3", "0", "1.5", ".5", "2.", "Pi", "I", "x", "n",
                     "#", "#2", "10", "E", "N", "\"s\"", "Infinity"])


def expr(depth):
    if depth == 0 or R.random() < 0.15:
        return atom()
    k = R.randrange(14)
    e = lambda: expr(depth - 1)  # noqa: E731
    if k < 5:
        op = R.choice(["+", "-", "*", "/", "^", "+", " ", "*", *TOKENS])
        return f"{e()}{op}{e()}"
    if k < 7:
        return f"({e()})"
    if k < 10:
        return f"{R.choice(PLAIN)}[{', '.join(e() for _ in range(R.choice([1, 1, 2, 2, 3])))}]"
    if k == 10:
        return "{" + ", ".join(e() for _ in range(R.randint(1, 3))) + "}"
    if k == 11:
        return f"{R.choice(['-', '+', '!', '-'])}{e()}"
    if k == 12:
        return f"{e()}{R.choice([chr(39), '!', '!!', '&', '_', '..', ';', '--', '__', '_.'])}"
    return f"{e()}[[{e()}]]"


def spoil(s):
    """s with something in it changed"""
    i = R.randrange(len(s) + 1)
    k = R.randrange(4)
    if k == 0:
        return s[:i] + s[i + 1:]
    if k == 1:
        return s[:i] + R.choice([*TOKENS, "[", "]", "]]", "{", "}", "(", ")", ",", "\n", " ",
                                 "(* c *)", '"', "\\", "$", "é", "\t"]) + s[i:]
    if k == 2:
        j = R.randrange(len(s) + 1)
        return s[:min(i, j)] + s[max(i, j):]
    return s[:i] + "\n" + s[i:]


CHAINS = [
    "", " ", "\n", "\n\n", ",", "a,b", "a,,b", ",a", "f[a,,b]", "f[,a]", "(a,b)", "()", "{}", "f[]", "f[[]]",
    "]", ")", "f[a", "f[a)", "(a]", "f[[a]", "f[a]]", "f[g[a]]", "f[g[h[a]]]", "f[g[[a]]]",
    "f[[g[a]]]", "f[[g[[a]]]]", "f[[g[a]]", "(f[a]])", "{f[a]]}", "f[[1]][[2]]", "f[[a[b]] ]",
    "f[[a[b]], c]", "a//b//c", "a//f", "a@@b@@c", "a@@@b", "a@@@b@@@c", "a/@b/@c", "a//@b",
    "a=b=c", "a:=b=c", "a=b:=c", "a+=b", "a->b->c", "a:>b", "a/.b->c", "a/.b/.c", "a/;b/;c",
    "a|b|c", "a||b&&c", "!a", "!a||b", "a!", "a!!", "a!b", "a'", "a''", "a'[x]", "a--", "a--b",
    "a;;b", "a;;b;;c", "a.b.c", "a.b {c} d", "a.b c", "a.b{c}", "a===b===c", "a=!=b", "a==b==c",
    "a<b<=c", "a!=b", "a>=b>c", "-a", "--a", "-3", "- 3", "-(3)", "-a^2", "-3^2", "2-3", "2 -3",
    "a-b-c", "a-b+c", "a/b/c", "a/b*c", "a*b/c", "a b c", "2 3", "2x", "x2", "a(b)", "(a)(b)",
    "(a)b", "{a}{b}", "f[a]b", "f[a]{b}", "a^b^c", "a^-b", "a^-3", "a^(-1)", "+a", "+", "-", "*",
    "a+", "a*", "*a", "a b +", "x_", "x__", "x___", "x_.", "x_Integer", "x_y_z", "_", "_a", "x?f",
    "x_?f", "#", "##", "#1", "##2", "#a", "# #", "#&", "#&[x]", "#+1&", "&", "a&b", "a&[b]&",
    ";", "a;", "a;;", "a;b", "a;b;", ";a", "a;b;c;", "(a;b)", "a\nb", "a\n+b", "a+\nb", "a\n\nb",
    "a;\nb", "a\nb;c\nd", "f[a\nb]", "(a\nb)", "a\n(\nb\n)", "\"a\"", "\"a\"\"b\"", "\"a\\\"b\"",
    "\"", "a\"", "\"\\\"", "a (* b *) c", "(* a *)", "(*)", "(*)a*)", "a (* \"b\" *)", "a *) b",
    "a (* b", "(* (* a *) b *)", "f[\"[\"]", "f[\"(\"]", "(\"(\")", "{\"{\", a}", "f[a, \"[\"]",
    "é", "a é", "é + \"b\"", "f[\"b\" é]", "\"é\" b", "a$b", "$", "a%b", "a`b", "1.2.3", "1..2",
    "1.", ".1", "a.1", "a...", "a..", "1.5.x", "a.5b", "x[1]!", "{a, b}[[1]]", "{{1, 2}, {3, 4}}",
    "a[b][c]", "(a+b)[c]", "a@b", "a~b~c", "a::b", "a=.", "f'[x]+f''[x]", "a**b", "a^^b", "&&", "a&&",
    "a|", "|a", "a==", "==a", "a b!", "a!!!", "-a!", "a^b!", "a_b", "a_ b", "a_[b]", "a[b_]:=b",
    "Sin[x]^2 Tan[y]", "f[x_, 3] := x^3 /; x > 0", "Plus @@ {x, y, z}", "a?b?c", "a;b;;c",
]
MMA = [
    *(f"{n}[{a}]" for n in HEADS for a in ("x", "2", "x, y", "1, 2", "x, y, z")),
    *(f"{n}[{a}]" for n in ("Simplify", "Cancel", "Polylog") for a in ("x, 3",)),
    "Prime[5]", "PrimePi[10]", "PrimeQ[7]", "PrimeQ[8] + 1", "Null", "Null[]", "Null[1, 2]", "I", "Pi", "Pi I",
    "#&", "#1 + #2 &", "#2 &", "#3 &", "#0 &", "#n &", "#n + #m &", "#n + #1 &", "#1.5 &", "x &", "(# &)[3]",
    "(#1 - #2 &)[x, y]", "#1^#1 & [2]", "(# &)[1, 2]", "Function[x, x^2]", "Function[{x, y}, x + y]",
    "Function[{x, y}, x + y][1, 2]", "Function[1, 2, 3]", "Function[2, x]", "Slot[1, 2] &", "Slot[-1] &",
    "Function[#]", "Function[#][x]", "Function[2 # + Function[#^2][3]][y]",
    "a[b][c]", "f[x][y]", "(x + y)[z]", "2[x]", "Sin[x][y]", "a@@@b@@@c", "x + Q", "S", "N", "Q", "x + S", "O",
    "f[S]", "lambda", "x + lambda", "None", "True", "False", "x && True", "x || y", "a > b > c", "a == b == c",
    "a == b", "1 == 1", "1 < 2", "x < y && y < z", "{1, 2} + 1", "{x, y}", "{x, {y, z}}[[1]]",
    "Flatten[{1, 2}]", "Flatten[{{1, x}, {2}}]", "Flatten[{1, {2, 3}}, 1]", "Max[]", "Log[2, 8]", "Log[8, 2]", "Log2[8]",
    "Log10[100]", "Log2[8, 2]", "ArcTan[1, 1]", "ArcTan[1]", "ArcTan[x, y, z]", "Identity[x]", "Identity[3]",
    "Expand[(x+1)^3]", "TrigExpand[Sin[x+y]]", "Defer[x + x]", "Re[x]", "Im[I]", "Sign[-3]",
    "Mod[7, 3]", "Rational[1, 2]", "Rational[x, y]", "Rational[4, 6] x", "1/0", "0/0", "2^-1", "2^(1/2)",
    "x^y^z", "3!", "x!", "x!!", "x'", "f'[x]", "\"abc\"", "\"a b\"", "\"1/2\"", "x + \"y\"", "f[\"x+y\"]",
    "1.5 x", ".5 + .25", "1.0", "x_ + 1", "x -> y", "f[x_] := x", "a; b", "a; ", "{}", "f[]", "",
    "é", "x + é", "é^2", "lambda x: x", "Sum[x, {x, 1, 3}]", "D[x^2, x]", "x.y", "x - y - z", "-x^2", "(-x)^2",
    "a b/c d", "a/b c", "a/(b c)", "Sqrt[4]", "Exp[I Pi]", "Abs[x]", "symbols", "sin", "sin[x]",
]


def mathematica_vectors():
    for s in CHAINS:
        add("chain", s)
        add("mma", s)
    for s in MMA:
        add("mma", s)
    for _ in times(220):
        s = expr(R.randint(1, 4))
        add("chain", s)
        add("mma", s)
        add("chain", spoil(s))
        add("mma", spoil(s))
    for _ in times(60):
        s = "".join(R.choice([*TOKENS, "a", "b", "1", "[", "]", ")", "(", "{", "}", ",", "\n", " "])
                    for _ in range(R.randint(1, 8)))
        add("chain", s)


FORMS = [
    "", "a", "a, b", "a[", "a]", "a[b]", "a[b]]", "a[b]]]", "a[b]], c", "a[b, c[d]], e", "a[b][c]", "a[[b]]",
    "[a]", "[]", "a[]", "a[,]", "a[b,]", "a [ b , c ]", "Sin[Times[x, y]]", "Plus[Times[x, y], z]",
    "Sin[Times[x, Plus[y, z], Power[w, n]]]]", "Rational[Rational[x, y], z]", "Rational[1, 2]", "Log[Power[x, y], z]",
    "Log2[x]", "Log10[Log2[x]]", "ArcTan[x, y]", "ArcTan[x]", "ArcTan[x, y, z]", "Null[x]", "List[a, b[c]]",
    "Max[a, b, Min[c, d]]", "Greater[a, b]", "Equal[a, b]", "And[a, b]", "Identity[Sin[x]]", "Sin[Sin[Sin[x]]]",
    "Function[x, y]", "Foo[Sin[x], Times[y, Exp[z]]]", "Plus[a, a]", "Power[a, a, a]", "Sign[a]",
    "Im[a]", "Re[a]", "Defer[a]", "Expand[a]", "f[Plus[a, b], Plus[b, a]]", "Flatten[a]", "PrimeQ[a]", "Mod[a, a]",
]
OLD = [
    "", "x", "Pi", "Pi ", "Pi+1", "xPi", "Pi x", "Pi*2", "2Pi+x", "- 6x", "Sin[x]^2", "2(x-1)", "3y+8", "ArcSin[2x+9(4-x)^2]/x",
    "x+y", "355/113", "2.718281828", "Sin[12]", "Exp[Log[4]]", "(x+1)(x+3)", "Cos[ArcCos[3.6]]", "Cos[x]==Sin[y]",
    "2*Sin[x+y]", "Sin[x]+Cos[y]", "Sin[Cos[x]]", "2*Sqrt[x+y]", "+Sqrt[2]", "-Sqrt[2]", "-1/Sqrt[2]",
    "-(1/Sqrt[3])", "1/(2*Sqrt[5])", "Mod[5,3]", "-Mod[5,3]", "(x+1)y", "x(y+1)", "Sin[x]Cos[y]", "Sin[x]^2Cos[y]^2",
    "Cosh[x]^2(1 + 3Tanh[y]^2)", "3 4", "3 x", "x 3", "x y", "1. x", "1. 5", "x .5", "x . 5", "2x2", "f(x)", "x  y",
    "x\ty", "Max[1, 2, 3]", "Max[x]", "Max[]", "Min[x, y]", "Log[2, 8]", "Log[2, 8, 3]", "Log2[8]", "Log10[x]", "Foo[x]",
    "foo[x]", "aSin[x]", "2Sin[x]", "Sin2[x]", "Sin[x", "Sin[x]]", "]Sin[", "(x", "{x}", "{", "Sin[x][y]", "x[1]",
    "Sin[Max[x, Cos[y], 2]]", "Max[Min[x, y], Sin[z]]", "Pochhammer[x, y]", "ArcTan[x, y]", "ExpIntegralEi[x]",
    "SinIntegral[x]", "CosIntegral[x]", "AiryAi[x]", "AiryAiPrime[x]", "AiryBi[x]", "AiryBiPrime[x]", "LogIntegral[4]",
    "PrimePi[7]", "Prime[5]", "PrimeQ[5]", "x^y^z", "Rational[1, 2]", "x!", "(", "a(b(c))", "a(\n", "(a)(b)", "5(x)", "5.(x)",
    "ArcSinh[x]+ArcCsch[y]", "2 Sin[ x ] Cos[ y ]", "é x", "x é", "Sin[é]", "x;y", "x,y", "[x]", "x+", "Sin[]",
]
TRANSLATED = [
    ("F[x]", {"F[x]": "sin(x)"}), ("F[2, 3]", {"F[x, y]": "x**y + y"}), ("F[1, 2, 3]", {"F[x, *y]": "Max(*y)+x"}),
    ("F[1]", {"F[x, *y]": "Max(*y)+x"}), ("F[]", {"F[x, *y]": "x"}), ("F[1, 2, 3]", {"F[*x]": "Max(*x)*Min(*x)"}),
    ("F[1]", {"F[x": "x"}), ("F[1]", {"F[x]": "f(x"}), ("F[1]", {"2*F[x]": "x"}), ("F[1]", {"F[x]*2": "x"}), ("F[1]", {"f[x]": "x"}),
    ("F[1]", {"F[]": "2"}), ("F[1]", {"F[x,]": "2"}), ("F[1]", {"F[,x]": "2"}), ("F[1, 2]", {"F[x, x]": "x+1"}), ("F[1]", {"{F}[x]": "x"}),
    ("F[1]", {"F[x]": "x"}), ("F[y]", {"F[x]": "(x + xx + 2*x)"}), ("F[y, 2]", {"F[a, ab]": "(ab + a)"}), ("G[1]", {"F[x]": "sin(x)"}),
    ("Sin[1]", {"Sin[x]": "cos(x)"}), ("F[G[2]]", {"F[x]": "sin(x)", "G[x]": "cos(x)"}), ("F[1]", {"F [ x ]": "2 (x) "}),
    ("F[1, 2]", {"F[x, y]": "(x y)", "F[*x]": "Max(*x)"}), ("F[1, 2, 3]", {"F[x, y]": "(x y)", "F[*x]": "Max(*x)"}),
    ("F[1, 2]", {"F[*x, y]": "(y)"}), ("F[a, b, c]", {"F[*x, y, z]": "(y)"}), ("F[1]", {"F[x]": "1+x"}), ("F[2 y]", {"F[x]": "Sin[x]+(x)"}),
    ("x", {}), ("Sin[x]", None), ("F[1]", {"F[x][y]": "(x)"}), ("F[1]", {"]F[": "(x)"}), ("F[1]", {"F[G[x]]": "(x)"}), ("x", 2), ("x", []),
]


def old_vectors():
    for s in FORMS:
        for op in ("list", "form", "forms"):
            add(op, s)
    for _ in times(40):
        s = "".join(R.choice(["a", "Sin", "Plus", "[", "]", ",", "[", "]", " "]) for _ in range(R.randint(1, 10)))
        add("list", s)
        add("forms", s)
    for s in OLD:
        add("old", s, None)
    for s, t in TRANSLATED:
        add("old", s, t)
    for _ in times(80):
        s = expr(R.randint(1, 3)).replace("{", "(").replace("}", ")")
        add("old", s, None)
        add("old", spoil(s), None)


# ---------------------------------------------------------------------------
# Maxima, ast_parser

MAXIMA = [
    "float(1/3)", "13^26", "sin(%pi/2) + cos(%pi/3)", "log(%e)", "%i^2", "%pie", "2%pi", "inf", "minf", "-inf", "infx", "xinf", "x_inf", "1/inf",
    "minus", "x-minus", "expand((x+1)^2)", "expand", "expanded", "xexpand(2)", "float(%pi)", "float(x)", "float", "trigexpand(sin(2*x))",
    "trigexpandx(2)", "sum(k, k, 1, 3)", "sum(k, k, 1, n)", "sum(k, k, 1)", "sum(x)", "product(k, k, 1, 4)", "product(k, k, 1, n)", "csc(x)", "sec(x)",
    "csc(%pi/2)", "sec(0)", "csc(0)", "cscx(2)", "ratsimp(2)", "a: 3", "a : x+1;", "a::3", " a:2", "a:", ":2", "a b:2", "a1_:2", "1:2", "a:b:c", "x;", "x;;; ;", "x $",
    ";", "", " ", "x + 1; ", "[1, 2, x]", "x = 2", "2*cos(x)^2 + sin(x)^2", "diff(x^x, x)", "diff(sin(x), x, 2)", "x!", "x!!", "a.b", "sqrt(81)", "__module__", "__doc__",
    "maxima_sum", "maxima_float(2)", "maxima_expand(2)", "x^2^3", "f(x)", "integrate", "%pi*%e*%i", "%PI", "% pi", "x%e", "{x}", "(x", "float((1+x)^2)", "expand([1, 2])",
    "é: 2", "éinf", "x²: 2", "csc(sec(x))", "float(expand((%pi+1)^2))", "expand(x, 2)", "x\n+1", "a:\nx", "lambda", "factor(12)", "x is None", "\"inf\"",
]
AST = [
    "a + b", "a + ", "1 + 2", "1 + 2.0", "Rational(1, 2)", "a", "6 * 7", "1/2", "x**2", "x^2", "True", "False", "None", "True + 1", "2j", "x + 2j", "'x'", "'x' + 'y'", "x + 'y'",
    "abs(x)", "Abs(x)", "max(1, 2)", "Max(1, 2)", "min", "pow(2, 3)", "sum([1, 2])", "print", "int(2)", "Q", "Q.even(x)", "S.Half", "S(1)/2", "E", "I**2", "pi", "oo", "zoo", "N(pi, 5)",
    "sin(x)**2", "f(x)", "Function('f')(x)", "lambda x: x", "lambda: x", "lambda: 1", "(lambda: 1)()", "lambda x, y: x + y", "lambda *a: a", "lambda x=1: x", "lambda **k: 2", "[1, x]", "(1, x)", "(1,)", "()", "[]", "{1: x}",
    "x if 1 else y", "1 if x else y", "x and y", "x or y", "not x", "1 and 2", "x < y", "x < y < z", "1 < 2", "1 < 2 < 3", "x == y", "1 == 1", "x is x", "1 in [1, 2]", "x & y", "x | y", "~x", "-x", "+x", "x // 2",
    "7 // 2", "7 % 3", "[1, 2, 3][0]", "[1, 2, 3][x]", "[1, 2, 3][1:]", "(1, 2)[-1]", "x.name", "x.foo", "x.subs(x, 1)", "Symbol('x', real=True)", "Symbol(2)", "Integer(2.5)", "Float('1.5')", "Float(2, 5)", "1_000",
    "0x1F", "1e3", "1.5e-3", "1E400", "x +", "x y", "(", ")", "", " ", " x ", "\tx", "x\n", "x\ny", "x; y", "x = 2", "x := 2", "(y := 2)", "import os", "'''", "0777", "1__0", "é", "é + 1", "x.é", "α*β", "a!", "f(x)(y)",
    "sin(x, y)", "sin()", "sin", "Add(1, 2, evaluate=False)", "Add(1, 2, evaluate=0)", "Matrix([[1, 2], [3, 4]])", "Eq(x, 1)", "x == 1.0", "...", "b'x'", "Integer", "Symbol", "Lambda(x, x + 1)(2)", "x[0]", "x(2)", "__builtins__", "len([1, 2])",
    "f'x'", "[x for x in y]", "*x", "f(*x)", "x @ y", "x << 2", "1 << 2", "1/0", "1.0/0", "0**0", "2**-1", "2**0.5", "10**20", "beta", "gamma(3)", "symbols('x y')", "expand((x + 1)**2)", "yield", "await x", "return x", "lambda",
]


def maxima_vectors():
    k, n = Symbol("k", integer=True), Symbol("n", integer=True)
    x = Symbol("x", positive=True)
    for s in MAXIMA:
        add("maxima", s, {})
        add("maxima", s, R.choice([{"k": k, "n": n}, {"x": x}, {"pi": x, "oo": n}, {"maxima_float": x}, {"csc": 2}]))
        if ":" in s:
            add("assign", s, {"y": 1})
            add("assign", s, {})
            add("assign", s, {"a": 1, "z": 2})
    words = ["inf", "minf", "x", "y", "%pi", "%e", "%i", "^", "+", "*", "(", ")", "2", " ", "sum", "expand(", "float(", ",", ":", "csc(", "sec("]
    for _ in times(80):
        add("maxima", "".join(R.choice(words) for _ in range(R.randint(2, 9))), {})
    for s in AST:
        add("ast", s, {})
        add("ast", s, R.choice([{"x": x}, {"x": 2, "a": x}, {"abs": x, "max": n}, {"Integer": x}, {"Symbol": n}, {"sin": 3}, {"x": None}, {"x": "s"}, {"y": [1, 2]}]))


# ---------------------------------------------------------------------------
# sympy_parser

NAMES = ["lambda_notation", "auto_symbol", "repeated_decimals", "auto_number", "factorial_notation",
         "implicit_multiplication_application", "convert_xor", "implicit_application", "implicit_multiplication",
         "convert_equals_signs", "function_exponentiation", "rationalize", "split_symbols", "split:xy ab", "split:"]
STANDARD = NAMES[:5]
TEXTS = [
    "x", "xy", "2x", "2*x", "x^2", "sin x", "sin(x)", "sin^2(x)", "ab c", "xy ab", "abxy(2)", "f(x)", "f x", "x = 2", "(x = 2) = y", "0.1", "0.3[4]", "x!", "x!!", "x!!!", "3.5x", "Q & S", "S", "Q",
    "lambda x: x", "lambda", "1 + 2", "1/2", "2**n3**n", "[1, x]", "(1, 2", "x)", "'x'", "x.name", "x is None", "None", "alpha", "x_1y", "a1b2", "Symbol", "__builtins__", "Integer(2)", "abs(x)", "max(1, 2)", "print(x)",
    "sqrt(2)", "exp x", "E^x", "pi x", "Ix", "x, y", "", " ", "x < y", "1 < 2", "-x", "a.b", "2.x", "$x", "x?", "xyz(3)", "Lambda(x, x)", "3 % 2", "1 if x else 2", "xy**2", "x**-y", "beta(x, y)", "N(2)",
]
LAMBDAS = ["lambda x, y: 1", "lambda t, l, g: t", "lambda t, l, g: t[1:]", "lambda t, l, g: [(1, 'x')] + t", "lambda t, l, g: [(1, 'y')]", "lambda t: t", "lambda: 1",
           "lambda t, l, g: l", "lambda t, l, g: t if 'x' in l else t[1:]", "lambda t, l, g: [(2, '7')]", "()", "(1)", "('x')", "(None)"]
GLOBALS = [["Symbol"], [], ["Symbol", "Integer"], ["Symbol", "Integer", "Function"], ["Symbol", "Integer", "Float", "sin", "pi", "S", "Q"], ["Integer"],
           ["Symbol", "Integer", "Add", "Mul", "Pow"], ["Symbol", "Function", "Integer", "factorial", "Eq", "Rational", "sin", "Lambda", "Float", "Number"]]


def expr_vectors():
    x, w = Symbol("x"), Symbol("w", real=True)
    locals_ = [None, {}, {"x": w}, {"x": 2}, {"xy": w}, {"x": ""}, {"f": ""}, {"x": None}, {"Q": w}, {"Integer": w}, {"": 1}, {"a": w, "b": x}, {"sin": w}]
    for s in TEXTS:
        for _ in range(3):
            ts = STANDARD + R.sample(NAMES[5:], R.randint(0, 3))
            add("expr", s, R.choice(locals_), ts, R.choice([None, *GLOBALS]), R.random() < 0.7)
        add("expr", s, None, STANDARD, R.choice(GLOBALS), True)
    for _ in times(150):
        ts = [R.choice(NAMES) for _ in range(R.randint(0, 6))]
        s = R.choice(TEXTS) + R.choice(["", "", " ", "+", "*", " "]) + R.choice(["", *TEXTS])
        add("expr", s, R.choice(locals_), ts, R.choice([None, *GLOBALS]), R.random() < 0.7)
    for t in LAMBDAS:
        for names in (["Symbol", "Integer"], None):
            for s in ("x", "x y", "(", "x + 1"):
                if names or "g:" not in t:
                    add("expr", s, {"x": w}, [*R.choice([STANDARD, []]), t], names, True)
                    add("expr", s, None, [t, *R.choice([STANDARD, []])], names, True)
    for _ in times(60):
        add("pick", [R.choice([R.randint(-14, 14), True, None, "x", tuple(R.choice([None, R.randint(-14, 14)]) for _ in range(2)) + (R.choice([None, None, 2, -1, 0]),)])
                     for _ in range(R.choice([1, 1, 2, 3]))])


def sym_expr_vectors():
    x, y = sp.symbols("x y")
    for e in (x + y, x / y, x**2, sp.sin(x) + sp.Rational(1, 2), sp.pi, sp.sqrt(x), sp.exp(x), sp.Max(x, y), sp.Eq(x, y),
              sp.Piecewise((x, x > 1), (y, True)), Function("f")(x), sp.gamma(x), sp.S(2), sp.S.true, sp.zoo):
        add("convert", e)
        add("convert", e, x * y)
    add("convert")
    for source in (None, "", "int a;"):
        for mode in (None, "", "c", "C", "f", "F", "py", "É", 2, 0):
            add("source", source, mode)
    add("source")
    add("source", "int a;")


for area in (mathematica_vectors, old_vectors, maxima_vectors, expr_vectors, sym_expr_vectors):
    R.seed(SEED * 100 + 7)
    area()
if STRESS:
    exprenc.DIFF = pathlib.Path(sys.argv[3])
write("mathematica", VECTORS, "Differential vectors for the small parsers of sympy.parsing and parse_expr's arguments.")
