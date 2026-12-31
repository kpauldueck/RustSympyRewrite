"""Vectors for `sympy.tensor.indexed` and `sympy.tensor.index_methods`, for
simple %-formatting, and for the code printers as objects.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python .venv/bin/python oracle/gen_diff_indexed.py

Writes oracle/diff/core_indexed.json. Ops:

    eval       the value of a Python expression in SymPy's namespace
    indices    get_indices(e)[0], as the sorted texts of its items
    structure  get_contraction_structure(e), as text (see `text`)
    printer    <class>(settings).doprint(e, assign_to), or ._print(e)
"""

import importlib
import itertools
import random

import sympy as sp
from sympy import Function, Idx, IndexedBase, Piecewise, Rational, exp, pi, sin, symbols
from sympy.tensor.index_methods import get_contraction_structure, get_indices

from exprenc import enc, vector, write

NAMESPACE = {}
exec("from sympy import *", NAMESPACE)

VECTORS = []


def push(op, args, f):
    try:
        VECTORS.append(vector(op, args, f))
    except AssertionError:
        pass  # not representable


def evaluate(code):
    push("eval", [code], lambda code: eval(code, dict(NAMESPACE)))


def text(o):
    """Sets, dicts, and tuples (get_contraction_structure makes them from
    sets) in the order of the texts of their items."""
    if isinstance(o, dict):
        return "{%s}" % ", ".join(sorted(f"{text(k)}: {text(v)}" for k, v in o.items()))
    if isinstance(o, (set, list, tuple)):
        items = [text(x) for x in o]
        return f"{type(o).__name__}({', '.join(items if isinstance(o, list) else sorted(items))})"
    return "None" if o is None else enc(o)


BASES = [
    "IndexedBase('A')", "IndexedBase(Symbol('A'))", "IndexedBase('A', real=True)",
    "IndexedBase('A', integer=True, positive=True)", "IndexedBase(Symbol('A', positive=True))",
    "IndexedBase('A', shape=(3, 4))", "IndexedBase('A', (Symbol('n'), 4))",
    "IndexedBase('A', 5)", "IndexedBase('A', shape=Symbol('n'))", "IndexedBase('A', [2, 3, 4])",
    "IndexedBase('A', shape=Tuple(2, Symbol('m')))", "IndexedBase('A', shape=())",
    "IndexedBase('A', None)", "IndexedBase(label='A', shape=(3,))",
]
LABELS = [
    "'i'", "Symbol('i')", "Symbol('i', integer=True)", "Symbol('i', real=True)", "3", "Integer(-2)",
    "Rational(1, 2)", "2.5", "1.0", "Symbol('i', integer=True) + 1", "pi", "Symbol('i', even=True)",
    "S.Infinity",
]
RANGES = [
    None, "None", "5", "0", "-2", "Symbol('n')", "Symbol('n', integer=True)",
    "Symbol('n', real=True)", "oo", "-oo", "Rational(3, 2)", "2.5", "pi", "(1, 4)", "[1, 4]",
    "Tuple(1, 4)", "(Symbol('a', integer=True), Symbol('b', integer=True))", "(0, oo)",
    "(-oo, oo)", "(0.5, 3)", "(0, pi)", "(1,)", "(1, 2, 3)", "()", "Symbol('n', integer=True) + 1",
    "nan", "zoo", "true", "false", "True",
]
INDICES = [
    "1", "0", "Symbol('i')", "Idx('i')", "Idx('i', 3)", "(1,)", "(Idx('i'), Idx('j'))", "1, 2",
    "[1, Symbol('k')]", "Tuple(1, 2)", "()", "1, 2, 3", "Symbol('x') + 1", "2.5", "'q'", "True",
    "Symbol('i'), Symbol('i')",
]
OTHERS = [
    "Indexed('A', 1)", "Indexed('A', Symbol('i'), Idx('j'))", "Indexed('A')", "Indexed()",
    "Indexed(Symbol('A'), 3)", "Indexed(Symbol('A') + 1, 3)", "Indexed(2, 3)",
    "Indexed(IndexedBase('A', shape=(3,)), 1, 2)", "Indexed('A', 'i', 'j')",
    "IndexedBase()", "IndexedBase('A', 1, 2, 3)", "Idx()", "IndexedBase('A') + 1",
    "IndexedBase('A')*2", "IndexedBase('A')[1]*IndexedBase('A')[1]",
    "IndexedBase('A')[1] + IndexedBase('A')[2]", "IndexedBase('A')[1]**2",
    "IndexedBase('A')[1] == IndexedBase('A')[1]", "IndexedBase('A')[1] == IndexedBase('A')[2]",
    "IndexedBase('A') == IndexedBase('A', real=True)",
    "IndexedBase('A') == IndexedBase('A', shape=(3,))",
    "IndexedBase('A', real=True)[1] == IndexedBase('A', real=True)[1]",
    "IndexedBase('A', real=True)[1] == IndexedBase('A')[1]",
    "IndexedBase('A', real=True)[1] - IndexedBase('A')[1]",
    "sqrt(IndexedBase('A', positive=True)[1]**2)", "sqrt(IndexedBase('A')[1]**2)",
    "Abs(IndexedBase('A', negative=True)[Idx('i')])", "Idx('i') == Idx('i')",
    "Idx('i') == Symbol('i', integer=True)", "Idx('i', 3) == Idx('i')", "Idx('i') + Idx('i')",
    "Idx('i') + 1 > Idx('i')", "Idx('i', 3).subs(Symbol('i', integer=True), 2)",
    "Idx('i', Symbol('n', integer=True)).subs(Symbol('n', integer=True), 4)",
    "Idx('i').subs(Symbol('i', integer=True), Symbol('j', integer=True))",
    "Idx('i').subs(Symbol('i', integer=True), Symbol('j'))",
    "IndexedBase('A')[Idx('i')].xreplace({Idx('i'): Integer(3)})",
    "IndexedBase('A')[Idx('i')].xreplace({Idx('i'): Symbol('j')})",
    "IndexedBase('A')[Idx('i')].subs(Idx('i'), 3)",
    "IndexedBase('A')[Symbol('i')].subs(Symbol('i'), 3)",
    "IndexedBase('A')[Symbol('i'), Symbol('j')].subs(Symbol('i'), Symbol('j'))",
]
ATTRIBUTES = [
    f"{e}.{a}" for e in ("IndexedBase('A', (2, 3))", "IndexedBase('A', real=True)",
                         "IndexedBase('A')[Idx('i'), Symbol('j') + 1]", "Idx('i')", "Idx('i', 5)",
                         "Idx('i', (2, oo))", "Idx(3)")
    for a in ("base", "indices", "rank", "label", "lower", "upper", "is_real", "is_integer",
              "is_positive", "is_commutative", "is_zero", "args", "is_number", "nonsense")
] + ["IndexedBase('A', (2, 3)).shape", "IndexedBase('A').shape"]
FORMATS = ["%s", "%r", "%d", "%i", "%%", "a%sb", "%s%s", "%s, %r", "x", "", "%s%%", "%", "%s and %d"]
VALUES = [
    "1", "'a'", "None", "True", "Symbol('x')", "Integer(3)", "Rational(1, 2)", "(1,)", "(1, 'b')",
    "(Symbol('x'), Symbol('y')**2)", "()", "[1, 2]", "[]", "{}", "{'a': 1}", "('a', 2)", "-7",
    "pi", "-Rational(7, 2)", "I", "oo", "2.7", "-0.5", "1e30", "IndexedBase('A')", "true",
    "(1, 2, 3)", "Symbol('x') + 1", "(Integer(2), Integer(5))",
]


def indexed_expressions():
    x, y, A = map(IndexedBase, "xyA")
    i, j, k = map(Idx, "ijk")
    z = symbols("z")
    f = Function("f")
    atoms = [x[i], y[j], x[i, i], A[i, j], A[j, i], A[k, k], y[k], x[j]*A[i, j], z, sp.Integer(2),
             i, sp.Indexed("B", i, j, j)]
    yield from atoms
    yield Piecewise((x[i], z > 0), (y[i], True))
    yield Piecewise((x[i], z > 0), (y[i], True)) + z
    yield Piecewise((x[i], z > 0), (y[i], True)) + Piecewise((x[j], z > 1), (y[j], True))
    yield sp.Integral(x[i], z)
    yield sp.Integral(z, (z, 0, 1))
    ops = [lambda a, b: a + b, lambda a, b: a*b, lambda a, b: a**b,
           lambda a, b: f(a, b), lambda a, b: exp(a)*b, lambda a, b: sin(a) + b]
    for a, b in itertools.product(atoms, repeat=2):
        for op in ops:
            yield op(a, b)
    rng = random.Random(0)
    pool = atoms[:]
    for _ in range(500):
        e = rng.choice(ops)(rng.choice(pool), rng.choice(pool))
        if len(str(e)) < 90:
            pool.append(e)
            yield e


PRINTERS = {
    "numpy": ["NumPyPrinter", "SciPyPrinter", "CuPyPrinter", "JaxPrinter"],
    "pycode": ["PythonCodePrinter", "MpmathPrinter", "CmathPrinter", "SymPyPrinter"],
    "lambdarepr": ["LambdaPrinter", "NumExprPrinter", "IntervalPrinter"],
    "octave": ["OctaveCodePrinter"], "julia": ["JuliaCodePrinter"], "rcode": ["RCodePrinter"],
    "jscode": ["JavascriptCodePrinter"], "glsl": ["GLSLPrinter"], "c": ["C99CodePrinter"],
    "rust": ["RustCodePrinter"], "maple": ["MapleCodePrinter"], "mathematica": ["MCodePrinter"],
    "tensorflow": ["TensorflowPrinter"],
}


def printers():
    x, y = symbols("x y")
    exprs = [x**2 + 1, sin(x)/y, Rational(2, 3)*pi, sp.Abs(x) + sp.Max(x, y), sp.sqrt(x),
             Piecewise((x, x > 0), (y, True)), sp.gamma(x), IndexedBase("A")[Idx("i")], x > y,
             sp.And(x > 0, y > 0), sp.Integer(1)]
    settings = [None, {}, {"fully_qualified_modules": False}, {"strict": None}, {"precision": 5},
                {"nonsense": 1}, {"user_functions": {"sin": "SIN"}}]
    for module, names in PRINTERS.items():
        cls = {n: getattr(importlib.import_module("sympy.printing." + module), n) for n in names}
        for name in names:
            def doprint(target, st, e, to, cls=cls[name]):
                return cls(st).doprint(e, to) if to else cls(st).doprint(e)

            def _print(target, st, e, cls=cls[name]):
                return cls(st)._print(e)

            target = f"{module}.{name}"
            for e in exprs:
                for st in settings[:2] if e is not exprs[1] else settings:
                    push("printer", [target, st, e, None], doprint)
                push("_print", [target, None, e], _print)
            if module not in ("numpy", "pycode", "lambdarepr", "tensorflow"):
                push("printer", [target, None, exprs[0], "r"], doprint)


def main():
    for b in BASES:
        evaluate(b)
        for i in INDICES:
            evaluate(f"{b}[{i}]")
    for label in LABELS:
        for r in RANGES:
            evaluate(f"Idx({label})" if r is None else f"Idx({label}, {r})")
    for code in OTHERS + ATTRIBUTES:
        evaluate(code)
    for f, v in itertools.product(FORMATS, VALUES):
        evaluate(f"{f!r} % {v}")
    for e in indexed_expressions():
        push("indices", [e], lambda e: text(get_indices(e)[0]))
        push("structure", [e], lambda e: text(get_contraction_structure(e)))
    printers()
    write("indexed", VECTORS, __doc__)


if __name__ == "__main__":
    main()
