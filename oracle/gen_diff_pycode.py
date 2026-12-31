"""Differential vectors for the printers of Python, Octave, Julia, Maple, Mathematica, SMT-LIB and LaTeX as objects and functions.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_pycode.py

Writes oracle/diff/core_pycode.json, replayed by
crates/rsympy-core/tests/diff_pyrun.rs. One op, `run`: the value of `f()` (or
the class of what it raises), for the `def f():` that the argument is the
body of. What `from sympy import *` and `builtins` have is defined, and the
names in MORE. `CALL_int_float` is `Callable[[int], float]`.
"""

import builtins
import importlib
import re
from typing import Callable

import sympy as sp

from exprenc import value, write
from gen_diff_evaluator import run

# name -> its module (tests/diff_pyrun.rs has the same table)
MORE = {
    "CodePrinter": "sympy.printing.codeprinter",
    "PythonCodePrinter": "sympy.printing.pycode", "MpmathPrinter": "sympy.printing.pycode",
    "SymPyPrinter": "sympy.printing.pycode", "CmathPrinter": "sympy.printing.pycode",
    "NumPyPrinter": "sympy.printing.numpy", "SciPyPrinter": "sympy.printing.numpy",
    "CuPyPrinter": "sympy.printing.numpy", "JaxPrinter": "sympy.printing.numpy",
    "LambdaPrinter": "sympy.printing.lambdarepr", "NumExprPrinter": "sympy.printing.lambdarepr",
    "IntervalPrinter": "sympy.printing.lambdarepr",
    "OctaveCodePrinter": "sympy.printing.octave", "JuliaCodePrinter": "sympy.printing.julia",
    "MapleCodePrinter": "sympy.printing.maple", "MCodePrinter": "sympy.printing.mathematica",
    "lambdarepr": "sympy.printing.lambdarepr", "latex": "sympy.printing.latex",
    "split_super_sub": "sympy.printing.conventions",
    "requires_partial": "sympy.printing.conventions",
}

PYTHON = ["PythonCodePrinter", "MpmathPrinter", "SymPyPrinter", "CmathPrinter", "NumPyPrinter", "SciPyPrinter",
          "CuPyPrinter", "JaxPrinter", "LambdaPrinter", "NumExprPrinter"]
OTHERS = ["OctaveCodePrinter", "JuliaCodePrinter", "MapleCodePrinter", "MCodePrinter"]
LETTERS = "x, y, z = symbols('x y z')\nn, m = symbols('n m', integer=True)\n"
IMPORTS = "[(k, sorted(v)) for k, v in dict(p.module_imports).items()]"

SCALARS = """
sin(x)*exp(-y) + pi | sqrt(x)/3 | x**Rational(-1, 2) | Piecewise((x, x > 0), (y, True)) | Piecewise((x, x > 0))
Integral(exp(-x**2), (x, 0, oo)) | Integral(x*y, (x, 0, 1), (y, -z, z)) | Integral(x, x) | Sum(x**n, (n, 0, m))
Product(x + n, (n, 1, 5)) | Max(x, y, z) | Min(x, y) | And(x > 0, y < 1) | Or(x > 0, Not(y > 1)) | Mod(x, 3) | sign(x)
erf(x) + erfc(y) | gamma(x)*loggamma(y) | besselj(n, x) | fresnelc(x) | uppergamma(x, y) | lowergamma(x, y) | beta(x, y)
factorial(n) | binomial(n, m) | log(x, 2) | acosh(x) | atan2(y, x) | cot(x) | Derivative(sin(x), x) | Function('f')(x)
Heaviside(x) | KroneckerDelta(n, m) | EulerGamma + GoldenRatio + Catalan | 1 + 2*I | nan | Float('1.5', 20)*x | Rational(3, 7)
Eq(x, y) | Ne(x, 1) | ITE(x > 0, y > 0, z > 0) | Lambda(x, x**2)(y) | Si(x) + Ci(x) | polygamma(1, x) | true | S.Half**x
""".replace("\n", " | ").strip(" |").split(" | ")
MATRICES = """
Matrix([[x, 1], [y, sin(z)]]) | ImmutableMatrix([[1, 2, 3]]) | Matrix([1, x]) | Matrix(0, 0, []) | SparseMatrix(2, 2, {(0, 1): x})
ImmutableSparseMatrix(3, 2, {(2, 0): y, (0, 1): 1}) | SparseMatrix(2, 3, {}) | Matrix([[x]]) | Identity(3) | ZeroMatrix(2, 3)
MatrixSymbol('A', 3, 3)*MatrixSymbol('B', 3, 3) | MatrixSymbol('A', 3, 3).T | MatrixSymbol('A', 3, 3)**-1
MatrixSymbol('A', 3, 3)[1, 2] | MatrixSymbol('A', 3, 3)[0:2, 1] | HadamardProduct(MatrixSymbol('A', 2, 2), MatrixSymbol('B', 2, 2))
BlockMatrix([[MatrixSymbol('A', 2, 2), MatrixSymbol('B', 2, 2)]]) | DiagonalMatrix(MatrixSymbol('A', 3, 3)) | 2*Matrix([[x, y]])
""".replace("\n", " | ").strip(" |").split(" | ")
CONTAINERS = ["[x, y**2]", "(x, 1)", "(x,)", "[]", "[[x], [y, 1]]", "[1, 2.5, None]", "[Matrix([x, 1]), 2]", "(True, x > 0)",
              "{x: 1}", "'text'", "None", "3", "2.5", "Tuple(x, 1)"]
SETTINGS = ["{'fully_qualified_modules': False}", "{'allow_unknown_functions': True}", "{'user_functions': {'f': 'g', 'sin': 'my'}}",
            "{'precision': 5}", "{'error_on_reserved': True}", "{'full_prec': False}", "{'nope': 1}", "{'order': 'none'}"]
SET = ["Function('f')(x) + sin(x)", "Symbol('lambda') + pi", "Float('0.1234567890123')*x + y"]


def objects():
    for name in PYTHON:
        for e in SCALARS + MATRICES:
            yield f"p = {name}()\nreturn (p.doprint({e}), {IMPORTS})"
        for e in CONTAINERS:
            yield f"p = {name}()\nreturn p.doprint({e})"
        yield (f"p = {name}()\na = p.doprint(sin(x))\nb = p.doprint(sqrt(y) + pi)\nreturn (a, b, {IMPORTS})")
        yield f"p = {name}()\nreturn (p._module_format('a.b.c'), p._module_format('d.e', register=False), {IMPORTS})"
        yield f"p = {name}()\nreturn (p.language, p.printmethod, p.standard, 'lambda' in p.reserved_words, p._module)"
        yield f"p = {name}()\nreturn (hasattr(p, '_print_Abs'), hasattr(p, '_print_nothing'), hasattr(p, 'module_imports'))"
        yield f"p = {name}()\nreturn (p._print_Pow(sqrt(x)), p._print_Pow(1/sqrt(x), rational=True), {IMPORTS})"
        yield f"return {name}()._get_comment('text')"
        yield f"return {name}()._print_seq([x, 1])"
        yield f"return {name}()._print(x + 1)"
    for name in OTHERS:
        for e in SCALARS + MATRICES + CONTAINERS:
            yield f"return {name}({{}}).doprint({e})"
        yield f"p = {name}({{}})\nreturn (p.printmethod, p.language, 'end' in p.reserved_words, hasattr(p, 'module_imports'))"
        yield f"return {name}({{}}).module_imports"
        yield f"return {name}({{}})._get_comment('text')"
        yield f"return {name}({{}})._print(x*y)"
    for name in PYTHON + OTHERS:
        for s in SETTINGS:
            for e in SET:
                yield f"return {name}({s}).doprint({e})"
    for e in ["x", "x + 1", "sin(x)", "pi"]:
        yield f"return CodePrinter().doprint({e})"
    yield "return (CodePrinter().reserved_words == set(), CodePrinter().printmethod)"
    yield "return CodePrinter()._print(x + y)"
    for e in ["IndexedBase('A')[n, m]", "IndexedBase('A')", "Idx('i', 3)", "IndexedBase('A')[Idx('i', 3)]*x"]:
        for name in ["CodePrinter", "PythonCodePrinter", "OctaveCodePrinter", "JuliaCodePrinter", "MapleCodePrinter"]:
            yield f"return {name}()._print({e})"
            yield f"return {name}().doprint({e})"


FUNCTIONS = {
    "pycode": ["", "fully_qualified_modules=False", "standard='python3'", "standard='python2'"],
    "lambdarepr": [""],
    "octave_code": ["", "assign_to='q'", "inline=False", "contract=False", "assign_to=MatrixSymbol('q', 2, 2)"],
    "julia_code": ["", "assign_to='q'", "inline=False", "contract=False", "assign_to=MatrixSymbol('q', 2, 2)"],
    "maple_code": ["", "assign_to='q'", "inline=False"],
    "mathematica_code": ["", "user_functions={'sin': 'SIN'}", "user_functions={'sin': [(lambda x: True, 'S1')]}"],
}


def functions():
    for name, settings in FUNCTIONS.items():
        for s in settings:
            es = CONTAINERS + SCALARS + MATRICES if not s else ["sin(x) + 1", "Matrix([[x, 1], [y, 2]])", "pi*x", "[sin(x), y]"]
            for e in es:
                yield f"return {name}({', '.join([e] + [s] * bool(s))})"


LATEX = ["mode='inline'", "mode='equation'", "mode='equation*', itex=True", "mode='nope'", "mul_symbol='dot'", "mul_symbol=' , '",
         "fold_short_frac=True", "fold_short_frac=False, mode='inline'", "fold_func_brackets=True", "fold_frac_powers=True",
         "inv_trig_style='full'", "inv_trig_style='power'", "inv_trig_style='nope'", "ln_notation=True", "long_frac_ratio=2",
         "root_notation=False", "imaginary_unit='j'", "imaginary_unit='rj'", "gothic_re_im=True", "mat_str='matrix'",
         "mat_delim='('", "mat_delim=None", "mat_symbol_style='bold'", "symbol_names={x: 'x_i'}", "order='rev-lex'",
         "order='none'", "decimal_separator='comma'", "decimal_separator='nope'", "parenthesize_super=False",
         "diff_operator='rd'", "diff_operator='D'", "full_prec=True", "min=2, max=2", "disable_split_super_sub=True", "perm_cyclic=False",
         "nope=1"]
LATEX_E = ["asin(x)**2 + log(y)/3", "Rational(3, 2)*x*y**Rational(1, 3)/(x + 1)", "sin(x)*re(y) + 2*I", "Matrix([[x, 1.5], [y, 2]])",
           "Integral(Derivative(Function('f')(x), x), (x, 0, 1.25))", "MatrixSymbol('A', 2, 2)*Symbol('x_1^a')"]


def latex():
    for s in LATEX:
        for e in LATEX_E:
            yield f"return latex({e}, {s})"
    for e in CONTAINERS + ["{x, y}", "{1: [x]}", "[]", "Dict({x: y})", "(1, (x, [y]))", "'a_b'", "True"]:
        yield f"return latex({e})"
    for e in ["FourierTransform(Function('f')(x), x, y)", "LaplaceTransform(Function('f')(x), x, y)",
              "InverseMellinTransform(Function('f')(x), x, y, 0, 1)", "HankelTransform(Function('f')(x), x, y, 0)"]:
        yield f"return latex({e})"


SMT = """
x + y | x*2 - 3 | Eq(x, y) | Ne(x, y) | x < y | And(x, y) | Or(x > 1, Not(y)) | Xor(x, y) | Implies(x, y) | ITE(x, y, z)
Piecewise((x, x > 0), (y, True)) | Piecewise((x, x > 0)) | pi*x | E**x | E | 1/x | sqrt(x) | Float('1e-20')*x | Float('1e30') | Float(2.5)
n + 1 | Eq(n, x) | Eq(x, 1) | Eq(x, 1.5) | Eq(x, y > 1) | Function('f')(x) | gamma(x) | I*x | oo | zoo | nan | true | false | x
Symbol('a b') | Symbol('1a') > 2 | Derivative(Function('f')(x), x) | Q.positive(x) | Q.negative(x) | Q.zero(x) | Q.nonzero(x)
Q.nonpositive(x) | Q.nonnegative(x) | Q.prime(x) | Q.gt(x, y) | Q.ne(x, y) | Q.eq(x, 1) | Q.le(x, 2) | atan2(x, y) | Max(x, y, 3) | cot(x)
[x > 1, y < 2, Eq(x, y)] | [x, y] | [] | (x, y) | 3 | 2.5 | True | [Eq(x, y), Eq(y, z), z] | [Eq(n, z), Eq(z, y)] | [n > 1, Eq(z, n)] | Abs(x)
Interval(0, 1) | Interval(-oo, oo) | Interval(0, oo) | Matrix([x]) | Rational(-3, 4) | Symbol('t', real=True) + 1 | And(n, x) | None | 'x > 1'
""".replace("\n", " | ").strip(" |").split(" | ")
SMT_SETTINGS = [
    ("x + y", "precision=3"), ("pi*x", "precision=3"), ("pi*x", "precision=0"), ("pi", "known_constants={pi: 'PI'}"),
    ("pi + E", "known_constants={pi: 'PI', E: 'e'}"), ("E", "known_constants={E: 'e'}"), ("pi", "known_constants={pi: '3x'}"),
    ("E", "known_constants={E: 'e'}, known_functions={Add: 'plus'}"), ("x", "known_constants={x: 'XX'}"),
    ("x + y", "known_functions={Add: 'plus'}"), ("x*y", "known_functions={Add: 'plus'}"),
    ("Ne(x, y)", "known_functions={Ne: 'distinct'}"), ("Ne(x, y)", "known_functions={Equality: 'EQ', Not: 'NO'}"),
    ("Ne(x, y)", "known_functions={Not: 'NO'}"), ("Q.gt(x, y)", "known_functions={Add: 'plus'}"),
    ("sin(x)", "known_functions={sin(x): 'special'}"), ("Float('1e-20')", "known_functions={Mul: 'M', Pow: 'P'}"),
    ("Float('1e-20')", "known_functions={Mul: 'M'}"), ("Piecewise((x, x > 0), (y, True))", "known_functions={StrictGreaterThan: 'GT', ITE: 'IF'}"),
    ("x + y", "symbol_table={x: int, y: bool}"), ("x + y", "symbol_table={x: int}"), ("And(x, y)", "symbol_table={x: int}"),
    ("Eq(x, y)", "symbol_table={x: int}"), ("n + 1", "symbol_table={n: float}"), ("x + y", "known_types={float: 'R'}"),
    ("x + y", "known_types={int: 'R'}"), ("x + y", "known_types={float: 'a b'}"), ("x > 1", "auto_assert=False"),
    ("x > 1", "auto_declare=False"), ("x + y", "prefix_expressions=['(set-logic QF)', x > 2, 3, 1.5]"),
    ("x + y", "suffix_expressions=['(check-sat)', y]"), ("x + y", "suffix_expressions=[[x]]"), ("x + y", "prefix_expressions=[]"),
    ("x + y", "known_functions={}"), ("[Eq(x, y), Eq(y, z)]", "symbol_table={z: int}"), ("x", "nope=1"),
]
SMT_FUNCTIONS = [
    ("f(x)", "CALL_bool_float"), ("f(x)", "CALL_bool_bool"), ("f(x)", "CALL_int_float"),
    ("f(x, y)", "CALL_int_bool_int"), ("Eq(f(x), y)", "CALL_int_bool"), ("f(n)", "CALL_bool_float"),
    ("f(f(x))", "CALL_int_int"), ("f(x) > y", "int"), ("f(x + 1)", "CALL_float_float"), ("f()", "CALL_int"),
]


def smtlib():
    for e in SMT:
        yield f"w = []\nr = smtlib_code({e}, log_warn=w.append)\nreturn (r, sorted(w))"
    for e, s in SMT_SETTINGS:
        yield f"w = []\nr = smtlib_code({e}, {s}, log_warn=w.append)\nreturn (r, sorted(w))"
    for e, t in SMT_FUNCTIONS:
        yield f"f = Function('f')\nw = []\nr = smtlib_code({e}, symbol_table={{f: {t}}}, log_warn=w.append)\nreturn (r, sorted(w))"
    yield "f = Function('f')\nreturn smtlib_code(f(x) + 1, known_functions={f: 'F', Add: '+'})"
    yield "return smtlib_code(x + 1, log_warn=lambda s: 1/0)"


NAMES = """alpha beta1 x_1 x1 x__1 x^a_b w_n_1 dvarmathbf x_1^2 a12b3 _x x_ alpha_11 beta__a_1 x11^a x_a_b__c__d 10 a^b^c omega0dot
αβ x_αβ ω1 x₁""".split()


def conventions():
    for s in NAMES:
        yield f"return split_super_sub('{s}')"
    yield "return split_super_sub('')"
    yield "f = Function('f')\nreturn [requires_partial(Derivative(e, x)) for e in [f(x), f(x, y), x*y, sin(x), f(n), f(x, 2)]]"
    yield "f = Function('f')\nreturn requires_partial(Integral(f(x, y), (y, 0, 1)))"
    yield "return requires_partial(3)"


def execute(body):
    source = "def f():\n" + "\n".join("    " + line for line in body.split("\n"))
    names = {}
    exec("from sympy import *", names)
    names |= {k: getattr(importlib.import_module(m), k) for k, m in MORE.items()}
    for name in re.findall(r"CALL_\w+", source):
        *params, result = [getattr(builtins, t) for t in name.split("_")[1:]]
        names[name] = Callable[params, result]
    exec(source, names)
    return names["f"]()


def main():
    vectors, seen = [], set()
    for part in (objects, functions, latex, smtlib, conventions):
        for body in part():
            body = LETTERS + body
            if body in seen:
                continue
            seen.add(body)
            v = run("run", [value(body)], {}, lambda: execute(body))
            if v is None:
                print("not encodable:", body.replace("\n", "; ")[:200])
            else:
                vectors.append(v)
    print(len(vectors), sp.__version__)
    write("pycode", vectors, __doc__.split("\n\n")[0])


if __name__ == "__main__":
    main()
