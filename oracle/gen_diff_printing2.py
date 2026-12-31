"""Differential vectors for the printers of text: `pretty` (in Unicode and in ASCII), `str` and `srepr`
on nested and odd objects, and the printer objects with classes derived from them.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_printing2.py [DIR SEED COUNT]

Writes oracle/diff/core_printing2.json, replayed by
crates/rsympy-core/tests/diff_printing2.rs. Every vector starts from Python
code and the names in it. The op `run` runs the code as the body of a
function; the other ops are printing functions, called on what the code
returns with the keyword arguments given. The codes come from one seeded
generator and from the lists below. With DIR, writes COUNT codes of another
seed there, for a stress run (RSYMPY_DIFF_DIR).
"""

import importlib
import pathlib
import random
import re
import signal
import sys
import warnings

import sympy as sp

import exprenc
from exprenc import vector, write

warnings.simplefilter("ignore")

# names that `from sympy import *` does not have
PATHS = {name: f"{module}.{name}" for module, names in {
    "sympy.core.function": "UndefinedFunction",
    "sympy.core.mod": "Mod",
    "sympy.core.symbol": "Str",
    "sympy.matrices.expressions.applyfunc": "ElementwiseApplyFunction",
    "sympy.printing.conventions": "requires_partial split_super_sub",
    "sympy.printing.dot": "dotnode dotedges styleof attrprint purestr",
    "sympy.printing.latex": "LatexPrinter latex",
    "sympy.printing.precedence": "precedence PRECEDENCE",
    "sympy.printing.pretty.pretty": "PrettyPrinter pretty",
    "sympy.printing.pretty.pretty_symbology": "center center_accent is_combining line_width",
    "sympy.printing.pretty.stringpict": "prettyForm stringPict",
    "sympy.printing.printer": "Printer",
    "sympy.printing.repr": "ReprPrinter srepr",
    "sympy.printing.str": "StrPrinter StrReprPrinter sstr sstrrepr",
    "sympy.printing.tableform": "TableForm",
    "sympy.sets.setexpr": "SetExpr",
    "sympy.stats.crv_types": "Normal Exponential",
    "sympy.stats.frv_types": "Die",
    "sympy.stats.symbolic_probability": "Covariance Variance Probability Expectation",
    "sympy.stats.crv": "SingleContinuousDomain",
}.items() for name in names.split()}


def lookup(path):
    module, _, name = path.rpartition(".")
    return getattr(importlib.import_module(module), name)


SYMBOLS = {name: f"Symbol('{name}')" for name in "a b c x y z t alpha omega_1 x_0 xhat".split()}
SYMBOLS.update(
    n="Symbol('n', integer=True)", k="Symbol('k', integer=True)", p="Symbol('p', positive=True)",
    A="Symbol('A', commutative=False)", B="Symbol('B', commutative=False)",
    f="Function('f')", g="Function('g')", X="MatrixSymbol('X', 3, 3)", Y="MatrixSymbol('Y', 3, 3)",
    M="MatrixSymbol('M', n, n)", v="MatrixSymbol('v', 3, 1)")


def names_in(code):
    """(name, dotted path) for SymPy's names; what is none is Python's."""
    words = set(re.findall(r"(?<![.'\w])[A-Za-z_]\w*", re.sub(r"'[^'\n]*'", "''", code)))
    return [(w, PATHS.get(w, "")) for w in sorted(words)
            if w in PATHS or not w.startswith("__") and hasattr(sp, w) and w not in SYMBOLS]


def symbols_in(code):
    words = set(re.findall(r"(?<![.'\w])[A-Za-z_]\w*", re.sub(r"'[^'\n]*'", "''", code)))
    return [w for w in sorted(words) if w in SYMBOLS]


def execute(code):
    env = {w: lookup(path) if path else getattr(sp, w) for w, path in names_in(code)}
    base = {"Symbol": sp.Symbol, "Function": sp.Function, "MatrixSymbol": sp.MatrixSymbol, "n": sp.Symbol("n", integer=True)}
    env.update({w: eval(SYMBOLS[w], base) for w in symbols_in(code)})
    source = "def f_():\n" + "\n".join("    " + line for line in code.split("\n"))
    exec(source, env)
    # (a few random objects never get made)
    signal.alarm(5)
    try:
        return env["f_"]()
    finally:
        signal.alarm(0)


def too_long(*_):
    raise RuntimeError("too long")


signal.signal(signal.SIGALRM, too_long)


class Codes:
    def __init__(self, seed):
        self.rng = random.Random(seed)

    def pick(self, *items):
        return items[self.rng.randrange(len(items))]

    def number(self):
        return self.pick("1", "2", "3", "-1", "-2", "0", "10", "S(1)/2", "-S(3)/4", "S(5)/3", "Float('1.5')",
                         "Float('-0.25', 3)", "Float('1e30')", "Float('1.2e-20', 5)", "I", "pi", "E", "oo", "GoldenRatio",
                         "EulerGamma")

    def atom(self):
        if self.rng.random() < 0.35:
            return self.number()
        return self.pick("x", "y", "z", "t", "n", "k", "p", "alpha", "omega_1", "x_0", "xhat", "f(x)", "g(x, y)")

    def expr(self, d):
        if d <= 0:
            return self.atom()

        def e():
            return self.expr(d - 1 - self.rng.randrange(2))
        low, high = self.pick(("0", "1"), ("x", "oo"), ("-oo", "oo"), ("1", "n"), ("0", "n + 1"))
        fn1 = self.pick("sin", "cos", "tan", "exp", "log", "Abs", "sqrt", "gamma", "factorial", "conjugate", "re",
                        "floor", "ceiling", "erf", "zeta", "DiracDelta", "Heaviside", "cbrt", "asinh", "cot", "f",
                        "factorial2", "subfactorial", "LambertW", "lowergamma", "Chi", "elliptic_k", "elliptic_e",
                        "transpose", "adjoint", "sign", "catalan", "bernoulli", "bell")
        fn2 = self.pick("besselj", "binomial", "beta", "polygamma", "Mod", "atan2", "uppergamma", "hermite",
                        "LeviCivita", "KroneckerDelta", "RisingFactorial", "FallingFactorial", "g", "Max", "Min",
                        "chebyshevt", "legendre", "expint", "polylog", "elliptic_f", "jacobi_symbol_", "hankel1")
        if fn2 == "jacobi_symbol_":
            fn2 = "Max"
        if fn1 == "lowergamma":
            fn1 = "sin"
        return self.pick(
            f"({e()} + {e()})", f"({e()} + {e()} + {e()})", f"({e()} - {e()})", f"{e()}*{e()}",
            f"({e()})/({self.pick('x', 'y + 1', 'sin(x)', 'z*n', '2*p', 'sqrt(x)')})", f"({e()})**({e()})",
            f"-({e()})", f"{fn1}({e()})", f"{fn1}({e()})", f"{fn1}({e()})**{self.pick('2', '-1', 'n', 'y/z')}",
            f"{fn2}({e()}, {e()})", f"Rational(1, 3)**({e()})", f"root({e()}, {self.pick('3', '5', 'n')})",
            f"Integral({e()}, {self.pick('x', '(x, %s, %s)' % (low, high), 'x, y')})",
            f"Sum({e()}, (k, {self.pick('1', 'n', '0')}, {self.pick('oo', 'n', '10')}))",
            f"Product({e()}, (k, 1, {self.pick('oo', 'n')}))",
            f"Derivative({self.pick('f(x)', 'g(x, y)', 'sin(x*y)', 'x**2 + y')}, {self.pick('x', 'x, 2', 'x, y', 'x, n')})",
            f"Limit({e()}, x, {self.pick('0', 'oo', 'y')}{self.pick('', ', dir=' + chr(39) + '-' + chr(39))})",
            f"Subs({self.pick('f(x)', 'Derivative(f(x), x)', 'x**2')}, x, {e()})",
            f"Piecewise(({e()}, {self.cond(d - 1)}), ({e()}, True))",
            f"Mul({e()}, {e()}, evaluate=False)", f"Add({e()}, {e()}, evaluate=False)",
            f"Pow({e()}, {self.pick('-1', '2', 'S(1)/2', '-S(1)/2', 'x')}, evaluate=False)",
            f"({e()})*A*B", f"A**2*({e()})", f"Order({self.pick('x', 'x**2', 'x*y')})", f"UnevaluatedExpr({e()})",
            f"SingularityFunction({self.pick('x', 'x*y', '1/x')}, {self.pick('0', 'a', '-2', 'y')}, "
            f"{self.pick('n', '2', '-1', 'x/2')})",
            f"hyper([{e()}], [2, n], {e()})", f"meijerg([1], [2], [y], [n, 3], {e()})")

    def cond(self, d):
        if d <= 0 or self.rng.random() < 0.5:
            return f"({self.pick('x', 'y', 'x + 1', 'sin(z)', 'n')} {self.pick('<', '>', '<=', '>=')} {self.pick('0', 'y', '2', 'z**2', 'pi')})"
        return self.pick(f"And({self.cond(d - 1)}, {self.cond(d - 1)})", f"Or({self.cond(d - 1)}, {self.cond(d - 1)})",
                         f"Not({self.pick('a', 'And(a, b)', 'Or(a, b)')})", "Eq(x, y)", "Ne(x, 0)")

    def logic(self, d=2):
        if d == 0:
            return self.pick("a", "b", "c", "x < y", "Eq(x, 1)", "true", "Contains(x, S.Reals)")
        p, q, r = (self.logic(d - 1) for _ in range(3))
        op = self.pick("And", "Or", "Xor", "Nand", "Nor", "Implies", "Equivalent", "Not", "ITE")
        if op == "Not":
            return f"Not({p})"
        return f"ITE({self.pick('a', 'b')}, {q}, {r})" if op == "ITE" else f"{op}({p}, {q})"

    def set(self, d=2):
        if d == 0:
            return self.pick("Interval(0, 1)", "Interval.open(x, y)", "Interval(0, oo)", "S.Reals", "S.Integers",
                             "S.EmptySet", "FiniteSet(1, 2, 3)", "FiniteSet(x, y)", "Range(0, 10, 2)", "Range(5, oo)",
                             "Range(-oo, 3)", "S.Naturals0", "FiniteSet(FiniteSet(1), x)", "S.UniversalSet",
                             "Interval.Lopen(-1, S(1)/2)", "S.Complexes")
        s, u = self.set(d - 1), self.set(d - 1)
        return self.pick(
            f"Union({s}, {u}, evaluate=False)", f"Intersection({s}, {u}, evaluate=False)",
            f"Complement({s}, {u}, evaluate=False)", f"ProductSet({s}, {u})", f"SetExpr({s})", f"PowerSet({s})",
            f"SymmetricDifference({s}, {u}, evaluate=False)", f"ImageSet(Lambda(x, {self.expr(1)}), {s})",
            f"ConditionSet(x, {self.cond(1)}, {s})", f"Contains({self.expr(1)}, {s}, evaluate=False)",
            "ComplexRegion(Interval(0, 1)*Interval(2, 3))", f"ProductSet({s}, {s})")

    def matrix(self, d=2):
        if d == 0:
            entry = [self.expr(1) for _ in range(4)]
            return self.pick(
                "X", "Y", "Identity(3)", "ZeroMatrix(3, 3)", "OneMatrix(3, 3)", "X.T", "X.I", "X[0, 1]", "X[:2, 1:]",
                "Adjoint(X)", f"Matrix([[{entry[0]}, {entry[1]}], [{entry[2]}, {entry[3]}]])",
                f"ImmutableMatrix([[{entry[0]}, {entry[1]}]])", "Matrix(0, 0, [])", "Matrix([[x], [y]])",
                "SparseMatrix([[1, 0], [0, x]])", "M", "DiagonalMatrix(X)", "MatrixSymbol('Omega', 3, 3)")
        a, b = (self.pick("X", "Y", "X.T", "X*Y", "X + Y", "2*X", "Identity(3)", "-Y", "X.I", "X**2") for _ in range(2))
        return self.pick(
            f"({a})*({b})", f"({a}) + ({b})", f"({a})**{self.pick('2', '-1', 'n')}", f"({self.expr(1)})*{a}",
            f"Trace({a})", f"Determinant({a})", f"HadamardProduct({a}, {b}, evaluate=False)",
            f"KroneckerProduct({a}, {b}, evaluate=False)", f"HadamardPower(X, {self.pick('2', 'n', 'x + y')})",
            f"({a}).applyfunc({self.pick('sin', 'Lambda(x, x**2)', 'exp')})", f"DotProduct(v, v)",
            f"Transpose({a}, evaluate=False)", f"BlockMatrix([[X, Y], [Y, X]])", f"({a}).applyfunc(cos)**2",
            f"MatMul({self.number()}, X, evaluate=False)", f"MatAdd({a}, {b}, evaluate=False)")

    def stats(self):
        x = self.pick("Normal('U', 0, 1)", "Exponential('W', p)", "Normal('U', alpha, 2)")
        return self.pick(
            f"Expectation({x})", f"Expectation({x}**2 + 1)", f"Variance({x})", f"Covariance({x}, Normal('V', 1, 2))",
            f"Probability({x} > {self.pick('0', 'x', '1/y')})", f"Expectation({x})**2", f"1/Variance({x})",
            f"Expectation({x}, {x} > 1)", "Die('D', 6)", f"{x} + x", "Die('D', 4).pspace.domain", f"{x}.pspace.domain",
            f"where({x}**2 > 1)", f"where({x} < {self.pick('0', '2')})")

    def series(self):
        return self.pick(
            f"fourier_series({self.pick('x', 'x**2', 'Abs(x)', 'S(3)', 'x**3')}, (x, -pi, pi))",
            f"fps({self.pick('log(1 + x)', 'exp(x)', 'sin(x)', '1/(1 - x)', 'cos(x)')})",
            f"sequence({self.pick('n**2', '(1, 2, 3)', 'x*n')}, (n, {self.pick('0, oo', '1, 4', '-oo, 0', '0, 3')}))",
            f"series({self.pick('exp(x)', 'cos(x)', '1/sin(x)', 'log(1 + x)')}, x, 0, {self.pick('3', '5')})")

    def poly(self):
        p = self.pick("x**2 + 2*x*y - 3", "x**3 - 1", "3*x*y**2 + y", "x**5 + x + 1", "pi*x**2 + S(1)/2")
        return self.pick(
            f"Poly({p}, x, y)", f"Poly({p.replace('y', '2')}, x)", f"Poly({p.replace('y', '2').replace('pi', '3')}, x, modulus=7)" if "/" not in p else f"Poly({p}, x)",
            "CRootOf(x**5 + x + 1, 0)", "RootSum(x**5 + x + 1, Lambda(z, z**2 + 1))", "RootSum(x**5 + 11*x - 2)",
            "groebner([x**2 + 2*y**2, x*y + 1], x, y)", "ZZ[x, y]", "QQ.frac_field(x)", "ring('x, y', QQ)[0]",
            "ring('x, y', QQ, lex)[1]**2 + 1", "field('x', ZZ)[1]/3", "QQ.old_poly_ring(x)", "ZZ.old_poly_ring(x, y)",
            "GF(5)", "ZZ_I", "QQ.algebraic_field(sqrt(2))", "RealField(100)", "ZZ.old_poly_ring(x)([1, 2, 3])",
            "ring('t', ZZ[x])[1] - 2", "QQ[x].frac_field(y)")

    def misc(self):
        return self.pick(
            "Lambda(x, x**2)", "Lambda((x, y), x/y)", "Lambda((), 1)", f"Tuple({self.expr(1)}, {self.expr(1)})",
            f"Dict({{x: {self.expr(1)}}})", "Permutation([1, 2, 0])", "Permutation(1, 3)(0, 2)", "Cycle(1, 2)(3, 4)",
            f"Eq({self.expr(1)}, {self.expr(1)}, evaluate=False)", f"Ne({self.expr(2)}, 0, evaluate=False)",
            "Str('x')", "Wild('w')", "WildFunction('F')", "IndexedBase('A')[n, k]", "Idx('i', 5)", "AccumBounds(0, 1)",
            "Function('f_1')", "Function('f')(x)**2", "Symbol('')", "Symbol('a b')", "Symbol('x_1__2')", "Symbol('Gammadot')",
            "Symbol('vecxbar_ij^k')", "MatrixSymbol('A_1', n, 2)", "Symbol('lambda')", "gamma", "sin", "beta",
            "PermutationGroup(Permutation([1, 0, 2]))", "LeviCivita(x, y, z)", "S.ComplexInfinity", "S.NaN", "-oo", "zoo*x",
            "Quaternion_", "Interval(0, 1).boundary", "Order(x, (x, oo))", "Order(x*y, x, y)", "Order(1, x)",
            "fourier_transform(f(x), x, y)", "LaplaceTransform(f(t), t, x)", "InverseMellinTransform(f(x), x, y, 0, 1)",
            "TableForm([[1, x], [y]])", "TableForm([[0, 2], [x**2, 'b']], headings='automatic', alignments='cr')")\
            .replace("Quaternion_", "Str('Q')")

    def python(self, d=2):
        if d == 0:
            return self.pick(self.expr(1), self.expr(2), "1", "1.5", "'text'", "None", "True", "[]", "()", "{}", "set()",
                             "X", "Interval(0, 1)", "'it' + chr(39) + 's'", "frozenset()", "10**20", "float('inf')", "1e-7",
                             self.matrix(0), "2j", "a & b")
        v = [self.python(d - 1) for _ in range(3)]
        n = self.rng.randrange(1, 4)
        return self.pick(
            f"[{', '.join(v[:n])}]", f"({', '.join(v[:n])},)", f"{{x: {v[0]}, y**2: {v[1]}}}", f"{{1: {v[0]}}}",
            f"{{'k': {v[0]}, 'a': {v[1]}}}", "{x}", f"frozenset([{self.pick('x', '1', 'x + y')}])", f"{{{self.expr(1)}}}",
            f"[{v[0]}, [{v[1]}]]", f"({v[0]}, {{x: {v[1]}}})")

    def any(self):
        kind = self.pick(*["expr"] * 8, "logic", "set", "set", "matrix", "matrix", "matrix", "stats", "series", "poly",
                         "misc", "misc", "python", "python")
        if kind == "expr":
            return self.expr(self.pick(2, 3, 3, 4))
        if kind == "matrix":
            return self.matrix(self.pick(0, 2, 2))
        return getattr(self, kind)()


UNICODE, ASCII = {"use_unicode": True}, {"use_unicode": False}
PRETTY = "sympy.printing.pretty.pretty.pretty"
STR, REPR = "sympy.printing.str.sstr", "sympy.printing.repr.srepr"
PRINTERS = [(PRETTY, UNICODE), (PRETTY, ASCII), (STR, {}), (REPR, {})]
SETTINGS = [
    (PRETTY, {"order": "rev-lex"}), (PRETTY, {"order": "none"}), (PRETTY, {"num_columns": 30}),
    (PRETTY, {"num_columns": 60, "use_unicode": False}), (PRETTY, {"use_unicode_sqrt_char": False}),
    (PRETTY, {"root_notation": False}), (PRETTY, {"mat_symbol_style": "bold"}), (PRETTY, {"imaginary_unit": "j"}),
    (PRETTY, {"full_prec": True}), (PRETTY, {"perm_cyclic": False}), (PRETTY, {"wrap_line": False}),
    (STR, {"order": "none"}), (STR, {"order": "rev-lex"}), (STR, {"full_prec": True}), (STR, {"full_prec": False}),
    (STR, {"sympy_integers": True}), (STR, {"abbrev": True}), (STR, {"min": -3, "max": 3}), (STR, {"dps": 4}),
    (STR, {"perm_cyclic": False}), ("sympy.printing.str.sstrrepr", {}), (REPR, {"order": "none"}),
    (REPR, {"perm_cyclic": False})]

EXPRESSIONS = ["x + y**2 + 1", "Float('1.23456789')*x", "S(1)/3", "[x, 'a', Float('2.0')]", "Permutation(1, 2)(3, 4)",
               "X*Y.T + 2*X", "I*sqrt(x)", "root(x, 5)", "{y: 1, x: 'b'}", "Integral(x**2, (x, 0, 1))", "None", "'text'"]
CLASSES = ["StrPrinter", "StrReprPrinter", "ReprPrinter", "PrettyPrinter", "LatexPrinter"]


def derived():
    """Printer objects and classes, as code for `run`."""
    for cls in CLASSES:
        for e in EXPRESSIONS:
            if cls in ("ReprPrinter", "StrPrinter", "StrReprPrinter") or not e.startswith("{y"):
                yield f"return {cls}().doprint({e})"
        yield f"p = {cls}()\nreturn (p._print(x + 1) == p._print(x + 1), type(p).__name__)" if cls != "PrettyPrinter" else \
            "p = PrettyPrinter()\nreturn str(p._print(x**2 + 1/y))"
        yield f"return sorted({cls}()._settings)"
        yield f"return {cls}({{'order': 'none'}})._settings['order']"
        yield f"return {cls}({{'nothing': 1}})"
        yield f"return {cls}._default_settings == {cls}()._settings"
        yield f"p = {cls}()\nreturn (hasattr(p, '_print_Add'), hasattr(p, '_print_Nothing'), p.printmethod)"
    yield from [
        "return StrPrinter({'order': 'none', 'full_prec': True}).doprint(x + Float('1.5'))",
        "return StrPrinter({'dps': 3}).doprint([pi.evalf(), S(1)/3])",
        "return StrPrinter().parenthesize(x + y, PRECEDENCE['Mul'])",
        "return StrPrinter().parenthesize(x*y, PRECEDENCE['Mul'])",
        "return StrPrinter().parenthesize(x*y, PRECEDENCE['Mul'], strict=True)",
        "return StrPrinter().stringify([x + y, x*y, x], ' ; ', PRECEDENCE['Mul'])",
        "return StrPrinter().emptyPrinter('x')", "return ReprPrinter().reprify([x, y], '; ')",
        "return PrettyPrinter({'use_unicode': False}).doprint(Integral(sqrt(x)/y, x))",
        "return PrettyPrinter({'use_unicode': True, 'wrap_line': False}).doprint(alpha**2)",
        "return Printer().doprint(x + 1)", "return (precedence(x + y), precedence(x*y), precedence(-x), precedence(2), precedence(-S(1)/2))",
        "return (precedence(X*Y), precedence(X + Y), precedence(x < y), precedence(Integral(x, x)), precedence(f(x)))",
        "class P(StrPrinter):\n    def _print_Symbol(self, e):\n        return '<' + e.name + '>'\nreturn P().doprint(x*y + sin(z)**2)",
        "class P(StrPrinter):\n    def _print_Symbol(self, e):\n        return '<' + e.name + '>'\nreturn (P().doprint([x, {y: 1}]), P().doprint(X*x))",
        "class P(StrPrinter):\n    def _print_sin(self, e):\n        return 'SIN[%s]' % self._print(e.args[0])\nreturn P().doprint(1/sin(x + 1) + cos(sin(y)))",
        "class P(StrPrinter):\n    def _print_Pow(self, e):\n        return '%s^%s' % (self.parenthesize(e.base, PRECEDENCE['Pow']), self.parenthesize(e.exp, PRECEDENCE['Pow']))\nreturn P().doprint((x + 1)**2/y + sqrt(z))",
        "class P(StrPrinter):\n    def _print_Derivative(self, e):\n        return str(e.args[0].func) + chr(39)*len(e.args[1:])\nreturn P().doprint(f(x).diff(x) + x)",
        "class P(StrPrinter):\n    def _print_Integral(self, e):\n        return 'int(%s)' % super()._print_Integral(e)\nreturn P().doprint(Integral(x, x)*2)",
        "class P(StrPrinter):\n    def emptyPrinter(self, e):\n        return '?'\nreturn (P().doprint(x + 1), P().doprint(None))",
        "class P(StrPrinter):\n    _default_settings = dict(StrPrinter._default_settings, order='none')\nreturn (P().doprint(1 + x), P()._settings['order'])",
        "class P(StrPrinter):\n    def __init__(self, settings=None):\n        super().__init__(settings)\n        self.count = 0\n    def _print_Symbol(self, e):\n        self.count += 1\n        return e.name\np = P()\nreturn (p.doprint(x + y*x), p.count)",
        "class P(ReprPrinter):\n    def _print_Symbol(self, e):\n        return e.name\nreturn P().doprint(x + y**2)",
        "class P(ReprPrinter):\n    def _print_Rational(self, e):\n        return '%s/%s' % (e.p, e.q)\nreturn P().doprint([x/3, S(1)/2])",
        "class P(LatexPrinter):\n    def _print_Symbol(self, e):\n        return r'\\mathbf{%s}' % e.name\nreturn P().doprint(x**2/y)",
        "class P(LatexPrinter):\n    def _print_Integral(self, e):\n        return r'\\int ' + self._print(e.function)\nreturn P({'mode': 'inline'}).doprint(Integral(x**2, x) + 1)",
        "class P(PrettyPrinter):\n    def _print_Symbol(self, e):\n        return prettyForm(e.name.upper())\nreturn P({'use_unicode': False}).doprint(x**2/y + sqrt(x))",
        "class P(PrettyPrinter):\n    def _print_Integral(self, e):\n        return prettyForm(*self._print(e.function).parens('[', ']'))\nreturn P().doprint(Integral(x/y, x)**2)",
        "class F(Function):\n    def _sympystr(self, printer):\n        return 'F<%s>' % printer._print(self.args[0])\nreturn (sstr(F(x)), str(F(x + 1)))",
        "class F(Function):\n    def _sympyrepr(self, printer):\n        return 'F<%s>' % printer._print(self.args[0])\nreturn srepr(F(x))",
        "class F(Function):\n    def _pretty(self, printer):\n        return prettyForm(*printer._print(self.args[0]).parens('<', '>'))\nreturn pretty(F(x/y), use_unicode=False)",
        "class F(Function):\n    pass\nreturn (str(F(x)), srepr(F(x, y)))",
        "class B(Basic):\n    pass\nreturn (str(B(x, y)), srepr(B(x)))",
        "p = prettyForm('a\\nb')\nreturn (p.height(), p.width(), p.baseline, str(p))",
        "p = prettyForm('x')\nreturn [str(q) for q in (p + p, p*p, p/p, p**p, (p + p)*p, (p/p)**p)]",
        "p = prettyForm('x/y', binding=prettyForm.DIV)\nreturn (str(p*p), str(p**p), str(p + p), repr(p))",
        "p = stringPict('10\\n33', 1)\nreturn (p.left('  '), p.right(' = ', p), p.below('---'), p.above('+'), p.parens())",
        "return (stringPict.next('a', 'b\\nc'), stringPict.stack('ab', stringPict.LINE, 'c'))",
        "p = prettyForm('a')\nreturn (p == 'a', p == prettyForm('a'), len(p), p[0])",
        "return prettyForm(*prettyForm('a\\nb').parens('[', ']')).render(wrap_line=False)",
        "return [center('ab', n, '*') for n in range(2, 7)]", "return center('abc', 2)",
        "return (center_accent('abc', chr(771)), center_accent('ab', chr(771)), center_accent('', chr(771)))",
        "return (line_width('abc'), line_width('a' + chr(771)), is_combining(chr(771)), is_combining('a'))",
        "return (split_super_sub('a_x^1'), split_super_sub('x1'), split_super_sub('alpha__2_3'), split_super_sub(''))",
        "return (requires_partial(Derivative(f(x), x)), requires_partial(Derivative(g(x, y), x)), requires_partial(Derivative(x*y, x)))",
        "return attrprint({'b': 1, 'a': x})", "return attrprint({'b': 'c', 'a': 'd'}, delimiter='; ')",
        "return styleof(x, [(Basic, {'color': 'red'}), (Symbol, {'shape': 'box'}), (Integer, {'color': 'blue'})])",
        "return dotprint(x**2 + y, styles=[(Expr, {'color': 'red'})], atom=lambda e: not e.args, rankdir='LR')",
        "return dotprint(x + 2*y, labelfunc=srepr, repeat=False, maxdepth=1)", "return dotprint(x*y, labelfunc=lambda e: 'leaf')",
        "return dotedges(x + 2, atom=lambda e: e.is_Atom)", "return dotedges(x, atom=lambda e: e.is_Atom)",
        "return dotnode(x, styles=[(Symbol, {'label': 'no'})], pos=(1, 2))", "return purestr(x + 2, with_args=True)",
        "t = TableForm([[5, 7], [4, 2], [10, 3]], headings=(('a', 'bb', 'c'), None))\nreturn (str(t), repr(t), t.as_str(), t.as_latex())",
        "t = TableForm([[x, 0], ['y + 1', None]], pad='-', wipe_zeros=False, alignments='right')\nreturn (str(t), t.as_latex(), t.as_matrix())",
        "return str(TableForm([[1, 2], [3, 4]], alignments='lcr'))", "return str(TableForm([[1, 2]], alignments='lx'))",
        "return str(TableForm([[1, 2]], headings=(None, None, None)))", "return str(TableForm([[x, 2, 3], [1]], headings=[None, 'automatic'], alignments='<^>'))",
        "d = [[1], [2, 3]]\nTableForm(d)\nreturn d",
        "t = TableForm([[0, -1], [2, 0]], formats=[lambda x, i, j: '(%s)' % x if x < 0 else None]*2)\nreturn latex(t)",
        "return latex(TableForm([[1, x]], formats=['%s!', None], headings=('automatic', 'automatic')))",
        "return TableForm([])",
    ]


OVERRIDES = [
    ("StrPrinter", "_print_Symbol", "'<' + e.name + '>'"),
    ("StrPrinter", "_print_Pow", "'pow(%s, %s)' % (self._print(e.base), self._print(e.exp))"),
    ("StrPrinter", "_print_Integral", "'Int[%s]' % self._print(e.function)"),
    ("ReprPrinter", "_print_Symbol", "e.name"),
    ("ReprPrinter", "_print_Rational", "'%s/%s' % (e.p, e.q)"),
    ("ReprPrinter", "_print_Integer", "'<%s>' % e.p"),
    ("ReprPrinter", "_print_Add", "'sum(%s)' % self.reprify(e.args, ' + ')"),
    ("LatexPrinter", "_print_Symbol", "'{' + e.name.upper() + '}'"),
    ("PrettyPrinter", "_print_Symbol", "prettyForm(e.name.upper())"),
    ("PrettyPrinter", "_print_Pow", "prettyForm(*self._print(e.base).parens('<', '>'))"),
]

VECTORS = []
SEEN = set()


def push(op, code, kwargs):
    key = (op, code, tuple(kwargs.items()))
    if key in SEEN:
        return
    SEEN.add(key)

    def run(code, _names, _symbols, kwargs):
        out = execute(code)
        return out if op == "run" else lookup(op)(out, **kwargs)

    symbols = [(w, SYMBOLS[w]) for w in symbols_in(code)]
    try:
        vec = vector(op, [code, names_in(code), symbols, kwargs], run)
        # (the number of a Dummy depends on what ran before)
        if "dummy_index" not in str(vec["out"]):
            VECTORS.append(vec)
    except (TypeError, NotImplementedError, RuntimeError) as e:
        print("not encodable:", op, code.replace("\n", "; ")[:90], e)


def main(seed=3, count=220, where=None):
    codes = Codes(seed)
    for _ in range(count):
        code = "return " + codes.any()
        try:
            execute(code)
        except Exception:  # noqa: BLE001: what cannot be made is no case for the printers
            continue
        for op, kwargs in PRINTERS + codes.rng.sample(SETTINGS, 2):
            push(op, code, kwargs)
    # what the classes below print differently can be anywhere in an object
    for _ in range(count // 3):
        base, what, how = codes.rng.choice(OVERRIDES)
        head = f"class Own({base}):\n    def {what}(self, e):\n        return {how}\n"
        code = head + f"return Own().doprint({codes.any()})"
        try:
            execute(code)
        except Exception:  # noqa: BLE001: as above
            continue
        push("run", code, {})
    for code in derived():
        push("run", code, {})
    if where:
        exprenc.DIFF = pathlib.Path(where)
    write("printing2", VECTORS, "pretty, str and srepr on nested objects, and printer objects")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        main(int(sys.argv[2]), int(sys.argv[3]), sys.argv[1])
    else:
        main()
