"""Compares rsympy with SymPy on random problems.

    cargo build --release -p rsympy --example ask
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/fuzz.py SEED N [KIND ...]

makes the N problems SEED, SEED + 1, ... (of these kinds, or of all, see
KINDS), asks SymPy and `crates/rsympy/examples/ask.rs`, and prints each
answer that differs in its `srepr`, `str`, `latex` or `pretty`. The same seed
and kinds give the same problems. Problems SymPy needs more than LIM seconds
for (default 1.5) are left out; so are answers that SymPy itself changes with
the hash seed.

Nothing here is a test that must pass: a difference is a bug to fix and to
keep as a vector of a `gen_diff_*.py`.
"""

import ast
import builtins
import collections
import contextlib
import functools
import importlib
import io
import json
import multiprocessing
import multiprocessing.connection
import multiprocessing.pool
import os
import pathlib
import random
import re
import resource
import signal
import subprocess
import sys
import time
import types
import warnings

warnings.simplefilter("ignore")

ROOT = pathlib.Path(__file__).parent.parent
TARGET = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
ASK = pathlib.Path(os.environ.get("RSYMPY_ASK", TARGET / "release" / "examples" / "ask"))
LIM = float(os.environ.get("LIM", "1.5"))
SLOW = {"cos_257(": 40}  # these get more seconds, as every call of them is slow
JOBS = os.cpu_count() or 1
TEXTS = ("repr", "str", "latex", "pretty")


class Problems:
    """Random SymPy code; the methods named in KINDS each give a line."""

    classes_of_functions = None

    def __init__(self, seed):
        self.r = random.Random(seed)

    def p(self, *options):
        return self.r.choice(options)

    def chance(self, p):
        return self.r.random() < p

    def many(self, f, lo, hi, sep=", "):
        return sep.join(f() for _ in range(self.r.randint(lo, hi)))

    # -- expressions

    def num(self):
        return self.p("2", "3", "-1", "-2", "5", "1/2", "-1/3", "3/2", "0", "1",
                      "sqrt(2)", "pi", "I", "E", "0.5", "-1.25", "2.0", "12", "7/5")

    def var(self):
        return self.p("x", "x", "x", "y", "y", "a", "n", "p", "k", "t")

    def fun(self):
        if self.chance(.6):
            return self.p("sin", "cos", "tan", "exp", "log", "sqrt")
        return self.p(
            "asin", "acos", "atan", "sinh", "cosh", "tanh", "cot", "sec", "csc",
            "Abs", "sign", "gamma", "erf", "factorial", "conjugate", "re", "im",
            "arg", "floor", "ceiling", "asinh", "acosh", "atanh", "coth", "acot",
            "LambertW", "zeta", "Heaviside", "DiracDelta", "cbrt", "Ei", "erfc",
            "fibonacci", "digamma", "loggamma", "sinc", "Si", "Ci", "li", "sech")

    def fun2(self):
        return self.p("atan2", "Max", "Min", "besselj", "binomial", "Mod",
                      "polygamma", "root", "log", "beta", "uppergamma",
                      "legendre", "chebyshevt", "hermite", "KroneckerDelta",
                      "RisingFactorial", "FallingFactorial", "polylog")

    def e(self, d=2):
        """An expression of depth at most `d`."""
        if d <= 0 or self.chance(.1):
            return self.num() if self.chance(.35) else self.var()
        k = self.r.random()

        def a():
            return self.e(d - 1)
        if k < .28:
            return f"({a()} {self.p('+', '+', '-')} {a()})"
        if k < .46:
            return f"({a()})*({a()})"
        if k < .58:
            return f"({a()})/({a()})"
        if k < .72:
            n = self.p("2", "3", "-1", "-2", "1/2", "-1/2", "1/3", "x", "n", "a", "4")
            return f"({a()})**({n})"
        if k < .93:
            return f"{self.fun()}({a()})"
        if k < .97:
            return f"{self.fun2()}({a()}, {a()})"
        return self.p(f"f({a()})", f"f({a()}, {a()})", f"g({a()})")

    def poly(self, names="x", deg=4):
        """A polynomial, as a product of factors or as a sum of terms."""
        def term():
            c = self.p("", "", "2*", "3*", "-", "-2*", "5*", "7*", "-4*", "6*", "1/2*")
            m = "*".join(f"{self.p(*names)}**{self.r.randint(1, deg)}"
                         for _ in range(self.p(1, 1, 2) if len(names) > 1 else 1))
            return f"{c}{m}"

        def total():
            c = self.p("1", "2", "-1", "3", "-5", "4", "0", "-6", "1/3")
            return f"({self.many(term, 1, 3, ' + ')} + {c})"
        if self.chance(.5):
            fs = [total() for _ in range(self.p(1, 2, 2, 3))]
            f = "*".join(x + self.p("", "", "**2", "**3") for x in fs)
            return f"expand({f})" if self.chance(.7) else f
        return total()

    def ratio(self, names="x"):
        return f"({self.poly(names, 2)})/({self.poly(names, 2)})"

    # -- the kinds of problems

    def diff(self):
        d = self.p(1, 2, 2, 3)
        e = self.p(self.e(d), self.e(d), self.e(d), self.ratio(),
                   f"Integral({self.e(1)}, (x, {self.e(1)}, {self.e(1)}))",
                   f"Sum({self.e(1)}, (k, 1, {self.p('n', 'oo', '4', 'x')}))",
                   f"Piecewise(({self.e(1)}, x > {self.num()}), ({self.e(1)}, True))",
                   f"Subs({self.e(1)}, x, {self.e(1)})", f"f({self.e(1)}, g(x))",
                   f"Matrix([[{self.e(1)}, {self.e(1)}]])",
                   f"Derivative(f({self.e(1)}), x)")
        how = self.p("x", "x", "x", "x, 2", "x, y", "x, 3", "(x, 2), y", "y", "x, x",
                     "f(x)", "x, n", "x, 0")
        return self.p(f"diff({e}, {how})", f"diff({e}, {how})", f"({e}).diff({how})",
                      f"Derivative({e}, {how})", f"Derivative({e}, {how}).doit()",
                      f"diff({e}, {how}, evaluate=False)",
                      f"idiff({self.poly('xy', 2)}, y, x{self.p('', ', 2')})")

    def expand(self):
        d = self.p(2, 3, 3, 4)
        e = self.p(self.e(d), self.e(d), self.poly("xy", 3), f"({self.e(2)})**{self.p('2', '3', '4', 'n')}",
                   f"sin({self.poly('xy', 1)})", f"exp({self.e(2)})", f"log({self.e(2)})")
        hint = self.p("", "", "", ", trig=True", ", complex=True", ", force=True",
                      ", deep=False", ", func=True", ", modulus=3", ", frac=True",
                      ", numer=True", ", denom=True", ", power_base=False",
                      ", power_exp=False", ", mul=False", ", log=False",
                      ", multinomial=False", ", basic=False")
        name = self.p("expand_mul", "expand_log", "expand_trig", "expand_func",
                      "expand_complex", "expand_power_base", "expand_power_exp",
                      "expand_multinomial")
        return self.p(f"expand({e}{hint})", f"expand({e}{hint})", f"({e}).expand({hint[2:]})",
                      f"{name}({e})")

    def factor(self):
        names = self.p("x", "x", "xy", "xyz")
        e = self.p(self.poly(names), self.poly(names), self.ratio(names),
                   self.e(2), f"{self.poly(names, 2)} + {self.poly(names, 2)}")
        opt = self.p("", "", "", "", ", extension=sqrt(2)", ", extension=I", ", gaussian=True",
                     ", modulus=5", ", modulus=2", ", deep=True", ", frac=True",
                     ", extension=True", ", extension=[sqrt(2), sqrt(3)]", ", expand=False")
        return f"factor({e}{opt})"

    def polys(self):
        names = self.p("x", "x", "xy")
        f, g = self.poly(names, 3), self.poly(names, 3)
        gens = ", ".join(names)
        one = self.p("factor_list", "sqf", "sqf_list", "factor_terms", "cancel", "together",
                     "apart", "horner", "content", "primitive", "sqf_part", "sqf_norm",
                     "ground_roots", "Poly", "monic", "LC", "LM", "LT", "degree_list",
                     "total_degree", "discriminant", "real_roots", "nroots", "roots",
                     "count_roots", "decompose", "all_roots", "degree", "gff_list",
                     "ratsimp", "numer", "denom", "fraction", "radsimp", "RootOf0",
                     "intervals", "is_zero_dimensional", "poly", "symmetrize")
        two = self.p("gcd", "lcm", "div", "rem", "quo", "pdiv", "prem", "resultant",
                     "subresultants", "gcdex", "half_gcdex", "invert", "cofactors",
                     "terms_gcd", "cancel", "compose", "exquo", "pquo", "groebner")
        if one == "RootOf0":
            return f"RootOf({f}, {self.p('0', '1', '-1')}){self.p('', '.evalf()', '.n(5)')}"
        opt = self.p("", "", "", f", {gens}", ", x", ", domain=QQ", ", modulus=3")
        if self.chance(.55):
            f = self.p(f, f, f, self.ratio(names))
            return f"{one}({f}{opt})"
        if two == "groebner":
            return f"groebner([{f}, {g}], {gens}{self.p('', ', order=' + repr('grevlex'))})"
        if two == "cancel":
            return f"cancel(({f})/({g}){opt})"
        return f"{two}({f}, {g}{opt})"

    def domains(self):
        """Factoring, gcds, resultants and Groebner bases over several domains."""
        names = self.p("x", "x", "xy", "xyz")
        gens = ", ".join(names)
        root = self.p("sqrt(2)", "sqrt(3)", "I", "sqrt(-3)", "2**(1/3)", "sqrt(2) + I")
        opt = self.p(", domain=ZZ", ", domain=QQ", ", domain=QQ", *(f", modulus={p}" for p in (2, 3, 5, 7, 11, 101)),
                     f", extension={root}", f", extension={root}", ", gaussian=True", ", domain=ZZ_I",
                     ", domain=QQ.frac_field(a)", ", domain=ZZ[a]", "")

        def one(deg):
            def term():
                c = self.p("", "", "-", "2*", "3*", "-5*", "7*", "12*")
                if "extension" in opt and self.chance(.3):
                    c = f"({root})*"
                if "a" in opt[-3:] and self.chance(.4):
                    c = self.p("a*", "(a + 1)*", "a**2*")
                return c + "*".join(f"{n}**{self.r.randint(0, deg)}" for n in names)
            return f"({self.many(term, 1, 4, ' + ')} + {self.p(1, 1, -1, 2, 3, -6, 0)})"
        rational = opt in (", domain=QQ", "") and self.chance(.3)
        common, deg = one(2), 3 if len(names) == 1 else 1
        f, g = (f"expand({self.p(1, 1, 2, '1/2') if rational else 1}*{one(deg)}*{c})"
                for c in (self.p(common, one(2)), self.p(common, "1")))
        what = self.p("factor_list", "factor_list", "factor", "gcd", "gcd", "lcm", "cofactors", "resultant", "resultant",
                      "subresultants", "discriminant", "sqf_list", "sqf_norm", "div", "pdiv", "gcdex", "groebner",
                      "groebner", "groebner", "reduced", "sturm", "invert", "compose", "decompose", "cancel", "method",
                      "irreducible")
        if what in ("factor_list", "factor", "sqf_list", "sqf_norm", "sturm", "decompose", "discriminant"):
            return f"{what}({f}, {gens}{opt})"
        if what == "irreducible":
            return f"Poly({one(4)}, {gens}{opt}).{self.p('is_irreducible', 'is_sqf', 'factor_list()', 'sqf_part()')}"
        if what == "method":
            name = self.p("gcd", "resultant", "prem", "quo", "lcm", "cofactors", "intersect", "half_gcdex")
            return f"Poly({f}, {gens}{opt}).{name}(Poly({g}, {gens}{opt}))"
        if what in ("groebner", "reduced"):
            order = self.p("", ", order='grlex'", ", order='grevlex'", ", order='lex'")
            eqs = f"[{self.many(lambda: one(2), 2, 3)}]"
            if what == "reduced":
                return f"reduced({f}, {eqs}, {gens}{opt}{order})"
            return f"groebner({eqs}, {gens}{opt}{order}{self.p('', '', ', method=' + repr('f5b'))})"
        return f"{what}({f}, {g}, {gens}{opt})"

    def collect(self):
        e = self.p(self.e(3), self.poly("xy"), f"expand({self.poly('xya', 2)})")
        return self.p(
            f"collect({e}, {self.p('x', 'y', '[x, y]', 'sin(x)', 'exp(x)', 'x**2', 'f(x)')})",
            f"collect_const({e})", f"rcollect({e}, x)", f"collect({e}, x, factor)",
            f"collect({e}, x, evaluate=False)", f"collect_sqrt({e})",
            f"({e}).coeff(x{self.p('', ', 2', ', 0', ', -1')})", f"({e}).as_coefficients_dict()",
            f"Poly({e}, x).all_coeffs()", f"({e}).as_independent(x)", f"({e}).as_numer_denom()",
            f"({e}).as_coeff_Mul()", f"({e}).as_real_imag()", f"({e}).as_base_exp()",
            f"({e}).as_powers_dict()", f"({e}).as_ordered_terms()", f"({e}).as_poly()",
            f"({e}).normal()", f"({e}).round(2)", f"({e}).as_coeff_exponent(x)",
            f"({e}).extract_multiplicatively({self.e(1)})", f"({e}).args",
            f"({e}).is_polynomial(x)", f"({e}).is_rational_function(x)", f"count_ops({e})",
            f"({e}).is_real", f"({e}).is_positive", f"({e}).is_zero", f"({e}).primitive()",
            f"({e}).could_extract_minus_sign()", f"({e}).equals({self.e(2)})",
            f"({e}).has({self.e(1)})", f"({e}).is_algebraic_expr()", f"({e}).as_content_primitive()",
            f"({e}).as_ordered_factors()", f"({e}).is_constant()", f"({e}).conjugate()")

    def subs(self):
        d = self.p(2, 2, 3)
        e = self.e(d)
        return self.p(
            f"({e}).subs(x, {self.e(1)})", f"({e}).subs({self.e(1)}, {self.e(1)})",
            f"({e}).subs([(x, {self.e(1)}), (y, {self.e(1)})])",
            f"({e}).subs({{x: {self.e(1)}, y: x}}, simultaneous=True)",
            f"({e}).xreplace({{x: {self.e(1)}}})", f"({e}).replace(sin, cos)",
            f"({e}).evalf(subs={{x: {self.num()}, y: {self.num()}, a: 2, n: 3}})",
            f"({e}).subs({{x: {self.num()}, y: {self.num()}, a: 2, n: 3, k: 1, p: 2, t: 1}})"
            + self.p("", ".evalf()", ".n(30)", ".n(5)", ".simplify()"),
            f"({e}).rewrite({self.p('exp', 'cos', 'sin', 'tan', 'log', 'gamma', 'Piecewise', 'sqrt')})",
            f"N({e}, {self.p(5, 15, 20, 40)})", f"nsimplify({e}, rational=True)")

    def eq(self, d=1):
        k = self.r.random()
        if k < .3:
            return self.poly("x", self.p(1, 2, 2, 3, 4))
        if k < .4:
            return self.ratio()
        if k < .5:
            return f"Eq({self.e(d)}, {self.e(1)})"
        if k < .65:
            f = self.p("sin(x)", "cos(x)", "exp(x)", "log(x)", "tan(x)", "sqrt(x)", "2**x",
                       "sqrt(x + 1)", "Abs(x)", "sin(2*x)")
            return f"{self.poly('x', 2)}".replace("x", f"({f})")
        if k < .8:
            return self.p("a*x**2 + b*x + c", "a*x + b", "x**2 - a", "x**3 - a*x", "x*y - a",
                          "exp(a*x) - b", "a**x - b", "log(x, a) - 2", "x**n - a",
                          "sqrt(x + a) - x", "sqrt(x) + sqrt(x + 1) - 3", "Abs(x - 1) - 2",
                          "1/x + 1/(x + 1) - a", "a/x - b", "x + 1/x - a")
        return f"{self.e(d)} - ({self.e(1)})"

    def rel(self):
        return f"{self.poly('x', 2)} {self.p('<', '<=', '>', '>=')} {self.p('0', '1', '2')}"

    def lin(self, names):
        s = " + ".join(f"{self.p('1', '2', '-1', '3', '0', 'a', '-2', '1/2')}*{v}" for v in names)
        return f"{s} - {self.p('1', '2', '0', '5', 'b', '-3')}"

    def solve(self):
        e, d = self.eq(), self.eq(2)
        dom = self.p("", "", ", S.Reals", ", Interval(0, 5)", ", S.Integers")
        two = f"[{self.lin('xy')}, {self.lin('xy')}]"
        three = f"[{self.lin('xyz')}, {self.lin('xyz')}, {self.lin('xyz')}]"
        nl = f"[{self.poly('xy', 2)}, {self.lin('xy')}]"
        return self.p(
            f"solve({e}, x)", f"solve({e}, x)", f"solve({e}, x)", f"solve({d}, x)",
            f"solve({e}, x, dict=True)", f"solve({e})", f"solve({two}, [x, y])",
            f"solve({two}, [x, y], dict=True)", f"solve({three}, [x, y, z])",
            f"solve({nl}, [x, y])", f"solve({self.rel()}, x)",
            f"solve({e}, x, set=True)", f"solve([{e}, x > 0], x)",
            f"solveset({e}, x{dom})", f"solveset({e}, x{dom})", f"solveset({d}, x{dom})",
            f"solveset({self.rel()}, x, S.Reals)", f"linsolve({two}, [x, y])",
            f"linsolve({three}, (x, y, z))", f"nonlinsolve({nl}, [x, y])",
            f"solve_linear({e})", f"roots({self.poly('x', 4)}, x)",
            f"solve_univariate_inequality({self.rel()}, x)",
            f"reduce_inequalities([{self.rel()}, {self.rel()}], x)",
            f"solve_poly_system([{self.poly('xy', 2)}, {self.poly('xy', 1)}], x, y)",
            f"nsolve({e}, x, {self.p('1', '0.5', '2', '-1')})", f"checksol({e}, x, {self.num()})",
            f"dsolve(f(x).diff(x) - {self.p('f(x)', 'x*f(x)', 'x', 'f(x)**2', 'f(x) + x', 'sin(x)')})",
            f"dsolve(f(x).diff(x, 2) + {self.num()}*f(x).diff(x) + {self.num()}*f(x))",
            f"rsolve(f(n + 1) - {self.num()}*f(n) - {self.num()}, f(n))",
            f"solve_undetermined_coeffs(Eq(a*x + b*x + c, {self.lin('x')}), [a, b, c], x)")

    def entry(self):
        return self.p(*["1", "2", "-1", "0", "0", "3", "4", "-2", "1/2", "5", "7"] * 3,
                      "x", "x", "y", "a", "x + 1", "x**2", "sqrt(2)", "I", "0.5", self.e(1))

    def mat(self, rows, cols, numbers=False):
        def item():
            return self.p("1", "2", "-1", "0", "3", "-2", "4", "5", "1/2") if numbers else self.entry()
        body = ", ".join("[" + ", ".join(item() for _ in range(cols)) + "]" for _ in range(rows))
        return f"{self.p('Matrix', 'Matrix', 'Matrix', 'ImmutableMatrix')}([{body}])"

    def matrix(self):
        n, m = self.p(1, 2, 2, 2, 3, 3, 4), self.p(1, 2, 3, 3, 4)
        num = self.chance(.5)
        s, t, w = self.mat(n, n, num), self.mat(n, n, num), self.mat(n, m, num)
        v = self.mat(n, 1, num)
        one = self.p("det()", "inv()", "rref()", "rank()", "T", "H", "C", "trace()", "adjugate()",
                     "charpoly()", "charpoly(x)", "cofactor_matrix()", "LUdecomposition()",
                     "QRdecomposition()", "is_symmetric()", "norm()", "norm(1)", "is_diagonal()",
                     "is_upper", "is_square", "shape", "tolist()", "as_real_imag()", "nullspace()",
                     "rowspace()", "columnspace()", "minor(0, 0)", "echelon_form()", "vec()",
                     "vech()", "row(0)", "col(-1)", "free_symbols", "cofactor(0, 0)",
                     "det(method='berkowitz')", "det(method='lu')", "inv(method='LU')",
                     "inv(method='ADJ')", "is_hermitian", "is_nilpotent()", "expand()",
                     "applyfunc(sin)", "applyfunc(factor)", "as_immutable()", "values()",
                     "is_zero_matrix", "is_symbolic()", "diagonal()", "rot90()", "pinv()",
                     "has(x)", "evalf()", "n(3)", "diff(x)", "subs(x, 2)", "simplify()",
                     "is_lower", "is_Identity", "atoms(Symbol)", "rref(pivots=False)",
                     "upper_triangular()", "lower_triangular(-1)", "reshape(1, 0)", "copy()",
                     "cholesky()", "LDLdecomposition()", "is_positive_definite", "doit()",
                     "todok()", "is_anti_symmetric()", "irregular(2, 3)", "permute([[0, 0]])")
        return self.p(
            f"{s}.{one}", f"{s}.{one}", f"{s}.{one}", f"{s}.{one}", f"{w}.{one}", f"{w}.{one}",
            f"{s}*{t}", f"{s} + {t}", f"{s}*{w}", f"{s}**{self.p('2', '3', '-1', '0', '-2')}",
            f"{s} - {self.e(1)}*{t}", f"{w}*{self.e(1)}", f"{w}/{self.e(1)}", f"{s}.LUsolve({v})",
            f"{s}.solve({v})", f"{s}.gauss_jordan_solve({v})", f"{w}.row_join({v})",
            f"Matrix.hstack({s}, {w})", f"Matrix.vstack({s}, {t})", f"{s}.col_join({t})",
            f"{v}.dot({v})", f"{self.mat(3, 1)}.cross({self.mat(3, 1)})", f"{s} == {t}",
            f"diag({self.e(1)}, {self.num()}, {s})", f"{w}[{self.p('0', '-1', '0, 0', ':, 0', '0, :', '1:, :')}]",
            f"eye({n}) + {s}", f"zeros({n}, {m}) + {w}", f"ones({n})*{w}",
            f"Matrix([{self.e(2)}, {self.e(1)}]).jacobian([x, y])", f"hessian({self.e(2)}, [x, y])",
            f"kronecker_product({s}, {t})", f"{s}.{self.p('row_swap', 'col_swap')}(0, -1)",
            f"{s}.row_insert(1, {self.mat(1, n, num)})", f"{s}.extract([0], [0, 0])",
            f"wronskian([{self.e(1)}, {self.e(1)}], x)", f"{s}.multiply_elementwise({t})",
            f"Matrix({n}, {m}, lambda i, j: i {self.p('+', '*', '-')} {self.p('j', 'x', '2*j')})",
            f"det({s})", f"trace({s})", f"{s}.row_del(0)", f"GramSchmidt([{v}, {v}])",
            f"MatrixSymbol('A', {n}, {n})*{s}", f"Transpose({w}).doit()", f"Inverse({s}).doit()",
            f"Determinant({s})", f"BlockMatrix([[{s}, {w}]])", f"{s}.QRsolve({v})")

    # -- text in, text out

    def number_text(self):
        r = self.r
        n = r.randint(0, 10 ** self.p(1, 2, 3, 12, 25))
        return self.p(f"{n}", f"{n}.", f"{n}.{r.randint(0, 999)}", f".{n}", f"{n}e{r.randint(-20, 20)}",
                      f"{n}.5E-{r.randint(0, 400)}", hex(n), bin(n), oct(n), f"{n:_}", f"{n}j",
                      f"{n}.25J", f"0.{n}[3]", f"{n}/{r.randint(0, 40)}", f"0{n}", f"-{n}",
                      f"{n / 7}", f"{n * 1.1e-9}", f"{n}.0")

    def source(self, d=2):
        """An expression as people type it."""
        if d <= 0:
            return self.p(self.number_text(), "x", "y", "alpha", "x1", "x_1", "beta_2", "xy", "pi",
                          "e", "E", "I", "i", "oo", "foo", "lamda", "Q", "N", "S", "theta", "abc",
                          "zoo", "nan", "True", "None", "x'", "x''", "Gamma", "O", "2x", "3 x", "C")

        def a():
            return self.source(d - 1)
        op = self.p("+", "-", "*", "/", "**", "^", " ", "", "//", "%", " + ", " - ", "*-", "<", ">=",
                    "==", "=", "!=", "&", "|", ">>", "<<", ",", " and ", " or ", "@", "- -")
        return self.p(
            f"{a()}{op}{a()}", f"{a()}{op}{a()}", f"{a()}{op}{a()}", f"({a()}){op}({a()})",
            f"({a()})({a()})", f"{self.fun()}({a()})", f"{self.fun()} {a()}", f"{self.fun()}{a()}",
            f"{self.fun()}**2 {a()}", f"{self.fun()}^2({a()})", f"{a()}!", f"{a()}!!", f"-{a()}",
            f"~{a()}", f"|{a()}|", f"[{a()}, {a()}]", f"{{{a()}: {a()}}}", f"({a()},)", f"({a()}",
            f"{a()} if {a()} else {a()}", f"not {a()}", f"{{{a()}, {a()}}}", f"{a()}.diff(x)",
            f"lambda x: {a()}", f"{a()})", f"f({a()})", f"{self.p('x', 'y')}({a()})",
            f"Integral({a()}, x)", f"sqrt {a()}", f"{a()}(x + 1)", f"{a()}**{a()}")

    def parse(self):
        t = repr(self.source(self.p(1, 1, 2, 2, 3)))
        return self.p(
            f"sympify({t})", f"sympify({t})", f"S({t})", f"sympify({t}, evaluate=False)",
            f"sympify({t}, rational=True)", f"sympify({t}, convert_xor=False)",
            f"parse_expr({t})", f"parse_expr({t}, evaluate=False)",
            f"parse_expr({t}, transformations='all')", f"parse_expr({t}, transformations='all')",
            f"parse_expr({t}, transformations='implicit')", f"parse_expr({t}, {{'x': y}})",
            f"parse_expr({t}, transformations='all', evaluate=False)",
            f"sympify({t}, strict=True)", f"symbols({t})", f"symbols('x:3, y(1:4), {self.p('z', 'a:c', 'w2')}')",
            f"Rational({self.number_text()!r})", f"Float({self.number_text()!r})", f"Integer({self.number_text()!r})")

    def name(self):
        return self.p("alpha", "beta_1", "x_12", "x__2", "x_a_b", "Gamma", "xhat", "xdot_1", "vec_x",
                      "lamda", "x1", "alpha_beta", "omegabar", "a_{1}", "epsilon", "varphi", "Omega1",
                      "x_dot", "hbar", "R2D2", "xprime", "mathbf", "x^2", "theta__1_2", "aleph", "x y")

    def show(self):
        def sym():
            return f"Symbol({self.name()!r}{self.p('', '', '', ', positive=True', ', commutative=False')})"
        d = self.p(1, 2, 2, 3, 3)

        def a(d=1):
            return self.p(self.e(d), self.e(d), sym(), self.num())
        lims = self.p("x", "(x, 0, 1)", f"(x, {a()}, {a()})", "(x, a)", "x, y", "(x, 0, oo), (y, 0, x)")
        c = self.p(f"x > {self.num()}", f"Eq(x, {a()})", "x < y", f"Ne({a()}, 0)",
                   "And(x > 0, y > 0)", "Or(x < 1, x > 2)", "Not(Eq(x, y))")
        return self.p(
            self.e(d), self.e(d), f"sympify({json.dumps(self.e(d))}, evaluate=False)",
            f"sympify({json.dumps(self.e(d))}, evaluate=False)",
            f"sympify({json.dumps(self.e(2))}, evaluate=False)".replace("x", "Z"),
            f"{sym()}{self.p('*', '+', '**', '/')}{sym()} + {a()}", f"{sym()}**2*{sym()}",
            f"Integral({a(2)}, {lims})", f"Derivative({self.p('f(x)', 'f(x, y)', a(2))}, {self.p('x', '(x, 2)', 'x, y', '(x, n)')}, evaluate=False)",
            f"Sum({a(2)}, (k, {self.p('0', '1', 'a')}, {self.p('n', 'oo', '10')}))",
            f"Product({a(2)}, (k, 1, n))", f"Limit({a(2)}, x, {self.p('0', 'oo', 'a')}, {self.p('+', '-', '+-')!r})",
            f"Piecewise(({a()}, {c}), ({a()}, {self.p('True', c)}))", f"Eq({a(2)}, {a(1)})", c,
            f"Interval({self.p('0', '-oo', '1/2')}, {self.p('1', 'oo', 'pi')}, {self.p('True', 'False')}, {self.p('True', 'False')})",
            f"Union(Interval(0, 1), FiniteSet({self.many(a, 1, 3)}))", f"FiniteSet({self.many(a, 0, 3)})",
            f"ConditionSet(x, {c}, S.Reals)", f"ImageSet(Lambda(n, {a()}), S.Integers)",
            f"Lambda({self.p('x', '(x, y)')}, {a(2)})", f"Subs({a(2)}, {self.p('x', '(x, y)')}, {self.p('0', '(0, 1)')})",
            f"O({self.p('x', 'x**2', 'x**3*log(x)')}) + {a()}", self.mat(self.p(1, 2, 3), self.p(1, 2, 3)),
            f"[{self.many(a, 0, 3)}]", f"({self.many(a, 1, 3)},)", f"{{{a()}: {a()}, {sym()}: {a()}}}",
            f"Float({self.r.uniform(-1, 1) * 10 ** self.r.randint(-20, 20)!r}, {self.p(3, 15, 30)})*{a()}",
            f"UnevaluatedExpr({a()})*{a()}", f"Mul({a()}, {a()}, {a()}, evaluate=False)",
            f"Add({a()}, {a()}, {a()}, evaluate=False)", f"Pow({a()}, {a()}, evaluate=False)",
            f"Rational({self.r.randint(-50, 50)}, {self.r.randint(1, 50)})*{a()}",
            f"MatrixSymbol('A', 2, 2){self.p('', '.T', '**-1', '**2', '*2', '[0, 1]')}",
            f"exp({a(2)}, evaluate=False)", f"log({a(2)}, evaluate=False)",
            f"sqrt({a(2)}, evaluate=False)", f"root({a(2)}, {self.p('3', '4', 'n')}, evaluate=False)",
            f"latex({a(2)}, {self.p('mode=' + repr('inline'), 'fold_short_frac=True', 'mul_symbol=' + repr('dot'), 'ln_notation=True', 'inv_trig_style=' + repr('full'), 'fold_func_brackets=True', 'root_notation=False', 'order=' + repr('lex'), 'long_frac_ratio=1', 'itex=True, mode=' + repr('equation'), 'symbol_names={x: ' + repr('q') + '}', 'imaginary_unit=' + repr('j'), 'full_prec=True', 'decimal_separator=' + repr('comma'))})",
            f"pretty({a(2)}, {self.p('use_unicode=False', 'use_unicode=False', 'order=' + repr('rev-lex'), 'wrap_line=False', 'use_unicode_sqrt_char=False', 'num_columns=30')})",
            f"sstr({a(2)}, {self.p('order=' + repr('lex'), 'full_prec=True', 'sympy_integers=True', 'abbrev=True')})",
            f"srepr({a(2)})", f"{self.p('ccode', 'fcode', 'pycode', 'jscode', 'mathematica_code', 'octave_code', 'mathml', 'julia_code', 'cxxcode', 'rust_code', 'python')}({a(2)})")

    def simple(self):
        """What a homework program asks besides."""
        e = self.e(self.p(1, 2, 2, 3))
        n, m = self.r.randint(-5, 500), self.r.randint(1, 60)
        return self.p(
            f"integrate({self.poly('x', 3)}, x)", f"integrate({self.poly('x', 3)}, (x, {self.num()}, {self.num()}))",
            f"integrate({self.e(1)}, x)", f"integrate({self.ratio()}, x)", f"summation({self.poly('k', 2)}, (k, 1, n))",
            f"factorint({n * m})", f"divisors({n})", f"isprime({n})", f"nextprime({n})", f"igcd({n}, {m})",
            f"ilcm({n}, {m})", f"totient({m})", f"primefactors({n})", f"mod_inverse({n}, {m})",
            f"Rational({n}, {m}).round(3)", f"continued_fraction(Rational({n}, {m}))",
            f"nsimplify({self.r.random():.6f}, tolerance=0.001)", f"nsimplify({self.r.random() * 3!r})",
            f"simplify({e})", f"Point({n}, {m}).distance(Point({self.num()}, {self.num()}))",
            f"Line(Point(0, {m}), Point({n}, 1)).slope", f"Circle(Point(0, {m}), {self.num()}).equation()",
            f"radsimp(1/({self.p('sqrt(2)', 'sqrt(3)', 'sqrt(x)')} + {self.p('1', 'sqrt(5)', 'y', 'sqrt(2)')}))",
            f"interpolate([{self.many(self.num, 2, 4)}], x)", f"Interval({n}, 600).intersect(Interval({m}, {self.p('oo', '100')}))",
            f"FiniteSet({n}, {m}) - FiniteSet({m})", f"binomial({m}, {n % 7})", f"trigsimp({e})", f"sqrtdenest(sqrt({m} + {n % 9}*sqrt({self.p(2, 3, 5)})))",
            f"to_cnf({self.p('x & (y | z)', 'Not(x & y) | z', 'x >> y', 'Equivalent(x, y)')})",
            f"simplify_logic({self.p('(x & y) | (x & ~y)', 'x ^ y', '(x | y) & (x | z)', '~(x | y)')})",
            f"({n} + {self.num()})**{self.p('1/2', '-1', '3', '1/3', 'x')}", f"bernoulli({m})", f"fourier_series(x, (x, -{m}, {m})).truncate(2)",
            f"satisfiable({self.p('x & ~x', 'x & y', 'x | y')})", f"piecewise_fold(Piecewise((x, x < {n}), (y, True))*{e})")

    # -- calculus, and the areas around it

    def smooth(self):
        """What a calculus exercise has: short, of elementary functions."""
        c = self.p("2", "3", "1/2", "5", "a", "-1", "pi")
        f = self.p("sin", "cos", "tan", "exp", "log", "sqrt", "atan", "asin", "sinh", "cosh")
        inner = self.p("x", "x", "x", f"{c}*x", "x**2", f"x + {c}", "1/x", "sqrt(x)")
        g = f"{f}({inner})"
        n = self.p("2", "3", "-1", "1/2", "-2")
        return self.p(
            g, g, f"x**{n}*{g}", f"x*{g}", f"{g}/x", f"{g}**{self.p('2', '3', '-1')}",
            f"{c}*{g} + x**{n}", f"{g}*{self.p('exp(x)', 'exp(-x)', 'sin(x)', 'cos(x)', 'log(x)')}",
            f"1/({g} + {c})", f"sqrt({self.p('1 - x**2', 'x**2 + 1', 'x**2 - a**2', 'a**2 + x**2', '2*x - x**2', 'x**2 + x + 1')})",
            f"x**{n}/sqrt({self.p('1 - x**2', 'x**2 + 4', 'x + 1', 'x**2 - 9')})", self.ratio(),
            f"({self.poly('x', 2)})*{g}", f"exp({self.p('-x**2', '-a*x**2', 'I*x', '-Abs(x)', 'x**2')})",
            f"1/(x**2 {self.p('+', '-')} {self.p('1', '4', 'a**2', '2')})", f"Abs({self.poly('x', 1)})",
            f"{self.p('sin', 'cos', 'tan', 'sec')}(x)**{self.p('2', '3', '4', '-2')}*{self.p('sin', 'cos', 'tan')}(x)**{self.p('1', '2', '3')}")

    def bound(self):
        return self.p("0", "0", "1", "2", "-1", "oo", "-oo", "pi", "pi/2", "a", "1/2", "E", "pi/4")

    def integral(self):
        e = self.smooth()
        two = f"{self.p('x*y', 'x + y', 'x**2*y', 'exp(x + y)', 'sin(x)*y', '1', 'x/y')}"
        return self.p(
            f"integrate({e}, x)", f"integrate({e}, x)", f"integrate({e}, x)",
            f"integrate({e}, (x, {self.bound()}, {self.bound()}))",
            f"integrate({e}, (x, {self.bound()}, {self.bound()}))",
            f"integrate({two}, (x, 0, {self.p('1', 'y', '2')}), (y, {self.p('0', '1')}, {self.p('1', '2', 'a')}))",
            f"Integral({e}, (x, {self.p('0', '1', '1/2')}, {self.p('2', '3')})).evalf()",
            f"Integral({e}, (x, 1, 3)).as_sum({self.p('2', '3', '4', 'n')}, {self.p('left', 'right', 'midpoint', 'trapezoid')!r})",
            f"integrate({self.rel()}, x)", f"Integral({e}, x).transform(x, {self.p('2*x', 'x + 1', 'x**2')})",
            f"integrate(Piecewise(({e}, x < 1), ({self.poly('x', 2)}, True)), (x, 0, 2))",
            f"integrate({e}, x, {self.p('manual=True', 'manual=True', 'heurisch=True', 'risch=False')})",
            f"line_integrate({self.p('x + y', 'x*y', 'x**2')}, Curve([{self.p('t', 'cos(t)', 't**2')}, {self.p('t', 'sin(t)')}], (t, 0, {self.p('1', 'pi', '2')})), [x, y])")

    def limit(self):
        e, g = self.smooth(), self.smooth()
        at = self.p("0", "0", "0", "oo", "oo", "-oo", "1", "a", "pi/2", "-1", "2")
        way = self.p("", "", "", ", '-'", ", '+'", ", '+-'")
        e = self.p(e, f"({e})/({g})", f"({e})*({g})", f"({e}) - ({g})", f"(1 + {self.p('1', 'a', '-2')}/x)**({self.p('x', '2*x', 'x**2')})",
                   self.ratio(), f"({self.p('sin(x) - x', '1 - cos(x)', 'exp(x) - 1', 'tan(x) - sin(x)', 'log(1 + x)')})/x**{self.p('1', '2', '3')}",
                   f"x**{self.p('x', '(1/x)', 'sin(x)')}", f"sqrt(x**2 + {self.p('x', '1', '3*x')}) - x", self.e(2))
        return self.p(f"limit({e}, x, {at}{way})", f"limit({e}, x, {at}{way})", f"limit({e}, x, {at}{way})",
                      f"Limit({e}, x, {at}{way}).doit()", f"limit_seq({self.ratio('n')}, n)",
                      f"continuous_domain({e}, x, S.Reals)", f"singularities({e}, x)",
                      f"is_increasing({self.poly('x', 3)}, Interval(0, 2))", f"periodicity({e}, x)",
                      f"function_range({self.p(self.poly('x', 2), 'sin(x)', 'exp(-x)', '1/x')}, x, {self.p('S.Reals', 'Interval(1, 3)')})",
                      f"stationary_points({self.poly('x', 3)}, x, S.Reals)", f"maximum({self.poly('x', 2)}, x, Interval(-1, 2))",
                      f"minimum({self.poly('x', 2)}, x, Interval(-1, 2))", f"is_convex({self.poly('x', 3)}, x)",
                      f"finite_diff_weights({self.p(1, 2)}, [{self.many(self.num, 2, 4)}], 0)")

    def series(self):
        e = self.p(self.smooth(), self.smooth(), f"({self.smooth()})*({self.smooth()})", self.ratio(), self.e(2))
        n = self.p(3, 4, 5, 6)
        return self.p(
            f"series({e}, x, 0, {n})", f"series({e}, x, 0, {n})", f"series({e}, x, {self.p('1', 'oo', 'a', 'pi')}, {n})",
            f"({e}).series(x, n={n}).removeO()", f"({e}).nseries(x, 0, {n})", f"({e}).as_leading_term(x)",
            f"({e}).leadterm(x)", f"residue({e}, x, {self.p('0', '0', '1', 'I', '-1')})", f"({e}).lseries(x)",
            f"fps({e}, x)", f"fps({e}, x).truncate({n})", f"fourier_series({e}, (x, -pi, pi)).truncate({self.p(1, 2, 3)})",
            f"({e}).aseries(x, {n})", f"O({e}, x)", f"O({e}, (x, oo))",
            f"sequence({self.poly('k', 2)}, (k, 0, 5)).coeff(2)", f"SeqPer((1, 2, {self.num()}), (n, 0, 10))[:4]")

    def sums(self):
        t = self.p("k", "k**2", "1/k", "1/k**2", "2**k", "x**k", "x**k/factorial(k)", "(-1)**k/k", "k*2**k", "binomial(n, k)",
                   "1/(k*(k + 1))", "a**k", "1/(k**2 + 1)", "sin(k)", "k*x**k", "(-1)**k", "1/2**k", "k**3 - k", "1/factorial(k)",
                   "log(k)", "cos(k*x)", "binomial(n, k)*x**k", "k/(k + 1)", "exp(-k)", "1/(2*k + 1)**2", self.ratio("k"))
        lo, hi = self.p("0", "1", "1", "2", "a"), self.p("n", "n", "oo", "oo", "10", "n - 1", "2*n")
        return self.p(
            f"summation({t}, (k, {lo}, {hi}))", f"summation({t}, (k, {lo}, {hi}))", f"Sum({t}, (k, {lo}, {hi})).doit()",
            f"product({t}, (k, 1, {hi}))", f"Sum({t}, (k, 1, oo)).is_convergent()", f"Sum({t}, (k, 1, oo)).is_absolutely_convergent()",
            f"Sum({t}, (k, 1, oo)).evalf()", f"Sum({t}, (k, 1, n)).{self.p('change_index(k, k + 1)', 'euler_maclaurin(2, 2)', 'reverse_order(k)', 'expand()', 'simplify()', 'diff(x)')}",
            f"Product({t}, (k, 1, 5)).doit()", f"gosper_sum({t}, (k, 0, n))", f"Sum({t}, (k, 1, 4), (n, 1, 3)).doit()",
            f"rsolve({{y(n): 0, y(0): 1}}, y(n))".replace("y(n): 0, y(0): 1", "").replace("{}", f"f(n + 2) - {self.num()}*f(n + 1) - {self.num()}*f(n)").replace("y(n)", "f(n)"),
            f"combsimp({self.p('binomial(n, k)*k', 'factorial(n)/factorial(n - 2)', 'binomial(n + 1, k + 1)/binomial(n, k)')})",
            f"gammasimp(gamma(x + {self.p('1', '2')})/gamma(x))", f"hyperexpand(hyper(({self.many(self.num, 1, 2)},), ({self.p('1', '2', '1/2')},), x))")

    def ode(self):
        y, r = "f(x)", self.p("0", "x", "sin(x)", "exp(x)", "1", "x**2", "exp(-x)", "cos(2*x)")
        a, b, c = self.num(), self.num(), self.p("1", "1", "x", "2", "x**2")
        first = self.p(
            f"{y}.diff(x) + {a}*{y} - {r}", f"x*{y}.diff(x) + {a}*{y} - {r}", f"{y}.diff(x) - x*{y}**{self.p('2', '-1', '3')}",
            f"{y}.diff(x) - ({y}/x + {self.p('1', '(f(x)/x)**2', 'x')})", f"{y}.diff(x) - {self.p('exp(f(x))', 'f(x)*(1 - f(x))', 'sin(x)*f(x)', 'cos(f(x))', 'x/f(x)')}",
            f"(2*x*{y} + 1) + (x**2 + 2*{y})*{y}.diff(x)", f"{y}.diff(x)**2 - {self.p('1', 'x', 'f(x)')}",
            f"{y}.diff(x) + {self.p('1/x', 'x', 'tan(x)')}*{y} - {r}")
        second = self.p(
            f"{c}*{y}.diff(x, 2) + {a}*{y}.diff(x) + {b}*{y} - {r}", f"{y}.diff(x, 2) + {a}*{y} - {r}",
            f"x**2*{y}.diff(x, 2) + {a}*x*{y}.diff(x) + {b}*{y} - {self.p('0', 'x', 'log(x)')}",
            f"{y}.diff(x, 3) - {a}*{y}", f"{y}.diff(x, 2) - {self.p('x', 'x**2')}*{y}")
        ics = self.p("", "", ", ics={f(0): 1}", ", ics={f(0): 1, f(x).diff(x).subs(x, 0): 0}", ", ics={f(1): 2}")
        return self.p(
            f"dsolve({first}, {y}{ics})", f"dsolve({first}, {y})", f"dsolve({second}, {y}{ics})", f"dsolve({second}, {y})",
            f"classify_ode({self.p(first, second)}, {y})", f"checkodesol({first}, dsolve({first}, {y}))",
            f"dsolve([f(x).diff(x) - {a}*f(x) - {b}*g(x), g(x).diff(x) - {self.num()}*f(x)], [f(x), g(x)])",
            f"dsolve(Eq({y}.diff(x), {self.p('x*y', 'f(x) + x', 'f(x)**2 + 1', 'x**2*f(x)')}))",
            f"ode_order({second}, {y})", f"pdsolve(f(x, y).diff(x) + {a}*f(x, y).diff(y) - {self.p('0', 'f(x, y)', 'x')})")

    def trig(self):
        t = self.p("sin(x)", "cos(x)", "tan(x)", "sin(2*x)", "cos(2*x)", "sin(x)**2", "cos(x)**2", "cot(x)", "sec(x)", "sinh(x)", "cosh(x)")
        u = self.p("sin(x)", "cos(x)", "cos(x)**2", "sin(y)", "cos(y)", "sin(3*x)", "tan(x)**2", "1", "cos(x)**4", "exp(I*x)", "cosh(x)**2")
        e = self.p(f"{t} {self.p('+', '-')} {u}", f"{t}*{u}", f"{t}/({u})", f"({t} + {u})**2", f"({t}*{u} + {self.p('1', 'cos(x)', 'sin(x)**2')})/{self.p('cos(x)', 'sin(x)', '2')}")
        v = self.p("0", "1/2", "1", "sqrt(2)/2", "-1", "-1/2", "sqrt(3)/2")
        q = f"{self.p('sin', 'cos', 'tan', 'sec', 'cot', 'csc')}({self.p('pi/3', 'pi/4', '5*pi/6', 'pi/12', '7*pi/6', 'pi/5', '-pi/8', '11*pi/12', '100*pi/3', 'pi/24')})"
        i = f"{self.p('asin', 'acos', 'atan', 'acot', 'asec', 'acsc')}({self.p('1/2', '1', 'sqrt(3)', '-1/2', 'sqrt(2)/2', '2', '0', 'x', 'sin(x)', '(sqrt(5) - 1)/4')})"
        return self.p(
            f"trigsimp({e})", f"trigsimp({e})", f"simplify({e})", f"simplify({e})", f"expand_trig({e})", f"fu({e})",
            f"solve({e} - {v}, x)", f"solveset({e} - {v}, x, {self.p('S.Reals', 'Interval(0, 2*pi)', 'S.Complexes')})", f"solve({t} - {v}, x)",
            f"solveset({t} - {v}, x, {self.p('S.Reals', 'Interval(0, 2*pi)')})", q, i, f"{q}.rewrite(sqrt)", f"({e}).rewrite({self.p('exp', 'tan', 'sin', 'cos')})",
            f"trigsimp({e}, method={self.p('groebner', 'combined', 'fu', 'old')!r})", f"({e}).subs(x, {self.p('pi/6', 'pi/4', 'pi/2', 'pi', '2*pi/3')})",
            f"exptrigsimp({self.p('exp(I*x) + exp(-I*x)', 'exp(x) - exp(-x)', '(exp(x) - exp(-x))/(exp(x) + exp(-x))')})", f"{self.p('sin', 'cos', 'tan')}({i})")

    # -- the printers

    def applied(self, d=0):
        """A function class of SymPy's with arguments of its number."""
        import sympy

        if self.classes_of_functions is None:
            found = [n for n in sorted(sympy.functions.__all__) if isinstance(getattr(sympy, n, None), sympy.core.function.FunctionClass)
                     and n not in ("Piecewise", "Function")]
            Problems.classes_of_functions = [(n, sorted(map(int, a)) if (a := getattr(sympy, n).nargs) and a.is_finite_set else [1, 2, 3])
                                  for n in found]
        name, counts = self.p(*self.classes_of_functions)
        args = ", ".join(self.e(d) for _ in range(self.p(*counts)))
        return f"{name}({args}{self.p('', '', ', evaluate=False')})"

    def printed(self):
        """What a printer may get: all kinds of expressions, and some more."""
        a, b = (self.p(self.e(1), self.e(1), self.e(0), self.applied()) for _ in range(2))
        sym = self.p("x", "y", "Symbol('x_1')", "Symbol('lamda')", "Symbol('if')", "Symbol('beta_1', real=True)")
        rel = f"{self.p('Eq', 'Ne', 'Lt', 'Le', 'Gt', 'Ge')}({a}, {b}, evaluate=False)"
        A = self.p("MatrixSymbol('A', 2, 2)", "MatrixSymbol('A', 3, 3)", "MatrixSymbol('M', n, n)")
        i = "Idx('i', 3)"
        return self.p(
            self.e(2), self.e(2), self.e(3), self.applied(), self.applied(1), self.applied(1), f"{self.applied()}*{self.applied()}",
            f"{self.applied()}**{self.p('2', '-1', 'x', '1/2', '-1/2', 'n')}", f"{a}/{self.applied()}", rel,
            f"sympify({json.dumps(self.e(2))}, evaluate=False)", f"sympify({json.dumps(self.e(3))}, evaluate=False)",
            f"Mul({a}, {b}, {self.num()}, evaluate=False)", f"Add({a}, {b}, {self.num()}, evaluate=False)", f"Pow({a}, {b}, evaluate=False)",
            f"Mul({a}, Pow({b}, -1, evaluate=False), evaluate=False)", f"Mul({self.num()}, Pow({self.num()}, {self.num()}, evaluate=False), {a}, evaluate=False)",
            f"Piecewise(({a}, x {self.p('<', '>', '<=')} {self.num()}), ({b}, {self.p('True', 'y > 0', 'Eq(x, y)')}))",
            f"Piecewise(({a}, And(x > 0, y < 1)), ({b}, Or(x < 0, Eq(y, 0))), (0, True))", f"{self.p('And', 'Or', 'Xor', 'Implies', 'Nand', 'Equivalent')}({rel}, x > {self.num()})",
            f"Not({rel})", f"ITE(x > 0, {a}, {b})", self.p("x & y | ~z", "x >> y", "true", "false", "~(x & y)", "x ^ y"),
            f"Integral({a}, {self.p('x', '(x, 0, 1)', '(x, 0, 1), (y, 0, x)', '(x, a)')})", f"Sum({a}, (k, {self.p('0', '1')}, {self.p('n', '10', 'oo')}))",
            f"Product({a}, (k, 1, n))", f"Derivative({self.p('f(x)', 'f(x, y)', a, 'f(2*x)')}, {self.p('x', '(x, 2)', 'x, y')}, evaluate=False)",
            f"Limit({a}, x, 0)", f"Subs(Derivative(f(x), x), x, {self.num()})", self.mat(self.p(1, 2, 3), self.p(1, 2, 3)), f"ImmutableMatrix([[{a}, {b}]])",
            f"SparseMatrix([[0, {a}], [{b}, 0]])", A, f"{A}.T", f"{A}**-1", f"{A}*{A}", f"{a}*{A} + {A}", f"{A}[0, 1]", f"{A}**2", f"Trace({A})", f"Determinant({A})",
            f"{A}[0, 0] + {a}", f"HadamardProduct({A}, {A})", f"Identity(2)", "ZeroMatrix(2, 3)", "BlockMatrix([[Identity(2), ZeroMatrix(2, 2)]])",
            f"IndexedBase('b')[{i}]*{a}", f"IndexedBase('b', shape=(3, 4))[{i}, Idx('j', 4)]", f"NDimArray([[{a}, {b}], [1, 2]])",
            f"Lambda(({self.p('x,', 'x, y')}), {a})", f"Tuple({a}, {b})", f"[{a}, {b}]", f"({a}, {b})", f"{{{sym}: {a}}}", f"FiniteSet({a}, {b})",
            f"Interval(0, {self.p('1', 'oo')}, True)", "S.Reals", "Range(0, 10, 2)", f"Contains(x, {self.p('Interval(0, 1)', 'S.Integers', 'S.Reals')})",
            f"{sym} + {a}", f"{sym}*{a}", f"Float('{self.r.uniform(-9, 9) * 10 ** self.p(0, 0, 5, -7, 20)!r}', {self.p(5, 15, 17, 30)})", f"Rational({self.r.randint(-50, 50)}, 7)*{a}",
            f"Dummy('d')", f"Wild('w')", self.p("oo", "-oo", "nan", "zoo", "I", "pi", "E", "GoldenRatio", "Catalan", "EulerGamma", "TribonacciConstant"),
            f"Assignment({sym}, {a})", f"Mod({a}, {b}, evaluate=False)", f"UnevaluatedExpr({a})/{b}", f"O(x**2) + {a}", f"Poly({self.poly('x', 3)}, x)",
            f"{self.p('Max', 'Min')}({a}, {b}, {self.num()})", f"({a}) % ({b})", f"KroneckerDelta(x, {self.p('y', '1')})", f"sign({a}, evaluate=False)", f"Heaviside(x, {self.num()})")

    def exotic(self):
        """An object of a class that only some printers know."""
        a, b = (self.p(self.e(1), self.e(0), self.num(), self.var()) for _ in range(2))
        k, m, n = (self.p("0", "1", "2", "3", "n", "k") for _ in range(3))
        S = self.p("Interval(0, 1)", "Interval.open(a, oo)", "S.Integers", "S.Naturals", "S.Reals", "S.Complexes", "S.EmptySet", "FiniteSet(1, x)", "Range(0, 7, 3)", "Range(n)")
        A = self.p("MatrixSymbol('A', 2, 2)", "MatrixSymbol('A_1', n, n)", "Identity(2)", "MatrixSymbol('C', 2, 2)")
        B = self.p("MatrixSymbol('B', 2, 2)", "ZeroMatrix(2, 2)", "OneMatrix(2, 2)", "Matrix([[1, x], [y, 2]])")
        N = "ReferenceFrame('N')"
        C = "CoordSys3D('C')"
        v = f"({a}*{N}.x + {b}*{self.p(N + '.y', N + '.z', N + '.x')})"
        w = f"({a}*{C}.i + {b}*{self.p(C + '.j', C + '.k', C + '.x*' + C + '.i')})"
        q = self.p(f"Ket({self.p(chr(39) + 'psi' + chr(39), a)})", f"Bra({self.p(chr(39) + 'phi' + chr(39), a)})", "Operator('A')", "Dagger(Operator('B'))", "JzKet(1, 0)", "JxBra(1/2, -1/2)",
                   "HermitianOperator('H')", "UnitaryOperator('U')", "JzKetCoupled(1, 0, (1, 1))", "Jz", "Jplus", "J2", "Qubit('010')", "QubitBra('1')", "IntQubit(5)", "X(0)", "CNOT(1, 0)", "H(1)", "T(0)",
                   "QFT(0, 2)", "BosonOp('a')", "FermionOp('c')", "BosonFockKet(1)", "SigmaZ()", "SigmaX('s')", "OuterProduct(Ket('a'), Bra('b'))", "InnerProduct(Bra('b'), Ket('a'))",
                   "Rotation(a, 0, 1)", "XKet()", "PxBra()", "Density([Ket('a'), 1])", "IdentityOperator()", "TimeDepKet('psi', 't')", "Wavefunction(x**2, x)", "UGate((0,), Matrix([[1, 0], [0, 1]]))")
        r = self.p("Operator('A')", "Operator('B')", q)
        var = self.p("Variable('v', type=float64)", "Variable('w')", "Variable('i', type=integer)", "Pointer('p')", "Element('m', (1, 2))")
        code = self.p(
            f"Declaration({var})", f"Declaration(Variable(x, value={a}, type=real))", f"For(k, Range(0, {self.num()}), [Assignment(x, {a})])", f"While(x < {self.num()}, [Assignment(x, {a}), break_])",
            f"CodeBlock(Assignment(x, {a}), Assignment(y, {b}))", f"FunctionPrototype(real, 'g', [{var}])", f"FunctionDefinition(real, 'g', [Variable(x, type=real)], [Return({a})])", f"FunctionCall('g', [{a}])",
            f"AddAugmentedAssignment(x, {a})", f"aug_assign(x, {self.p(chr(39) + '*' + chr(39), chr(39) + '-' + chr(39), chr(39) + '/' + chr(39))}, {b})", f"Return({a})", f"Print([{a}, {b}])", "Comment('a note')",
            "QuotedString('text')", "Scope([Assignment(x, 1)])", "Stream('stderr')", "none", "float64", "complex64", "int16", "FloatType('own', 80, nmant=63, nexp=15)", var, "break_", "continue_",
            f"Assignment({var}, {a})", "Str('s')")
        T = "TensorIndexType('L', dummy_name='L')"
        i0, i1 = (f"{self.p('', '-')}TensorIndex('{n}', {T})" for n in "ij")
        H = f"TensorHead('H', [{T}, {T}])"
        return self.p(
            # matrix expressions
            f"({A} + {B})", f"{A}*{B}", f"({A} + {B})*{B}", f"({A}*{B}).T", f"({A} + {B})**2", f"({A}*{B}).I", f"Inverse({A} + {B})" if "Matrix(" not in B else f"Inverse({A})", f"Adjoint({A}*{A})", f"KroneckerProduct({A}, {B})", f"HadamardProduct({A}, {A} + {B})",
            f"HadamardPower({A}, {a})", f"{a}*{A} - {b}*{B}", f"Trace({A} + {B})", f"Determinant({A}*{A})", f"{A}[{m}, {n}]" if "Identity" not in A else f"{A}[0, 1]", f"({A}*{A})[0, 1]", f"{A}[0, :]", f"{A}[:1, 1:]", f"BlockMatrix([[{A}, {A}]])", f"BlockDiagMatrix({A}, Identity(3))",
            f"DiagMatrix(MatrixSymbol('d', 2, 1))", f"DiagonalMatrix({A})", f"FunctionMatrix(2, 3, Lambda((k, n), {a}))", f"MatPow({A}, {a}, evaluate=False)", f"MatMul({a}, {A}, {B}, evaluate=False)", f"MatAdd({A}, {B}, evaluate=False)", f"{A}.applyfunc(sin)", f"DotProduct(Matrix([1, x]), Matrix([y, 2]))",
            f"Integral({A}, (x, 0, 1))", f"Derivative(Trace({A}), {A})", "PermutationMatrix(Permutation(1, 0))", f"ArrayContraction(ArrayTensorProduct({A}, {A}), (1, 2))", f"ArrayDiagonal(ArrayTensorProduct({A}, {A}), (0, 2))", f"PermuteDims(ArrayTensorProduct({A}, {A}), Permutation([0, 2, 1, 3]))",
            f"ArrayAdd({A}, {A}.T)", "ArraySymbol('Q', (2, 3, 2))", "ArraySymbol('Q', (2, 3, 2))[0, 1, 1]", f"ImmutableSparseNDimArray([[{a}, 0], [0, {b}]])", f"MutableDenseNDimArray([[[{a}, 1], [2, {b}]], [[1, 2], [3, 4]]])", "ZeroArray(2, 3)", "OneArray(2, 3)",
            # sets, logic, calculus
            f"Union({S}, {S}, evaluate=False)", f"Intersection({S}, {S}, evaluate=False)", f"Complement({S}, {S}, evaluate=False)", f"SymmetricDifference({S}, {S}, evaluate=False)", f"{S} * {S}", f"ProductSet({S}, {S}, {S})", f"PowerSet({S})", f"ImageSet(Lambda(x, {a}), {S})",
            f"ImageSet(Lambda((x, y), {a}), {S}, {S})", f"ConditionSet(x, {self.p('x > ', 'x < ', 'Eq(x, ')}{b}{')' if False else ''}, {S})".replace("Eq(x, " + b, f"Eq(x, {b})"), f"ComplexRegion(Interval(0, 1) * Interval(0, 2*pi), polar={self.p(True, False)})", "S.Rationals", "S.Naturals0", f"AccumBounds({self.num()}, {self.num()})".replace("I", "1"),
            f"Exists(x, x > 0)" if False else f"Q.positive({a})", f"Q.prime(x) & ~Q.even(y)", f"ForAll(x)" if False else f"Contains({a}, {S}, evaluate=False)", f"DisjointUnion({S}, {S})", "S.UniversalSet", "FiniteSet((1, x), (y, 2))",
            f"SeqFormula({a}, (k, 0, {self.p('oo', '5')}))", f"SeqPer(({a}, {b}, 1), (k, 0, {self.p('oo', '5')}))", f"SeqAdd(SeqPer((1, 2), (n, 0, oo)), SeqFormula(n**2))", f"fourier_series({self.p('x', 'x**2', 'cos(x)', 'x**3')}, (x, -pi, pi))", f"fps({self.p('exp(x)', 'sin(x)', '1/(1 - x)', 'atan(x)', 'log(1 + x)')})",
            f"O({a}, x)", f"O(x + y, (x, 0), (y, 0))", f"Limit({a}, x, {self.p('0', 'oo')}, {self.p(chr(39) + '-' + chr(39), chr(39) + '+-' + chr(39), chr(39) + '+' + chr(39))})", f"LaplaceTransform({a}, t, s)" if False else f"LaplaceTransform({a}, x, y)", f"FourierTransform({a}, x, k)", f"InverseMellinTransform(f(x), x, y, (0, 1))",
            f"Subs({a}, (x, y), ({b}, 1))", f"Derivative(f(x, y), (x, {k}), y)", "f(x).diff(x)*f(x)", "Function('g')(x, y).diff(x, 2, y)", f"Integral({a}, (x, y, {k}), z)", f"Sum({a}*(-1)**k, (k, 0, n), (n, 1, 3))", f"Product({a} + k, (k, 1, oo))",
            # polynomials, special functions
            f"meijerg([[{a}], [1, 2]], [[{b}], [{k}]], {self.var()})", f"hyper([{a}, 1], [{b}, 2], {self.var()})", "appellf1(a, 1, 2, y, x, y)", f"rootof(x**5 - x + {self.r.randint(1, 5)}, {self.r.randint(0, 4)})", f"RootSum(x**5 + x + {self.r.randint(2, 7)}, Lambda(x, {a}))",
            f"Poly({self.poly('x', 3)}, x, {self.p('modulus=5', 'domain=QQ', 'domain=ZZ', 'domain=RR')})", f"Poly({self.poly('x', 2)} + y, x, y)", f"groebner([x**2 + y, x*y - 1], x, y, order={self.p(chr(39) + 'lex' + chr(39), chr(39) + 'grlex' + chr(39))})", self.p("ZZ", "QQ", "RR", "CC", "GF(5)", "ZZ[x]", "QQ.frac_field(x, y)", "QQ.algebraic_field(sqrt(2))", "EX", "ZZ_I"),
            f"ring('x,y', ZZ)[1]**2 + 3*ring('x,y', ZZ)[2]", "field('x,y', QQ)[1]/(field('x,y', QQ)[2] + 1)", f"Ynm({m}, {n}, x, y)", f"Znm({m}, {n}, x, y)", f"KroneckerDelta({m}, {n})", f"LeviCivita({k}, {m}, n)", f"SingularityFunction(x, {a}, {self.r.randint(-2, 3)})", f"Piecewise(({a}, Contains(x, {S})), ({b}, True))",
            f"mathieuc(a, {m}, x)", f"DiracDelta(x, {self.r.randint(0, 2)})", f"polylog({a}, x)", f"elliptic_pi({m}, x, y)", f"Chi(x)*Shi(y)", f"stieltjes({m}, x)", f"dirichlet_eta({a})", f"jacobi({k}, {m}, {n}, x)", f"assoc_laguerre({k}, {m}, x)", "ConstantSymbol('c')" if False else "TribonacciConstant",
            # quantum
            q, q, f"{q}*{r}", f"{a}*{q}", f"Commutator({r}, Operator('B'))", f"AntiCommutator({r}, Operator('B'))", f"TensorProduct({q}, {q})", f"Dagger({r})", f"Operator('A')*{r} + {b}*Operator('B')", f"Operator('A')**{self.p('2', 'n')}", f"CG({m}, {n}, {k}, 1, {m}, {n})", f"Wigner3j({m}, {n}, {k}, 1, {m}, {n})", f"Wigner6j({m}, {n}, {k}, 1, {m}, {n})",
            f"Wigner9j(1, 2, 3, 4, 5, 6, 7, {m}, 9)", "ComplexSpace(2)", "HilbertSpace()*FockSpace()", "ComplexSpace(2)**x", "L2(Interval(0, oo))", "ComplexSpace(2) + FockSpace()", f"Commutator({r}, Operator('B'))**2", "WignerD(1, 1, 0, a, x, y)", "Rotation.d(1, 1, 0, x)",
            # vectors, units, stats, others
            v, v, f"dynamicsymbols('q')", "dynamicsymbols('q').diff()", f"dynamicsymbols('q')*{N}.x", f"({N}.x | {N}.y)", f"{a}*({N}.x | {N}.x) + ({N}.y | {N}.z)", w, w, f"Gradient({C}.x*{C}.y)", f"Divergence({w})", f"Curl({w})", f"Cross({w}, {C}.i)", f"Dot({w}, {C}.i)", f"Laplacian({C}.x**2)", f"{a}*({C}.i | {C}.j)", f"{C}.x*{a}", f"{C}.origin",
            f"{a}*{self.p('meter', 'kilogram', 'newton', 'second', 'joule')}", "meter/second**2", "speed_of_light", "Quantity('Q', abbrev='q')", "Dimension('length')**2", "Normal('X', 0, 1)", f"Expectation(Normal('X', 0, 1) + {a})", "Variance(Normal('X', 0, 1))", "Covariance(Normal('X', 0, 1), Normal('Y', 0, 1))", "Probability(Normal('X', 0, 1) > 1)", "Normal('X', 0, 1).pspace",
            f"Permutation({self.p('[1, 0, 2]', '1, 2', '[[0, 1], [2, 3]]', '[2, 0, 1, 3]')})", "Cycle(1, 2)", "PermutationGroup([Permutation(1, 2), Permutation(0, 1)])", "SymmetricGroup(3)", "Partition([1, 2], [3])", "IntegerPartition([3, 1, 1])", "FreeGroup('a, b')" if False else "free_group('a b')[1]**2",
            "Object('A')", "NamedMorphism(Object('A'), Object('B'), 'f')", "IdentityMorphism(Object('A'))", "Category('K')", "Diagram([NamedMorphism(Object('A'), Object('B'), 'f')])", "Point(x, 1)", "Segment((0, 0), (1, 2))", "Circle((0, 0), 2)", "Triangle((0, 0), (1, 0), (0, 1))", "Ray((0, 0), (1, 1))", "Ellipse((0, 0), x, 1)",
            f"TransferFunction({a}, {self.p('x + 1', 'x**2 + 2*x')}, x)", "Series(TransferFunction(1, x, x), TransferFunction(x, x + 2, x))", "Parallel(TransferFunction(1, x, x), TransferFunction(x, x + 2, x))", "Feedback(TransferFunction(1, x, x), TransferFunction(x, x + 2, x))", "TransferFunctionMatrix([[TransferFunction(1, x, x)], [TransferFunction(x, x + 2, x)]])",
            f"{H}({i0}, {i1})", f"{a}*{H}({i0}, {i1})", f"{H}({i0}, {i1})*{H}(-({i1}), TensorIndex('k', {T}))", f"PartialDerivative({H}({i0}, {i1}), {H}(TensorIndex('k', {T}), TensorIndex('l', {T})))", f"{H}({i0}, {i1}) + {H}({i1}, {i0})", T, H, "R2.x", "R2.dx", "R2.e_x", "TensorProduct(R2.dx, R2.dy)" if False else "WedgeProduct(R2.dx, R2.dy)", "Differential(R2.x*R2.y)", "BaseScalarField(R2_r, 0)",
            # code
            code, code, code, code, code, code, "CRootOf(x**3 + x + 1, 0)", "Order(x)", "UndefinedKind", "NumberKind", "MatrixKind(NumberKind)", "Mul", "sin", "f", "Symbol", "Integer", "None", "True", "0.1", "'text'", "range(3)" if False else "{1, x}", "frozenset([x, y])")

    def printers_exotic(self):
        return self.printers(True)

    def printers(self, exotic=False):
        """`printed()` (or `exotic()`) as each printer shows it, with some of its settings."""
        e = self.exotic() if exotic else self.printed()

        def settings(*options):
            return "".join(", " + o for o in options if self.chance(1 / (len(options) + 1)))
        name = self.p(
            "ccode", "ccode", "cxxcode", "fcode", "fcode", "glsl_code", "jscode", "julia_code", "octave_code", "maple_code", "mathematica_code", "rcode", "rust_code",
            "pycode", "pycode", "NumPyPrinter", "SciPyPrinter", "MpmathPrinter", "SymPyPrinter", "TensorflowPrinter", "TorchPrinter", "JaxPrinter", "CuPyPrinter", "LambdaPrinter",
            "NumExprPrinter", "IntervalPrinter", "CmathPrinter", "smtlib_code", "mathml", "mathml", "python", "dotprint", "tree", "latex", "latex", "latex", "pretty", "pretty", "sstr", "sstrrepr", "srepr",
            "vlatex", "vsprint", "vpprint", "sstr", "repr", "print_ccode", "multiline_latex", "pprint")
        if name.endswith("Printer"):
            if name in ("LambdaPrinter", "NumExprPrinter", "IntervalPrinter"):
                return f"{name}().doprint({e})"
            return f"{name}({{{settings(repr('fully_qualified_modules') + ': False', repr('precision') + ': 8').lstrip(', ')}}}).doprint({e})"
        given = {
            "ccode": ("standard=" + self.p("'c89'", "'c99'", "'c11'"), "precision=8", "assign_to='r'", "contract=False", "human=False", "user_functions={'f': 'fun', 'sin': 'mysin'}", "dereference=[x]"),
            "cxxcode": ("standard=" + self.p("'c++98'", "'c++11'", "'c++17'"), "assign_to='r'", "precision=5"),
            "fcode": ("standard=" + self.p("66", "77", "90", "95", "2003", "2008"), "source_format=" + self.p("'free'", "'fixed'"), "assign_to='r'", "precision=8", "human=False", "contract=False", "name_mangling=False", "user_functions={'f': 'fun'}"),
            "glsl_code": ("use_operators=False", "zero='0'", "assign_to='r'", "mat_nested=True", "glsl_types=False"),
            "jscode": ("assign_to='r'", "precision=5", "human=False", "user_functions={'f': 'fun'}"),
            "julia_code": ("assign_to='r'", "inline=False", "precision=5", "human=False", "contract=False"),
            "octave_code": ("assign_to='r'", "inline=False", "precision=5", "human=False", "contract=False"),
            "maple_code": ("assign_to='r'", "inline=False", "precision=5"), "mathematica_code": ("user_functions={'f': 'Fun'}",),
            "rcode": ("assign_to='r'", "precision=5", "contract=False"), "rust_code": ("assign_to='r'", "precision=5", "contract=False"),
            "pycode": ("fully_qualified_modules=False", "standard='python3'", "precision=5", "allow_unknown_functions=True"),
            "smtlib_code": ("auto_assert=False", "auto_declare=False", "precision=5"),
            "mathml": ("printer='presentation'", "printer='presentation'", "mul_symbol='times'", "root_notation=False", "fold_short_frac=True", "ln_notation=True", "mat_delim='('", "inv_trig_style='full'", "fold_frac_powers=True"),
            "latex": ("mode=" + self.p("'inline'", "'equation'", "'equation*'"), "fold_short_frac=True", "fold_frac_powers=True", "fold_func_brackets=True", "mul_symbol=" + self.p("'dot'", "'times'", "'ldot'"),
                      "ln_notation=True", "inv_trig_style=" + self.p("'full'", "'power'"), "root_notation=False", "order=" + self.p("'lex'", "'grlex'", "'rev-lex'", "'none'"), "long_frac_ratio=" + self.p("1", "2"),
                      "mat_str='array'", "mat_delim=" + self.p("'('", "''"), "itex=True", "symbol_names={x: 'q'}", "imaginary_unit=" + self.p("'j'", "'ri'", "'tj'"), "gothic_re_im=True", "decimal_separator='comma'",
                      "parenthesize_super=False", "mat_symbol_style='bold'", "diff_operator=" + self.p("'rd'", "'td'"), "adjoint_style='star'", "full_prec=True", "min=-2, max=2", "perm_cyclic=False", "disable_split_super_sub=True"),
            "pretty": ("use_unicode=False", "use_unicode=True", "order=" + self.p("'lex'", "'rev-lex'", "'none'"), "wrap_line=False", "use_unicode_sqrt_char=False", "num_columns=40", "root_notation=False", "full_prec=True", "mat_symbol_style='bold'", "imaginary_unit='j'"),
            "sstr": ("order=" + self.p("'lex'", "'grlex'", "'rev-lex'", "'none'"), "full_prec=" + self.p("True", "False"), "sympy_integers=True", "abbrev=True", "min=-2, max=2", "dps=5"),
            "sstrrepr": ("order='lex'", "full_prec=True"), "srepr": ("order=" + self.p("'lex'", "'none'"),),
            "vlatex": ("mode='inline'", "fold_short_frac=True"), "vpprint": ("use_unicode=False",), "dotprint": ("atom=lambda x: False",),
            
        }.get(name, ())
        if name == "tree":
            return f"tree({e}, assumptions=False)"
        if name == "multiline_latex":
            return f"multiline_latex(x, {e}, {self.p(1, 2, 3)}{settings('use_dots=True', 'environment=' + self.p(repr('eqnarray'), repr('IEEEeqnarray')))})"
        return f"{name.removeprefix('print_') if name == 'print_ccode' else name.replace('pprint', 'pretty') if name == 'pprint' else name}({e}{settings(*given)})"

    def stats(self):
        a, b = self.p("0", "1", "2", "-1", "a"), self.p("1", "2", "3", "1/2")
        x = self.p(f"Normal('X', {a}, {b})", f"Uniform('X', 0, {b})", f"Exponential('X', {b})", "Die('X', 6)", f"Binomial('X', {self.p(3, 5)}, 1/{self.p(2, 3)})",
                   f"Poisson('X', {b})", f"Geometric('X', 1/{self.p(2, 3)})", "Bernoulli('X', 1/3)", f"Gamma('X', {b}, {b})", f"Beta('X', {b}, 2)", "ChiSquared('X', 3)",
                   "FiniteRV('X', {1: 1/2, 2: 1/3, 5: 1/6})", f"Triangular('X', 0, {b}, {b})", f"DiscreteUniform('X', [1, 2, 5])", "Hypergeometric('X', 10, 4, 3)")
        need = {"Normal": "crv_types", "Uniform": "crv_types", "Exponential": "crv_types", "Die": "frv_types", "Binomial": "frv_types", "Poisson": "drv_types",
                "Geometric": "drv_types", "Bernoulli": "frv_types", "Gamma": "crv_types", "Beta": "crv_types", "ChiSquared": "crv_types", "FiniteRV": "frv_types",
                "Triangular": "crv_types", "DiscreteUniform": "frv_types", "Hypergeometric": "frv_types"}
        name = x.partition("(")[0]
        f = self.p("P", "P", "E", "E", "variance", "std", "density", "cdf", "skewness", "kurtosis", "median", "moment", "characteristic_function", "entropy")
        arg = {"P": f"{x} {self.p('>', '<', '>=', '<=')} {self.p('1', '2', '0', '3')}", "E": self.p(x, f"{x}**2", f"2*{x} + 1"),
               "moment": f"{x}, {self.p(1, 2, 3)}", "variance": self.p(x, f"3*{x} + 1")}.get(f, x)
        if f == "P" and self.chance(.3):
            arg = f"{x} > 1, {x} {self.p('<', '>')} {self.p('3', '2')}"
        home = "rv" if f in ("density", "cdf", "characteristic_function") else "rv_interface"
        after = self.p("", "(x)", "(1)") if f in ("density", "cdf", "characteristic_function") else ""
        target = "sympy.stats.rv.probability" if f == "P" else "sympy.stats.rv.expectation" if f == "E" else f"sympy.stats.{home}.{f}"
        made = {"rv_interface": "function"}.get(home, "function")
        return (f"function sympy.stats.{need[name]}.{name} as {name}\n{made} {target} as {'Pr' if f == 'P' else 'Ex' if f == 'E' else f}\n"
                f"{'Pr' if f == 'P' else 'Ex' if f == 'E' else f}({arg}){after}")

    def shapes(self):
        def n():
            return self.p("0", "1", "2", "3", "-1", "4", "1/2", "-2", "5", "x" if self.chance(.2) else "6")

        def pt():
            return f"Point({n()}, {n()})"

        def shape():
            return self.p(f"Line({pt()}, {pt()})", f"Segment({pt()}, {pt()})", f"Ray({pt()}, {pt()})", f"Circle({pt()}, {self.p(1, 2, 3)})",
                          f"Triangle({pt()}, {pt()}, {pt()})", f"Polygon({pt()}, {pt()}, {pt()}, {pt()})", f"Ellipse({pt()}, {self.p(1, 3)}, {self.p(2, 5)})",
                          f"RegularPolygon({pt()}, {self.p(1, 2)}, {self.p(3, 4, 6)})", pt(), f"Line({pt()}, slope={n()})", f"Circle({pt()}, {pt()}, {pt()})")
        s, t = shape(), shape()
        one = self.p("area", "perimeter", "centroid", "center", "slope", "length", "midpoint", "equation()", "circumcircle", "incircle", "angles", "sides",
                     "vertices", "bounds", "is_convex()", "perpendicular_bisector()", "coefficients", "foci", "eccentricity", "orthocenter", "circumference",
                     "is_right()", "medians", "altitudes", "arbitrary_point()", "ambient_dimension", "reflect(Line((0, 0), (1, 1)))", "rotate(pi/2)", "translate(1, 2)",
                     "scale(2)", "tangent_lines(Point(5, 5))", "is_equilateral()", "is_isosceles()", "inradius", "circumradius", "bisectors()", "random_point(seed=1)")
        return self.p(f"{s}.{one}", f"{s}.{one}", f"{s}.{one}", f"{s}.intersection({t})", f"intersection({s}, {t})", f"{s}.distance({pt()})", s,
                      f"{s}.encloses({t})", f"{s}.contains({pt()})", f"{s}.is_similar({t})", f"{s} == {t}", f"convex_hull({pt()}, {pt()}, {pt()}, {pt()})",
                      f"Line({pt()}, {pt()}).{self.p('angle_between', 'is_parallel', 'is_perpendicular', 'smallest_angle_between')}(Line({pt()}, {pt()}))",
                      f"Point.is_collinear({pt()}, {pt()}, {pt()})", f"Line({pt()}, {pt()}).{self.p('parallel_line', 'perpendicular_line', 'projection', 'perpendicular_segment')}({pt()})",
                      f"Plane(Point3D({n()}, {n()}, 1), Point3D(1, 0, {n()}), Point3D(0, {n()}, 0)).{self.p('equation()', 'normal_vector', 'distance(Point3D(1, 1, 1))', 'projection(Point3D(2, 3, 4))')}")

    def sets(self):
        def one(d=1):
            if d and self.chance(.5):
                return self.p(f"Union({one(0)}, {one(0)})", f"Intersection({one(0)}, {one(0)})", f"Complement({one(0)}, {one(0)})",
                              f"SymmetricDifference({one(0)}, {one(0)})", f"({one(0)} + {one(0)})", f"({one(0)} - {one(0)})")
            return self.p(f"Interval({self.num()}, {self.num()}, {self.p('True', 'False')}, {self.p('True', 'False')})", f"Interval(-oo, {self.num()})", f"Interval({self.num()}, oo)",
                          f"FiniteSet({self.many(self.num, 0, 4)})", "S.Reals", "S.Integers", "S.Naturals", "S.Rationals", "S.EmptySet", f"Range({self.p('0', '-3', '1')}, {self.p('10', '7', 'oo')}, {self.p(1, 2, 3)})",
                          f"imageset(Lambda(x, {self.p('2*x', 'x**2', 'x + 1', '3*x - 1', 'sin(x)')}), {self.p('S.Integers', 'Interval(-1, 2)', 'S.Reals', 'FiniteSet(1, 2, 3)')})",
                          "FiniteSet(x, 1, y)", f"ConditionSet(x, x**2 {self.p('<', '>')} 2, S.Reals)", "ProductSet(Interval(0, 1), FiniteSet(1, 2))", "PowerSet(FiniteSet(1, 2))")
        s = one()
        return self.p(s, s, f"{s}.{self.p('measure', 'boundary', 'closure', 'interior', 'inf', 'sup', 'is_open', 'is_closed', 'complement(S.Reals)', 'is_empty', 'is_finite_set', 'as_relational(x)', 'powerset()', 'is_iterable')}",
                      f"{s}.contains({self.num()})", f"{s}.is_subset({one()})", f"{s}.is_disjoint({one()})", f"{s}.intersect({one()})", f"{s}.union({one()})", f"{s} == {one()}",
                      f"imageset(x, {self.poly('x', 2)}, {s})", f"Contains(x, {s})", f"list({s})[:3]" if "FiniteSet" in s else s, f"({self.rel()}).as_set()",
                      f"And({self.rel()}, {self.rel()}).as_set()", f"simplify({self.p('And', 'Or')}({self.rel()}, x {self.p('<', '>=')} {self.num()}))")

    def transforms(self):
        e = self.p("exp(-a*t)", "sin(a*t)", "t**2", "t*exp(-t)", "cos(t)", "Heaviside(t - 1)", "1", "t**n", "exp(-t)*sin(2*t)", "DiracDelta(t)", "exp(-t**2)", "sinh(t)", "t*cos(t)",
                   "Heaviside(t)", "sqrt(t)", "exp(t)*t**3", "f(t).diff(t)", "f(t)", "t*Heaviside(t - 2)")
        g = self.p("1/s", "1/s**2", "1/(s + 1)", "s/(s**2 + 4)", "1/(s**2 + 1)", "exp(-s)/s", "1/((s + 1)*(s + 2))", "(s + 1)/(s**2 + 2*s + 5)", "1/s**3", "1/(s*(s - a))", "1/sqrt(s)", "s/(s + 1)", "1/(s**2 - 1)**2")
        no = self.p("", ", noconds=True", ", noconds=True")
        h = self.p("exp(-x**2)", "exp(-Abs(x))", "Heaviside(x)*exp(-x)", "1/(x**2 + 1)", "DiracDelta(x)", "exp(-a*x**2)", "x*exp(-x**2)", "1", "sin(x)")
        return self.p(f"laplace_transform({e}, t, s{no})", f"laplace_transform({e}, t, s{no})", f"inverse_laplace_transform({g}, s, t)", f"inverse_laplace_transform({g}, s, t)",
                      f"fourier_transform({h}, x, k)", f"inverse_fourier_transform({h}, x, k)", f"{self.p('sine', 'cosine')}_transform({h}, x, k)", f"mellin_transform({h}, x, s)",
                      f"hankel_transform({self.p('exp(-x)', '1/x', 'exp(-x)/x', 'x')}, x, k, {self.p('0', '1')})")

    def assume(self):
        c = self.p("Q.positive(x)", "Q.real(x)", "Q.integer(x)", "Q.negative(x)", "Q.even(x)", "Q.odd(x)", "Q.positive(x) & Q.real(y)", "Q.imaginary(x)", "Q.nonzero(x)", "Q.rational(x)", "Q.prime(x)", "~Q.zero(x)")
        e = self.p("x", "x**2", "-x", "x + 1", "2*x", "x*y", "Abs(x)", "sqrt(x)", "exp(x)", "x + y", "1/x", "I*x", "log(x)", "(-1)**x", self.e(2))
        return self.p(f"ask(Q.{self.p('positive', 'real', 'integer', 'negative', 'even', 'odd', 'complex', 'nonzero', 'rational', 'zero', 'finite', 'irrational', 'imaginary', 'prime')}({e}), {c})",
                      f"refine({self.p('sqrt(x**2)', 'Abs(x)', '(-1)**x', 'sign(x)', 'atan2(y, x)', 'exp(I*pi*x)', 're(x)', 'floor(x)', e)}, {c})",
                      f"simplify(Piecewise(({e}, x > 0), ({self.e(1)}, x < {self.num()}), (0, True)))", f"powsimp({self.p('x**a*x**b', 'x**a*y**a', 'sqrt(x)*sqrt(y)', '(x**a)**b', 'exp(x)*exp(y)', '2**x*4**x')}{self.p('', ', force=True')})",
                      f"powdenest({self.p('(x**a)**b', 'sqrt(x**2)', '(x**2)**(1/2)', '(exp(x))**y')}{self.p('', ', force=True')})", f"logcombine({self.p('log(x) + log(y)', '2*log(x)', 'log(x) - log(y)', 'a*log(x)')}{self.p('', ', force=True')})",
                      f"simplify({self.e(3)})", f"simplify(({self.poly('x', 2)})/({self.poly('x', 2)}))", f"nsimplify({self.e(1)}, [pi, sqrt(2)])", f"besselsimp(besselj({self.p('1/2', '3/2', '0')}, x))",
                      f"cse([{self.e(2)}, {self.e(2)}])", f"rad({self.num()})", f"deg({self.num()})", f"N({self.e(2)}, 25)")


    def solvers(self):
        n, p1, p2 = self.num, self.poly("x", 1), self.poly("x", 2)
        two = self.p("x + y", "x - y", "x*y", "x**2 + y**2", "x**2 - y", "2*x + 3*y", "x**2 + x*y", "x*y + x", "x/y", "exp(x) - y", "sin(x) - y", "x**3 - y")
        other = self.p("x + 2*y", "x - y", "x**2 - y**2", "y**2 - x", "a*x + y", "x*y + y", "y - 1", "sqrt(x) + y")
        rel = f"{self.p(p1, p2, f'Abs({p1})', self.ratio(), self.poly('x', 3), 'exp(x)', 'sin(x)', 'x**2/(x + 1)')} {self.p('<', '>', '<=', '>=')} {n()}"
        dio = self.p(f"{n()}*x + {n()}*y - {n()}", f"x**2 - {self.p(2, 3, 5, 7, 13, 4)}*y**2 - {self.p(1, -1, 4, 9, 0)}", f"x*y + {n()}*x - {n()}*y - {self.p(6, 12, 0)}",
                     f"x**2 + y**2 - {self.p(5, 25, 50, 3)}", "x**2 + y**2 - a**2", f"x**2 + {self.p(2, 3, 5)}*y**2 - {self.p(2, 3, 7)}*a**2", "x**2 + x*y + y**2 - 7",
                     f"{n()}*x**2 + {n()}*x*y + {n()}*y**2 + {n()}*x + {n()}*y + {n()}", f"{n()}*x + {n()}*y + {n()}*a - {n()}", "x**2 - y**2 - 15", "x**2 + 3*x - y", p2)
        rec = self.p(f"f(n + 1) - {n()}*f(n)", f"f(n + 1) - f(n) - {self.p('n', '1', 'n**2', '2**n')}", f"f(n + 2) - {n()}*f(n + 1) + {n()}*f(n) - {self.p('0', '1', 'n', '3**n')}",
                     "f(n + 1) - n*f(n)", "(n + 1)*f(n + 1) - f(n)", "f(n + 2) - f(n + 1) - f(n)", "n*f(n + 1) - (n + 1)*f(n)")
        pde = self.p(f"{n()}*u.diff(x) + {n()}*u.diff(y) - {self.p('0', 'u', 'x', 'exp(x)', 'x + y')}", "x*u.diff(x) + y*u.diff(y)", "x*u.diff(x) - y*u.diff(y) - u").replace("u", "f(x, y)")
        low = f"[x + {self.p(1, 2)}*y <= {self.p(4, 6)}, {self.p(3, 1)}*x + y <= {self.p(5, 9)}, x >= {self.p(0, 1)}, y >= 0]"
        return self.p(
            f"solve([{two} - {n()}, {other} - {n()}], [x, y]{self.p('', ', dict=True', ', set=True')})", f"solve([{two} - {n()}, {other} - {n()}], x, y)",
            f"nonlinsolve([{two} - {n()}, {other} - {n()}], [x, y])", f"linsolve([{n()}*x + {n()}*y - {n()}, {n()}*x + {n()}*y - {self.p(n(), 'a')}], x, y)",
            f"linsolve([{n()}*x + {n()}*y + {n()}*a - {n()}, x - y + a], (x, y, a))", f"solve_poly_system([{self.p('x*y - 1', 'x**2 - y', 'x + y')}, {self.p('x + y - 2', '2*x**2 - y', 'y - x**3')}], x, y)",
            f"solve({rel}, x)", f"solveset({rel}, x, S.Reals)", f"reduce_inequalities([{rel}, x {self.p('<', '>')} {n()}], x)", f"solve_univariate_inequality({rel}, x{self.p('', ', relational=False')})",
            f"diophantine({dio})", f"diophantine({dio})", f"diophantine({dio})", f"rsolve({rec}, f(n))", f"rsolve({rec}, f(n), {{f(0): {n()}, f(1): {n()}}})",
            f"pdsolve({pde})", f"classify_pde({pde})", f"checkpdesol({pde}, pdsolve({pde}))",
            f"lpmin({n()}*x + {n()}*y, {low})", f"lpmax({n()}*x + {n()}*y, {low})", f"linprog([{n()}, {n()}], [[1, {n()}], [{n()}, 1]], [{self.p(3, 4)}, 5])",
            f"nsolve({self.p('cos(x) - x', 'x**3 - 2', 'exp(x) - 3*x - 2', 'log(x) - 1', p2, 'tan(x) - 2')}, x, {self.p('1', '0.5', '2', '(1, 2)')})", f"nsolve([x**2 + y - 2, x - y], [x, y], [1, {self.p(1, 2)}])",
            f"decompogen({self.p('sin(x**2)', 'exp(sin(x) + 1)', 'x**4 + 2*x**2 + 1', 'sqrt(x**2 - 1)', 'Abs(2*x - 1)', self.poly('x', 4))}, x)",
            f"solve({self.p('a*x**2 + y*x + 1', 'x**3 + a*x', 'exp(a*x) - y', 'log(x) + log(x + 1) - a', 'x*exp(x) - a', '2**x - 3*x', 'x**x - 2', 'Abs(x - 1) - Abs(x + 2) - 1', 'sqrt(x) + sqrt(x + 1) - 2', 'x + sqrt(x) - a', '(x**2 - 1)**(1/3) - 2', 'Piecewise((x - 1, x > 0), (x + 1, True))', 'LambertW(x) - 1', 'x**6 - 1', 'x**5 - x - 1', 'sinh(x) - 2')}, {self.p('x', 'x', 'a', 'x, dict=True', 'x, check=False', 'x, quick=True')})",
            f"solveset({self.p('exp(x) - 3', 'x**3 - 1', 'Abs(x) - 2', 'log(x) - 2', 'sqrt(x) - a', 'x**4 - 5*x**2 + 4', '2**x - 8', 'x + 1/x - 3', 'exp(2*x) - exp(x) - 6', 'x**2 + 1', 'sin(x)*cos(x)', 'tan(x) - x', 'Abs(x - 1) + Abs(x)- 3', 'x*exp(x)', '1/x')}, x, {self.p('S.Reals', 'S.Complexes', 'Interval(0, 5)', 'S.Integers')})",
            f"solve_linear({two}, {self.p(other, n())})", f"linear_eq_to_matrix([{n()}*x + a*y - {n()}, x - {n()}*y], [x, y])", f"checksol({p2}, x, {n()})", f"homogeneous_order({two}, x, y)",
            f"solve_undetermined_coeffs({n()}*a*x + a + n - {p1}, [a, n], x)", f"det_quick(Matrix([[x, {n()}], [{n()}, a]]))",
            f"factor_system([{self.p('x**2 - 1', 'x*y - y', 'x**2 - y**2')}, {self.p('y - 1', 'x*y', 'y**2 - 1')}])", f"solve_triangulated([{self.p('x**2 + y - 1', 'x - y')}, y**2 - {self.p(1, 4)}], x, y)")

    def numbers(self):
        def n(top=400):
            return self.r.choice([self.r.randint(1, 30), self.r.randint(1, top), self.p(0, 1, 2, 4, 97, 360, 1001, 65537, 2**31 - 1), -self.r.randint(1, 40)])
        k, m, odd = self.r.randint(0, 9), self.r.randint(1, 60), 2*self.r.randint(1, 60) + 1
        return self.p(
            f"factorint({n(10**7)})", f"factorint({n(10**5)}, multiple=True)", f"divisors({n(5000)}{self.p('', ', proper=True')})", f"divisor_count({n(5000)}, {self.p(1, 2, 3)})", f"divisor_sigma({n(5000)}, {self.p(0, 1, 2)})",
            f"totient({n(5000)})", f"reduced_totient({n(5000)})", f"mobius({n()})", f"primenu({n()})", f"primeomega({n()})", f"isprime({n(10**6)})", f"nextprime({n(10**5)}, {self.p(1, 2, 5)})", f"prevprime({n(10**5)})",
            f"prime({n()})", f"primepi({n(3000)})", f"list(primerange({n()}, {n()}))", f"primorial({k}, {self.p('True', 'False')})", f"perfect_power({n(5000)})", f"multiplicity({self.p(2, 3, 5, 6)}, {n(5000)})",
            f"factorrat(Rational({n()}, {m}))", f"n_order({n()}, {m})", f"primitive_root({m})", f"is_primitive_root({k}, {odd})", f"is_quad_residue({n()}, {m})", f"sqrt_mod({n()}, {m}{self.p('', ', True')})",
            f"nthroot_mod({n()}, {self.p(2, 3, 4, 5)}, {m}{self.p('', ', True')})", f"quadratic_residues({m})", f"legendre_symbol({n()}, {self.p(3, 7, 13, 31, 9)})", f"jacobi_symbol({n()}, {odd})", f"discrete_log({self.p(41, 17, 101)}, {n(40)}, {self.p(2, 3, 7)})",
            f"npartitions({self.r.randint(0, 200)})", f"continued_fraction({self.p('Rational(' + str(n()) + ', ' + str(m) + ')', 'sqrt(' + str(m) + ')', '(1 + sqrt(' + str(m) + '))/2')})", f"continued_fraction_reduce([{self.many(lambda: self.p("1", "2", "3", "7"), 1, 5)}])",
            f"egyptian_fraction(Rational({self.r.randint(1, 60)}, {m}){self.p('', ', ' + repr(self.p('Greedy', 'Graham Jewett', 'Takenouchi', 'Golomb')))})", f"binomial_coefficients({k})", f"multinomial_coefficients({self.p(1, 2, 3)}, {k})",
            f"trailing({n()})", f"digits({n()}, {self.p(2, 10, 16, -2)})", f"antidivisors({n()})", f"udivisors({n()})", f"mersenne_prime_exponent({self.p(1, 5, 9)})", f"is_perfect({self.p(6, 28, 12, 496, n())})", f"is_abundant({n()})", f"is_deficient({n()})", f"is_amicable(220, {self.p(284, 5)})",
            f"core({n(5000)}, {self.p(2, 3)})", f"proper_divisors({n()})", f"composite({m})", f"compositepi({n()})", f"igcdex({n()}, {n()})", f"mod_inverse({n()}, {m})", f"integer_nthroot({abs(n(10**6))}, {self.p(2, 3, 5)})", f"integer_log({n(10**5)}, {self.p(2, 3, 10)})",
            f"quadratic_congruence({k}, {n()}, {n()}, {m})", f"polynomial_congruence(x**2 + {k}*x + {n()}, {m})", f"crt([{self.p('5, 7', '6, 4', '3, 5')}], [{self.r.randint(0, 9)}, {self.r.randint(0, 9)}])", f"solve_congruence(({k}, 5), ({k}, {self.p(7, 10, 15)}))",
            f"factorint({n(10**5)}, limit={self.p(5, 20)})", f"smoothness_p({n(5000)})", f"continued_fraction_periodic({k}, {self.p(1, 2, 3)}, {self.p(2, 7, 13)})", f"mobius(Symbol('n', integer=True, positive=True))", f"abundance({n()})", f"is_carmichael({self.p(561, 1105, 1000, n())})",
            f"kronecker_symbol({n()}, {n()})", f"randprime(5, 8)", f"totient(x)", f"pi_hex_digits({k}, {self.p(5, 14)})", f"is_strong_lucas_prp({odd})", f"is_square({n()})", f"mr({odd}, [2, 3])")

    def groups(self):
        size = self.p(3, 4, 5, 6)

        def perm(size=size):
            v = list(range(size))
            self.r.shuffle(v)
            return f"Permutation({v})"
        p, q = perm(), perm()
        g = self.p(f"PermutationGroup({p}, {q})", f"PermutationGroup({p})", f"SymmetricGroup({self.p(3, 4, 5)})", f"AlternatingGroup({self.p(3, 4, 5)})", f"DihedralGroup({self.p(3, 4, 5, 6)})", f"CyclicGroup({self.p(3, 4, 6)})", "AbelianGroup(2, 3)", "(SymmetricGroup(3)*CyclicGroup(2))")
        one = self.p("order()", "is_abelian", "is_transitive()", "orbits()", "center()", "derived_subgroup()", "is_solvable", "is_nilpotent", "basic_orbits", "basic_transversals", "base", "strong_gens", "derived_series()", "lower_central_series()", "is_primitive()", "minimal_blocks([0, 1])", "conjugacy_classes()",
                     "stabilizer(0)", "abelian_invariants()", "is_cyclic", "is_dihedral", "degree", "composition_series()", "sylow_subgroup(2)", "is_perfect", "max_div", "transitivity_degree", "is_alt_sym()", "generators", "is_symmetric", "is_trivial", "identity", "orbit(1)", "pointwise_stabilizer([0, 1])", "is_polycyclic", "is_elementary(2)", "presentation()", "abelian_invariants()")

        single = self.p("cyclic_form", "full_cyclic_form", "order()", "parity()", "signature()", "inversions()", "rank()", "descents()", "ascents()", "support()", "cycles", "cycle_structure", "transpositions()", "inversion_vector()", "is_odd", "is_Identity", "length()", "index()", "max()", "min()", "next_lex()", "runs()", "rank_trotterjohnson()", "next_trotterjohnson()", "rank_nonlex()", "next_nonlex()", "atoms()", "list()", "get_precedence_matrix()", "get_adjacency_matrix()", "array_form")
        parts = f"[{', '.join(str(self.r.randint(1, 4)) for _ in range(self.r.randint(1, 4)))}]"
        subset = f"Subset([{', '.join(repr(c) for c in 'abcd' if self.chance(.5))}], ['a', 'b', 'c', 'd'])"
        return self.p(
            f"{g}.{one}", f"{g}.{one}", f"{g}.{one}", f"{p}.{single}", f"{p}.{single}", f"{p}*{q}", f"{p}**{self.p(2, 3, -1, -2)}", f"{p}.commutator({q})", f"{p}.get_precedence_distance({q})", f"{p}^{q}", f"{p}.commutes_with({q})",
            f"{g}.contains({perm()})", f"{g}.is_subgroup({g})", f"{g}.coset_factor({perm()})", f"{g}.coset_rank({perm()})", f"{g}.centralizer({p})", f"{g}.generator_product({perm()})", f"Permutation({self.r.randint(0, 3)}, {self.r.randint(4, 6)})({self.r.randint(0, 3)}, 7)",
            f"IntegerPartition({parts}).{self.p('conjugate', 'as_dict()', 'next_lex()', 'prev_lex()', 'as_ferrers()', 'partition')}", f"Partition([1, {self.p(2, 3)}], [{self.p(4, 5)}]).{self.p('rank', 'RGS', 'partition', 'sort_key()')}",
            f"Prufer([[0, 1], [{self.p(0, 1)}, 2], [{self.p(0, 1, 2)}, 3]]).{self.p('prufer_repr', 'tree_repr', 'rank', 'size', 'nodes', 'next()', 'prev()')}", f"{subset}.{self.p('next_binary()', 'prev_binary()', 'next_lexicographic()', 'prev_lexicographic()', 'next_gray()', 'prev_gray()', 'rank_binary', 'rank_lexicographic', 'rank_gray', 'size', 'cardinality')}",
            f"GrayCode({self.p(2, 3, 4)}, rank={self.p(1, 2, 3)}).{self.p('current', 'rank', 'next()', 'selections', 'n')}", f"{self.p('tetrahedron', 'cube', 'octahedron')}.{self.p('faces', 'edges', 'corners', 'size', 'pgroup', 'array_form')}", f"Polyhedron(list('abcd')[:{self.p(3, 4)}]).{self.p('corners', 'size', 'faces')}",
            f"Cycle(1, 2)(2, {self.p(3, 4)}).list()")

    def logic(self):
        def f(d):
            if d <= 0 or self.chance(.15):
                return self.p("x", "y", "a", "n", "x", "y", "true", "false") if self.chance(.12) else self.p("x", "y", "a", "n")
            op = self.p("And", "Or", "Not", "Implies", "Equivalent", "Xor", "ITE", "Nand", "Nor", "Xnor", "&", "|", "~", ">>")
            if op in ("Not", "~"):
                return f"{op}({f(d - 1)})"
            if op in ("&", "|", ">>"):
                return f"(({f(d - 1)}) {op} ({f(d - 1)}))"
            count = {"ITE": 3, "Implies": 2, "Xnor": 2}.get(op) or self.p(2, 2, 3)
            return f"{op}({', '.join(f(d - 1) for _ in range(count))})"
        e, g = f(3), f(2)
        terms = sorted({self.r.randint(0, 7) for _ in range(4)})
        care = [i for i in range(8) if i not in terms and self.chance(.3)]
        return self.p(
            e, f"to_cnf({e}{self.p('', ', True')})", f"to_dnf({e}{self.p('', ', True')})", f"to_nnf({e}{self.p('', ', False')})", f"to_anf({e})", f"simplify_logic({e}{self.p('', ', form=' + repr(self.p('cnf', 'dnf')))})",
            f"simplify({e})", f"satisfiable({e})", f"satisfiable({e}, algorithm={self.p('dpll', 'dpll2')!r})", f"SOPform([x, y, a], {terms}, {care})", f"POSform([x, y, a], {terms}, {care})", f"ANFform([x, y, a], {[self.r.randint(0, 1) for _ in range(8)]})",
            f"bool_map({e}, {g})", f"({e}).equals({g})", f"({e}).subs(x, {self.p('true', 'false', 'y', '~y')})", f"list(truth_table({g}, [x, y]))", f"valid({e})", f"entails({e}, [{g}])", f"gateinputcount({e})", f"({e}).atoms()", f"({e}).free_symbols",
            f"({e}).{self.p('to_nnf()', 'to_anf()', 'args', 'func', 'binary_symbols', 'to_nnf(simplify=False)')}", f"And({self.rel()}, {self.rel()}, {self.rel()})", f"Or({self.rel()}, {self.rel()})", f"simplify(Or(And({self.rel()}, {self.rel()}), {self.rel()}))", f"Not({self.rel()})",
            f"distribute_and_over_or({e})", f"distribute_or_over_and({e})", f"is_cnf({e})", f"is_dnf({e})", f"is_nnf({e})", f"to_int_repr([x | y, ~y], [x, y])", f"term_to_integer({[self.r.randint(0, 1) for _ in range(4)]})")
    def chain(self):
        """What one problem gives, handed to another function."""
        kind = self.p(*("diff", "expand", "factor", "collect", "subs", "integral", "limit", "series", "sums", "trig", "simple", "transforms")*3, "polys", "solve", "matrix", "integral", "limit", "series", "sums", "trig", "sets", "assume", "solvers", "logic", "numbers", "transforms", "ode")
        code = getattr(self, kind)()
        for _ in range(self.p(1, 1, 2)):
            code = self.p(
                f"simplify({code})", f"factor({code})", f"expand({code})", f"({code}).subs(x, {self.e(1)})", f"({code}).diff(x)", f"N({code}, {self.p(10, 20, 30)})", f"together({code})", f"apart({code}, x)", f"cancel({code})",
                f"({code}).{self.p('free_symbols', 'args', 'is_real', 'is_positive', 'is_finite', 'is_commutative', 'is_number', 'is_algebraic', 'kind', 'atoms()', 'func', 'doit()', 'as_numer_denom()', 'as_coeff_Mul()', 'as_coeff_Add()', 'as_real_imag()', 'as_ordered_terms()', 'as_ordered_factors()', 'as_powers_dict()', 'as_base_exp()', 'as_independent(x)', 'as_coefficients_dict()', 'as_expr()', 'as_poly(x)', 'as_dummy()', 'as_set()', 'as_content_primitive()', 'primitive()', 'conjugate()', 'transpose()', 'adjoint()', 'normal()', 'is_polynomial(x)', 'is_rational_function(x)', 'is_algebraic_expr(x)', 'is_constant()', 'count_ops()', 'sort_key()', 'canonical_variables', 'n(5)', 'nsimplify()', 'evalf(subs={x: 2})', 'could_extract_minus_sign()', 'getn()', 'removeO()')}",
                f"({code}).{self.p('has(x)', 'has(sin)', 'count(x)', 'xreplace({x: y})', 'replace(x, y)', 'replace(sin, cos)', 'rewrite(exp)', 'rewrite(Piecewise)', 'coeff(x)', 'coeff(x, 2)', 'find(Symbol)', 'match(Wild(\'w\')*x)', 'equals(0)', 'series(x, 0, 3)', 'limit(x, 0)', 'integrate(x)', 'as_leading_term(x)', 'extract_multiplicatively(2)', 'round(3)', 'is_equal(x)')}",
                f"[{code}, x]", f"Matrix([[{code}, 1], [x, 2]]).{self.p('det()', 'inv()', 'T', 'trace()', 'applyfunc(simplify)')}", f"Eq({code}, {self.e(1)})", f"{self.p('Abs', 're', 'im', 'sign', 'sqrt', 'exp', 'log', 'sin', 'floor', 'arg', 'conjugate', 'gamma')}({code})", f"({code}) {self.p('+', '*', '-', '/', '**')} ({self.e(1)})", f"solve({code}, x)", f"solveset({code}, x)", f"collect({code}, x)", f"Poly({code}, x)", f"cse({code})", f"powsimp({code})", f"radsimp({code})", f"lambdify(x, {code})(2)", f"piecewise_fold({code})", f"trigsimp({code})", f"nsimplify({code})", f"logcombine({code})", f"signsimp({code})", f"count_ops({code})", f"sympify({code})", f"degree({code}, x)", f"roots({code}, x)", f"integrate({code}, x)", f"limit({code}, x, 0)", f"srepr({code})", f"pycode({code})", f"ccode({code})", f"mathematica_code({code})", f"Tuple({code}, 1)")
        return code

    DEEP_ONE = "sin cos tan cot sec csc asin acos atan acot asec acsc sinh cosh tanh coth sech csch asinh acosh atanh acoth exp log sqrt cbrt" \
        " Abs sign re im arg conjugate floor ceiling frac gamma loggamma digamma factorial erf erfc erfi Si Ci Ei li zeta fresnels airyai" \
        " LambertW Heaviside DiracDelta sinc elliptic_k expint_1 polylog_2 besselj_0 besselj_h exp_polar principal_branch_2 dirichlet_eta"
    DEEP_TWO = "Max Min binomial beta uppergamma lowergamma besselj besseli bessely besselk chebyshevt legendre hermite laguerre atan2 polygamma RisingFactorial FallingFactorial KroneckerDelta Mod log Derivative_x Piecewise_x polylog zeta expint LeviCivita".split()
    DEEP_NAMES = {"a": "", "x": "", "y": "real=True", "p": "positive=True", "n": "integer=True", "m": "integer=True, nonnegative=True",
                  "k": "integer=True, positive=True", "z": "complex=True", "q": "negative=True", "e": "even=True, integer=True", "w": "imaginary=True"}

    def deep(self):
        """Larger expressions of every function there is, in symbols about
        which something is known, through one or two of the functions that
        rewrite expressions."""
        used = self.r.sample(sorted(self.DEEP_NAMES), self.p(1, 2, 2, 3))

        def sym(n):
            known = self.DEEP_NAMES[n]
            return f"Symbol('{n}'{', ' + known if known else ''})"

        def leaf():
            return self.p(*[sym(self.p(*used))] * 5, self.num(), "2", "I", "pi", "E", "Rational(1, 2)", "sqrt(2)", "-1", "oo" if self.chance(0.1) else "3")

        def make(d):
            if d <= 0:
                return leaf()
            a = make(d - 1)
            kind = self.r.random()
            if kind < 0.35:
                return f"({a} {self.p('+', '+', '-', '*', '*', '/')} {make(self.p(0, d - 1))})"
            if kind < 0.48:
                return f"({a})**{self.p('2', '-1', '3', 'Rational(1, 2)', 'Rational(-3, 2)', '-2', 'Rational(1, 3)', leaf())}"
            if kind < 0.86:
                name, _, order = self.p(*self.DEEP_ONE.split()).partition("_")
                if name in ("elliptic", "exp", "principal", "dirichlet") and order:
                    name, order = {"elliptic": "elliptic_k", "exp": "exp_polar", "principal": "exp", "dirichlet": "dirichlet_eta"}[name], ""
                first = {"": "", "h": "Rational(1, 2), "}.get(order, f"{order}, ")
                return f"{name}({first}{a})"
            name = self.p(*self.DEEP_TWO)
            if name == "Derivative_x":
                return f"Derivative({a}, {sym(self.p(*used))})"
            if name == "Piecewise_x":
                return f"Piecewise(({a}, {leaf()} {self.p('<', '>=')} {sym(self.p(*used))}), ({make(d - 2)}, True))"
            return f"{name}({leaf()}, {a})"
        code = make(self.p(2, 3, 3, 4))
        v = sym(self.p(*used))
        for _ in range(self.p(1, 1, 1, 2)):
            code = self.p(
                f"simplify({code})", f"({code}).diff({v})", f"({code}).diff({v}, 2)", f"({code}).doit()", f"expand({code})", f"expand_func({code})",
                f"expand_log({code}, force={self.p('True', 'False')})", f"expand_complex({code})", f"expand_trig({code})", f"({code}).expand(complex=True)",
                f"({code}).as_real_imag()", f"refine({code}, Q.{self.p('positive', 'negative', 'real', 'integer', 'zero')}({v}))", f"powsimp({code})",
                f"powsimp({code}, force=True)", f"powdenest({code})", f"powdenest({code}, force=True)", f"gammasimp({code})", f"combsimp({code})",
                f"besselsimp({code})", f"trigsimp({code})", f"logcombine({code}, force={self.p('True', 'False')})", f"radsimp({code})", f"factor({code})",
                f"factor_terms({code})", f"together({code})", f"cancel({code})", f"collect({code}, {v})", f"signsimp({code})", f"hyperexpand({code})",
                f"({code}).rewrite({self.p('exp', 'cos', 'sin', 'tan', 'gamma', 'factorial', 'hyper', 'meijerg', 'Piecewise', 'log', 'sqrt', 'erf', 'Heaviside', 'besselj', 'sign', 'Abs', 'floor', 'zeta', 'uppergamma', 'expint', 'Integral', 'Sum')})",
                f"({code}).subs({v}, {self.p('0', '1', '-1', 'oo', '-oo', 'I', 'pi', 'Rational(1, 2)', leaf())})", f"({code}).xreplace({{{v}: {leaf()}}})",
                f"({code}).evalf(subs={{{v}: {self.p('2', '0.5', '-1.25', '3')}}})", f"N({code}, {self.p('15', '25', '5')})", f"({code}).series({v}, 0, 3)",
                f"({code}).as_leading_term({v})", f"limit({code}, {v}, {self.p('0', 'oo', '1')})", f"nsimplify({code})", f"conjugate({code})", f"Abs({code})",
                f"({code}).{self.p(*[f'is_{f}' for f in 'real positive negative zero integer finite nonzero rational algebraic extended_real imaginary complex even odd nonnegative hermitian infinite commutative'.split()])}",
                f"({code}).{self.p('as_numer_denom()', 'as_coeff_Mul()', 'as_base_exp()', 'as_powers_dict()', 'as_independent(' + v + ')', 'free_symbols', 'count_ops()', 'could_extract_minus_sign()', 'is_constant()', 'as_ordered_terms()', 'sort_key()', 'primitive()', 'as_content_primitive()', 'getO()', 'is_meromorphic(' + v + ', 0)', 'is_polynomial(' + v + ')', 'atoms()', 'period()', 'inverse()', 'fdiff()', 'func', 'as_set()', 'equals(0)', 'transpose()', 'canonical', 'is_comparable', 'taylor_term(2, ' + v + ')', 'aseries(' + v + ', n=3)', 'nseries(' + v + ', n=3)', 'round(2)')}",
                f"latex({code})", f"pretty({code})", f"str({code})", f"mathematica_code({code})", f"ccode({code})", f"pycode({code})", f"octave_code({code})",
                f"integrate({code}, {v})", f"sqrtdenest({code})", f"piecewise_fold({code})", f"cse({code})", f"count_ops({code}, visual=True)",
                f"periodicity({code}, {v})", f"continuous_domain({code}, {v}, S.Reals)", f"separatevars({code})", f"nfloat({code})", f"polarify({code})", f"unpolarify({code})")
        return code

    # -- calculus

    def integrand(self):
        x = self.p("x", "x", "x", "2*x", "x**2", "a*x", "x + 1")
        f = self.p("sin", "cos", "exp", "log", "sqrt", "tan", "atan", "sinh", "cosh", "erf", "asin", "sec")
        g = self.p("sin", "cos", "exp", "log")
        p = self.poly("x", 2)
        return self.p(
            self.poly("x", 4), self.ratio(), self.ratio(), f"({self.poly('x', 3)})/({self.poly('x', 4)})",
            f"{f}({x})", f"x*{f}({x})", f"({p})*{f}({x})", f"{f}({x})**{self.p('2', '3', '-1', '-2')}",
            f"{f}({x})*{g}(x)", f"exp({self.p('-', '')}x)*{f}({x})", f"{f}({x})/x", f"x**{self.p('n', 'a', '1/2', '-3/2')}*{g}(x)",
            f"1/(x**2 + {self.p('1', 'a', 'a**2', '4', '-1', 'x')})", f"1/sqrt({self.p('1 - x**2', 'x**2 + 1', 'x**2 - 4', 'a**2 - x**2', 'x', 'x + 1')})",
            f"sqrt({self.p('1 - x**2', 'x**2 + 1', 'x + 1', '4*x + 3')})", f"sin(x)**{self.p('2', '3', '4')}*cos(x)**{self.p('1', '2', '3')}",
            f"exp({self.p('-x**2', 'x**2', '-a*x**2', 'I*x', '-x**2/2')})", f"log({p})", f"1/(1 + {g}(x))", f"x**2*exp(-x)/{self.p('2', 'pi', 'a')}",
            f"Abs({self.p('x', 'x - 1', 'x**2 - 1')})", f"Piecewise(({p}, x < 1), ({self.e(1)}, True))",
            f"DiracDelta(x{self.p('', ' - 1')})*{g}(x)", f"Heaviside(x{self.p('', ' - 1')})*{p}", f"{self.e(2)}", f"x**y", f"f(x).diff(x)*{self.p('1', 'f(x)')}")

    def integrals(self):
        e = self.integrand()
        ends = self.p(("0", "1"), ("0", "1"), ("0", "pi"), ("0", "oo"), ("-oo", "oo"), ("1", "2"), ("-1", "1"),
                      ("0", "a"), ("a", "b"), ("1", "oo"), ("0", "x"), ("-pi", "pi"), ("0", "2*pi"), ("x", "1"))
        lims = f"(x, {ends[0]}, {ends[1]})"
        return self.p(
            f"integrate({e}, x)", f"integrate({e}, x)", f"integrate({e}, x)", f"integrate({e}, {lims})",
            f"integrate({e}, {lims})", f"integrate({e}, {lims})", f"integrate({e}, {lims}, conds='none')",
            f"integrate({self.poly('xy', 2)}, {self.p('x', '(x, 0, y)')}, {self.p('y', '(y, 0, 1)')})",
            f"Integral({e}, {lims}).{self.p('evalf()', 'n(5)', 'doit()', 'diff(a)', 'free_symbols', 'as_sum(3)', 'is_zero', 'has(a)')}",
            f"Integral({e}, {lims}).{self.p('transform(x, 2*x)', 'transform(x, x + 1)', 'subs(a, 2)', 'function', 'limits', 'simplify()', 'expand()', 'principal_value()')}",
            f"manualintegrate({e}, x)", f"ratint({self.ratio()}, x)", f"heurisch({e}, x)", f"integral_steps({e}, x)",
            f"laplace_transform({self.p('t', 't**2', 'exp(-a*t)', 'sin(a*t)', 't*exp(-t)', 'cos(t)', 'Heaviside(t - 1)', '1', 'sinh(t)', 't**(1/2)')}, t, s{self.p('', ', noconds=True')})",
            f"inverse_laplace_transform({self.p('1/s', '1/(s + 1)', '1/s**2', 's/(s**2 + 4)', '1/(s**2 + 2*s + 5)', 'exp(-s)/s', '1/(s*(s + a))')}, s, t)",
            f"fourier_transform({self.p('exp(-x**2)', 'exp(-a*x**2)', '1', 'exp(-Abs(x))', 'Heaviside(x)*exp(-x)')}, x, k)",
            f"mellin_transform({self.p('exp(-x)', '1/(1 + x)', 'sin(x)', 'log(1 + x)', 'exp(-x**2)')}, x, s)",
            f"integrate({self.poly('xy', 1)}*{self.p('sin(x)', 'exp(y)', 'exp(x*y)')}, x, y)",
            f"polytope_integrate(Polygon((0, 0), (0, {self.p('1', '2')}), ({self.p('1', '3')}, 0)), {self.poly('xy', 2)})")

    def limits(self):
        e = self.p(self.e(2), self.ratio(), self.integrand(), f"({self.e(1)})/({self.e(1)})",
                   f"({self.e(2)} - {self.num()})/x", f"(1 + {self.p('1', 'a', '2')}/x)**x", f"x**x", f"sin({self.e(1)})/x",
                   f"(exp(x) - 1 - x)/x**{self.p('1', '2', '3')}", f"x*log({self.e(1)})")
        at = self.p("0", "0", "0", "oo", "oo", "-oo", "1", "a", "pi", "pi/2", "2")
        d = self.p("", "", "", ", '-'", ", '+-'", ", '+'")
        n = self.p("3", "4", "5", "2", "6")
        return self.p(
            f"limit({e}, x, {at}{d})", f"limit({e}, x, {at}{d})", f"limit({e}, x, {at}{d})", f"limit({e}, x, {at}{d})",
            f"Limit({e}, x, {at}{d}).doit()", f"({e}).limit(x, {at})", f"gruntz({e}, x, {at})",
            f"series({e}, x, {self.p('0', '0', '1', 'oo', 'a')}, {n})", f"series({e}, x, 0, {n})", f"series({self.integrand()}, x, 0, {n})",
            f"({e}).series(x, 0, {n}).removeO()", f"({e}).series(x, 0, {n}, dir='-')", f"({e}).nseries(x, n={n})",
            f"({e}).as_leading_term(x)", f"({e}).leadterm(x)", f"({e}).aseries(x, n={n})", f"residue({e}, x, {self.p('0', '1', '-1', 'I')})",
            f"O({e}, x)", f"O({e}, (x, oo))", f"{e} + O(x**{n})", f"({self.poly('x', 5)} + O(x**{n}))*({self.poly('x', 5)} + O(x**{n}))",
            f"(({self.poly('x', 5)}) + O(x**{n}))**{self.p('2', '-1', '1/2')}", f"O({self.e(1)}).contains({self.e(1)})",
            f"fps({e}, x).truncate({n})", f"fps({e}, x)", f"fourier_series({self.p('x', 'x**2', 'Abs(x)', 'sin(x)**2', 'exp(x)', 'Piecewise((0, x < 0), (1, True))')}, (x, -pi, pi)).truncate({self.p('2', '3')})",
            f"limit_seq({self.p('(n + 1)/n', '(2*n**2 + 1)/(n**2 - n)', 'binomial(2*n, n)/4**n', '(-1)**n', 'n*sin(1/n)', '(1 + 1/n)**n')}, n)",
            f"difference_delta({self.poly('n', 3)}, n)", f"differentiate_finite({e}, x)",
            f"finite_diff_weights({self.p('1', '2')}, [{self.many(self.num, 2, 4)}], 0)",
            f"singularities({e}, x)", f"is_increasing({self.poly('x', 3)}, Interval(0, 2))", f"stationary_points({self.poly('x', 3)}, x)",
            f"maximum({self.poly('x', 3)}, x, Interval(-1, 2))", f"continuous_domain({e}, x, S.Reals)", f"function_range({self.poly('x', 2)}, x, S.Reals)",
            f"periodicity({e}, x)", f"euler_equations(f(x).diff(x)**2/2 - {self.p('f(x)**2', 'x*f(x)', 'f(x)')}, f(x), x)")

    def large(self):
        """A problem of calculus with an expression made of two or three."""
        parts = [self.p(self.integrand, self.integrand, self.ratio, lambda: self.poly("x", 3))() for _ in range(self.p(2, 2, 3))]
        e = self.p(" + ", "*", "*", " - ").join(f"({p})" for p in parts)
        inner = self.p("x", "x", "x", "x**2", "2*x + 1", "a*x", "sqrt(x)", "exp(x)", "1/x", "log(x)")
        if inner != "x":
            e = re.sub(r"\bx\b", f"({inner})", e)
        at = self.p("0", "0", "oo", "oo", "-oo", "1", "a")
        lims = self.p("(x, 0, 1)", "(x, 0, oo)", "(x, -oo, oo)", "(x, 1, 2)", "(x, 0, a)", "(x, 0, pi)")
        return self.p(
            f"integrate({e}, x)", f"integrate({e}, x)", f"integrate({e}, x)", f"integrate({e}, {lims})", f"integrate({e}, {lims})",
            f"limit({e}, x, {at})", f"limit({e}, x, {at})", f"limit({e}, x, {at}{self.p(", '-'", ", '+-'")})", f"gruntz({e}, x, {at})",
            f"series({e}, x, {self.p('0', '0', '1', 'oo')}, {self.p('3', '4', '6')})", f"({e}).as_leading_term(x)", f"({e}).nseries(x, n=4)",
            f"manualintegrate({e}, x)", f"heurisch({e}, x)", f"residue({e}, x, {self.p('0', '1')})", f"diff({e}, x, {self.p('1', '2', '3')})",
            f"simplify({e})", f"expand({e})", f"factor({e})", f"trigsimp({e})", f"integral_steps({e}, x)", f"integrate(diff({e}, x), x)",
            f"singularities({e}, x)", f"periodicity({e}, x)", f"solve({e}, x)")

    def homework(self):
        """A problem as in a book of calculus for school or the first year of college."""
        p, k = self.p, lambda: self.p("2", "3", "4", "5", "6", "7", "1/2", "3/2", "2/3")
        n, m = self.p("2", "3", "4", "5"), self.p("1", "2", "3")
        u = p("x", "x", "2*x", "3*x", "x/2", "x**2", "x + 1", "2*x - 1", "5*x + 2", "x**3", "1 - x", "pi*x")
        trig = p("sin", "cos", "tan", "sec", "csc", "cot")
        f = p(f"{trig}({u})", f"sin({u})**{n}", f"cos({u})**{n}", f"sin({u})**{m}*cos({u})**{n}", f"tan({u})**{n}", f"sec({u})**{n}",
              f"exp({u})", f"exp(-{k()}*x)", f"x**{m}*exp({p('x', '-x', '2*x', '-x/3')})", f"x**{m}*{p('sin', 'cos')}({p('x', '2*x', '3*x')})",
              f"exp({p('x', '2*x', '-x')})*{p('sin', 'cos')}({p('x', '3*x')})", f"log({u})", f"x**{n}*log(x)", f"log(x)**{m}/x", "1/(x*log(x))",
              f"sqrt({u})", f"x*sqrt({p('x + 1', 'x**2 + 1', '1 - x**2', '4 - x**2', '2*x + 3')})", f"1/sqrt({p('1 - x**2', '9 - x**2', 'x**2 + 4', 'x**2 - 1')})",
              f"1/(x**2 + {p('1', '4', '9', '2*x + 2', '4*x + 5')})", f"x/({p('x**2 + 1', 'x**2 - 4', '(x + 1)**2', 'x**2 + x + 1')})",
              f"({self.poly('x', 2)})/({p('x**2 - 1', 'x**2 - 5*x + 6', 'x**3 - x', '(x - 1)*(x**2 + 1)', 'x*(x + 2)**2')})",
              f"{p('asin', 'acos', 'atan')}({p('x', '2*x')})", f"x*atan(x)", f"{k()}**x", f"x**{k()}", self.poly("x", 3), f"({u} + {k()})**{n}", "Abs(x - 1)",
              f"exp(sqrt(x))", f"exp(x)/(1 + exp(x))", f"sin(x)/(1 + cos(x))", f"x*exp(-x**2)", f"sinh({u})", f"1/(1 + sqrt(x))")
        g = p(f"{p('sin', 'cos')}(x)", "exp(x)", "x**2 + 1", "log(x)", "x", "sqrt(x)")
        both = p(f, f, f"({f})*({g})", f"({f}) + {g}", f"({f})/({g})", f"{k()}*({f})")
        ends = p("(x, 0, 1)", "(x, 1, 2)", "(x, 0, pi)", "(x, 0, pi/2)", "(x, -1, 1)", "(x, 1, E)", "(x, 0, oo)", "(x, 1, oo)", "(x, 0, 4)", "(x, -2, 3)", "(x, 0, pi/4)")
        at = p("0", "0", "0", "oo", "oo", "1", "2", "pi", "-oo", "pi/2")
        quotient = p(f"({f} - 1)/x", f"({f})/({g})", f"(sin({k()}*x))/x", f"(1 - cos({k()}*x))/x**2", f"(1 + {k()}/x)**({n}*x)", f"sqrt(x**2 + {k()}*x) - x",
                     f"({self.poly('x', 3)})/({self.poly('x', 3)})", f"(x**{n} - 1)/(x - 1)", f"(exp({k()}*x) - 1)/sin(x)", "x*log(x)", "x**x", "(tan(x) - x)/x**3")
        term = p(f"1/n**{n}", f"({p('1/2', '1/3', '-1/2', '2/3')})**n", f"n/{n}**n", "1/(n*(n + 1))", "x**n/factorial(n)", "(-1)**n/n", "(-1)**n/(2*n + 1)", self.poly("n", 3), "1/factorial(n)", "n*x**n", "1/(n**2 - 1)")
        return p(
            f"integrate({f}, x)", f"integrate({f}, x)", f"integrate({both}, x)", f"integrate({both}, x)", f"integrate({f}, {ends})", f"integrate({f}, {ends})", f"integrate({both}, {ends})",
            f"diff({both}, x)", f"diff({both}, x, 2)", f"simplify(diff({both}, x))", f"limit({quotient}, x, {at})", f"limit({quotient}, x, {at})", f"limit({quotient}, x, {at}, '-')",
            f"series({f}, x, 0, {p('4', '5', '6')})", f"series({both}, x, {p('0', '1')}, 4)", f"summation({term}, (n, 1, oo))", f"summation({term}, (n, 1, k))", f"summation({term}, (n, 0, {p('5', '10', '20')}))",
            f"solve(diff({f}, x), x)", f"solve({self.poly('x', 3)}, x)", f"solve({f} - 1, x)", f"solveset({f}, x)", f"integrate({self.poly('xy', 2)}, (x, 0, 1), (y, 0, x))".replace("(y, 0, x)", "(y, 0, 2)"),
            f"integrate({self.poly('xy', 2)}, (y, 0, x), (x, 0, 1))", f"Sum({term}, (n, 1, oo)).is_convergent()", f"dsolve(f(x).diff(x) - {p('f(x)', 'x*f(x)', 'x', 'f(x) + x', 'f(x)**2')}, f(x))",
            f"stationary_points({self.poly('x', 3)}, x)", f"idiff(x**2 + y**2 - {k()}, y, x)", f"apart(({self.poly('x', 1)})/({p('x**2 - 1', 'x**2 + 3*x + 2', 'x**3 - x')}), x)", f"({f}).evalf(subs={{x: {k()}}})")

    def forms(self):
        """Homework expressions brought to one form: simplify, trigsimp and
        the functions an app calls next to them, alone and one after the
        other on the same expression."""
        p, r = self.p, self.r
        i = lambda lo=1, hi=6: str(r.randint(lo, hi))
        a = p("a", "a", "Symbol('a', positive=True)", "Symbol('a', real=True)", "Symbol('a', integer=True)")
        v = p("x", "x", "x", "Symbol('x', positive=True)", "Symbol('x', real=True)")

        def trig():
            f = p("sin", "cos", "tan", "cot", "sec", "csc")
            g = p("sin", "cos")
            arg = p(v, v, f"{i(2, 3)}*{v}", f"{v}/2", f"({v} + {a})", f"({v} + pi/{p('2', '3', '4', '6')})", f"(2*{v})")
            return p(f"{f}({arg})", f"{g}({arg})**2", f"{g}({arg})**{i(2, 4)}", f"{f}({arg})*{g}({v})", f"1/{g}({arg})", f"{g}({arg})/{f}({arg})")

        def term():
            return p(trig(), trig(), f"exp({p(v, f'{i()}*{v}', f'log({v})', f'I*{v}', f'{v} + {a}')})", f"log({p(v, f'{v}**{i(2, 3)}', f'{a}*{v}', f'{v}*{a}', f'exp({v})', f'({v} + 1)')})",
                     f"sqrt({p(v, f'{v}**2', f'{a}**2*{v}', f'{i(2, 12)}', f'{v} + 1', f'{v}**2 + 2*{v} + 1')})", f"{v}**{p(a, '(1/3)', 'Rational(3, 2)', i(2, 4), '-2', f'({a} + 1)')}",
                     f"({v} + {i()})**{i(2, 3)}", f"{a}**{v}", f"(1 + {v})/({v} - {i()})", f"{v}**{i(1, 3)}", f"{p('sinh', 'cosh', 'tanh')}({v})", f"{p('asin', 'acos', 'atan')}({v})",
                     f"factorial({p('n', 'n + 1', 'n - 1')})", f"gamma({v} + {i()})", f"binomial(n, {i(1, 3)})", f"Abs({v})", f"{v}**{a}*{v}**{p('b', a, i())}")

        def expr():
            ts = [term() for _ in range(p(1, 2, 2, 3))]
            ops = [p(" + ", " - ", "*", "/", " + ", "*") for _ in ts[1:]]
            e = ts[0] + "".join(o + t for o, t in zip(ops, ts[1:]))
            c = p("", "", f"{i(2, 5)}*", f"{a}*", "-")
            return p(e, f"{c}({e})", f"({e})**2", f"({e})/({term()})", f"1/({e}) + 1/({term()})")

        known = p(f"sin({v})**2 + cos({v})**2", f"1 - 2*sin({v})**2", f"2*sin({v})*cos({v})", f"(1 - cos(2*{v}))/2", f"tan({v})*cos({v})", f"sec({v})**2 - tan({v})**2",
                  f"sin({v})/cos({v}) + cos({v})/sin({v})", f"(sin({v}) + cos({v}))**2", f"cos({v})**4 - sin({v})**4", f"sin({v} + {a}) - sin({v})*cos({a})", f"cos(3*{v})", f"sin({v})**3",
                  f"log({v}) + log({a})", f"log({v}**2) - 2*log({v})", f"exp({v})*exp({a})", f"exp(2*log({v}))", f"sqrt({v}**2)", f"({v}**2 - 1)/({v} - 1)", f"{v}**{a}*{v}**2", f"(exp({v}) - exp(-{v}))/2",
                  f"cosh({v})**2 - sinh({v})**2", f"(1 + tan({v})**2)*cos({v})**2", f"sin({v})**4 + 2*sin({v})**2*cos({v})**2 + cos({v})**4", f"exp(I*{v}) + exp(-I*{v})", f"factorial(n + 1)/factorial(n)",
                  f"gamma({v} + 1)/gamma({v})", f"binomial(n + 1, 2) - binomial(n, 2)", f"sqrt(8) + sqrt(2)", f"1/(sqrt(2) + 1)", f"(sqrt(3) + 1)/(sqrt(3) - 1)", f"(x**3 - 1)/(x**2 + x + 1)")
        e = p(expr(), expr(), known)
        one = p("simplify", "simplify", "trigsimp", "trigsimp", "factor", "together", "cancel", "expand", "expand_trig", "logcombine", "powsimp", "radsimp",
                "ratsimp", "powdenest", "expand_log", "combsimp", "gammasimp", "nsimplify", "collect", "apart", "fu", "exptrigsimp", "signsimp", "nsimplify")
        opt = {"logcombine": p("", ", force=True"), "powsimp": p("", ", force=True", ", combine='exp'", ", combine='base'"), "expand_log": p("", ", force=True"),
               "powdenest": p("", ", force=True"), "trigsimp": p("", "", ", method='fu'", ", method='matching'", ", deep=True"), "simplify": p("", "", ", ratio=1", ", rational=True", ", inverse=True"),
               "collect": f", {v}", "apart": f", {p('x', v)}" if "x" in e else ""}

        def call(f, x):
            return f"{f}({x}{opt.get(f, '')})"

        rewrite = p("sin", "cos", "tan", "exp", "cot", "sqrt", "log", "Pow", "gamma", "factorial", "binomial", "sinh", "cosh")
        chain = call(p("factor", "simplify", "cancel", "together", "expand", "trigsimp", "radsimp", "powsimp"), call(one, e))
        return p(call(one, e), call(one, e), call(one, e), chain, chain, f"({e}).rewrite({rewrite})", f"simplify(({e}).rewrite({rewrite}))",
                 f"({e}).equals({p(e, known, '0', '1')})", f"simplify(({e}) - ({p(e, known)}))", f"({e}).expand(trig=True)", f"({e}).simplify()", f"({e}).trigsimp()",
                 f"({e}).factor()", f"({e}).cancel()", f"({e}).together()", f"({e}).powsimp()", f"({e}).ratsimp()", f"count_ops({call(one, e)})",
                 call(p("simplify", "factor", "trigsimp"), call(p("expand", "together", "cancel", "radsimp"), call(one, e))))

    def parameters(self):
        """Homework polynomials that are awkward rather than big: parameters with
        assumptions, extensions and moduli, partial fractions with symbols,
        cubics and quartics with symbolic coefficients, inequalities, systems
        with infinitely many solutions."""
        p = self.p
        fact = p("positive", "real", "integer", "nonzero", "negative", "nonnegative")
        a = p("a", "a", f"Symbol('a', {fact}=True)")
        b = p("b", f"Symbol('b', {p('positive', 'real', 'integer')}=True)")

        def coef(symbolic=True):
            plain = ["1", "2", "-1", "-3", "4", "1/2", "-2/3", "5", "0", "6"]
            more = [a, f"-{a}", f"2*{a}", f"({a} + 1)", f"{a}*{b}", f"{a}**2", b, f"({a} - {b})",
                    "sqrt(2)", "I", f"sqrt({a})", f"1/{a}"] if symbolic else ["sqrt(2)", "I", "3/4"]
            return p(*plain, *plain, *more)

        def poly(deg, symbolic=True, var="x"):
            terms = [f"({coef(symbolic)})*{var}**{i}" for i in range(deg, 0, -1) if i == deg or self.chance(.7)]
            return " + ".join(terms + [f"({coef(symbolic)})"])

        def integer_poly(deg, var="x"):
            terms = [f"{p('', '2*', '-', '3*', '-4*', '6*')}{var}**{i}" for i in range(deg, 0, -1) if i == deg or self.chance(.6)]
            return " + ".join(terms + [p("1", "-1", "2", "-6", "4", "0", "-3")])

        def factored(symbolic=True):
            roots = [p("1", "-2", "3", "1/2", a, f"-{a}", b, "sqrt(2)", "-sqrt(3)", "I", f"2*{a}")
                     if symbolic else p("1", "-2", "3", "1/2", "-1", "4") for _ in range(p(2, 3, 3, 4))]
            f = "*".join(f"(x - ({r}))" for r in roots)
            return f"expand({f})" if self.chance(.7) else f

        def rel():
            op = p("<", "<=", ">", ">=")
            left = p(integer_poly(p(1, 2, 2, 3)), f"({integer_poly(1)})/({integer_poly(p(1, 2))})",
                     f"Abs({integer_poly(1)})", f"({integer_poly(2)})*({integer_poly(1)})", factored(False))
            return f"{left} {op} {p('0', '0', '1', '-2', '3', 'x')}"

        def lin(names):
            return " + ".join(f"({p('1', '2', '-1', '3', '-2', '1/2', a)})*{n}" for n in names) + f" - ({p('0', '1', '4', '-3', b)})"

        deg = p(2, 3, 3, 4, 5)
        f, g = p(poly(deg), factored(), poly(deg, False)), p(poly(p(1, 2, 3)), factored())
        ext = p(", extension=sqrt(2)", ", extension=I", ", gaussian=True", ", extension=[sqrt(2), sqrt(3)]",
                ", extension=sqrt(-3)", ", domain=QQ.algebraic_field(sqrt(5))")
        mod = p(", modulus=2", ", modulus=3", ", modulus=5", ", modulus=7", ", modulus=11")
        ratio = p(f"({poly(p(0, 1, 2))})/({factored()})", f"({integer_poly(2)})/(({integer_poly(1)})*({integer_poly(2)}))",
                  f"1/((x - {a})*(x - {b}))", f"x/((x + {a})**2*(x - 1))", f"({a}*x + 1)/(x**2 - {a}**2)",
                  f"1/(x**2 + {a}**2)", f"(x**3 + {a})/(x**2 - 1)")
        cubic = p(f"x**3 + ({coef()})*x + ({coef()})", f"x**3 + ({coef()})*x**2 + ({coef()})",
                  f"x**3 - {a}", f"x**4 + ({coef()})*x**2 + ({coef()})", f"x**4 - {a}*x**2 + {b}",
                  f"x**3 + {a}*x**2 + {b}*x", f"x**4 - {a}", poly(p(3, 4)))
        e1, e2, e3 = lin("xyz"), lin("xyz"), lin("xy")
        dependent = p(f"[{e1}, {e2}, ({e1}) + ({e2})]", f"[{e1}, 2*({e1})]", f"[{e3}, -3*({e3})]",
                      f"[{e1}, {e2}]", f"[{e3}, {lin('xy')}]")
        return p(
            f"factor({f})", f"factor({f}, x)", f"factor({poly(deg, False)}{ext})", f"factor({integer_poly(deg)}{mod})",
            f"factor_list({f}, x)", f"factor({f}{ext})", f"sqf_list({f}, x)",
            f"Poly({f}, x)", f"Poly({f}, x).all_coeffs()", f"Poly({f}, x).LC()", f"Poly({f}, x).discriminant()",
            f"Poly({integer_poly(deg)}, x{mod})", f"Poly({integer_poly(deg)}, x{mod}).factor_list()",
            f"Poly({poly(deg, False)}, x{ext})", f"Poly({f}, x).domain", f"Poly({f}, x, {a}).degree_list()",
            f"gcd({f}, {g})", f"lcm({f}, {g})", f"cancel(({f})/({g}))", f"div({f}, {g}, x)", f"resultant({f}, {g}, x)",
            f"discriminant({f}, x)", f"together(1/({g}) + 1/x)",
            f"apart({ratio}, x)", f"apart({ratio}, x)", f"apart({ratio}, x, full={p('True', 'False')})",
            f"apart({ratio})",
            f"roots({cubic}, x)", f"roots({cubic}, x)", f"roots({cubic}, x, cubics=False)", f"roots({factored()}, x)",
            f"roots({cubic}, x, multiple=True)", f"solve({cubic}, x)", f"solveset({factored()}, x)",
            f"real_roots({integer_poly(deg)})", f"nroots({integer_poly(deg)}, n={p('5', '15')})",
            f"solve_univariate_inequality({rel()}, x)", f"solve_univariate_inequality({rel()}, x, relational=False)",
            f"reduce_inequalities([{rel()}, {rel()}], x)", f"reduce_inequalities({rel()}, x)", f"solve({rel()}, x)",
            f"solveset({rel()}, x, S.Reals)",
            f"linsolve({dependent}, [x, y, z])", f"linsolve({dependent}, [x, y])", f"solve({dependent}, [x, y, z], dict=True)",
            f"solve({dependent}, [x, y])", f"nonlinsolve([x*y - {a}, {lin('xy')}], [x, y])")

    def student(self):
        """What a student types into a homework program, and what the program then asks."""
        p = self.p
        k, n = lambda: p("2", "3", "4", "5", "6", "7", "9", "10"), p("2", "3", "4", "5")
        signed = lambda: p("", "-", "") + k()
        line = lambda: f"{k()}x {p('+', '-')} {k()}"
        u = p("x", "x", f"{k()}x", f"{k()}x", "x^2", "x/2", line())
        poly = p(f"{k()}x^2 {p('+', '-')} {line()}", f"x^3 {p('+', '-')} {line()}", f"{line()}", f"x^2 - {k()}", f"x^4 - {k()}x^2 + {k()}", f"(x + {k()})(x - {k()})", f"0.{k()}x^2 + 1.5x")
        trig = p("sin", "sin", "cos", "cos", "tan", "sec", "csc", "cot")
        f = p(
            poly, f"({poly})/({p(line(), 'x', 'x^2 + 1', 'x^2 - 4', 'x^2 + 5x + 6', 'x^2 - 6x + 9')})", f"{trig}({u})", f"{k()}{trig}({u})", f"{p('sin', 'cos')}^{p('2', '3', '4')}(x)", f"sin({u})cos({u})", f"tan(x)sec(x)", f"sec(x)^2",
            f"x{p('sin', 'cos')}({u})", f"x^2 {p('sin', 'cos')}({k()}x)", f"e^({p('-', '')}{u})", f"{k()}e^({p('-', '')}{k()}x)", f"x e^({p('-', '')}x)", f"x^2 e^({k()}x)", f"e^x {p('sin', 'cos')}(x)", f"x e^(-x^2)", f"ln({u})", f"x ln(x)", f"ln(x)/x", f"ln(x)^2", f"log(x, {p('2', '10')})",
            f"sqrt({line()})", f"sqrt({k()} - x)", f"x sqrt({p('x + 1', 'x^2 + 1', line())})", f"1/sqrt({p('x', 'x + 1', '1 - x^2', '4 - x^2', 'x^2 + 9')})", f"sqrt({p('4', '9', '16')} - x^2)", f"cbrt(x)", f"x^(2/3)", f"x^(-{k()})", f"{k()}/x^{n}", f"1/({line()})^{n}", f"1/(x^2 + {p('1', '4', '9', '16')})", f"1/(x^2 - {p('1', '4', '9')})", f"1/(x(x + {k()}))", f"(x + 1)/(x^2 {p('+', '-')} {line()})", f"x/(x^2 + {k()})",
            f"{k()}^x", f"arctan(x)", f"arcsin(x)", f"x arctan(x)", f"abs({line()})", f"(e^x - e^(-x))/2", f"1/(1 + e^x)", f"sinh({u})", f"cosh(x)^2", f"({line()})^{p('5', '7', '10')}", f"x({line()})^{n}", f"1/(1 + sin(x))", f"sin({k()}x)cos({k()}x)", f"sin(x)/x", f"x^{n} + {k()}^x", f"sqrt(x) + 1/sqrt(x)", f"(sqrt(x) + 1)^2/x")
        names = {"arctan": "atan", "arcsin": "asin", "arccos": "acos", "abs": "Abs", "e": "E"}
        def read(t):
            known = ", ".join(f"'{a}': {b}" for a, b in names.items() if re.search(rf"(?<![a-z]){a}(?![a-z])", t))
            return f"parse_expr('{t}', {{{known}}}, transformations='all')"
        end = lambda: p("0", "1", "2", "3", "4", "-1", "-2", "pi", "pi/2", "pi/4", "oo", "E", "0.5", "ln(2)", "sqrt(3)")
        a, b = p("0", "0", "1", "1", "2", "-1", "-pi", "pi/6", "-oo", "a"), end()
        g = read(f)
        at = p("0", "0", "1", "2", "3", "oo", "-oo", "pi", "pi/2", "-1", "a")
        small = p("0", "0", "1", "pi/4", "a")
        term = p(f"{k()}/n^{n}", f"(-1)^n/{p('n', 'sqrt(n)', 'n^2', '(2n + 1)', 'ln(n + 1)')}", f"{k()}(1/{k()})^n", f"(2/3)^(n + 1)", f"n/(n^2 + {k()})", f"n^2/{k()}^n", f"1/(n(n + {p('1', '2', '3')}))", f"1/(4n^2 - 1)", f"{k()}^n/n!", f"n!/n^n", f"x^n/{k()}^n", f"(x - {k()})^n/n", f"x^(2n)/(2n)!", f"(-1)^n x^(2n + 1)/(2n + 1)!", f"1/(n ln(n))", f"sin(n)/n^2", f"{line()}".replace("x", "n"), f"n^2 + {k()}n", f"ln(1 + 1/n)", f"(1 + 1/n)^n")
        top = lambda q: p(f"integrate({q}, x)", f"integrate({q}, x)", f"integrate({q}, (x, {a}, {b.replace('ln', 'log')}))", f"integrate({q}, (x, {a}, {b.replace('ln', 'log')}))", f"diff({q}, x)", f"diff({q}, x, 2)", f"simplify(diff({q}, x))", f"factor(diff({q}, x))",
            f"limit({q}, x, {at})", f"limit({q}, x, {at}, '-')", f"limit(({q} - ({q}).subs(x, {p('1', '2', 'a')}))/(x - {p('1', '2', 'a')}), x, {p('1', '2', 'a')})", f"limit((({q}).subs(x, x + h) - {q})/h, h, 0)", f"limit({q}/x, x, oo)", f"series({q}, x, {small}, {p('3', '4', '5', '6')})", f"series({q}, x, 0, {p('3', '4', '6')}).removeO()",
            f"integral_steps({q}, x)", f"manualintegrate({q}, x)", f"simplify(diff(integrate({q}, x), x) - {q})", f"integrate({q}, (x, {a}, {b.replace('ln', 'log')})).evalf()", f"Integral({q}, (x, 0, {k()})).evalf(6)", f"Integral({q}, (x, 0, 2)).as_sum({p('4', '6', '10')}, '{p('left', 'right', 'midpoint', 'trapezoid')}')", f"Integral({q}, x).transform(x, {p('2*x', 'x + 1', 'x - 1', 'x/3')})",
            f"solve({q}, x)", f"solve({q} - {k()}, x)", f"solve(diff({q}, x), x)", f"solveset({q}, x, S.Reals)", f"solveset(diff({q}, x) > 0, x, S.Reals)", f"continuous_domain({q}, x, S.Reals)", f"function_range({q}, x, Interval(0, {k()}))", f"maximum({q}, x, Interval(1, {k()}))", f"minimum({q}, x, Interval(1, {k()}))", f"is_increasing({q}, Interval(1, 2), x)", f"stationary_points({q}, x)", f"periodicity({q}, x)",
            f"integrate(pi*({q})**2, (x, 0, {k()}))", f"integrate(sqrt(1 + diff({q}, x)**2), (x, 1, 2))", f"integrate(({q})*exp(-s*x), (x, 0, oo))", f"laplace_transform({q}, x, s)", f"apart({q}, x)", f"expand({q})", f"factor({q})", f"together({q})", f"simplify({q})", f"({q}).subs(x, {end().replace('ln', 'log')})", f"nsimplify(integrate({q}, (x, 0, 1)))", f"dsolve(Eq(f(x).diff(x), {q}), f(x))", f"dsolve(f(x).diff(x, 2) + {signed()}*f(x) - {q}, f(x))", f"dsolve(f(x).diff(x) - {q}*f(x), f(x), ics={{f(0): {k()}}})", f"fourier_series({q}, (x, -pi, pi)).truncate(3)", f"integrate({q}, x).subs(x, 1) - integrate({q}, x).subs(x, 0)", g)
        t = read(term)
        sums = p(f"summation({t}, (n, {p('1', '1', '0', '2')}, oo))", f"summation({t}, (n, 1, {p('10', '20', 'k', 'k - 1')}))", f"Sum({t}, (n, 2, oo)).is_convergent()", f"Sum({t}, (n, 2, oo)).is_absolutely_convergent()", f"limit({t}, n, oo)", f"limit_seq({t}, n)", f"Sum({t}, (n, 1, oo)).evalf()", f"simplify({t}.subs(n, n + 1)/{t})", f"limit(Abs(simplify({t}.subs(n, n + 1)/{t})), n, oo)", f"product({t}, (n, 1, {p('5', 'k')}))")
        return sums if self.chance(.2) else top(g)

    def awkward(self):
        """Sizes at which a limit of ours could cut an answer short: numbers
        around the edges of machine integers, long ranges, lists and texts,
        empty and large matrices, high degrees."""
        p, r = self.p, self.r
        edge = lambda: p(-1, 1, 1) * (p(0, 2**15, 2**16, 2**24, 2**31, 2**31, 2**32, 2**32, 2**53, 2**63, 2**63, 2**64, 2**64, 2**127, 2**128, 10**6, 10**9, 10**18, 10**19, 10**30) + r.randint(-3, 3))
        z = lambda: str(e) if (e := edge()) >= 0 else f"({e})"
        up = lambda: str(abs(edge()) + 4)
        n = lambda: p(0, 1, 2, 5, 60, 61, 64, 65, 100, 128, 200, 255, 256, 257, 400, 500, 1000, 1001)
        m = lambda: p(0, 1, 2, 3, 9, 16, 17, 33, 60)
        long = lambda: p(1023, 1024, 1025, 4000, 4097, 9999, 10001, 65537, 100001, 500001, 700001)
        i, x = lambda: r.randint(1, 9), "x"
        a, b, c, N, L = z(), z(), z(), n(), long()
        code = p(
            # numbers
            f"{a}*{b} + {c}", f"Integer({a})*{b} - {c}", f"Integer({a})//{up()}", f"Integer({a}) % {up()}", f"{a} // {up()}, {a} % {up()}", f"divmod(Integer({a}), {up()})",
            f"{a} >> {n()}, {a} << {n()}", f"Integer({a}) & {b}, Integer({a}) | {b}, Integer({a}) ^ {b}", f"~{a}", f"Integer({a}) >> {n()}", f"Integer({a}) << {n()}",
            f"Rational({a}, {up()}) + Rational({b}, {up()})", f"Rational({a}, {up()})**{i()}", f"floor(Rational({a}, {i()})), ceiling(Rational({a}, {i()}))", f"Float({a})", f"Float({a}, {n() + 1})", f"float({a})", f"int(float({a}))", f"int({a}*1.0)",
            f"Float('1e{a}')".replace("(-", "-").replace(")')", "')"), f"Float(2)**{a}", f"exp({a}).evalf()", f"sin({a}).evalf()", f"log({up()}).evalf({N + 1})", f"N(sqrt({up()}), {n() + 1})", f"N(pi, {long()})", f"gamma(Float({a}))", f"tan({a}).n(30)", f"Float({a}) == {a}", f"round({a}.5)" if "(" not in a else f"round({a}/7, 3)",
            f"x**{a}*x**{b}", f"(x**{a})**{b}", f"(x**2)**{a}", f"(-1)**{a}", f"I**{a}", f"(-I)**{a}", f"(-x)**{a}", f"0**{a}", f"1**{a}", f"exp({a}*I*pi)", f"cos({a}*pi), sin({a}*pi/2)", f"cos({a}*pi/{i()})", f"tan(x + {a}*pi)", f"log(exp({a}))", f"root({up()}, {i()})", f"root(-{up()}, {n() + 1})", f"sqrt({up()}*{i()}**2)", f"sqrt({a})*sqrt({b})",
            f"Integer(2)**{n()}", f"Integer({i()})**(-{n()})", f"len(str(Integer({i()})**{p(3000, 4300, 9000, 20000)}))", f"Integer(10)**{p(4299, 4300)} % {up()}", f"binomial({up()}, {i()})", f"binomial({p(1000, 5000, 20000)}, {n()}) % {up()}", f"binomial({a}, {b})", f"factorial({n()}) % {up()}", f"factorial({p(3000, 20000)}) % {up()}", f"ff({up()}, {i()}), rf({up()}, {i()})", f"subfactorial({n()})", f"factorial2({n()})",
            f"fibonacci({n()}), lucas({n()})", f"fibonacci({p(5000, 20000)}) % {up()}", f"bernoulli({n()})", f"euler({n()})", f"harmonic({n()})", f"catalan({n()})", f"bell({n()})", f"tribonacci({n()})", f"partition({n()})", f"zeta({n() + 2})", f"zeta(-{n()})", f"stirling({p(60, 100, 130)}, {i()})", f"motzkin({n()})", f"genocchi({n() + 1})",
            # number theory
            f"factorint({up()})", f"isprime({up()})", f"nextprime({up()})", f"prevprime({up()})", f"divisor_count({up()})", f"divisors({up()})[-5:]", f"totient({up()})", f"primepi({p(10**4, 10**5, 10**6)})", f"prime({p(1000, 10001, 80000)})", f"len(list(primerange({up()}, {up()})))" if r.random() < .1 else f"list(primerange({(k := up())}, {k} + {p(100, 1000)}))", f"mobius({up()})",
            f"perfect_power({up()})", f"integer_nthroot({up()}, {p(2, 3, 10, 64, 1000, 2**31, 2**64)})", f"integer_log({up()}, {p(2, 3, 10, 2**32, 2**64)})", f"multiplicity({p(2, 3, 2**32)}, {up()})", f"mod_inverse({a}, {up()})", f"igcd({a}, {b}, {c}), ilcm({a}, {b})", f"igcdex({a}, {b})", f"pow({a}, {up()}, {up()})", f"Mod({a}, {b})", f"Mod(x**{up()}, {i()})", f"digits({a}, {p(2, 10, 256, 2**32, 2**64)})", f"continued_fraction(Rational({a}, {up()}))", f"egyptian_fraction(Rational({p(3, 7, 11)}, {p(100, 1009, 2**16 + 1)}))",
            f"crt([{up()}, {up()}], [{a}, {b}])", f"sqrt_mod({a}, {up()})", f"n_order({i()}, {p(2**31 - 1, 2**32 + 15, 2**61 - 1)})", f"primitive_root({p(2**31 - 1, 2**32 + 15, 2**61 - 1)})", f"trailing({a})", f"nsimplify({a}.5)" if "(" not in a else f"nsimplify({a}/3)", f"Integer({a}).bit_length()", f"cyclotomic_poly({n() + 1}, x)", f"primorial({n() + 1})", f"sorted(sqrt_mod({p(1, 4, 0)}, {p(2**24, 3**12, 2**4*3**2*5*7*11*13)}, True))[-9:]",
            # ranges, lists and texts
            f"sum(range({L}))", f"sum([k % {i()} for k in range({L})])", f"len(list(range({L}))), max(range({L}))", f"len(range({a}, {b}, {p(1, 2, 3, 2**33, -1)}))", f"list(range({(k := z())}, {k} + {i()}))", f"{a} in range({up()})", f"range({up()})[-1]", f"list(range({up()}))[{-i()}:]" if r.random() < .05 else f"list(range({L}))[{-i()}:]", f"[1, 2, 3]*{p(0, 3, 1000)} == [1, 2, 3]", f"len([1, 2]*{L})", f"[1, 2, 3][{a}:{b}]", f"[1, 2, 3][{a}]", f"(1, 2, 3)[::{a}]", f"'abcdef'[{a}:]", f"'abc'*{p(0, -1, 5)}", f"len('ab'*{L})", f"('ab'*{L}).count('ba')", f"('x'*{L} + 'y').find('y')", f"'x'.rjust({n()})", f"'%d' % {a}", f"'{{:,}}'.format({a})", f"'{{:e}}'.format({a})", f"hex({a}), bin({a}), oct({a})", f"int('{up()}', {p(10, 16, 36)})", f"int('1'*{p(4300, 4301, 100)}) % {up()}",
            f"str({a}*{b}), str(Integer({a})**{i()})", f"Range({a}, {b}).size", f"Range({a}, {b}, {p(1, 2, 7, 2**33)})[{p(0, -1, 5, 2**33)}]", f"len(Range({L}))", f"sum(Range({L}))", f"list(Range({a}, {b}))[-3:]" if r.random() < .05 else f"Range({a}, oo)[:3]", f"{a} in Range({b}, oo, {i()})", f"Range({a}, {b}).inf, Range({a}, {b}).sup", f"Range({L}).intersect(Range({b}, {c}, {i()}))", f"len(FiniteSet(*range({p(1000, 1025, 5000)})))", f"Interval({a}, {b}).measure", f"Intersection(Interval({a}, {b}), S.Integers)", f"sorted(set(range({L})))[-3:]", f"dict(zip(range({L}), range({L})))[{L - 1}]", f"len(set(k*k % {p(1009, 65537)} for k in range({L})))",
            f"list(itertools.islice(itertools.count({a}), 3))", f"len(list(subsets(range({p(9, 12, 14)}))))", f"len(list(subsets(range({p(20, 30)}), 3)))", f"len(list(multiset_permutations(range({p(4, 7)}))))", f"sum(1 for _ in partitions({p(20, 30, 40)}))", f"len(list(multiset_partitions({p(5, 8, 9)})))", f"nC({n()}, {i()}), nP({n()}, {i()})", f"len(list(cartes(range({p(30, 65)}), range({p(30, 65)}))))", f"len(list(combinations(range({p(20, 24)}), 5)))", f"list(sieve.primerange({L}))[-3:]", f"Permutation({p(100, 1025, 5000)}).size", f"Permutation(list(range(1, {p(100, 1025)})) + [0]).order()", f"SymmetricGroup({p(20, 21, 25, 40)}).order()", f"len(list(SymmetricGroup({p(5, 6)}).generate()))", f"(Permutation([1, 2, 0, 4, 3])**{a}).array_form", f"nT({p(30, 60)}), nT({p(10, 20)}, 3)",
            # sums and products, symbols
            f"Sum(k, (k, {a}, {b})).doit()", f"summation(k**{i()}, (k, 1, {up()}))", f"Sum(1/k, (k, 1, {p(100, 1000)})).doit()", f"Product(k, (k, 1, {p(50, 170, 300)})).doit()", f"summation(2**k, (k, 0, {n()}))", f"Sum(x**k, (k, 0, {p(60, 100, 300)})).doit()", f"len(symbols('a:{p(1000, 1025, 5000)}'))", f"symbols('x{a}')" if "(" not in a else f"Symbol('x')*{a}", f"Add(*symbols('a:{p(60, 300, 1025)}')).args[-1]", f"len(Mul(*symbols('a:{p(60, 300, 1025)}')).args)", f"Add(*[x]*{L})", f"Mul(*[x]*{L})", f"Max(*range({p(100, 1025)}))", f"diff(x**{a}, x, {i()})", f"diff(x**{N}, x, {n()})", f"diff(exp(2*x), x, {n()})", f"diff(sin(x), x, {up()})", f"Derivative(f(x), (x, {n()}))", f"integrate(x**{a}, x)", f"integrate(x**{N}, (x, 0, {i()}))", f"limit(x**{a}, x, oo)", f"limit((1 + 1/x)**({i()}*x), x, oo)", f"series(exp(x), x, 0, {p(30, 61, 70)}).coeff(x, {p(29, 60, 61)})", f"series(1/(1 - x), x, 0, {p(60, 61, 62, 100)})", f"series(sin(x), x, 0, {p(59, 61, 63)})", f"series(x**{N}*cos(x), x, 0, {p(5, 62, 70)})", f"O(x**{a}) + x**{b}",
            f"expand((x + 1)**{n()}).coeff(x, {i()})", f"expand((x + y)**{p(60, 100, 256, 257)}).coeff(y, {p(30, 57)})", f"len(expand((x + y + z)**{p(20, 30, 40)}).args)", f"expand((x + 1)**{N}).subs(x, {i()})", f"(x + 1).subs(x, {a})", f"Poly(x**{N} - 1, x).degree()", f"Poly((x + 1)**{p(100, 500)}, x).coeff_monomial(x**{i()})", f"factor(x**{p(60, 100, 105, 128, 240)} - 1)", f"factor_list(x**{p(255, 256, 500)} - 1)[1][:3]", f"Poly(x**{N} + {a}*x + {b}, x).eval({i()})", f"gcd(x**{n()} - 1, x**{n()} - 1)", f"div(x**{n()} - 1, x**{i()} - 1, x)[1]", f"rem(x**{N}, x**2 - x - 1, x)", f"resultant(x**{p(20, 60)} - 1, x**{p(5, 30)} + 2, x)", f"discriminant(x**{p(20, 60)} + x + 1, x)", f"Poly(x**{p(100, 500)} + {i()}, x, modulus={p(2, 7, 65537, 2**31 - 1, 2**61 - 1)}).pow(2).degree()", f"Poly({a}*x + {b}, x, modulus={p(7, 2**31 - 1, 2**61 - 1, 2**89 - 1)})", f"chebyshevt({n()}, x).subs(x, {i()})", f"legendre({p(20, 60, 100)}, x).coeff(x, {i()})", f"hermite({p(20, 60, 100)}, {i()})", f"laguerre({p(20, 60, 100)}, {i()})", f"Poly(x**{p(60, 100)} - 2, x).count_roots()", f"count_roots((x - {a})*(x - {b})*(x**2 - 2))", f"real_roots((x - {a})*(x - {b}))", f"roots(x**2 + {a}*x + {b})", f"solve(x**2 - {a})", f"solve(x - {a}*x + {b})", f"nroots(x**{p(20, 60, 100)} - 1, n=5)[:3]", f"len(nroots(x**{p(20, 60)} + x + 1, n=5))", f"degree(x**{up()} + 1, x)", f"factor(x**{up()}*y + x**{up()})", f"solve(x**{p(20, 60, 100)} - 1)[:3]", f"len(solve(x**{p(20, 60, 100)} - 1))", f"solveset(sin(x) - 1, x, Interval(0, {p(100, 1000)}))", f"interpolate([k**2 for k in range(1, {p(10, 30, 61)})], x)", f"apart(1/(x**{p(8, 12, 20)} - 1))", f"cancel((x**{n()} - 1)/(x - 1)).subs(x, 2)", f"Poly(range({p(100, 1000, 1025)}), x).degree()",
            # matrices
            f"zeros({m()}, {m()}).shape", f"eye({m()}).det()", f"Matrix({m()}, {m()}, lambda i, j: i*j + {i()}).rank()", f"Matrix({(k := m())}, {k}, lambda i, j: 1/(i + j + Integer(1))).trace()", f"Matrix({(k := p(0, 1, 2, 9, 16, 17, 33))}, {k}, lambda i, j: Integer({i()})**(i*j) % 97).det()", f"(eye({(k := m())})*{a}).det()", f"(eye({(k := m())})*{i()} + ones({k})).inv()[:3]", f"ones({(k := m())})**{n()} == ones({k})*{k}", f"Matrix([[1, 1], [1, 0]])**{n()}", f"Matrix([[{a}, {b}], [{c}, {z()}]]).det()", f"Matrix([[{a}, {b}], [{c}, {z()}]]).inv()", f"Matrix([[{i()}, {i()}], [0, {i()}]])**{p(60, 200)}", f"Matrix([[0, 1], [0, 0]])**{up()}", f"eye(2)**{up()}", f"diag(*range({m()})).charpoly().degree()" , f"diag(*range({p(0, 1, 5, 17)})).eigenvals()", f"Matrix({m()}, {m()}, range).shape" if 0 else f"Matrix(1, {m()}, lambda i, j: j)*Matrix({m()}, 1, lambda i, j: i)", f"zeros({m()}, 0).T.shape, zeros(0, {m()}).det()" , f"Matrix({p(5, 33, 60)}, {p(5, 33, 60)}, lambda i, j: (i*7 + j*j) % 11).rref()[1]", f"len(Matrix({p(3, 33)}, {p(40, 60)}, lambda i, j: (i*7 + j*j) % 11).nullspace())", f"str(ones({m()}, {m()}))", f"SparseMatrix({up()}, {up()}, {{(1, 1): 2}}).shape", f"SparseMatrix({up()}, {up()}, {{(3, 1): 2}})[3, 1]", f"MatrixSymbol('A', {up()}, {up()}).shape", f"MatrixSymbol('A', {up()}, 3)[{a}, 1]", f"hstack({i()})" if 0 else f"Matrix.hstack(*[eye(2)]*{p(1, 60, 600)}).shape", f"Matrix(range({p(100, 1025)})).norm()",
            # logic
            f"satisfiable(And(*[Or(symbols(f'a{{k}}'), Not(symbols(f'a{{k + 1}}'))) for k in range({p(5, 40, 70)})])) is not False", f"len(list(satisfiable(Or(*symbols('a:{p(3, 6, 9)}')), all_models=True)))", f"simplify_logic(And(*symbols('a:{p(5, 8, 9, 12)}')))", f"len(truth_table_rows)" if 0 else f"len(list(truth_table(Or(*symbols('a:{p(3, 8, 11)}')), symbols('a:{p(3, 8, 11)}'))))",
            f"nsum" if 0 else f"Sum(1/k**2, (k, 1, oo)).evalf({p(15, 50, 100)})", f"Integral(exp(-x**2), (x, 0, {i()})).evalf({p(15, 50, 70)})", f"nsolve(x**{i()} - {up()}, x, {up()})", f"besselj({n()}, {i()}).evalf()", f"polygamma({p(0, 5, 60)}, {i()}).evalf()", f"uppergamma({p(2, 60, 100)}, x).subs(x, 1)", f"expand_func(gamma(x + {n()})).subs(x, 1)", f"gammasimp(gamma(x + {n()})/gamma(x))" , f"rf(x, {n()}).subs(x, 1)", f"combsimp(factorial(k + {i()})/factorial(k))", f"LC(Poly({a}*x**3 + {b}*x))", f"Poly({a}*x**2 + {b}*x + {c}).primitive()", f"terms_gcd({a}*x**{up()} + {b}*x**{up()})",
            f"powsimp(x**{a}*y**{a})", f"powdenest((x**{a})**y)", f"simplify(x**{a}/x**{b})", f"together(1/x**{a} + 1/x**{b})", f"collect({a}*x**{up()} + {b}*x**{up()}, x)", f"Eq(x, {a}).subs(x, {b})", f"{a} < {b}, Integer({a}) >= {b}, {a} == Float({b})", f"abs({a}), sign({a}), -{a}", f"hash({a}), hash(Integer({a}))", f"hash(Rational({a}, {up()}))", f"random_poly(x, 3, 0, 1)" if 0 else f"Float({a}, 5)*Float({b}, 30)", f"latex({a}*x**{b})", f"pretty({a}*x + {b})", f"srepr(Float({a})/3)")
        # (in statements, a number is a Python int)
        return f"do from sympy.abc import *\ndo from sympy import *\ndo import itertools\n{code}" if r.random() < .6 else code

    def marking(self):
        """An answer that a student typed (right, right in another form, or
        nearly right) and how a program marks it against the expected one."""
        p, r = self.p, self.r
        i = lambda lo=2, hi=12: r.randint(lo, hi)
        a, b, c, d, n = i(), i(), i(), i(), i(2, 5)
        s, x = p("+", "-"), p("x", "x", "x", "x", "y", "t", "a", "theta")
        k = p("", "", str(a))
        ax, sx, cx, tx = f"{k}{x}", f"sin({k}{x})", f"cos({k}{x})", f"tan({k}{x})"
        q = p(2, 3, 5, 6, 7, 10)
        deg = p(15, 18, 30, 36, 45, 60, 72, 75, 90, 105, 120, 135, 150, 210, 225, 240, 300, 315, 330, 390)
        fn = p("sin", "cos", "tan")
        # ways to write one and the same thing
        same = p(
            # fractions and polynomials
            (f"({a}{x} + {b})/{c}", f"{a}{x}/{c} + {b}/{c}", f"{a}/{c} {x} + {b}/{c}"),
            (f"{a}/{b} + {c}/{d}", f"{a * d + b * c}/{b * d}", f"({a}*{d} + {b}*{c})/({b}*{d})", f"{(a * d + b * c) / (b * d):.3f}"),
            (f"({x} + {a})({x} - {b})", f"{x}^2 + {a - b}{x} - {a * b}".replace("+ -", "- "), f"{x}({x} - {b}) + {a}({x} - {b})"),
            (f"({a}{x} {s} {b})^2", f"{a * a}{x}^2 {s} {2 * a * b}{x} + {b * b}", f"{a * a}({x} {s} {b}/{a})^2"),
            (f"{a}/({x} + {b}) + {c}/({x} - {d})", f"({a}({x} - {d}) + {c}({x} + {b}))/(({x} + {b})({x} - {d}))"),
            (f"({x}^2 - {a * a})/({x} - {a})", f"{x} + {a}", f"({x} + {a})({x} - {a})/({x} - {a})"),
            (f"({x}^3 - {a ** 3})/({x} - {a})", f"{x}^2 + {a}{x} + {a * a}"),
            (f"1/(1/{x} + 1/{a})", f"{a}{x}/({x} + {a})", f"{x}/(1 + {x}/{a})"),
            (f"({x} + y)^{n} - ({x} - y)^{n}", f"expand(({x} + y)^{n} - ({x} - y)^{n})"),
            (f"-{b}/(2*{a}) + sqrt({b * b} + 4*{a}*{c})/(2*{a})", f"(-{b} + sqrt({b * b + 4 * a * c}))/{2 * a}", f"{2 * c}/({b} + sqrt({b * b + 4 * a * c}))"),
            # roots and powers
            (f"sqrt({a * a * q})", f"{a}sqrt({q})", f"{a * q}/sqrt({q})", f"({a * a * q})^(1/2)"),
            (f"{a}/sqrt({q})", f"{a}sqrt({q})/{q}", f"sqrt({a * a}/{q})"),
            (f"1/(sqrt({q}) {s} {a})", f"(sqrt({q}) {'-' if s == '+' else '+'} {a})/({q} - {a * a})"),
            (f"sqrt({q + b} + 2sqrt({q * b}))", f"sqrt({q}) + sqrt({b})"),
            (f"sqrt({x}^2)", f"abs({x})", x), (f"sqrt({a * a}{x}^{2 * n})", f"{a}{x}^{n}", f"{a}abs({x}^{n})"),
            (f"{x}^({a}/{b}) {x}^({c}/{d})", f"{x}^({a * d + b * c}/{b * d})"), (f"({x}^{a})^(1/{b})", f"{x}^({a}/{b})"),
            (f"cbrt({q ** 3 * 2}{x}^3)", f"{q}{x}cbrt(2)"), (f"({x}^{n} y^-2)^-3", f"y^6/{x}^{3 * n}", f"{x}^(-{3 * n})y^6"),
            (f"{a}^({x} + {n})", f"{a ** n} {a}^{x}", f"{a}^{x} {a}^{n}"), (f"{q * q}^{x}", f"{q}^(2{x})", f"({q}^{x})^2"),
            # logarithms and exponentials
            (f"ln({a}{x})", f"ln({a}) + ln({x})"), (f"ln({x}^{n})", f"{n}ln({x})"), (f"ln({x} + {a}) - ln({x})", f"ln(1 + {a}/{x})", f"ln(({x} + {a})/{x})"),
            (f"log({a}, {b})", f"ln({a})/ln({b})"), (f"e^({n}ln({x}))", f"{x}^{n}"), (f"ln({a ** n})", f"{n}ln({a})"), (f"e^({x} + {a})", f"e^{x} e^{a}"),
            (f"(e^{x} + e^(-{x}))^2 - (e^{x} - e^(-{x}))^2", "4"), (f"cosh({ax})^2 - sinh({ax})^2", "1"), (f"tanh({x})", f"(e^{x} - e^(-{x}))/(e^{x} + e^(-{x}))", f"1 - 2/(e^(2{x}) + 1)"),
            # trigonometry
            (f"{sx}^2", f"1 - {cx}^2", f"(1 - cos(2*{ax}))/2", f"{tx}^2 {cx}^2"), (f"sin(2{x})", f"2sin({x})cos({x})", f"2tan({x})/(1 + tan({x})^2)"),
            (f"cos(2{x})", f"cos({x})^2 - sin({x})^2", f"1 - 2sin({x})^2", f"2cos({x})^2 - 1", f"(1 - tan({x})^2)/(1 + tan({x})^2)"),
            (f"{tx}", f"{sx}/{cx}", f"1/cot({ax})", f"sec({ax})/csc({ax})"), (f"sec({ax})^2 - 1", f"{tx}^2", f"{sx}^2/{cx}^2"),
            (f"({a}{sx} + {a}{cx})^2", f"{a * a} + {2 * a * a}{sx}{cx}", f"{a * a}(1 + sin(2*{ax}))"), (f"(1 - {cx})/{sx}", f"{sx}/(1 + {cx})", f"tan({ax}/2)", f"csc({ax}) - cot({ax})"),
            (f"sin({x} + pi/{n})", f"sin({x})cos(pi/{n}) + cos({x})sin(pi/{n})"), (f"sin({x} + y)", f"sin({x})cos(y) + cos({x})sin(y)"), (f"cos({x} - pi/2)", f"sin({x})", f"-cos({x} + pi/2)"),
            (f"sin({a}{x})cos({b}{x})", f"(sin({a + b}{x}) + sin({a - b}{x}))/2"), (f"sin(3{x})", f"3sin({x}) - 4sin({x})^3"), (f"{sx}^4 - {cx}^4", f"-cos(2*{ax})", f"1 - 2{cx}^2"),
            (f"{a}sin({x}) + {b}cos({x})", f"sqrt({a * a + b * b})sin({x} + atan({b}/{a}))"), (f"1/(1 + {sx}) + 1/(1 - {sx})", f"2sec({ax})^2", f"2/{cx}^2"),
            (f"{fn}({deg}*pi/180)", f"{fn}({deg}deg)", f"{fn}(pi*{deg}/180)", f"{getattr(__import__('math'), fn)(deg * 0.017453292519943295):.4f}"),
            (f"{fn}({deg}*pi/180)", p("1/2", "sqrt(3)/2", "sqrt(2)/2", "1/sqrt(2)", "-1/2", "1", "sqrt(3)", "1/sqrt(3)", "-sqrt(3)/3", "(sqrt(6) - sqrt(2))/4", "(sqrt(6) + sqrt(2))/4", "2 - sqrt(3)", "(sqrt(5) - 1)/4", "0")),
            (f"arcsin({p('1/2', 'sqrt(2)/2', '-1', 'sqrt(3)/2')})", p("pi/6", "pi/4", "-pi/2", "30deg", "pi/3")), (f"arctan({x}) + arctan(1/{x})", "pi/2"), (f"cos(arcsin({x}))", f"sqrt(1 - {x}^2)"),
            # derivatives and integrals that were worked out
            (f"diff({x}^{n}*exp({a}*{x}), {x})", f"{x}^{n - 1} e^({a}{x})({n} + {a}{x})"), (f"diff(sin({a}*{x})/{x}, {x})", f"({a}{x} cos({a}{x}) - sin({a}{x}))/{x}^2"),
            (f"diff(({x}**2 + {a})/({x} + {b}), {x})", f"({x}^2 + {2 * b}{x} - {a})/({x} + {b})^2"), (f"diff(sqrt({a}*{x}**2 + {b}), {x})", f"{a}{x}/sqrt({a}{x}^2 + {b})"),
            (f"diff(log(sin({a}*{x})), {x})", f"{a}cot({a}{x})"), (f"diff({x}**{x}, {x})", f"{x}^{x}(ln({x}) + 1)"), (f"diff(tan({x})**{n}, {x})", f"{n}tan({x})^{n - 1} sec({x})^2"))
        same = list(same)
        r.shuffle(same)
        one, two = same[0], same[-1]

        def nearly(t):
            """`t` with one slip in it."""
            places = [m for m in re.finditer(r"\d+|[+-]|sin|cos|sqrt", t)]
            if not places:
                return t + " + 1"
            m = p(*places)
            w = m[0]
            new = {"+": "-", "-": "+", "sin": "cos", "cos": "sin", "sqrt": "2"}.get(w) or p(str(int(w) + 1), str(int(w) * 2), str(max(int(w) - 1, 0)))
            return t[:m.start()] + new + t[m.end():]
        if self.chance(.35):
            two = nearly(two)
        about = p("", "", "", "", "positive=True", "real=True")

        def read(t):
            names = {"arctan": "atan", "arcsin": "asin", "abs": "Abs", "e": "E", "deg": "pi/180"}
            known = [f"'{w}': {v}" for w, v in names.items() if re.search(rf"(?<![a-z]){w}(?![a-z])", t)]
            if about:
                known.append(f"'{x}': Symbol('{x}', {about})")
            return f"parse_expr('{t}', {{{', '.join(known)}}}, transformations='all')"
        one, two = read(one), read(two)
        z = f"Symbol('{x}'{', ' + about if about else ''})"
        return p(
            *[f"simplify({one} - {two})"] * 3, *[f"simplify({one} - {two}) == 0"] * 2, *[f"({one}).equals({two})"] * 4, f"simplify({two})", f"trigsimp({one} - {two})", f"trigsimp({two})",
            f"radsimp({two})", f"factor({two})", f"factor({one} - {two})", f"expand({one} - {two})", f"expand({two}, trig=True)", f"together({one} - {two})", f"cancel({one} - {two})",
            f"ratsimp({two})", f"nsimplify({two})", f"powsimp({two})", f"logcombine({two}, force=True)", f"simplify({one}/{two})", f"simplify(Eq({one}, {two}))", f"Eq({one}, {two})", f"({one} - {two}).is_zero",
            f"abs(N({one} - {two})) < 1e-6" if x not in one else f"({one} - {two}).subs({z}, {p('2', '1/3', '0.7', 'pi/5')}).evalf()", f"solve({one} - {two}, {z})", f"solve({two} - {i()}, {z})",
            f"solveset({one} - {two}, {z}, S.Reals)", f"collect(expand({two}), {z})", f"FiniteSet({one}, {two})", f"FiniteSet(*solve({z}**2 - {a + b}*{z} + {a * b}, {z})) == FiniteSet({a}, {p(b, b, b + 1)})",
            f"Interval({min(a, b)}, {max(a, b)}) == ({z} >= {min(a, b)}).as_set().intersect(({z} <= {p(max(a, b), max(a, b) + 1)}).as_set())" if about != "positive=True" else f"simplify({one})",
            f"Equivalent({p('x >> y', '~(x & y)', 'x & (y | z)')}, {p('~x | y', '~y >> ~x', '~x | ~y', '(x & y) | (x & z)', 'x | (y & z)')}).simplify()", f"reduce_inequalities([{two} {p('<', '>=')} {i()}], {z})" if self.chance(.3) else f"simplify({two} - {one})")

    def typed(self):
        """A problem of calculus whose symbols have assumptions."""
        line = getattr(self, self.p("integrals", "integral", "limits", "limit", "series", "sums", "summing", "transforms"))()
        x = self.p("positive", "positive", "real", "negative", "integer", "nonnegative")
        n = self.p("integer", "integer", "positive", "even")
        kinds = {"x": f"{x}=True", "a": self.p("positive=True", "real=True", "negative=True"), "n": f"{n}=True{', positive=True' if n != 'positive' else ''}",
                 "b": "positive=True", "t": self.p("positive=True", "real=True"), "s": self.p("positive=True", "complex=True")}
        return re.sub(r"\b([xansbt])\b(?!['=])", lambda m: f"Symbol('{m[1]}', {kinds[m[1]]})", line)

    def summing(self):
        t = self.p(self.poly("k", 3), f"{self.num()}**k", "1/k", "1/k**2", "1/k**3", "x**k", "x**k/factorial(k)", "k*x**k", "(-1)**k/k", "1/(k*(k + 1))",
                   "binomial(n, k)", "k*binomial(n, k)", "binomial(n, k)*x**k", "1/factorial(k)", "(-1)**k*x**(2*k)/factorial(2*k)", "sin(k*x)", "k**a", "a**k",
                   f"1/({self.poly('k', 2)})", "harmonic(k)", "f(k)", f"({self.poly('k', 2)})*2**k", "1/(k**2 + 1)", self.e(1).replace("x", "k"), "(-1/2)**k", "k**2/3**k")
        ends = self.p("(k, 1, n)", "(k, 0, n)", "(k, 1, oo)", "(k, 0, oo)", "(k, 1, 10)", "(k, 0, 5)", "(k, a, b)", "(k, 1, n - 1)", "(k, n, 2*n)", "(k, 2, oo)", "(k, 3, 1)")
        return self.p(
            f"summation({t}, {ends})", f"summation({t}, {ends})", f"summation({t}, {ends})", f"Sum({t}, {ends}).doit()", f"product({t}, {ends})", f"Product({t}, {ends}).doit()",
            f"Sum({t}, {ends}).{self.p('evalf()', 'n(5)', 'is_convergent()', 'is_absolutely_convergent()', 'diff(x)', 'free_symbols', 'reverse_order(0)', 'change_index(k, k + 1)', 'euler_maclaurin()', 'simplify()', 'is_zero', 'subs(n, 3)', 'subs(n, 3).doit()', 'expand()', 'factor()', 'rewrite(Product)')}",
            f"Product({t}, {ends}).{self.p('evalf()', 'is_convergent()', 'rewrite(Sum)', 'simplify()', 'reverse_order(0)', 'free_symbols')}",
            f"gosper_sum({t}, {ends})", f"hyperexpand(hyper([{self.many(self.num, 0, 2)}], [{self.many(self.num, 0, 1)}], {self.p('x', '1', '-1', 'x**2')}))",
            f"Sum({t}, {ends}) + Sum({t}, {ends})", f"summation({self.poly('kx', 2)}, (k, 1, x), (x, 1, n))",
            f"sequence({self.poly('k', 2)}, (k, 0, {self.p('5', 'oo')}))[:4]", f"SeqFormula({self.poly('n', 2)}, (n, 0, 9)) + SeqPer(({self.many(self.num, 1, 3)},), (n, 0, 9))")

    def set_(self, d=1):
        if d > 0 and self.chance(.5):
            a, b = self.set_(d - 1), self.set_(d - 1)
            return self.p(f"Union({a}, {b})", f"Intersection({a}, {b})", f"Complement({a}, {b})", f"SymmetricDifference({a}, {b})", f"ProductSet({a}, {b})")
        ends = sorted(self.r.sample(["-oo", "-2", "0", "1/2", "1", "2", "3", "5", "oo"], 2), key=lambda t: float(eval(t.replace("oo", "1e9"))))
        return self.p(
            f"Interval({ends[0]}, {ends[1]}, {self.p('True', 'False')}, {self.p('True', 'False')})", f"Interval({ends[0]}, {ends[1]})", f"FiniteSet({self.many(self.num, 1, 4)})",
            f"FiniteSet({self.many(lambda: self.e(1), 1, 3)})", "S.Reals", "S.Integers", "S.Naturals", "S.Naturals0", "S.Rationals", "S.Complexes", "EmptySet",
            f"Range({self.r.randint(-5, 5)}, {self.r.randint(-9, 20)}, {self.p('1', '2', '-1', '3')})", f"Range({self.p('0, oo', '-oo, 0', '1, oo, 2', '0, -oo, -3')})",
            f"ImageSet(Lambda(n, {self.p('2*n', 'n**2', '2*n + 1', 'n*pi', '2*n*pi + pi/2', '1/n')}), {self.p('S.Integers', 'S.Naturals', 'Range(4)')})",
            f"ConditionSet(x, {self.p('x > 1', 'Eq(sin(x), 0)', 'x**2 < 2')}, {self.p('S.Reals', 'S.Integers', 'Interval(0, 5)')})", "Interval(a, b)", "Interval(0, a)")

    def set_methods(self):
        a, b = self.set_(self.p(0, 1, 1)), self.set_(self.p(0, 0, 1))
        return self.p(
            self.set_(2), f"({a}).{self.p('union', 'intersect', 'is_subset', 'is_disjoint', 'is_superset', 'is_proper_subset', 'symmetric_difference')}({b})",
            f"({a}).{self.p('complement(S.Reals)', 'boundary', 'closure', 'interior', 'measure', 'inf', 'sup', 'is_open', 'is_closed', 'is_empty', 'is_finite_set', 'is_iterable', 'as_relational(x)', 'powerset()', 'kind', 'free_symbols', 'is_countable')}",
            f"({a}).contains({self.p(self.num(), self.e(1))})", f"({self.num()}) in ({a})", f"({a}) - ({b})", f"({a}) & ({b})", f"({a}) | ({b})", f"({a}) == ({b})",
            f"imageset(x, {self.p(self.e(1), self.poly('x', 2))}, {a})", f"list(({a}))[:3]" if "oo" not in a and "S." not in a else f"({a}).subs(a, 1)", f"simplify({a})", f"len({a})")


    # -- special functions and matrices

    FUNCTIONS = {
        1: "sin cos tan cot sec csc sinc asin acos atan acot asec acsc sinh cosh tanh coth sech csch asinh acosh atanh acoth asech acsch exp log LambertW"
           " gamma loggamma digamma trigamma erf erfc erfi erfinv erfcinv Ei Si Ci Shi Chi li Li fresnels fresnelc expint(2,X) E1 airyai airybi airyaiprime airybiprime"
           " factorial factorial2 subfactorial fibonacci lucas tribonacci bernoulli euler catalan harmonic genocchi bell(X) partition motzkin andre"
           " Abs sign re im arg conjugate floor ceiling frac sqrt cbrt Heaviside DiracDelta zeta dirichlet_eta riemann_xi elliptic_k elliptic_e polar_lift unpolarify periodic_argument(X,2*pi) exp_polar exp_polar(I*X)"
           " primorial(X) Max(X,2) Min(X,1) adjoint transpose real_root(X,3) stieltjes sympify",
        2: "besselj bessely besseli besselk hankel1 hankel2 jn yn marcumq(1,X) beta lowergamma uppergamma polygamma zeta polylog atan2 binomial ff rf RisingFactorial"
           " legendre chebyshevt chebyshevu hermite hermite_prob laguerre chebyshevt_root chebyshevu_root elliptic_f elliptic_e elliptic_pi mathieus(X) harmonic KroneckerDelta Max Min Mod log"
           " fibonacci bell bernoulli euler root SingularityFunction(1) DiracDelta Heaviside expint betainc(1,1) genocchi stirling LambertW",
        3: "gegenbauer assoc_legendre assoc_laguerre jacobi(1) Ynm(0) elliptic_pi bell LeviCivita Max Min betainc(X) betainc_regularized(1) SingularityFunction nC multigamma(X) appellf1(1,1) lerchphi",
    }

    def value(self):
        """Something to put into a function."""
        return self.p(
            self.num(), self.num(), self.num(), "x", "x", "y", "n", "-x", "2*x", "x + 1", "x + pi", "I*x", "x*y", "1/x", "x**2", "sqrt(x)", "0", "1", "-1", "oo", "-oo", "zoo", "nan", "I", "-I", "2*I", "1 + I", "pi", "-pi", "E",
            f"{self.r.randint(-9, 25)}*pi/{self.p(2, 3, 4, 5, 6, 8, 10, 12, 24)}", f"{self.r.randint(-9, 9)}*I*pi/{self.p(2, 3, 4, 6)}", f"Rational({self.r.randint(-9, 15)}, {self.p(2, 2, 3, 4, 5)})", f"{self.r.randint(-40, 90) / 16}", f"{self.r.randint(-40, 90) / 16} + {self.r.randint(1, 30) / 8}*I",
            "sqrt(3)/2", "-sqrt(2)/2", "sqrt(2 - sqrt(3))/2", "p", "-p", "t", "k", "exp(x)", "log(x)", "asin(x)", "acos(y)", "f(x)", "exp_polar(I*pi)", "sqrt(2)", "GoldenRatio", "EulerGamma", "AccumBounds(0, 1)")

    def with_values(self):
        n = self.p(1, 1, 1, 2, 2, 3)
        name = self.p(*self.FUNCTIONS[n].split())
        name, _, given = name.partition("(")
        given = given.rstrip(")").split(",") if given else []
        if "X" in given:
            return f"{name}({', '.join(self.value() if a == 'X' else a for a in given)})"
        return f"{name}({', '.join([*given, *(self.value() for _ in range(n - (len(given) if n > 1 else 0)))])})"

    def functions(self):
        f = self.with_values()
        if self.chance(.3):
            return f
        way = self.p(
            "evalf()", "evalf()", "evalf(30)", "n(5)", "diff(x)", "diff(x, 2)", "diff(y)", "diff(n)", "as_real_imag()", "expand(func=True)", "expand(complex=True)", "expand(trig=True)", "series(x, 0, 3)", "as_leading_term(x)", "is_real", "is_positive",
            "is_zero", "is_finite", "is_integer", "is_extended_real", "is_nonnegative", "is_algebraic", "is_rational", "conjugate()", "inverse()", "args", "free_symbols", "subs(x, 0)", "subs(x, 1)", "subs(x, oo)", "subs(n, 2)", "subs(x, y)", "limit(x, 0)", "limit(x, oo)",
            "simplify()", "rewrite(exp)", "rewrite(gamma)", "rewrite(hyper)", "rewrite(meijerg)", "rewrite(cos)", "rewrite(sin)", "rewrite(tan)", "rewrite(log)", "rewrite(besselj)", "rewrite(Piecewise)", "rewrite(Sum)", "rewrite(Integral)", "rewrite(factorial)", "rewrite(erf)", "rewrite(zeta)",
            "rewrite(uppergamma)", "rewrite(expint)", "rewrite(sqrt)", "rewrite(Heaviside)", "rewrite(polygamma)", "rewrite(harmonic)", "rewrite(jn)", "rewrite(besseli)", "rewrite(binomial)", "rewrite(tractable)", "is_commutative", "period()", "fdiff()", "fdiff(2)", "count_ops()", "is_comparable", "nseries(x, n=2)", "integrate(x)")
        return f"({f}).{way}" if self.chance(.75) else f"{f} {self.p('+', '*', '-', '/', '**')} {self.with_values()}"

    def matrices(self):
        """Methods of matrices that have a use, with fitting arguments."""
        n = self.p(1, 2, 2, 3, 3, 4)
        numbers = self.chance(.7)
        kind = self.p("", "", "", "", "Sparse", "Immutable", "ImmutableSparse")
        def new(rows, cols):
            m = self.mat(rows, cols, numbers)
            return {"": m, "Sparse": f"SparseMatrix({m})", "Immutable": f"ImmutableMatrix({m})", "ImmutableSparse": f"ImmutableSparseMatrix({m})"}[kind]
        a, b = new(n, n), new(n, n)
        if self.chance(.25):
            a = f"({a} + {a}.T)"
        i, j = self.r.randrange(n), self.r.randrange(n)
        way = self.p(
            "det()", f"det(method='{self.p('berkowitz', 'bareiss', 'lu', 'laplace', 'bird')}')", "inv()", f"inv(method='{self.p('GE', 'LU', 'ADJ', 'CH', 'LDL', 'QR', 'BLOCK')}')", "rref()", "rref(pivots=False)", "rref(normalize_last=False)", "rank()", "nullspace()", "columnspace()", "rowspace()", "left_eigenvects()",
            "eigenvals()", "eigenvals(multiple=True)", "eigenvects()", "eigenvals(rational=False)", "charpoly()", "charpoly(x)", "charpoly(y).as_expr()", "trace()", "adjugate()", "cofactor_matrix()", f"cofactor({i}, {j})", f"minor({i}, {j})", f"minor_submatrix({i}, {j})", "LUdecomposition()", "LUdecompositionFF()", "LUdecomposition_Simple()",
            "QRdecomposition()", "LDLdecomposition()", "LDLdecomposition(hermitian=False)", "cholesky()", "cholesky(hermitian=False)", "diagonalize()", "is_diagonalizable()", "is_diagonalizable(reals_only=True)", "jordan_form()", "jordan_form(calc_transform=False)", "singular_values()", "condition_number()", "norm()", "norm(1)", "norm(oo)", "norm(2)", "norm('fro')", "exp()", "log()", "is_positive_definite", "is_negative_semidefinite", "is_indefinite",
            "is_symmetric()", "is_hermitian", "is_nilpotent()", "is_echelon", "is_upper", "is_lower_hessenberg", "is_strongly_diagonally_dominant", "echelon_form()", "echelon_form(with_pivots=True)", "connected_components()", "connected_components_decomposition()", "strongly_connected_components()", "strongly_connected_components_decomposition()", "upper_hessenberg_decomposition()", "rank_decomposition()", "singular_value_decomposition()",
            "bidiagonalize()", "bidiagonal_decomposition()", "gauss_jordan_solve(ones(%d, 1))" % n, "LUsolve(ones(%d, 1))" % n, "solve(ones(%d, 1))" % n, "solve_least_squares(ones(%d, 1))" % n, "QRsolve(ones(%d, 1))" % n, "LDLsolve(ones(%d, 1))" % n, "pinv()", "pinv_solve(ones(%d, 1))" % n, "pinv(method='ED')", "irregular()" if n < 1 else "is_square", "flat()", "tolist()", "todok()", "vec()", "vech(check_symmetry=False)",
            f"row_del({i})" if not kind.startswith("Imm") else "shape", f"row({i})", f"col({j})", f"row_insert({i}, ones(1, {n}))", f"col_insert({j}, zeros({n}, 1))", f"row_join(eye({n}))", f"col_join(eye({n}))", "permute([%s])" % ", ".join(map(str, self.r.sample(range(n), n))), f"elementary_row_op('n->kn', {i}, 3)", f"elementary_col_op('n<->m', col1={i}, col2={j})",
            f"extract([{i}], [{j}, {i}])", "upper_triangular(1)", "lower_triangular(-1)", "diagonal()", f"diagonal({self.p(-1, 1, 0)})" if n > 1 else "diagonal()", "get_diag_blocks()", "applyfunc(lambda e: e**2)", "xreplace({x: 1})", "subs(x, 2)", "evalf(8)", "simplify()", "expand()", "free_symbols", "atoms()", "has(x)", "values()", "iter_items()" if n < 1 else "nnz()" if "Sparse" in kind else "H", "C", "D" if n == 4 else "T", "as_real_imag()",
            f"dot({new(n, 1)})", f"multiply_elementwise({b})", f"analytic_func(exp(x), x)", f"jacobian(Matrix([x, y]))" if n < 1 else "vec()", f"reshape(1, {n * n})", f"rot90({self.p(1, 2, -1)})", "is_anti_symmetric()", f"pow(3, method='{self.p('cayley', 'jordan', 'multiply', 'mulsimp')}')", "sum()" if n < 1 else "is_zero_matrix", "kind", "to_DM()" if n < 1 else "is_symbolic()", "hat()" if n < 1 else "limit(x, 0)", "diff(x)", "integrate(x)", "integrate((x, 0, 1))")
        shape = self.p(1, 2, 3)
        return self.p(
            f"({a}).{way}", f"({a}).{way}", f"({a}).{way}", f"({a}).{way}", f"({a})*({b})", f"({a})**{self.p(2, 3, -1, 0, 'n', 'Rational(1, 2)', 10)}", f"({a}) + ({b})", f"({a})/2 - ({b})*x", f"({a}) == ({b})", f"({new(n, shape)}).{self.p('T', 'rref()', 'rank()', 'nullspace()', 'pinv()', 'QRdecomposition()', 'LUdecomposition()', 'singular_values()', 'norm()', 'columnspace()', 'echelon_form()', 'rank_decomposition()')}",
            f"diag({a}, {b})", f"({a})[{self.p(':, 0', '0, :', '-1, -1', '0', ':', '0:2, 0', '::2, :')}]", f"Matrix.hstack({a}, {b})", f"Matrix.vstack({a}, {b})", f"({new(3, 1)}).cross({new(3, 1)})", f"wronskian([{self.e(1)}, {self.e(1)}], x)", f"hessian({self.poly('xy', 3)}, (x, y))", f"GramSchmidt([{new(2, 1)}, {new(2, 1)}], {self.p('True', 'False')})", f"({new(2, 1)}).jacobian([x, y])",
            f"smith_normal_form({a}, domain=ZZ)", f"hermite_normal_form({a})", f"smith_normal_decomp({a}, domain=ZZ)", f"casoratian([2**n, n], n)", f"Matrix({n}, {n}, lambda i, j: i {self.p('+', '*', '-', '**')} j)", f"jordan_cell({self.num()}, {n})", f"companion(Poly({self.poly('x', 3)}, x))" if self.chance(.3) else f"randMatrix({n}, seed=1)" if n < 1 else f"kronecker_product({a}, {b})")


    # -- every method and function there is

    def thing(self):
        """An object of one of many classes."""
        m, n = self.r.randint(-6, 12), self.r.randint(2, 9)
        return self.p(
            self.e(1), self.e(2), self.e(2), "x", "pi", "I", "oo", "-oo", "zoo", "nan", "S.Half", "E", "GoldenRatio", "S.EulerGamma",
            f"Integer({m})", f"Rational({m}, {n})", f"Float('{m}.{n}')", "sqrt(2)", "x + 1", "x*y", "x**2", "2*x*y + 3", "exp(x)", "sin(x)", "f(x)", "f(x).diff(x)",
            f"Poly({self.poly('x', 3)}, x)", f"Poly({self.poly('x', 3)}, x)", f"Poly({self.poly('xy', 2)}, x, y)", f"Poly({self.poly('x', 3)}, x, modulus=5)", "Poly(x**2 + sqrt(2), x, extension=True)",
            f"PurePoly({self.poly('x', 2)}, x)", f"groebner([{self.poly('xy', 2)}, {self.poly('xy', 1)}], x, y)", "CRootOf(x**5 - x + 1, 0)", "RootSum(x**3 + x + 1, Lambda(x, log(x)))",
            self.mat(2, 2), self.mat(3, 3, True), self.mat(2, 2, True), self.mat(2, 3), self.mat(3, 1), f"SparseMatrix({n}, {n}, {{(0, 0): 1, (1, 1): x}})", "eye(3)", "zeros(2, 3)",
            "MatrixSymbol('A', 2, 2)", "MatrixSymbol('A', n, n)", "MatrixSymbol('A', 2, 2)*MatrixSymbol('B', 2, 2)", "MatrixSymbol('A', 2, 2) + MatrixSymbol('B', 2, 2)", "MatrixSymbol('A', 2, 2).T", "MatrixSymbol('A', 2, 2).I", "Identity(2)", "ZeroMatrix(2, 3)", "OneMatrix(2, 2)",
            "Trace(MatrixSymbol('A', 2, 2))", "BlockMatrix([[Identity(2), ZeroMatrix(2, 2)]])", "DiagonalMatrix(MatrixSymbol('A', 2, 2))", "HadamardProduct(MatrixSymbol('A', 2, 2), MatrixSymbol('B', 2, 2))", "KroneckerProduct(MatrixSymbol('A', 2, 2), MatrixSymbol('B', 2, 2))", "MatrixSymbol('A', 2, 2)[0, 1]", "FunctionMatrix(2, 2, Lambda((x, y), x + y))",
            f"Integral({self.integrand()}, x)", f"Integral({self.poly('x', 2)}, (x, 0, {self.p('1', 'a', 'oo')}))", "Integral(x*y, (x, 0, 1), (y, 0, x))", f"Sum({self.poly('k', 2)}, (k, 1, {self.p('n', '5', 'oo')}))", "Product(k, (k, 1, n))",
            f"Limit(sin(x)/x, x, 0)", "Derivative(f(x), x, 2)", "Derivative(x**2*y, x, y)", "Subs(f(x).diff(x), x, 0)", f"O(x**{n})", f"x + O(x**{n})", "O(1/x, (x, oo))", "fps(exp(x), x)", "fourier_series(x, (x, -pi, pi))",
            "sequence(n**2, (n, 0, oo))", "SeqPer((1, 2, 3), (n, 0, 10))", "SeqFormula(n**2, (n, 0, 5)) + SeqPer((1, 2), (n, 0, 5))", "RecursiveSeq(f(n - 1) + f(n - 2), f(n), n, [0, 1])",
            self.set_(0), self.set_(0), self.set_(1), "S.Reals**2", "PowerSet(FiniteSet(1, 2))", "ComplexRegion(Interval(0, 1)*Interval(0, 1))", "DisjointUnion(Interval(0, 1), Interval(0, 2))",
            "Tuple(1, x, y)", "Dict({x: 1, y: 2})", "Lambda(x, x**2)", "Lambda((x, y), x + y)", "Piecewise((x, x > 0), (1, True))", "x > 1", "Eq(x, y)", "And(x > 1, y < 2)", "Symbol('x') & Symbol('y')", "Not(x)", "true", "Wild('w')", "Dummy('d')", "Symbol('x', positive=True)", "Symbol('A', commutative=False)",
            "hyper([1, 2], [3], x)", "meijerg([[1], []], [[0], []], x)", "gamma(x)", "besselj(n, x)", "factorial(n)", "binomial(n, k)", "Abs(x)", "log(x)", "tan(x)", "erf(x)", "atan2(y, x)", "Max(x, y)", "Heaviside(x)", "DiracDelta(x)", "zeta(x)", "KroneckerDelta(n, k)", "LambertW(x)", "polylog(2, x)", "Function('f')", "sin", "exp",
            "ZZ", "QQ", "GF(5)", "QQ[x]", "ZZ.frac_field(x)", "QQ.algebraic_field(sqrt(2))", "RR", "EX", "ZZ_I", f"ring('x, y', QQ)[1]**2 + {n}", "ring('x, y', ZZ)[0]", "field('x', ZZ)[1]/2", f"DomainMatrix.from_Matrix({self.mat(2, 2, True)})", f"AlgebraicNumber(sqrt({n}))", "poly(x**2 + 1).rep")

    ARGUMENTS = {
        "x": "x", "y": "y", "z": "z", "t": "t", "s": "s", "symbol": "x", "sym": "x", "symbols": "[x, y]", "syms": "x", "var": "x", "variable": "x", "variables": "[x, y]", "gen": "x", "gens": "x", "dummy": "Dummy('u')", "wrt": "x",
        "f": "x**2 + 1", "g": "x + 1", "h": "x", "p": "x**2 - 1", "q": "x + 2", "K": "QQ", "domain": "QQ", "ring": "ZZ", "field": "QQ", "matrix": "Matrix([[1, 2], [3, 4]])", "m": "2", "A": "Matrix([[1, 2], [3, 4]])", "B": "Matrix([[0, 1], [1, 0]])", "M": "Matrix([[1, 2], [3, 4]])", "mat": "Matrix([[1, 2], [3, 4]])", "rhs": "Matrix([1, 2])",
        "x0": "0", "a": "1", "b": "2", "c": "3", "lim": "oo", "func": "sin", "func_name": "'f'", "relation": "Eq(x, 1)", "rel": "x > 1", "set": "Interval(0, 1)", "s1": "Interval(0, 1)", "rows": "2", "cols": "2", "method": "'lu'", "hint": "'mul'", "string": "'x + 1'", "name": "'q'", "names": "'x, y'", "text": "'x'", "pattern": "x**2", "mapping": "{x: 2}", "rule": "{x: 2}", "repl_dict": "{}", "limits": "(x, 0, 1)", "args": "x", "seq": "[1, 2, 3]", "sequence": "[1, 2, 3]", "iterable": "[1, 2, 3]", "l": "[3, 1, 2]", "data": "[1, 2, 3]", "points": "[1, 2, 3]", "eq": "x**2 - 4", "eqs": "[x + y - 1, x - y]", "equations": "[x + y - 1, x - y]", "system": "[x + y - 1, x - y]", "polys": "[x**2 + y, y**2 - 1]", "exprs": "[x + 1, x**2]", "expr": None, "other": None, "old": "x", "new": "y"}

    def argument(self, name):
        if self.chance(.05):
            return self.e(1)
        got = self.ARGUMENTS.get(name, 0)
        if got == 0:
            return self.p("x", "2", "1", "0", "3", "y")
        return got or self.p(self.e(1), self.e(2), self.thing())

    def arguments(self, f):
        """Arguments that go with the signature of `f`."""
        import inspect
        out = []
        try:
            params = list(inspect.signature(f).parameters.values())
        except (TypeError, ValueError):
            return self.p("", "x", "2")
        for p in params:
            if p.name in ("self", "cls"):
                continue
            if p.kind == p.VAR_POSITIONAL:
                name = p.name.rstrip("s")
                out += [self.argument(name) for _ in range(self.p(0, 1, 1, 2))]
            elif p.kind == p.VAR_KEYWORD:
                continue
            elif p.default is p.empty and p.kind != p.KEYWORD_ONLY:
                out.append(self.argument(p.name))
            elif self.chance(.12):
                value = {True: "False", False: "True"}.get(p.default) if isinstance(p.default, bool) else self.argument(p.name)
                out.append(f"{p.name}={value}")
        # (the keyword arguments after the others)
        out.sort(key=lambda a: bool(re.match(r"\w+=[^=]", a)))
        return ", ".join(out)

    SKIP = ("print", "interactive", "Error", "Failed", "Exception", "NotAlgebraic", "NotInvertible", "NotReversible", "NotSupported", "numpy", "public", "FunctionClass", "MatrixBase", "handler", "preview", "plot", "test", "doctest", "init_", "random", "rand", "show", "lambdify", "source", "free_symbols_in_domain", "cse", "mpmath")

    def member(self):
        """A method or attribute of an object."""
        import sympy
        while True:
            o = self.thing()
            named = {"f": sympy.Function("f"), "g": sympy.Function("g")}
            names = {n: sympy.Symbol(n) for n in "xyzanpktb"}
            try:
                value = eval(re.sub(r"(?<![\w'.])(\d+)(?![\w'.])", r"Integer(\1)", o), {**vars(sympy), **names, **named})
            except Exception:
                continue
            members = [m for m in dir(value) if not m.startswith("_") and not any(w in m for w in self.SKIP)]
            if not members:
                continue
            name = self.p(*members)
            if self.chance(.04):
                name = self.p("__len__", "__hash__", "_eval_simplify", "__str__", "__iter__", "__contains__", "__getitem__", "_sorted_args", "_hashable_content", "sort_key", "class_key")
            try:
                f = getattr(value, name)
            except Exception:
                return f"({o}).{name}"
            if callable(f) and not isinstance(f, sympy.Basic):
                return f"({o}).{name}({self.arguments(f)})"
            return f"({o}).{name}"

    def call(self):
        """A function of the namespace that `from sympy import *` gives."""
        import sympy
        names = [n for n in sorted(sympy.__all__) if callable(getattr(sympy, n, None)) and not any(w in n for w in self.SKIP)]
        name = self.p(*names)
        return f"{name}({self.arguments(getattr(sympy, name))})"

    # -- larger systems

    def linear_systems(self):
        """Up to 6 linear equations, with numbers, letters and fractions of them."""
        n = self.p(2, 3, 3, 4, 4, 5, 6)
        names = [f"x{i}" for i in range(1, n + 1)]
        style = self.p("numbers", "letters", "letters", "few", "fractions", "roots")
        m = n + self.p(0, 0, 0, 0, 1, -1)
        full = self.p(1, 1, .8, .5)

        def c(i, j):
            k = str(self.r.randint(-6, 9))
            if self.r.random() > full:
                return "0"
            if style == "letters":
                return f"a{i}{j}" if n <= 4 else self.p("a", "b", "c", k)
            if style == "few":
                return self.p("a", "b", "a + b", "a*b", "a - 1", "a**2", "2*b", k, k, "0")
            if style == "fractions":
                return self.p("1/a", "a/b", "1/(a + b)", "b/2", "1/(a - 1)", "a", k, k, "2/3")
            if style == "roots":
                return self.p("sqrt(2)", "sqrt(3)", "1 + sqrt(2)", "I", k, k, k, "1/2")
            return self.p(k, k, k, "1/2", "-3/4")
        rows = [[c(i, j) for j in range(n + 1)] for i in range(m)]
        if self.chance(.15):
            rows[-1] = rows[0]
        eqs = [" + ".join(f"({a})*{v}" for a, v in zip(row, names)) + f" - ({row[-1]})" for row in rows]
        system, unknowns = f"[{', '.join(eqs)}]", ", ".join(names)
        matrix = f"Matrix([{', '.join('[' + ', '.join(row[:-1]) + ']' for row in rows)}])"
        right = f"Matrix([{', '.join(row[-1] for row in rows)}])"
        return self.p(
            f"solve({system}, [{unknowns}])", f"solve({system}, [{unknowns}])", f"solve({system}, [{unknowns}], dict=True)",
            f"linsolve({system}, [{unknowns}])", f"linsolve({system}, [{unknowns}])", f"linsolve(({matrix}, {right}), [{unknowns}])",
            f"nonlinsolve({system}, [{unknowns}])", f"solve({system}, [{unknowns}], set=True)",
            f"{matrix}.gauss_jordan_solve({right})", f"{matrix}.LUsolve({right})" if m >= n else f"{matrix}.nullspace()")

    def poly_systems(self):
        """2 to 4 polynomial equations, many with solutions that are numbers."""
        n = self.p(2, 2, 2, 3, 3, 4)
        names = "xyzt"[:n]
        at = {v: self.r.randint(-3, 4) for v in names}
        letters = self.chance(.25)

        def monomial(deg):
            return "*".join(self.r.choice(names) for _ in range(self.r.randint(1, deg)))

        def equation(deg):
            terms = [(self.r.choice([1, 1, 2, -1, -3, 4]), monomial(deg)) for _ in range(self.r.randint(2, 3))]
            left = " + ".join(f"{c}*{m}" for c, m in terms)
            if letters and self.chance(.5):
                return f"{left} - {self.p('a', 'b', 'a*b', 'a + 1')}"
            if self.chance(.75):
                return f"{left} - ({sum(c * eval(m, {}, at) for c, m in terms)})"
            return f"{left} - {self.r.randint(-5, 9)}"
        degrees = [self.p(2, 2, 3)] + [self.p(1, 1, 2) for _ in range(n - 1)]
        eqs = [equation(d) for d in degrees] + ([equation(1)] if self.chance(.1) else [])
        if n == 3 and self.chance(.2):
            eqs = ["x + y + z - 6", "x*y + y*z + z*x - 11", self.p("x*y*z - 6", "x**2 + y**2 + z**2 - 14")]
        system, unknowns = f"[{', '.join(eqs)}]", ", ".join(names)
        return self.p(
            f"solve({system}, [{unknowns}])", f"solve({system}, [{unknowns}])", f"solve({system}, [{unknowns}], dict=True)", f"solve({system})",
            f"nonlinsolve({system}, [{unknowns}])", f"nonlinsolve({system}, [{unknowns}])", f"solve_poly_system({system}, {unknowns})",
            f"groebner({system}, {unknowns}, order={self.p('lex', 'grevlex')!r})", f"solve({system}, [{unknowns[:4]}])")

    def letter_odes(self):
        """Differential equations with letters as coefficients."""
        y, d, d2 = "f(x)", "f(x).diff(x)", "f(x).diff(x, 2)"
        a, b, c = (self.p("a", "b", "c", "k", "a + 1", "2*a", "a*b", "k**2", "2", "-1") for _ in range(3))
        r = self.p("0", "0", "a", "x", "a*x", "exp(b*x)", "sin(k*x)", "cos(x)", "x*exp(x)", "x**2")
        one = self.p(
            f"{d} - {a}*{y} - {r}", f"{d} + {a}*x*{y} - {r}", f"x*{d} - {a}*{y} - {r}", f"{d} - {a}*{y}*({b} - {y})",
            f"{d} - {a}*{y} - {b}*{y}**2", f"{d} - {a}*({b} - {y})", f"{d} - {a}*sqrt({y})", f"{d} - {a}*{y}**2 - {b}", f"(x + {a})*{d} - {y}",
            f"{d} - ({a}*x + {b}*{y})/x", f"{d} - {a}*{y}/x - {b}*{y}**2")
        two = self.p(
            f"{d2} + {a}*{y} - {r}", f"{d2} - {a}*{d} - {r}", f"{d2} + {a}*{d} + {b}*{y}", f"{c}*{d2} + {a}*{d} + {b}*{y} - {r}",
            f"x**2*{d2} + {a}*x*{d} + {b}*{y}", f"{d2} + k**2*{y} - {self.p('0', 'sin(k*x)', 'cos(a*x)', 'exp(a*x)')}",
            f"{d2} - 2*{a}*{d} + ({a})**2*{y} - {r}", f"f(x).diff(x, 3) - {a}*{d}")
        system = self.p(
            f"[{d} - {a}*{y} - {b}*g(x), g(x).diff(x) - {c}*g(x)], [f(x), g(x)]", f"[{d} - {a}*g(x), g(x).diff(x) + {b}*f(x)], [f(x), g(x)]",
            f"[{d} - {a}*{y}, g(x).diff(x) - {b}*{y} - {r}], [f(x), g(x)]")
        ics = self.p("", "", ", ics={f(0): 1}", ", ics={f(0): b}")
        ics2 = self.p("", "", "", ", ics={f(0): 1, f(x).diff(x).subs(x, 0): c}")
        return self.p(f"dsolve({one}, {y}{ics})", f"dsolve({one}, {y})", f"dsolve({two}, {y}{ics2})", f"dsolve({two}, {y})", f"dsolve({system})",
                      f"classify_ode({self.p(one, two)}, {y})", f"checkodesol({one}, dsolve({one}, {y}))")


KINDS = {
    "parse": 3, "show": 4, "diff": 3, "expand": 3, "factor": 2, "polys": 3, "domains": 3, "collect": 2,
    "subs": 3, "solve": 4, "matrix": 4, "simple": 1,
    "integral": 4, "limit": 4, "series": 3, "sums": 3, "ode": 3, "trig": 4, "stats": 3, "shapes": 3,
    "sets": 3, "transforms": 2, "assume": 3,
    "solvers": 5, "numbers": 3, "groups": 4, "logic": 3, "chain": 8,
    "functions": 5, "matrices": 5,
    "deep": 4,
    "integrals": 3, "limits": 3, "summing": 2, "set_methods": 2, "member": 4, "call": 4, "typed": 4, "large": 4, "homework": 6, "student": 6, "marking": 6, "awkward": 6, "parameters": 6, "forms": 6, "printers": 6, "printers_exotic": 6,
    "linear_systems": 4, "poly_systems": 4, "letter_odes": 4,
}
# where the names are that `from sympy import *` does not give
HOMES = {
    "ntheory.residue_ntheory": "n_order primitive_root is_primitive_root is_quad_residue sqrt_mod nthroot_mod quadratic_residues"
    " legendre_symbol jacobi_symbol discrete_log quadratic_congruence polynomial_congruence",
    "ntheory.modular": "crt solve_congruence", "ntheory.digits": "digits", "ntheory.bbp_pi": "pi_hex_digits",
    "ntheory.continued_fraction": "continued_fraction continued_fraction_periodic continued_fraction_reduce",
    "ntheory.factor_": "factorrat antidivisors udivisors is_perfect is_abundant is_deficient is_amicable core proper_divisors"
    " smoothness_p abundance mersenne_prime_exponent is_carmichael",
    "ntheory.primetest": "is_strong_lucas_prp is_square mr",
    "ntheory.multinomial": "binomial_coefficients multinomial_coefficients",
    "core.intfunc": "igcdex",
    "combinatorics.permutations": "Permutation Cycle", "combinatorics.perm_groups": "PermutationGroup",
    "combinatorics.named_groups": "SymmetricGroup CyclicGroup AlternatingGroup DihedralGroup AbelianGroup",
    "combinatorics.graycode": "GrayCode", "combinatorics.polyhedron": "Polyhedron tetrahedron cube octahedron",
    "combinatorics.subsets": "Subset", "combinatorics.partitions": "Partition IntegerPartition", "combinatorics.prufer": "Prufer",
    "logic.boolalg": "Xnor to_anf distribute_and_over_or distribute_or_over_and to_int_repr is_nnf is_cnf is_dnf ANFform"
    " gateinputcount truth_table term_to_integer",
    "logic.inference": "valid entails", "solvers.simplex": "linprog lpmin lpmax",
    "matrices.normalforms": "smith_normal_form hermite_normal_form smith_normal_decomp", "functions.combinatorial.numbers": "nC nP nT stirling",
    "printing.glsl": "glsl_code", "printing.maple": "maple_code", "printing.rcode": "rcode", "printing.pycode": "MpmathPrinter SymPyPrinter CmathPrinter",
    "printing.numpy": "NumPyPrinter SciPyPrinter CuPyPrinter JaxPrinter", "printing.tensorflow": "TensorflowPrinter", "printing.pytorch": "TorchPrinter",
    "printing.lambdarepr": "LambdaPrinter NumExprPrinter IntervalPrinter", "printing.dot": "dotprint", "printing.tree": "tree", "printing.str": "sstrrepr",
    "printing.smtlib": "smtlib_code", "physics.vector.printing": "vlatex vsprint vpprint",
    "matrices.expressions": "HadamardProduct HadamardPower KroneckerProduct DiagMatrix DiagonalMatrix FunctionMatrix DotProduct PermutationMatrix OneMatrix",
    "tensor.array.expressions.array_expressions": "ArrayContraction ArrayTensorProduct ArrayDiagonal PermuteDims ArrayAdd ArraySymbol ZeroArray OneArray",
    "tensor.tensor": "TensorIndexType TensorIndex TensorHead", "tensor.toperators": "PartialDerivative",
    "physics.quantum": "Ket Bra Operator Dagger HermitianOperator UnitaryOperator OuterProduct InnerProduct IdentityOperator TimeDepKet Commutator AntiCommutator TensorProduct HilbertSpace FockSpace ComplexSpace L2",
    "physics.quantum.spin": "JzKet JxBra JzKetCoupled Jz Jplus J2 Rotation WignerD", "physics.quantum.qubit": "Qubit QubitBra IntQubit", "physics.quantum.gate": "X CNOT H T UGate", "physics.quantum.qft": "QFT",
    "physics.quantum.boson": "BosonOp BosonFockKet", "physics.quantum.fermion": "FermionOp", "physics.quantum.pauli": "SigmaZ SigmaX", "physics.quantum.cartesian": "XKet PxBra", "physics.quantum.density": "Density",
    "physics.quantum.state": "Wavefunction", "physics.quantum.cg": "CG Wigner3j Wigner6j Wigner9j", "physics.vector": "ReferenceFrame dynamicsymbols", "vector": "CoordSys3D Gradient Divergence Curl Cross Dot Laplacian",
    "physics.units": "meter kilogram newton second joule speed_of_light Quantity Dimension", "stats": "Normal", "stats.symbolic_probability": "Expectation Variance Covariance Probability",
    "combinatorics": "Permutation Cycle PermutationGroup SymmetricGroup Partition IntegerPartition free_group", "categories": "Object NamedMorphism IdentityMorphism Category Diagram",
    "physics.control.lti": "TransferFunction Series Parallel Feedback TransferFunctionMatrix", "diffgeom": "WedgeProduct Differential BaseScalarField", "diffgeom.rn": "R2 R2_r",
    "codegen.ast": "Assignment Variable Pointer Element Declaration For While CodeBlock FunctionPrototype FunctionDefinition FunctionCall AddAugmentedAssignment aug_assign Return Print Comment QuotedString Scope Stream none float64"
    " complex64 int16 integer real FloatType break_ continue_", "core.symbol": "Str", "core.kind": "UndefinedKind NumberKind", "matrices.kind": "MatrixKind", "series.sequences": "SeqAdd SeqPer SeqFormula",
    "integrals.transforms": "LaplaceTransform FourierTransform InverseMellinTransform", "calculus.accumulationbounds": "AccumBounds", "polys.rings": "ring", "polys.fields": "field",
}
HOMES = {name: module for module, names in HOMES.items() for name in names.split()}
FACTS = ("positive", "real", "integer", "negative", "nonzero", "nonnegative", "imaginary")


@functools.cache
def home(name):
    """The line that imports a name of HOMES, from the module that has it."""
    path = f"sympy.{HOMES[name]}"
    thing = getattr(importlib.import_module(path), name)
    if isinstance(thing, (type, types.FunctionType)):
        module, own = thing.__module__, thing.__qualname__
        if getattr(importlib.import_module(module), own, None) is thing:
            path = f"{module}.{own}"
            return f"{'class' if isinstance(thing, type) else 'function'} {path} as {name}"
    return f"sympy {HOMES[name]}.{name} as {name}"


def problem(seed, kinds):
    g = Problems(seed)
    kind = g.r.choices(kinds, [KINDS[k] for k in kinds])[0]
    code = getattr(g, kind)()
    # (Python reads `f` and `g` as symbols in the arguments of calls)
    code = re.sub(r"(?<![\w'.])([fg])(?=\()", r"Function('\1')", code)
    if kind not in ("parse", "student", "marking", "awkward"):
        # a number with a name of its own, so that `1/2` is no float
        for name in "xyank":
            if g.chance(.15):
                symbol = f"Symbol({name!r}, {g.p(*FACTS)}=True)"
                code = re.sub(rf"(?<![\w'.]){name}(?![\w'=])", symbol, code)
    if "\n" not in code or kind == "awkward":
        used = [w for w in dict.fromkeys(re.findall(r"(?<![\w'.])[A-Za-z_]\w*", code)) if w in HOMES]
        code = "".join(home(w) + "\n" for w in used) + code
    return kind, code


# ---------------------------------------------------------------------------
# SymPy's answers


class TooLong(BaseException):
    pass


def stop(*_):
    raise TooLong


class Numpy:
    """numpy for the code whose answers need it, and for no other: rsympy
    stands for SymPy without numpy, except in what plots draw and in what
    comes with them. (matplotlib is never there.)"""
    WITH = ("sympy.physics.continuum_mechanics.", "sympy.physics.control.", "sympy.plotting.")
    module = None

    @classmethod
    def load(cls):
        """Before SymPy is imported, whose modules look for it once."""
        sys.path.append(str(pathlib.Path(__file__).resolve().parent / ".numpy"))
        try:
            import numpy
        except ImportError:
            sys.exit("needs numpy: pip install --target oracle/.numpy numpy==2.5.5")
        cls.module = numpy

    @classmethod
    def show_to(cls, code):
        if cls.module:
            wanted = any(name in code for name in cls.WITH)
            sys.modules["numpy"] = cls.module if wanted else None


def steps_of(code):
    """The session of code with lines `do x = Symbol('x')` between its imports
    and its expression, None for other code."""
    if "\ndo " not in "\n" + code:
        return None
    *lines, last = code.split("\n")
    return [["run", line[3:]] if line.startswith("do ") else ["import", line] for line in lines] + [["run", last]]


def last_of(answers):
    """The answer of such a session: its first failure or its last answer."""
    if not isinstance(answers, list):
        return answers
    failed = (a for a in answers if isinstance(a, dict) and ({"error", "unported", "panic"} & a.keys()))
    return next(failed, answers[-1] if answers else None)


def ask_sympy(code):
    """The object `ask.rs` prints, or None if SymPy takes too long."""
    try:
        if isinstance(code, list):
            return session(code)
        steps = steps_of(code)
        return last_of(session(steps)) if steps else answer(code)
    except TooLong:  # (also one that comes while `answer` cleans up)
        return None


def imported(line):
    """The name and object of `class sympy.core.mul.Mul as Mul` (or `function`)
    or `int 3 as int_3` (or `float`), the lines that can stand before the code."""
    kind, path, _, name = line.split(" ")
    if kind in ("int", "float"):
        return name, {"int": int, "float": float}[kind](path)
    if kind == "sympy":
        path = f"sympy.{path}"
    module, _, member = path.rpartition(".")
    return name, getattr(importlib.import_module(module), member)


def ordered(a):
    """`a` with a list, ordered by the text of the items, for every set in it:
    the order of a set means nothing."""
    import sympy

    if type(a) in (set, frozenset):
        items = sorted(map(ordered, a), key=lambda a: sympy.srepr(a, order="none"))
        return [type(a).__name__, *items]
    if type(a) in (list, tuple):
        return type(a)(map(ordered, a))
    if type(a) is dict:
        return {k: ordered(v) for k, v in a.items()}
    return a


def texts_of(a):
    import sympy

    texts = {
        "repr": lambda a: sympy.srepr(ordered(a), order="none"), "str": sympy.sstr,
        "latex": sympy.latex, "pretty": lambda a: sympy.pretty(a, use_unicode=True),
    }
    out = {}
    for k, f in texts.items():
        try:
            out[k] = f(a)
        except Exception as x:
            out[k] = {"error": type(x).__name__}
    return out


def limit(code):
    return next((seconds for part, seconds in SLOW.items() if part in code), LIM)


def answer(code):
    import sympy
    from exprenc import fresh_state

    Numpy.show_to(code)
    signal.signal(signal.SIGALRM, stop)
    fresh_state()
    signal.setitimer(signal.ITIMER_REAL, limit(code))
    try:
        try:
            *imports, code = code.split("\n")
            a = sympy.sympify(code, locals=dict(map(imported, imports)) or None)
        except Exception as x:
            return {"error": type(x).__name__}
        return texts_of(a)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


def session(steps):
    """The list `ask.rs` prints for these steps, as far as SymPy got in time."""
    from exprenc import fresh_state

    Numpy.show_to(json.dumps(steps))
    vars(builtins).pop("_", None)  # (which an earlier session can have left there)
    signal.signal(signal.SIGALRM, stop)
    fresh_state()
    names, out = {"__name__": "__main__"}, []
    seconds = limit(json.dumps(steps))
    try:
        for kind, code, *value in steps:
            if kind in ("value", "missing"):  # (its name, how `ask.rs` reads it, where it is)
                module, name = value[-1]
                with contextlib.suppress(ImportError, AttributeError):
                    module = importlib.import_module(module)
                    names[code] = getattr(module, name) if name else module
                continue
            if kind == "import":
                if code == "*":
                    exec("from sympy import *", names)
                else:
                    name, value = imported(code)
                    names[name] = value
                continue
            printed, value, made = io.StringIO(), None, {}
            signal.setitimer(signal.ITIMER_REAL, 2 * seconds)
            with contextlib.redirect_stdout(printed):
                try:
                    tree = ast.parse(code)
                    if len(tree.body) == 1 and isinstance(tree.body[0], ast.Expr):
                        value = eval(compile(ast.Expression(tree.body[0].value), "<doc>/doctest.py", "eval"), names)
                        made = {} if value is None else texts_of(value)
                    else:
                        exec(compile(tree, "<doc>/doctest.py", "exec"), names)
                except TooLong:
                    raise
                # (`Failed` of an installed pytest is no `Exception`)
                except BaseException as x:
                    out.append({"error": type(x).__name__})
                    continue
                finally:
                    signal.setitimer(signal.ITIMER_REAL, 0)
            if printed.getvalue():
                made["printed"] = printed.getvalue()
            out.append(made or None)
    except TooLong:
        pass
    signal.setitimer(signal.ITIMER_REAL, 0)
    return out


def make(job):
    seed, kinds = job
    kind, code = problem(seed, kinds)
    return kind, code, ask_sympy(code)


def alone(f, jobs, limit=600, skip=False):
    """`[f(job) for job in jobs]`, each in a process of its own, JOBS at once.
    One that ends without an answer or takes `limit` seconds is an error, or
    None with `skip`.
    (`multiprocessing.Pool` would wait for it forever.)"""
    def run(job, pipe):
        pipe.send(f(job))
        pipe.close()

    fork = multiprocessing.get_context("fork")
    out, waiting, running = [None] * len(jobs), list(enumerate(jobs))[::-1], {}
    while waiting or running:
        while waiting and len(running) < JOBS:
            i, job = waiting.pop()
            answer, end = fork.Pipe(False)
            process = fork.Process(target=run, args=(job, end), daemon=True)
            process.start()
            end.close()
            running[answer] = i, process, time.time()
        ready = multiprocessing.connection.wait([*running, *(p.sentinel for _, p, _ in running.values())], min(limit, 5))
        for answer, (i, process, start) in list(running.items()):
            if answer in ready or process.sentinel in ready:
                try:
                    out[i] = answer.recv()
                except EOFError:
                    process.join()
                    if not skip:
                        sys.exit(f"the process for {jobs[i]!r:.300} ended without an answer (exit code {process.exitcode})")
            elif time.time() - start > limit:
                process.kill()
                if not skip:
                    sys.exit(f"no answer in {limit} s: {jobs[i]!r:.300}")
            else:
                continue
            del running[answer]
            process.join()
    return out


# set while there are problems that Python can't be interrupted in, such as
# a power with 2**63 digits: each gets a process of its own, with 3 GB
ENDLESS = "FUZZ_ENDLESS"


def bounded(job):
    f, arg = job
    resource.setrlimit(resource.RLIMIT_AS, (3 << 30, 3 << 30))
    return f(arg)


def recheck():
    """(another process, with another hash seed) SymPy's answers again"""
    codes = json.load(sys.stdin)
    with contextlib.redirect_stdout(sys.stderr):  # (some answers print)
        if ENDLESS in os.environ:
            answers = alone(bounded, [(ask_sympy, c) for c in codes], 3 * LIM, True)
        else:
            with multiprocessing.Pool(JOBS, maxtasksperchild=200) as pool:
                answers = pool.map(ask_sympy, codes, chunksize=5)
    json.dump(answers, sys.stdout)


# ---------------------------------------------------------------------------
# rsympy's answers


def ask_rsympy(codes):
    steps = [None if isinstance(c, list) else steps_of(c) for c in codes]
    out = ask_all([s or c for s, c in zip(steps, codes)])
    return [last_of(a) if s else a for s, a in zip(steps, out)]


def ask_all(codes):
    out = []
    while len(out) < len(codes):
        text = "".join(json.dumps(c) + "\n" for c in codes[len(out):])
        r = subprocess.run(["sh", "-c", 'ulimit -v 6291456; exec "$0"', str(ASK)], input=text,
                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        # (some functions print what they do)
        out += [json.loads(line) for line in r.stdout.splitlines() if line.startswith(('{"', '"', '['))]
        if len(out) < len(codes) and (not out or out[-1] != "timeout" or r.returncode != 3):
            out.append("crash")
    return out


def dummies(text):
    """Dummy symbols numbered in the order they appear."""
    seen = {}
    return re.sub(r"(?<=dummy_index=)\d+", lambda m: str(seen.setdefault(m[0], len(seen))), text)


# `repr` of a Python set gives the elements in the order of their hashes
SET_ORDER = "Python's set order"


def compare(want, got):
    """(what differs, SymPy's, rsympy's) or None; ("unported", why)."""
    if isinstance(got, str):
        return got, want, got
    if "unported" in got:
        return "unported", got["unported"], None
    if "error" in want or "error" in got or "panic" in got:
        return None if want == got else ("answer", want, got)
    for k in TEXTS:
        w, g = want[k], got[k]
        if isinstance(g, dict) and "unported" in g:
            if k == "repr" and SET_ORDER in g["unported"] and str(w).startswith(("{", "set(")):
                continue  # (`str` has compared the elements)
            return "unported", f"{k}: {g['unported']}", None
        if k == "repr" and isinstance(w, str) and isinstance(g, str):
            w, g = dummies(w), dummies(g)
        if w != g:
            return k, w, g
    return None


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    kinds = sys.argv[3:] or list(KINDS)
    start = time.time()
    jobs = [(s, kinds) for s in range(seed, seed + count)]
    if "awkward" in kinds:
        import sympy  # noqa: F401 (once, not in each process)
        os.environ[ENDLESS] = "1"
        answers = alone(bounded, [(make, job) for job in jobs], 3 * LIM, True)
        made = {a[1]: (a[0], a[2]) for a in answers if a and a[2]}
    else:
        with multiprocessing.Pool(JOBS, maxtasksperchild=500) as pool:
            made = {c: (k, w) for k, c, w in pool.imap(make, jobs, chunksize=10) if w}
    report(made, count, time.time() - start)


def report(made, count, taken=0):
    """Asks rsympy the codes of `made`, which has the kind and SymPy's answer
    for each, and prints what differs. Returns the codes not answered alike."""
    codes = list(made)
    middle = time.time()
    with multiprocessing.pool.ThreadPool(JOBS) as pool:
        parts = pool.map(ask_rsympy, [codes[i::JOBS] for i in range(JOBS)])
    got = {}
    for i, part in enumerate(parts):
        got.update(zip(codes[i::JOBS], part))
    found = [(c, d) for c in codes if (d := compare(made[c][1], got[c]))]
    # what SymPy itself changes with the hash seed does not count
    again = set()

    def ask_again(seed, codes):
        if codes:
            env = dict(os.environ, PYTHONHASHSEED=seed)
            r = subprocess.run([sys.executable, str(pathlib.Path(__file__).resolve()), "--recheck"],
                               env=env, text=True, check=True, input=json.dumps(codes),
                               stdout=subprocess.PIPE)
            again.update(c for c, w in zip(codes, json.loads(r.stdout))
                         if w and compare(made[c][1], w))

    ask_again("1", [c for c, _ in found])
    # (a small set often has the same order under two seeds)
    for seed in "234":
        ask_again(seed, [c for c, d in found if c not in again
                         and (d[0] != "unported" or "set order" in d[1])])
    real = [(c, d) for c, d in found if c not in again and d[0] != "unported"]
    missing = [(c, d[1]) for c, d in found if c not in again and d[0] == "unported"]
    unported, example = collections.Counter(why for _, why in missing), {}
    for c, why in missing:
        if len(c) < len(example.get(why, c + " ")):
            example[why] = c
    for c, (what, w, g) in real:
        print(f"## [{made[c][0]}] {what}: {c}\n  sympy {w}\n  rust  {g}")
    for why, n in unported.most_common():
        print(f"{n:6} not ported: {why[:150]}: {example[why].split(chr(10))[-1][:200]}")
    print(f"{len(codes)} of {count} compared, {len(real)} differ, {len(again)} change with "
          f"the hash seed, {len(missing)} not ported; "
          f"SymPy {taken:.0f} s, rsympy {time.time() - middle:.0f} s")
    return [c for c, _ in real + missing]


if __name__ == "__main__":
    recheck() if sys.argv[1:] == ["--recheck"] else main()
