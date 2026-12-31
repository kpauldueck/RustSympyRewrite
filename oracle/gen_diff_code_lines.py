"""Differential vectors for everyday lines of code: the variations of SymPy's
docstring examples and the homework problems on which rsympy once differed.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_code_lines.py

Writes oracle/diff/core_code_lines.json, replayed by
crates/rsympy-solvers/tests/diff_code_lines.rs. A problem is code as
`fuzz.py` asks it: lines that import what it names (`function a.b.f as f`),
then an expression that `sympify` reads. The answer is its `srepr`, `str`,
`latex` and `pretty`, each a text or an error.
"""

import warnings

import sympy

from exprenc import fresh_state, write
from fuzz import dummies, imported

warnings.simplefilter("ignore")

LATEX = "function sympy.parsing.latex.parse_latex as parse_latex\n"
S1 = "sympy.solvers.solveset"
PROBLEMS = [
    # sets, whose order is CPython's when the hashes do not depend on the seed
    "diophantine(x**2 + y**2 - 1)",
    "solve(x**2 - 4, x, set=True)",
    "{S(5), S(3), S(9)}",
    "{(1, 2), (3, 4), (0, 0)}",
    "[{S(8), S(1), S(0)}, set(), {7}]",
    # the order of solutions with roots whose generators are swapped for Dummys
    "nonlinsolve([x**2 + x*y + y**2 - 6, x**3 + y**3 - 9], x, y)",
    # starred arguments
    "roots(iter([sqrt(5), x*y]), x)",
    "roots((sqrt(5) + x*y).lseries(x), x)",
    "integrate(oo**x, x)",
    "Transpose()",
    "factorial(*[4])",
    "[*[1, 2], 3]",
    "Max(*(x, 2), *[1])",
    "Symbol('x', **{'positive': True}).is_positive",
    "{**{x: 1}, y: 2}",
    "Matrix.orthogonalize(*[Matrix([1, I]), Matrix([1, -I])])",
    "sin(**3)",
    "f(**[1])",
    # objects printed as what they derive from
    "class sympy.solvers.diophantine.diophantine.DiophantineSolutionSet as D\nD([x, y], [t, u])",
    "class sympy.solvers.diophantine.diophantine.Linear as Linear\nLinear(2*x - 3*y - 5).solve()",
    # the internals of solveset and bivariate by name
    f"function {S1}._masked as _masked\n_masked(cos(1 + cos(x)), cos)[1]",
    f"function {S1}._masked as _masked\n_masked(exp(x) + sin(exp(x)), exp, sin)[1]",
    f"function {S1}._masked as _masked\n_masked(cos(1 + cos(x)), sqrt)",
    f"function {S1}._invert_modular as inv\ninv(Mod(1**(x**2 + x + 1), 7), S(3), n, x)",
    "function sympy.solvers.bivariate._mostfunc as _mostfunc\n_mostfunc(tan(x) + sin(sin(x)), sin)",
    "function sympy.solvers.bivariate._mostfunc as _mostfunc\n_mostfunc(exp(x), sqrt)",
    "(exp(x) + 1).atoms(sqrt)",
    "(exp(x) + 1).atoms(sqrt, exp)",
    # a missing argument comes before wrong options
    "invert(x**2 - 4, integer_power=True)",
    "gcdex(x**2 - 4, foo=True)",
    # matrices
    "Matrix.from_dok(3, 3, {(0, 0): 0, (1, 3): 3})",
    "Matrix.from_dok(3, 3, {(0, 0): 1, (3, 1): 3})",
    "Matrix.from_dok(3, 3, {(0, 0): 1, (1, 2): 3})",
    "Matrix.from_dok(2, 2, {(0, 0): 1, (5, 5): 0})",
    "Matrix.jordan_block(0, x)._eval_matrix_exp_jblock()",
    "Matrix.jordan_block(0, x)._eval_matrix_log_jblock()",
    "Matrix.jordan_block(3, x)._eval_matrix_log_jblock()",
    "Matrix([[1, 2], [-33, 4]]).table(StrPrinter())",
    "Matrix([[1, 2], [-33, 4]]).table(StrPrinter(), rowstart='{', rowend='}', align='<')",
    "Matrix([[1, x + 1], [-33, 4]]).table(StrPrinter(), align='center', colsep=' ')",
    "Matrix([[1, 2], [-33, 4]]).table(StrPrinter(), align='middle')",
    "zeros(0, 2).table(StrPrinter())",
    "Matrix([[0.5, 1]]).table(StrPrinter({'full_prec': True}))",
    "StrPrinter({'foo': 1})",
    "StrPrinter().doprint(x/2 + 1)",
    "StrPrinter().doprint(0.5*x + 1.25)",
    "StrPrinter({'min': -1, 'max': 1}).doprint(0.5*x + 12.25)",
    "StrPrinter({'dps': 3}).doprint(pi.evalf()*x)",
    # `print_function`s, which are objects
    "latex(x**2/3 + sqrt(y))",
    "latex(Rational(3, 2)*x, mode='equation', fold_short_frac=True)",
    "latex(x, foo=1)",
    "latex()",
    "srepr(x**2 + 1)",
    "sstrrepr('a')",
    "pretty(x**2/3, use_unicode=False)",
    "mathml(x**2)",
    "[latex(solve(x**2 - 2, x)), pretty(Matrix([[1, x]]))]",
    "sstr(pi.evalf(), dps=5, min=-2, max=2)",
    "StrPrinter({'order': 'grevlex', 'sympy_integers': True}).doprint(x + y**2/3 + 1)",
    "Matrix.irregular(1, ones(2, 2), ones(1, 2)*2, ones(1, 2)*3)",
    "Matrix.irregular(3, ones(1, 1), ones(3, 3)*2, ones(3, 2)*3, ones(2, 1)*4)",
    "Matrix.irregular(2, ones(1, 1), ones(3, 3)*2)",
    "Matrix.irregular(2, ones(2, 1), ones(3, 3)*2)",
    "Matrix([[1, 0], [2, 3]]).print_nonzero()",
    "BlockMatrix([[MatrixSymbol('A', n, n), MatrixSymbol('B', n, m)], [MatrixSymbol('C', m, n), "
    "MatrixSymbol('D', m, m)]]).schur(generalized=True)",
    "BlockMatrix([[MatrixSymbol('A', n, n), MatrixSymbol('B', n, m)], [MatrixSymbol('C', m, n), "
    "MatrixSymbol('D', m, m)]]).schur('B', generalized=True)",
    "BlockMatrix([[Matrix([[1, 2]]), Matrix([[3]])], [Matrix([[1, 1]]), Matrix([[2]])]]).schur('B', True)",
    "function sympy.matrices.sparsetools._csrtodok as f\nf([[5, 8, 3, 6], [0, 1, 2, 1], [0, 0, 2, 3, 7], [4, 3]])",
    "function sympy.matrices.sparsetools._csrtodok as f\nf([[5, 8, 3, 6], [0, 1, 2], [0, -2, 2, 3, 4], [4, 3]])",
    "function sympy.utilities.iterables.multiset_partitions as f\\nclass builtins.range as range\\n"
    "class builtins.list as list\\nlist(f(range(3, 1, -2)))",
    "function sympy.utilities.iterables.multiset_partitions as f\\nclass builtins.range as range\\n"
    "class builtins.list as list\\nlist(f(range(5, 1, -2)))",
    # two ints for the same place of the table
    "function sympy.ntheory.ecm.ecm as f\\nf(9804659461513846513)",
    "{4641991, 2112166839943}",
    "{2112166839943, 4641991}",
    # mpmath's matrices, which lambdified ones become
    "lambdify(x, Matrix([x, x + 1]))(1)",
    "[lambdify(x, Matrix([x, x + 1]))(1)]",
    "lambdify((x, y), Matrix([[x, y/3], [x*y, -1]]))(1, 200)",
    "[lambdify((x, y), Matrix([[x, y/3], [x*y, -1]]), modules='mpmath')(1, 200)]",
    "[lambdify(x, Matrix([[x, sqrt(x)]]))(-2)]",
    "lambdify(x, Matrix([[x, 1], [2, 3]]), 'mpmath')(1).T",
    "lambdify(x, Matrix([[x, 1], [2, 3]]), 'mpmath')(1)[1, 0]",
    "lambdify(x, Matrix([[x, 1], [2, 3]]), 'mpmath')(1)[1]",
    "lambdify(x, Matrix([[x, 1], [2, 3]]), 'mpmath')(1)[2, 0]",
    "lambdify(x, Matrix([[x, 1, 7]]), 'mpmath')(1)[2]",
    "list(lambdify(x, Matrix([[x, 1], [2, 3]]), 'mpmath')(1))",
    "len(lambdify(x, Matrix([[x, 1, 5]]), 'mpmath')(1))",
    "[lambdify(x, Matrix([[x, 1, 5]]), 'mpmath')(1).rows, lambdify(x, Matrix([[x, 1, 5]]), 'mpmath')(1).cols]",
    "lambdify(x, Matrix([[x, 1]]), 'mpmath')(1) == lambdify(x, Matrix([[1, x]]), 'mpmath')(1)",
    "Matrix(lambdify(x, Matrix([[x, 1], [2, 3]]), 'mpmath')(1))",
    "lambdify(x, Matrix([[x, y]]), 'mpmath')(1)",
    "function sympy.utilities.misc._replace as f\nf({'foo': 'bar', 'd': 't'})('food')",
    "function sympy.utilities.misc._replace as f\nf({})('food')",
    "function itertools.permutations as f\\nTuple(*f([x, y, z], 2))",
    # a Poly over a domain without a printer of its own
    "Matrix([[I, x], [2, sqrt(2)]]).charpoly('y')",
    "Matrix([[1, I], [2, a]]).charpoly(x).factor_list()",
    "Poly(I*a*x + 1, x)",
    # texts for symbols in evalf
    "(x + 1).evalf(subs={'x': 2})",
    "(sin(x) + y).evalf(30, subs={'x': 2, y: 0.1})",
    "Integral(1/t, (t, 1, a)).evalf(subs={'a': 2})",
    "(x + z).evalf(subs={'x': 2})",
    # what lark gives for a text with more than one meaning
    LATEX + "parse_latex('f(x)', backend='lark')",
    LATEX + r"parse_latex('\\frac{f(x)}{2} + g(y)', backend='lark')",
    LATEX + r"parse_latex('x (y + 1) = 3', backend='lark')",
    LATEX + "len(parse_latex('f(x)', backend='lark').children)",
    LATEX + "parse_latex('f(x)', backend='lark') == parse_latex('f(x)', backend='lark')",
]


def answer(code):
    *imports, code = code.split("\n")
    fresh_state()
    try:
        a = sympy.sympify(code, locals=dict(map(imported, imports)) or None)
    except Exception as x:  # noqa: BLE001: the exception is the answer
        return {"error": type(x).__name__}
    printers = [lambda a: sympy.srepr(a, order="none"), sympy.sstr, sympy.latex,
                lambda a: sympy.pretty(a, use_unicode=True)]
    out = []
    for f in printers:
        try:
            out.append({"str": dummies(f(a))})
        except Exception as x:  # noqa: BLE001
            out.append({"error": type(x).__name__})
    return {"list": out}


def main():
    write("code_lines", [{"op": "ask", "args": [{"str": c}], "out": answer(c)} for c in PROBLEMS],
          "Everyday lines of code: their srepr, str, latex and pretty.")


if __name__ == "__main__":
    main()
