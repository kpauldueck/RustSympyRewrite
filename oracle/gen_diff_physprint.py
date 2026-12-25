"""Differential vectors for sympy.physics and sympy.printing through their
own objects: the functions that print to the terminal, printer objects and
their methods, TableForm, the subclasses of Matrix, the labels of circuits,
represent() with integrals, and errors of the spin and Wigner functions.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_physprint.py

Writes oracle/diff/core_physprint.json, replayed by
crates/rsympy-core/tests/diff_physprint.rs. A vector is code as
`examples/ask.rs` reads it; the answer is a JSON object of the four texts of
the value and of what the code printed.
"""

import ast
import contextlib
import importlib
import io
import json
import re

import sympy

import fuzz
from exprenc import vector, write

MODULES = """
sympy.printing.str sympy.printing.repr sympy.printing.pretty.pretty
sympy.printing.pretty.pretty_symbology
sympy.printing.pycode sympy.printing.numpy sympy.printing.lambdarepr
sympy.printing.tableform sympy.printing.dot
sympy.printing.tree sympy.printing.mathml sympy.printing.latex
sympy.printing.python sympy.printing.codeprinter sympy.printing.maple
sympy.plotting.textplot sympy.integrals.laplace sympy.core.exprtools
sympy.core.function sympy.functions.combinatorial.numbers
sympy.physics.optics.gaussopt sympy.physics.optics.utils
sympy.physics.control.lti
sympy.physics.wigner sympy.physics.mechanics.actuator
sympy.physics.mechanics.rigidbody sympy.physics.vector.frame
sympy.physics.quantum.cartesian sympy.physics.quantum.represent
sympy.physics.quantum.state sympy.physics.quantum.spin
sympy.physics.quantum.gate sympy.physics.quantum.identitysearch
sympy.physics.quantum.dagger sympy.physics.quantum.grover
sympy.physics.quantum.circuitplot
""".split()

CODES = """
FlatMirror()
[latex(FlatMirror()), pretty([FlatMirror()]), srepr(FlatMirror()), sstr([FlatMirror()])]
[ThinLens(x), GeometricRay(x, 1)]
FreeSpace(x) + GeometricRay(1, 2)
nan*Matrix([1, 2])
nan - Matrix([1, 2])
nan/ImmutableMatrix([1, 2])
Matrix([1, 2])*nan
Matrix([1, 2]) + nan
represent(XOp()*XKet())
represent(XKet())
represent(PxOp()*PxKet())
Wavefunction(sqrt(2)*sin(x), x).is_commutative
Wavefunction(sin(x), (x, 0, pi)).norm
superposition_basis(int_2)
labeller(int_3, 'j')
labeller(int_2)
render_label('q0', {'q0': '0'})
render_label('q0')
latex(Feedback(StateSpace(Matrix([[-1]]), Matrix([[1]]), Matrix([[-1]]), Matrix([1])), StateSpace(Matrix([[0]]), Matrix([[1]]), Matrix([[1]]), Matrix([[0]]))))
O.set_vel(ReferenceFrame('N'), 0)
[*bfs_identity_search([X(int_0)], int_1, max_depth=int_2)]
[pretty(GateIdentity(X(0), X(0))), sstr(GateIdentity(X(0), X(0))), latex(GateIdentity(X(0), X(0)))]
srepr(Dagger(x))
is_subscriptable_in_unicode('12')
is_subscriptable_in_unicode('1w')
Max(*(1, 2, x))
[*(1, 2), *[x, y]]
TorqueActuator(x, ReferenceFrame('N').z, *(RigidBody('child', frame=ReferenceFrame('A')), RigidBody('parent', frame=ReferenceFrame('N'))))
wigner_d_small(Integer(2)/3, x)
wigner_d_small(-Integer(2), x)
wigner_d_small(float_1_5, x)
wigner_d_small(Integer(1)/2, x)
uncouple(JzKet(1, 0), (S(1), S(1)/2))
uncouple(JzKet(1, 0), (S(1)/2, S(1)/2))
TransferFunction(0, x + 1, x).zeros()
TransferFunction(0, x + 1, x).poles()
_fast_inverse_laplace(1/(3*x + 8), x, y)
_fast_inverse_laplace(apart(x/(x**2 + 5*x + 8), x, full=True), x, y).evalf(8)
_fast_inverse_laplace(1/(x**2 + 1), x, y)
StrPrinter()._print_Pow(sqrt(x), rational=True)
StrPrinter()._print_Pow(sqrt(x))
StrPrinter()._print_Pow(1/sqrt(x), rational=False)
StrPrinter()._print_Pow(sin(x), rational=True)
StrPrinter()._print_Pow(exp(-x), rational=True)
StrPrinter()._print_Pow(3*x)
StrPrinter().doprint(x + y**2)
StrPrinter({'order': 'old'}).doprint(x + y**2)
StrPrinter()._print_Add(x + 1)
StrPrinter()._print_Mul(x*y/2)
StrPrinter().parenthesize(x + 1, 50)
StrPrinter().stringify([x, y], ', ')
StrReprPrinter().doprint(x/2)
ReprPrinter().doprint(x + 1)
ReprPrinter().reprify([x, y], ', ')
PrettyPrinter().doprint(x**2/y)
PythonCodePrinter()._hprint_Pow(sqrt(x), rational=True)
PythonCodePrinter()._hprint_Pow(sqrt(x), sqrt='numpy.sqrt')
PythonCodePrinter()._hprint_Pow(1/sqrt(x), rational=False)
PythonCodePrinter()._hprint_Pow(exp(x), rational=True)
PythonCodePrinter()._print_Pow(sqrt(x), rational=True)
NumPyPrinter()._print_Pow(x**(-2))
NumPyPrinter()._print_Pow(sqrt(x), rational=True)
NumPyPrinter()._hprint_Pow(x**(-2))
SciPyPrinter()._print_Pow(1/sqrt(x), rational=True)
LambdaPrinter()._print_Pow(sqrt(x), rational=True)
LambdaPrinter()._print_Pow(sqrt(x))
MpmathPrinter()._print_Pow(sqrt(x), rational=True)
PythonCodePrinter()._hprint_Pow(cosh(x), rational=True)
PythonCodePrinter()._hprint_Pow(Integer(0), rational=True)
PythonCodePrinter()._hprint_Pow(3/sqrt(x), rational=True)
TableForm([[5, 7], [4, 2], [10, 3]])
TableForm([[5, 7], [4, 2], [10, 3]], headings='automatic')
TableForm([[5, 7], [4, 2], [10, 3]], headings=[None, ('y1', 'y2')], alignments='center')
TableForm([['x', 0], [y, x/2]], headings=[('a', 'b'), None], wipe_zeros=False)
TableForm([[0, 1], [1, 0]], alignments='lr').as_matrix()
TableForm([[0, 1], [1, 0]], pad='.')
TableForm([[0, 1], [1, 0]], alignments='xx')
latex(TableForm([[0, x**3], ['c', S(1)/4], [sqrt(x), sin(x**2)]], column_formats=['', '%s']))
print_mathml(x + 1)
print_mathml(x**2 + 1, printer='presentation')
print_latex(sqrt(x)/2)
print_python(sqrt(x) + y)
print_ccode(sin(x)**2)
print_fcode(sin(x)**2)
print_maple_code(sin(x)**2)
print_tree(x + 1, assumptions=False)
print_tree(x**2*y, assumptions=False)
pretty_print(x**2/y)
pprint(x**2/y, use_unicode=False)
textplot(sin(x)*x, 0, 15)
textplot(x**2, -int_1, int_1, W=int_30, H=int_7)
styleof(Basic(S(1)))
styleof(x + 1)
attrprint({'color': 'blue', 'shape': 'ellipse'})
dotprint(x + 2, styles=[(Basic, {'shape': 'box'})])
Factors(2*x**3/y)
[Factors(0), Factors(1), Factors(sin(x)*x)]
Term(4*x*(x + 1))
_coeff_isneg(-sqrt(2)*MatrixSymbol('A', 2, 3))
_coeff_isneg(sqrt(2)*MatrixSymbol('A', 2, 3))
_coeff_isneg(-3*x)
Symbol('B', commutative=int_2)
Symbol('B', commutative=int_1)
Lambda(x, x)(int_4)
Lambda(x, x + 1)(int_4)
cos(x).rewrite(sqrt, exp)
cos(x).rewrite((sqrt, cos), exp)
stirling(int_7, int_1, int_3)
stirling(int_4, int_1, int_4)
stirling(int_4, int_1, int_5)
stirling(int_1, -int_1, kind=int_1)
stirling(int_5, -int_1)
""".strip().splitlines()


def heads(code):
    """The lines that import what `code` names."""
    names = [n.id for n in ast.walk(ast.parse(code)) if isinstance(n, ast.Name)]
    for name in dict.fromkeys(names):
        if m := re.fullmatch(r"int_(\d+)", name):
            yield f"int {m[1]} as {name}"
        elif m := re.fullmatch(r"float_(\d+)_(\d+)", name):
            yield f"float {m[1]}.{m[2]} as {name}"
        elif not hasattr(sympy, name) and name not in ("x", "y"):
            for module in map(importlib.import_module, MODULES):
                if hasattr(o := getattr(module, name, None), "__qualname__"):
                    kind = "class" if isinstance(o, type) else "function"
                    yield f"{kind} {o.__module__}.{o.__qualname__} as {name}"
                    break
            else:
                raise NameError(name)


def run(code):
    printed = io.StringIO()
    with contextlib.redirect_stdout(printed):
        out = fuzz.answer(code)
    out["printed"] = printed.getvalue()
    return json.dumps(out, ensure_ascii=False, sort_keys=True)


def main():
    for module in MODULES:
        importlib.import_module(module)
    vectors = [vector("run", ["\n".join([*heads(c), c])], run) for c in CODES]
    write("physprint", vectors, "objects of sympy.physics and sympy.printing, and what prints")


if __name__ == "__main__":
    main()
