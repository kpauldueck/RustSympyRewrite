"""Differential vectors for the classes that SymPy's core/tests/test_args.py
makes and hardly another test: abstract classes of `sympy.stats`,
`AlgebraicNumber` and the functions between number fields, `IndexedIntegral`,
the oracle gate of Grover's algorithm, `AppliedUndef` and the parameters of
hypergeometric functions.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_args.py

Writes oracle/diff/core_args.json, replayed by
crates/rsympy-core/tests/diff_args.rs. The vectors are Python expressions as
those of gen_diff_stats_c.py, whose machinery evaluates them.
"""

import itertools
import re

import gen_diff_stats_c as programs
from sympy import Basic, sympify
from sympy.external.pythonmpq import PythonMPQ
from sympy.polys.domains.domain import Domain

STATS = "sympy.stats."
RV = STATS + "rv."
PROCESSES = STATS + "stochastic_process_types."
FIELDS = "sympy.polys.numberfields."
GROVER = "sympy.physics.quantum.grover."

NAMES = {
    **{n: RV + n for n in ("RandomDomain", "SingleDomain", "MatrixDomain", "ConditionalDomain")},
    "FiniteDomain": STATS + "frv.FiniteDomain",
    "SingleFiniteDomain": STATS + "frv.SingleFiniteDomain",
    "ContinuousDomain": STATS + "crv.ContinuousDomain",
    "DiscreteDomain": STATS + "drv.DiscreteDomain",
    "MatrixDistribution": STATS + "matrix_distributions.MatrixDistribution",
    "RandomMatrixEnsembleModel": STATS + "random_matrix_models.RandomMatrixEnsembleModel",
    **{n: PROCESSES + n for n in (
        "StochasticProcess", "DiscreteTimeStochasticProcess", "ContinuousTimeStochasticProcess",
        "MarkovProcess", "CountingProcess")},
    "AlgebraicNumber": "sympy.core.numbers.AlgebraicNumber",
    "to_number_field": FIELDS + "subfield.to_number_field",
    "field_isomorphism": FIELDS + "subfield.field_isomorphism",
    "is_isomorphism_possible": FIELDS + "subfield.is_isomorphism_possible",
    "primitive_element": FIELDS + "subfield.primitive_element",
    "minimal_polynomial": FIELDS + "minpoly.minimal_polynomial",
    "IndexedIntegral": "sympy.sandbox.indexed_integrals.IndexedIntegral",
    "OracleGate": GROVER + "OracleGate",
    "WGate": GROVER + "WGate",
    "IntQubit": "sympy.physics.quantum.qubit.IntQubit",
    "Qubit": "sympy.physics.quantum.qubit.Qubit",
    "superposition_basis": GROVER + "superposition_basis",
    "qapply": "sympy.physics.quantum.qapply.qapply",
    "AppliedUndef": "sympy.core.function.AppliedUndef",
    "Function": "sympy.core.function.Function",
    "Hyper_Function": "sympy.simplify.hyperexpand.Hyper_Function",
    "G_Function": "sympy.simplify.hyperexpand.G_Function",
    "ArrayContraction": "sympy.tensor.array.expressions.array_expressions.ArrayContraction",
    "ArrayDiagonal": "sympy.tensor.array.expressions.array_expressions.ArrayDiagonal",
    "ArrayAdd": "sympy.tensor.array.expressions.array_expressions.ArrayAdd",
    "ArrayTensorProduct": "sympy.tensor.array.expressions.array_expressions.ArrayTensorProduct",
    "IndexedBase": "sympy.tensor.indexed.IndexedBase",
    "Indexed": "sympy.tensor.indexed.Indexed",
    "Interval": "sympy.sets.sets.Interval",
    "FiniteSet": "sympy.sets.sets.FiniteSet",
    "Tuple": "sympy.core.containers.Tuple",
    "Poly": "sympy.polys.polytools.Poly",
    "Matrix": "sympy.matrices.dense.MutableDenseMatrix",
    "Range": "sympy.sets.fancysets.Range",
    "sqrt": "sympy.functions.elementary.miscellaneous.sqrt",
    "root": "sympy.functions.elementary.miscellaneous.root",
    "exp": "sympy.functions.elementary.exponential.exp",
    "sin": "sympy.functions.elementary.trigonometric.sin",
    "Rational": "sympy.core.numbers.Rational",
    "S": "sympy.core.sympify.sympify",
    "Symbol": "sympy.core.symbol.Symbol",
    "latex": "sympy.printing.latex.latex",
    "srepr": "sympy.printing.repr.srepr",
    "bool": "builtins.bool",
    "str": "builtins.str",
    "list": "builtins.list",
    "frozenset": "builtins.frozenset",
}

SETUP = {
    "x": "Symbol('x')", "y": "Symbol('y')", "z": "Symbol('z')",
    "theta": "Symbol('theta')", "f": "Function('f')",
    # domains
    "DF": "FiniteDomain(frozenset([(x, 1), (x, 2)]))",
    "DR": "RandomDomain([x], FiniteSet(1, 2))",
    "DC": "ContinuousDomain([x, y], Interval(0, 1))",
    "DD": "DiscreteDomain([x], S('Integers'))",
    "DS": "SingleDomain(x, FiniteSet(1, 2))",
    "DM": "MatrixDomain('x', Interval(0, 1))",
    "DQ": "ConditionalDomain(DR, x > 1)",
    "DP": "ConditionalDomain(SingleFiniteDomain(x, FiniteSet(1, 2)), x > 1)",
    # processes and distributions
    "PS": "StochasticProcess('Y', [1, 2, 3])", "PM": "MarkovProcess('Y', [1, 2, 3])",
    "PC": "CountingProcess('C')", "PD": "DiscreteTimeStochasticProcess('Y', [1, 2])",
    "PT": "ContinuousTimeStochasticProcess('Y', [1, 2])",
    "MD": "MatrixDistribution(1, [[1, 0], [0, 1]])",
    "EN": "RandomMatrixEnsembleModel('R', 3)",
    # numbers
    "A2": "AlgebraicNumber(sqrt(2))", "A21": "AlgebraicNumber(sqrt(2), [1, 1])",
    "A2h": "AlgebraicNumber(sqrt(2), [Rational(3, 2), -1])",
    "A2t": "AlgebraicNumber(sqrt(2), [2, 3], alias='theta')",
    "A6": "AlgebraicNumber(sqrt(2) + sqrt(3), [Rational(1, 2), 0, Rational(-9, 2), 0])",
    "Ac": "AlgebraicNumber(root(2, 3), [1, 0, 1])",
    "Ai": "AlgebraicNumber(S('I'), [3, 4])",
    "A0": "AlgebraicNumber(sqrt(2), [])", "A5": "AlgebraicNumber(sqrt(2), [5])",
    "Am": "AlgebraicNumber((x**2 - 2, sqrt(2)), [1, 1], alias=y)",
    # Grover
    "G2": "OracleGate(2, str)",
    "G1": "OracleGate(1, str)",
    # hypergeometric parameters
    "H1": "Hyper_Function([2], [1])", "H2": "Hyper_Function([1, Rational(1, 2)], [y, 3])",
    "M1": "G_Function([2], [], [], [1])", "M2": "G_Function([1, y], [2], [0, y + 1], [3])",
}

VECTORS = []


def add(template, **slots):
    keys = list(slots)
    for values in itertools.product(*slots.values()):
        text = template
        for k, v in zip(keys, values):
            text = text.replace(f"<{k}>", v)
        if text not in VECTORS:
            VECTORS.append(text)


def stats():
    domains = ["DF", "DR", "DC", "DD", "DS", "DM", "DQ", "DP"]
    add("<d>.<a>", d=domains, a=[
        "symbols", "set", "elements", "dict", "symbol", "is_Finite", "is_Continuous", "is_Discrete",
        "is_ProductDomain", "condition", "fulldomain", "as_boolean()", "compute_expectation(x)",
        "free_symbols", "args"])
    add("<i> in <d>", d=domains, i=["(x, 1)", "frozenset([(x, 1)])", "[(x, 1)]", "[(x, 3)]", "[(x, 1), (y, 2)]"])
    add("<f>(<d>)", d=domains, f=["str", "latex", "srepr", "list"])
    add("<c>", c=[
        "FiniteDomain()", "FiniteDomain([x], 1)", "FiniteDomain([(x, 1)])", "SingleDomain(x, 1)",
        "SingleDomain(1, 1)", "SingleDomain('x', 1)", "SingleDomain(x)", "SingleDomain(x + 1, S(1))",
        "MatrixDomain(1, x)", "MatrixDomain(x, [1])", "MatrixDomain(x)", "RandomDomain(x)",
        "RandomDomain('xy', x)", "RandomDomain([x], 1, 2)", "RandomDomain()", "RandomDomain((x, y))",
        "RandomDomain([x], S(1))", "ConditionalDomain(DR, S(True))", "ConditionalDomain(DR, True)",
        "ConditionalDomain(DR, x)", "ConditionalDomain(DR, y > 1)", "ConditionalDomain(x, x)",
        "ConditionalDomain(DR)", "ContinuousDomain([x], Interval(0, 1))",
        "DiscreteDomain([x, y], S('Naturals'))"])
    processes = ["PS", "PM", "PC", "PD", "PT"]
    add("<p>.<a>", p=processes, a=[
        "symbol", "state_space", "index_set", "number_of_states", "_state_index", "distribution(1)",
        "distribution()", "density(1)", "args", "free_symbols", "probability(x > 1)", "expectation(x)",
        "expectation(x, x > 1)", "joint_distribution(1, 2)", "joint_distribution(1)",
        "joint_distribution(x)", "limiting_distribution", "is_regular()"])
    add("<p><i>", p=processes, i=["(1)", "[1]", "(x)", "[x]", "(-1)", "[S(1)/2]", "(1, 2)", "[-1]"])
    add("<f>(<p>)", p=processes, f=["str", "srepr"])
    add("<c>('Y'<s>)", c=[
        "StochasticProcess", "MarkovProcess", "CountingProcess", "DiscreteTimeStochasticProcess",
        "ContinuousTimeStochasticProcess"],
        s=["", ", Interval(0, 1)", ", [1, x]", ", 3", ", (1, 2)", ", Tuple(1, 2)", ", Range(3)", ", x", ", 'ab'"])
    add("<c>", c=["StochasticProcess()", "StochasticProcess(1)", "StochasticProcess(x + 1)",
                  "StochasticProcess(x, [1, 2], 3)"])
    add("MD<a>", a=[".set", ".dimension", ".pdf(x)", ".check(1)", ".check()", "(x)", ".args", ".alpha", "(1, 2)"])
    add("EN<a>", a=[".symbol", ".dimension", ".density(x)", "(x)", ".normalization_constant", ".args",
                    ".joint_eigen_distribution()"])
    add("<c>", c=[
        "MatrixDistribution()", "MatrixDistribution([1, 2], x)", "MatrixDistribution(Matrix([1]))",
        "RandomMatrixEnsembleModel('R')", "RandomMatrixEnsembleModel('R', S(1)/2)",
        "RandomMatrixEnsembleModel('R', x)", "RandomMatrixEnsembleModel(1, 2)",
        "RandomMatrixEnsembleModel('R', -1)", "RandomMatrixEnsembleModel('R', 2.0)"])


def algebraic():
    # the constructor
    roots = ["sqrt(2)", "root(2, 3)", "S('I')", "S(3)", "sqrt(2) + sqrt(3)", "(x**2 - 2, sqrt(2))",
             "(Poly(x**2 - 3), sqrt(3))", "A21", "A2t", "x", "S('pi')", "[1, 2]", "(1,)", "1.5"]
    coeffs = ["", ", None", ", []", ", [1, 0]", ", [2, 3]", ", (1, 2, 3)", ", [Rational(1, 2), 1]",
              ", [x]", ", [0, 0, 1]", ", [1, 0, 0, 0, 5]", ", 3", ", [sqrt(2), 1]", ", Tuple(1, 1)"]
    add("AlgebraicNumber(<r><c>)", r=roots, c=coeffs)
    add("AlgebraicNumber(<r><c>, alias=<a>).<w>", r=["sqrt(2)", "A2t", "A21"], c=["", ", [1, 1]"],
        a=["'a'", "y", "None", "1"], w=["alias", "as_expr()", "as_poly()", "is_aliased"])
    add("AlgebraicNumber()")
    numbers = ["A2", "A21", "A2h", "A2t", "A6", "Ac", "Ai", "A0", "A5", "Am"]
    add("<n>.<a>", n=numbers, a=[
        "root", "alias", "is_aliased", "minpoly", "args", "coeffs()", "native_coeffs()", "as_expr()",
        "as_expr(z)", "as_poly()", "as_poly(z)", "is_primitive_element", "primitive_element()",
        "to_primitive_element()", "to_primitive_element(False)", "minpoly_of_element()", "to_root()",
        "to_root(radicals=False)", "to_root(minpoly=x**2 - 2)", "to_algebraic_integer()",
        "field_element([1, 2])", "field_element([])", "simplify()", "n()",
        "evalf(30)", "free_symbols", "is_number", "is_algebraic", "is_real", "is_rational",
        "is_positive", "is_commutative", "doit()", "expand()", "conjugate()", "func",
        "to_algebraic_integer().root", "is_AlgebraicNumber"])
    add("<f>(<n>)", f=["str", "latex", "srepr", "-", "abs"], n=numbers)
    add("<n> <o> <m>", n=["A2", "A21", "A2t", "A5"], m=["A21", "A2t", "sqrt(2)", "1", "x", "5"],
        o=["+", "*", "==", "!=", "-", "/", "**"])
    add("<n> <o> <m>", n=["A2", "Ac", "A5"], m=["A21", "2", "sqrt(3)"], o=["<", ">="])
    add("<n>**2", n=numbers)
    add("sin(<n>)", n=numbers)
    add("(<n> + x).subs(x, <m>)", n=["A2", "Ac"], m=["A2", "sqrt(2)", "1"])
    add("minimal_polynomial(<n><a>)", n=numbers + ["A2 + 1", "A2*sqrt(3)", "A2 + sqrt(3)", "Ac**2"],
        a=[", x", "", ", x, compose=False"])

    # between the fields
    pairs = ["sqrt(2)", "sqrt(3)", "-sqrt(2)", "sqrt(2) + sqrt(3)", "sqrt(8)", "sqrt(6)", "S('I')", "root(2, 4)",
             "S(3)", "A21"]
    for name in ("field_isomorphism", "is_isomorphism_possible"):
        add(f"{name}(AlgebraicNumber(<a>), AlgebraicNumber(<b>))", a=pairs, b=pairs)
    add("field_isomorphism(<a>, <b>, fast=<q>)", a=["sqrt(2)", "sqrt(6)", "A2t", "x", "root(2, 3)"],
        b=["sqrt(2)", "sqrt(2) + sqrt(3)", "A21", "3", "root(2, 6)"], q=["True", "False"])
    add("to_number_field(<a><b>)", a=["sqrt(2)", "sqrt(6)", "[sqrt(2), sqrt(3)]", "S('I')", "3", "x", "A21", "A2t"],
        b=["", ", sqrt(2)", ", sqrt(2) + sqrt(3)", ", A2t", ", alias='g'", ", sqrt(2), gen=z"])
    add("primitive_element([<a>]<b>)", a=["", "sqrt(2)", "sqrt(2), sqrt(3)", "S('I'), sqrt(2)", "A21", "3, sqrt(2)"],
        b=["", ", x", ", ex=True", ", x, ex=True", ", x, polys=True"])


def rest():
    # IndexedIntegral
    ii = ["IndexedIntegral(1, x)", "IndexedIntegral(Indexed('A', x), x)",
          "IndexedIntegral(Indexed('A', x), (x, 1, 2))", "IndexedIntegral(Indexed('A', x), (x, 0, z))",
          "IndexedIntegral(IndexedBase('A')[x]*IndexedBase('B')[y], x, y)",
          "IndexedIntegral(IndexedBase('A')[x] + x, x)", "IndexedIntegral()", "IndexedIntegral(1)",
          "IndexedIntegral(x)", "IndexedIntegral(x*y)", "IndexedIntegral(x, 1)",
          "IndexedIntegral(IndexedBase('A')[x], IndexedBase('A')[x])",
          "IndexedIntegral(IndexedBase('A')[x]**2, IndexedBase('A')[x])",
          "IndexedIntegral(IndexedBase('A')[x], (IndexedBase('A')[x], 0, 1))"]
    add("<i>", i=ii)
    add("<i>.<a>", i=ii[:6] + ii[11:], a=[
        "args", "function", "limits", "variables", "free_symbols", "bound_symbols", "is_number",
        "is_commutative", "doit()", "is_zero", "has_finite_limits", "diff(z)", "func"])
    add("<f>(<i>)", i=ii[:6] + ii[11:], f=["str", "latex"])

    # the oracle of Grover's algorithm
    add("<g>.<a>", g=["G1", "G2"], a=["args[0]", "targets", "nqubits", "hilbert_space", "min_qubits",
                                      "is_commutative", "get_target_matrix()"])
    add("qapply(<g>*IntQubit(<n>))", g=["G2"], n=["0, nqubits=2", "1, nqubits=2", "3, nqubits=2", "5, nqubits=3"])
    add("qapply(G1*Qubit('<b>'))", b=["0", "1", "10"])
    add("qapply(<g>*superposition_basis(<n>))", g=["G1", "G2"], n=["1", "2"])
    add("OracleGate(<a>).targets", a=["", "1", "bool", "x, bool", "1.5, bool", "2, 3",
                              "(1, 2), bool", "(0, 1), bool", "0, bool",
                              "-1, bool", "1, 2, 3"])
    add("WGate(2).<a>", a=["targets", "args"])

    # AppliedUndef
    undef = ["AppliedUndef(1, 2, 3)", "AppliedUndef(x)", "AppliedUndef()", "AppliedUndef(x, y + 1)"]
    add("<u>", u=undef + ["AppliedUndef(f)", "AppliedUndef(x, f)", "AppliedUndef('x')", "AppliedUndef(f(x))",
                          "AppliedUndef([1, 2])"])
    add("<u>.<a>", u=undef, a=["args", "func", "is_number", "free_symbols"])
    add("<u> == <v>", u=undef, v=undef + ["f(x)", "f(1, 2, 3)"])

    # hypergeometric parameters
    hyp = ["H1", "H2", "M1", "M2", "Hyper_Function([2], [2])", "G_Function([2], [], [], [2])"]
    add("<a> == <b>", a=hyp, b=hyp)
    add("<a>.args", a=hyp)

    # arrays of a base without shape
    base = "IndexedBase('A')"
    add("ArrayContraction(<a>, <i>)", a=[base, f"ArrayTensorProduct({base}, {base})", "IndexedBase('A', shape=(2, 2))"],
        i=["(0, 1)", "(0, 1), (2, 3)", "(1, 0)", "(0, 2)"])
    add("ArrayDiagonal(<a>, <i>)", a=[base, f"ArrayTensorProduct({base}, {base})", "IndexedBase('A', shape=(2, 2))"],
        i=["(0, 1)", "(0, 1), (2, 3)", "(1, 0)", "(0, 2)"])
    add("ArrayAdd(<a>, <b>)", a=[base, "IndexedBase('A', shape=(2, 2))"],
        b=[base, "IndexedBase('B')", "IndexedBase('B', shape=(2, 2))", "IndexedBase('B', shape=(2,))"])


def algebraic_number(printer, e):
    """The text that the Rust side writes: no alias, no minimal polynomial."""
    return f"AlgebraicNumber({printer._print(e.root)}, [{', '.join(map(printer._print, map(sympify, e.native_coeffs())))}])"


def main():
    programs._Text._print_AlgebraicNumber = algebraic_number
    stats()
    algebraic()
    rest()
    programs.NAMES, programs.SETUP = NAMES, SETUP
    programs.SPACE = {n: lookup(p) for n, p in NAMES.items()}
    plain = programs.plain

    def plain_or_class(v):
        if isinstance(v, type) and issubclass(v, Basic):
            return "'" + v.__name__
        if isinstance(v, Domain):
            return "'" + str(v)
        if isinstance(v, PythonMPQ):
            return "'" + str(v)
        return plain(v)

    programs.plain = plain_or_class
    programs.programs = lambda: VECTORS
    programs.run("args", re.split(r"\n\n", __doc__)[0].replace("\n", " "))


def lookup(path):
    module, name = path.rsplit(".", 1)
    return getattr(__import__(module, fromlist=[name]), name)


if __name__ == "__main__":
    main()
