"""Differential vectors for the stochastic processes, the joint distributions
and the random matrices of `sympy.stats`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_stats_c.py

Writes oracle/diff/core_stats_c.json, replayed by
crates/rsympy-core/tests/diff_stats_c.rs. Each vector is one Python
expression; its names are those of `NAMES` and of the variables of `SETUP`,
which the first vector lists. A Dummy in an answer (the index of a Sum) is
written as the Symbol `<name>_dummy`.
"""

import ast
import os
import signal
import sys
import warnings

from sympy import Dummy, Symbol
from sympy.core.basic import Basic
from sympy.matrices.matrixbase import MatrixBase
import sympy.stats.matrix_distributions  # noqa: F401
import sympy.stats.random_matrix_models  # noqa: F401
import sympy.stats.symbolic_multivariate_probability  # noqa: F401

from exprenc import vector, write

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "suite"))
from codec import _Text  # noqa: E402

STATS = "sympy.stats."
PROCESSES = STATS + "stochastic_process_types."
JOINT = STATS + "joint_rv_types."
MATRIX = STATS + "random_matrix_models."
RV = STATS + "rv."

NAMES = {
    **{n: PROCESSES + n for n in (
        "BernoulliProcess", "PoissonProcess", "WienerProcess", "GammaProcess",
        "DiscreteMarkovChain", "ContinuousMarkovChain", "StochasticProcess",
        "DiscreteTimeStochasticProcess", "ContinuousTimeStochasticProcess",
        "StochasticStateSpaceOf", "TransitionMatrixOf", "GeneratorMatrixOf")},
    **{n: JOINT + n for n in (
        "JointRV", "MultivariateNormal", "MultivariateLaplace", "MultivariateT", "NormalGamma",
        "GeneralizedMultivariateLogGamma", "GeneralizedMultivariateLogGammaOmega",
        "Multinomial", "MultivariateBeta", "MultivariateEwens", "NegativeMultinomial",
        "MultivariateBetaDistribution", "MultivariateEwensDistribution",
        "MultinomialDistribution", "NegativeMultinomialDistribution",
        "NormalGammaDistribution", "GeneralizedMultivariateLogGammaDistribution")},
    **{n: MATRIX + n for n in (
        "GaussianEnsemble", "GaussianUnitaryEnsemble", "GaussianOrthogonalEnsemble",
        "GaussianSymplecticEnsemble", "CircularEnsemble", "CircularUnitaryEnsemble",
        "CircularOrthogonalEnsemble", "CircularSymplecticEnsemble",
        "joint_eigen_distribution", "level_spacing_distribution",
        "GaussianUnitaryEnsembleModel", "GaussianOrthogonalEnsembleModel",
        "GaussianSymplecticEnsembleModel")},
    **{n: STATS + "matrix_distributions." + n for n in (
        "MatrixGamma", "Wishart", "MatrixNormal", "MatrixStudentT")},
    **{n: STATS + "symbolic_multivariate_probability." + n for n in (
        "ExpectationMatrix", "VarianceMatrix", "CrossCovarianceMatrix")},
    **{n: STATS + "symbolic_probability." + n for n in (
        "Expectation", "Variance", "Covariance", "Probability")},
    "Matrix": "sympy.matrices.dense.MutableDenseMatrix",
    "ImmutableMatrix": "sympy.matrices.immutable.ImmutableDenseMatrix",
    "MatrixSymbol": "sympy.matrices.expressions.matexpr.MatrixSymbol",
    "Range": "sympy.sets.fancysets.Range",
    "RandomMatrixSymbol": RV + "RandomMatrixSymbol",
    "marginal_distribution": JOINT + "marginal_distribution",
    "JointPSpace": STATS + "joint_rv.JointPSpace",
    "MarginalDistribution": STATS + "joint_rv.MarginalDistribution",
    "StochasticPSpace": STATS + "stochastic_process.StochasticPSpace",
    "P": RV + "probability",
    "E": RV + "expectation",
    "density": RV + "density",
    "RandomSymbol": RV + "RandomSymbol",
    "PSpace": RV + "PSpace",
    "Normal": STATS + "crv_types.Normal",
    "Poisson": STATS + "drv_types.Poisson",
    "Eq": "sympy.core.relational.Equality",
    "Ne": "sympy.core.relational.Unequality",
    "Interval": "sympy.sets.sets.Interval",
    "Contains": "sympy.sets.contains.Contains",
    "Lambda": "sympy.core.function.Lambda",
    "exp": "sympy.functions.elementary.exponential.exp",
    "S": "sympy.core.sympify.sympify",
    "Symbol": "sympy.core.symbol.Symbol",
    "FiniteSet": "sympy.sets.sets.FiniteSet",
}

SETUP = {
    "x": "Symbol('x')", "y": "Symbol('y')", "p": "Symbol('p')",
    "t": "Symbol('t', positive=True)", "d": "Symbol('d', positive=True)",
    "l": "Symbol('l', positive=True)", "g": "Symbol('g', positive=True)",
    "a": "Symbol('a', positive=True)", "b": "Symbol('b', positive=True)",
    "k": "Symbol('k', integer=True, positive=True)",
    "n": "Symbol('n', integer=True)", "m": "Symbol('m', negative=True)",
    "third": "S('1/3')",
    "B": "BernoulliProcess('B', third)", "BF": "BernoulliProcess('B', 0.6, 1, 0)",
    "BS": "BernoulliProcess('B', third, success=x, failure=y)",
    "N": "PoissonProcess('N', 3)", "NL": "PoissonProcess('N', l)",
    "W": "WienerProcess('W')", "G": "GammaProcess('G', l, g)",
    "MB": "MultivariateBeta('M', a, b)", "MB3": "MultivariateBeta('M', 1, 2, 3)",
    "MU": "Multinomial('M', 3, third, third, third)",
    "NM": "NegativeMultinomial('M', 5, third, S('1/2'))",
    "ME": "MultivariateEwens('M', 3, l)", "NG": "NormalGamma('M', 1, 2, 3, 4)",
    "JR": "JointRV('x', exp(-x)*exp(-y))",
    "GU": "GaussianUnitaryEnsemble('U', 2)", "GO": "GaussianOrthogonalEnsemble('U', 2)",
    "GS": "GaussianSymplecticEnsemble('U', 2)", "GE": "GaussianEnsemble('U', 3)",
    "CU": "CircularUnitaryEnsemble('U', 2)", "CO": "CircularOrthogonalEnsemble('U', 2)",
    # chains
    "T2": "Matrix([[S('1/2'), S('1/2')], [S('1/4'), S('3/4')]])",
    "T3": "Matrix([[1, 0, 0], [S('1/3'), S('1/3'), S('1/3')], [0, S('1/4'), S('3/4')]])",
    "T4": "Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [S('1/2'), 0, S('1/4'), S('1/4')], [0, 0, 0, 1]])",
    "TF": "Matrix([[0.5, 0.2, 0.3], [0.2, 0.5, 0.3], [0.2, 0.3, 0.5]])",
    "TS": "MatrixSymbol('T', 3, 3)", "TX": "Matrix([[p, 1 - p], [1, 0]])",
    "Y2": "DiscreteMarkovChain('Y', [0, 1], T2)", "Y3": "DiscreteMarkovChain('Y', [0, 1, 2], T3)",
    "Y4": "DiscreteMarkovChain('Y', trans_probs=T4)", "YF": "DiscreteMarkovChain('Y', [0, 1, 2], TF)",
    "YS": "DiscreteMarkovChain('Y', [0, 1, 2], TS)", "YX": "DiscreteMarkovChain('Y', [1, 5], TX)",
    "YN": "DiscreteMarkovChain('Y')",
    "GM": "Matrix([[-1, 1], [2, -2]])", "GZ": "Matrix([[-1, 1, 0], [1, -1, 0], [0, 1, -1]])",
    "C2": "ContinuousMarkovChain('C', [0, 1], GM)", "C3": "ContinuousMarkovChain('C', [0, 1, 2], GZ)",
    "CN": "ContinuousMarkovChain('C')",
    # vectors and matrices
    "I2": "Matrix([[1, 0], [0, 1]])", "Q2": "Matrix([[2, 1], [1, 3]])",
    "MN": "MultivariateNormal('M', [1, 2], I2)", "MQ": "MultivariateNormal('M', [0, x], Q2)",
    "ML": "MultivariateLaplace('M', [0, 0], I2)", "MT": "MultivariateT('M', [0, 0], I2, 2)",
    "WG": "MatrixGamma('X', 2, 1, I2)", "WW": "Wishart('X', 3, Q2)",
    "WN": "MatrixNormal('X', I2, I2, Q2)", "WT": "MatrixStudentT('X', 1, I2, I2, Q2)",
    "A": "MatrixSymbol('A', k, k)", "D": "MatrixSymbol('D', k, k)", "v": "MatrixSymbol('v', k, 1)",
    "X": "RandomMatrixSymbol('X', k, 1)", "Z": "RandomMatrixSymbol('Z', k, 1)",
    "V": "RandomMatrixSymbol('V', k, k)", "R2": "RandomMatrixSymbol('R', 2, 2)",
    "CS": "CircularSymplecticEnsemble('U', 2)", "CE": "CircularEnsemble('U', 2)",
}


def product(template, **values):
    out = [template]
    for key, vs in values.items():
        out = [s.replace(f"<{key}>", v) for s in out for v in vs]
    return out


def programs():
    out = []

    def add(template, **values):
        out.extend(product(template, **values))

    # constructors
    add("BernoulliProcess('B', <p>)", p=["0", "1", "p", "third", "2", "-1", "0.5", "1.5", "x", "l"])
    add("BernoulliProcess('B', third, <s>, <f>)", s=["1", "x", "'H'"], f=["0", "x", "1"])
    add("PoissonProcess(<n>, <l>)", n=["'X'", "x", "1", "B"],
        l=["0", "1", "-1", "l", "x", "m", "0.5", "'a'"])
    add("WienerProcess(<n>)", n=["'X'", "x", "1", "x + 1"])
    add("GammaProcess('X', <l>, <g>)", l=["0", "1", "l", "x", "m"], g=["0", "1", "g", "y", "m", "1.5"])
    add("<c>(1)", c=["DiscreteMarkovChain", "ContinuousMarkovChain", "BernoulliProcess"])
    add("DiscreteMarkovChain('Y', <s>)", s=["1", "x", "2.5"])
    add("ContinuousMarkovChain('Y', <s>)", s=["1", "x"])
    add("StochasticPSpace(<s>, <p>)", s=["'X'", "x", "1"], p=["B", "N", "W", "x"])

    # attributes
    processes = ["B", "BF", "BS", "N", "NL", "W", "G"]
    add("<p>.<a>", p=processes, a=[
        "symbol", "state_space", "index_set", "args", "key", "p", "success", "failure",
        "lamda", "gamma", "number_of_states", "name"])

    # indexing and calling
    times = ["0", "1", "3", "t", "n", "k", "-1", "0.5", "2.5", "x", "m", "S('1/2')", "'a'", "l"]
    add("<p>[<t>]", p=["B", "N", "W"], t=times)
    add("<p>(<t>)", p=["B", "N", "W", "G"], t=times)
    add("B[1, 2]")
    add("<p>.distribution(<t>)", p=processes, t=["1", "t", "S(0)", "k"])
    add("<p>.simple_rv(<v>)", p=["B", "N", "W", "G"], v=["B[1]", "N(t)", "W(2)", "G(1)"])
    rv = ["B[1]", "B[k]", "N(1)", "N(t)", "W(1)", "W(t)", "G(1)", "G(t)"]
    add("<v>.<a>", v=rv, a=["symbol", "key", "pspace", "free_symbols", "is_symbol",
                            "is_commutative", "is_finite", "args"])
    add("<v>.pspace.<a>", v=rv, a=["process", "domain", "symbol", "distribution", "args"])
    add("<v>.pspace.<a>", v=["B[1]", "N(1)", "W(1)", "G(1)"],
        a=["is_Finite", "is_Continuous", "is_Discrete", "set"])
    add("density(<v>)", v=rv)
    add("density(<v>)(<w>)", v=rv, w=["x", "1"])
    add("StochasticPSpace('X', B).<a>", a=["process", "domain", "distribution"])
    add("<p>.joint_distribution(<w>)", p=["B", "BF", "N", "W", "G"],
        w=["B[1], B[2]", "N(1), N(2)", "W(1), W(2)", "1, 2", "1", "t, 2", "W(1), 2", "B[1]", "G(1), G(2)",
           "B[1], B[2], B[3]", "k, B[1]", "x, 2"])

    # probabilities and expectations
    relations = ["Eq(<v>, <c>)", "Ne(<v>, <c>)", "<v> < <c>", "<v> <= <c>", "<v> > <c>", "<v> >= <c>"]
    for r in relations:
        add(f"P({r})", v=["B[1]", "BF[2]", "BS[1]"], c=["0", "1", "2", "x", "S('1/2')"])
        add(f"P({r})", v=["N(2)", "N(t)", "NL(t)"], c=["0", "1", "3", "-1", "S('1/2')"])
        add(f"P({r}, evaluate=False)", v=["B[1]", "N(t)", "W(t)"], c=["1"])
        add(f"P({r}, Contains(t, Interval(0, 1)))",
            v=["N(t)", "W(t)"], c=["2"])
        add(f"P({r}, <g>)", v=["B[2]"], c=["1"],
            g=["Eq(B[1], 0)", "B[1] > 0", "Eq(B[2], 1)", "Eq(B[2], 0)", "S(True)", "S(False)"])
        add(f"P({r}, <g>)", v=["N(2)"], c=["1"],
            g=["Eq(N(1), 0)", "N(1) < 2", "Eq(N(3), 1)", "S(True)", "Eq(N(2), 1)"])
        add(f"P(({r}) & (<w>))", v=["B[1]"], c=["1"],
            w=["Eq(B[2], 1)", "B[3] > 0", "Eq(B[1], 0)", "Eq(B[1], 1)", "B[2] > B[3]"])
        add(f"P(({r}) & (<w>))", v=["N(1)"], c=["2"],
            w=["Eq(N(2), 3)", "N(3) < 4", "Eq(N(1), 0)", "Eq(N(t), 3)"])
        add(f"P(({r}) | (<w>))", v=["B[1]"], c=["1"], w=["Eq(B[2], 1)", "Eq(B[1], 0)"])
        add(f"P(~({r}))", v=["B[1]", "N(2)"], c=["1"])
        add(f"P({r})", v=["B[1] + B[2]", "B[1]*B[2]", "2*B[1] - 1", "B[1]**2", "BF[1] + BF[2] + BF[3]",
                          "B[1] - B[1]"], c=["0", "1", "2"])
    add("P(Eq(N(t), <c>) & Eq(N(d), 2), Contains(t, Interval(0, 1)) & Contains(d, Interval(1, 2)))",
        c=["0", "1", "3"])
    add("P(<c>)", c=["S(True)", "S(False)", "Eq(N(2), N(1))", "N(2) > N(1)", "1", "x"])
    add("P(Eq(B[1], B[2]))")
    add("P(Eq(N(5), 3), Eq(N(<s>), <c>))", s=["2", "3", "6"], c=["0", "2", "3", "4"])
    add("P(Eq(N(5) - N(2), <c>))", c=["0", "1", "3"])

    values = ["<v>", "<v>**2", "2*<v> + 1", "x*<v>", "<v> + y", "exp(<v>)", "<v>**3 - <v>"]
    for e in values:
        add(f"E({e})", v=["B[1]", "BF[2]", "BS[1]", "N(2)", "N(t)", "W(2)"])
        add(f"E({e}, evaluate=False)", v=["B[1]", "N(2)", "W(t)", "G(t)"])
        add(f"E({e}, <g>)", v=["B[2]"], g=["Eq(B[1], 0)", "Eq(B[2], 1)", "B[2] > 0", "B[1] + B[2] > 0"])
        add(f"E({e}, <g>)", v=["N(t)", "W(t)"], g=["Contains(t, Interval(0, 1))"])
        add(f"E({e}, <g>)", v=["N(2)"], g=["Eq(N(1), 3)", "Eq(N(2), 3)", "N(2) < 2", "Eq(N(4), 3)"])
    add("E(<e>)", e=["1", "x", "B[1] + B[2]", "B[1]*B[2]", "B[1] + x*B[2]**2", "N(1) + N(2)",
                     "B[1] - B[1]", "B[1]*B[2]*B[3]"])

    # sums of processes
    add("<a> + <b>", a=["N", "NL", "W", "B"], b=["PoissonProcess('M', 2)", "N", "W", "1", "B"])
    add("N.split(<a>, <b>)", a=["1", "2", "l", "x", "-1", "S('5/2')"], b=["1", "2", "S('1/2')", "g", "5", "x"])

    # joint distributions
    add("MultivariateBeta('M', <a>)", a=["1", "1, 2", "[1, 2]", "a, b", "x, y", "0, 1", "-1, 2", "1, 2, 3", "l"])
    add("Multinomial('M', <n>, <p>)", n=["3", "k", "-1", "x", "S('1/2')"],
        p=["third, third, third", "[third, third]", "1, 1", "2", "p, 1 - p", "1", "-1, 2"])
    add("NegativeMultinomial('M', <n>, <p>)", n=["3", "k", "-1", "0"],
        p=["third, third", "[third, third]", "1, 1", "2", "p", "-1"])
    add("MultivariateEwens('M', <n>, <t>)", n=["3", "k", "-1", "1", "S('1/2')"], t=["l", "1", "0", "-1", "x"])
    add("NormalGamma('M', <m>, <l>, <a>, <b>)", m=["1", "x"], l=["2", "0", "l"], a=["3", "-1"], b=["4", "b", "0"])
    add("GeneralizedMultivariateLogGamma('M', <d>, <v>, <l>, <m>)", d=["S('1/2')", "2", "0"],
        v=["1", "-1"], l=["[1, 2]", "[1, 2, 3]", "[-1, 1]", "[1]"], m=["[1, 2]", "[1, 0]", "[1, 1, 1]"])
    add("JointRV('x', <f>)", f=["exp(-x)", "exp(-x)*exp(-y)", "1", "Lambda((x, y), x*y)"])
    joint = ["MB", "MB3", "MU", "NM", "ME", "NG", "JR"]
    add("<j>", j=joint)
    add("<j>.<a>", j=joint, a=["pspace", "symbol", "is_commutative", "args", "free_symbols"])
    add("<j>.pspace.<a>", j=joint, a=["set", "distribution", "component_count", "symbol", "pdf", "is_Continuous",
                                      "is_Discrete", "is_Finite", "value"])
    add("<j>.pspace.distribution.<a>", j=joint, a=["set", "args", "is_Continuous", "is_Discrete", "symbols"])
    add("<j>[<i>]", j=joint, i=["0", "1", "2", "3", "x", "-1", "n"])
    add("density(<j>)(<v>)", j=joint, v=["1", "1, 2", "x, y", "1, 1, 1", "x, y, l", "0, 0", "1, 0, 0", "0, 1",
                                        "S('1/2'), S('1/2')", "0.25, 0.75", "[1, 2]"])
    add("marginal_distribution(<j>, <i>)", j=["MU", "ME", "MB"], i=["0", "1", "MU[0]", "ME[1]", "5"])
    add("marginal_distribution(<j>)", j=joint)
    add("JointPSpace('M', <d>)", d=["MultivariateBetaDistribution([1, 2])", "MultivariateEwensDistribution(3, 1)"])

    # random matrices
    classes = ["GaussianEnsemble", "GaussianUnitaryEnsemble", "GaussianOrthogonalEnsemble",
               "GaussianSymplecticEnsemble", "CircularEnsemble", "CircularUnitaryEnsemble",
               "CircularOrthogonalEnsemble", "CircularSymplecticEnsemble"]
    add("<c>('U', <d>)", c=classes, d=["1", "2", "3", "k", "n", "-1", "0", "x", "S('1/2')"])
    matrices = ["GU", "GO", "GS", "GE", "CU", "CO", "CS", "CE"]
    add("<m>.<a>", m=matrices, a=["pspace", "symbol", "args", "is_commutative"])
    add("<m>.pspace.<a>", m=matrices, a=["model", "distribution", "symbol", "args"])
    add("<m>.pspace.model.<a>", m=matrices, a=["dimension", "symbol", "args", "normalization_constant", "beta"])
    add("joint_eigen_distribution(<m>)", m=matrices + ["x", "GaussianUnitaryEnsemble('U', k)"])
    add("level_spacing_distribution(<m>)", m=matrices + ["x"])
    add("density(<m>)", m=matrices)
    matrix_programs(add)
    return list(dict.fromkeys(out))


def matrix_programs(add):
    # Markov chains
    for c in ("DiscreteMarkovChain", "ContinuousMarkovChain"):
        add(f"{c}('Y', <s>, <t>)", s=["[0, 1]", "[0, 1, 2]", "None", "(x, y)", "[1, 1]", "Range(0, 2)",
                                      "FiniteSet(3, 4)", "Range(n)", "['a', 'b']"],
            t=["T2", "TS", "GM", "Matrix([[1, 2]])", "MatrixSymbol('T', n, n)", "x", "None"])
    chains = ["Y2", "Y3", "Y4", "YF", "YS", "YX", "YN"]
    add("<y>.<a>", y=chains + ["C2", "C3", "CN"], a=[
        "state_space", "index_of", "number_of_states", "transition_probabilities", "generator_matrix",
        "index_set", "args", "symbol", "limiting_distribution"])
    add("<y>.<m>", y=chains, m=[
        "communication_classes()", "canonical_form()", "decompose()", "fundamental_matrix()",
        "absorbing_probabilities()", "is_regular()", "is_ergodic()", "is_absorbing_chain()",
        "is_absorbing_state(0)", "is_absorbing_state(1)", "is_absorbing_state(7)",
        "stationary_distribution()", "stationary_distribution(condition_set=True)",
        "fixed_row_vector()", "expected_reward()"])
    add("<y>.<m>", y=["C2", "C3", "CN"], m=["stationary_distribution()", "transition_probabilities(t)"])
    add("<y>[<i>]", y=chains, i=["0", "1", "n", "k", "x", "-1", "S('1/2')"])
    add("<y>(<i>)", y=["C2", "CN"], i=["0", "1", "t", "x", "n"])
    for r in ("Eq(<y>[<i>], <s>)", "<y>[<i>] > <s>", "<y>[<i>] <= <s>", "Ne(<y>[<i>], <s>)"):
        add(f"P({r}, Eq(<y>[1], <g>))", y=["Y2", "Y3", "YF", "YS"], i=["2", "3"], s=["0", "1"], g=["0", "1"])
        add(f"P({r}, <g>)", y=["Y3"], i=["2", "0"], s=["1", "5"],
            g=["Y3[1] > 0", "Eq(Y3[1], 7)", "Eq(Y3[1], 0) | Eq(Y3[1], 1)", "Eq(Y3[4], 1)", "S(True)",
               "Eq(Y3[1], 1) & Eq(P(Eq(Y3[1], 1)), S('1/2'))"])
        add(f"P({r})", y=["Y2", "Y3", "YN"], i=["2"], s=["1"])
    add("P(Eq(Y3[3], 2) & Eq(Y3[2], <s>), Eq(Y3[1], 1))", s=["0", "1", "2"])
    add("P(Eq(Y3[1], 1) & Eq(Y3[2], 1), Eq(Y3[0], 1) & Eq(P(Eq(Y3[0], 1)), S('1/3')))")
    add("P(Eq(YN[2], 1), Eq(YN[1], 0) & <c>)", c=[
        "TransitionMatrixOf(YN, T2)", "TransitionMatrixOf(YN, T3) & StochasticStateSpaceOf(YN, [0, 1, 2])",
        "TransitionMatrixOf(YN, T3) & StochasticStateSpaceOf(YN, [0, 1])", "StochasticStateSpaceOf(YN, [0, 1])"])
    add("<c>", c=["TransitionMatrixOf(YN, T2)", "TransitionMatrixOf(YN, TS)", "TransitionMatrixOf(B, T2)",
                  "TransitionMatrixOf(YN, x)", "GeneratorMatrixOf(CN, GM)", "GeneratorMatrixOf(YN, GM)",
                  "StochasticStateSpaceOf(YN, [0, 1])", "StochasticStateSpaceOf(YN, 2)",
                  "StochasticStateSpaceOf(x, [0, 1])"])
    add("E(<e>, Eq(Y3[1], <g>))", e=["Y3[2]", "Y3[3]**2", "2*Y3[2] + 1", "Y3[1]"], g=["0", "1", "2", "9"])
    add("E(YF[3], Eq(YF[2], <g>))", g=["0", "1", "6"])
    add("P(Eq(C2(<t>), 1), Eq(C2(<s>), 0))", t=["1", "2"], s=["0", "1"])

    # vectors
    add("<d>('M', <m>, <s>)", d=["MultivariateNormal", "MultivariateLaplace", "Normal"],
        m=["[1, 2]", "[1, 2, 3]", "Matrix([1, x])", "[[1], [2]]", "MatrixSymbol('m', 2, 1)", "1"],
        s=["I2", "Q2", "[[1, 0], [0, 1]]", "[[1, 2], [2, 1]]", "[[1, 2], [3, 4]]",
           "MatrixSymbol('s', 2, 2)", "[[1, 0]]"])
    add("MultivariateT('M', <m>, <s>, <n>)", m=["[1, 2]", "[1]"], s=["I2", "[[1, 2], [2, 1]]"], n=["1", "k", "0", "-1", "x"])
    vectors = ["MN", "MQ", "ML", "MT"]
    add("<j>.pspace.<a>", j=vectors, a=["set", "distribution", "component_count", "pdf"])
    add("<j>.pspace.distribution.<a>", j=vectors, a=["set", "args", "is_Continuous"])
    add("density(<j>)(<v>)", j=vectors, v=["0, 0", "1, 2", "x, y", "1", "x, 0"])
    add("marginal_distribution(<j>, <i>)", j=vectors[:2], i=["0", "1", "0, 1", "5"])
    add("GeneralizedMultivariateLogGammaOmega('M', <o>, 1, [1, 2], [1, 2])",
        o=["Matrix([[1, S('1/2')], [S('1/2'), 1]])", "Matrix([[1, 2], [2, 1]])", "Q2", "I2"])

    # matrix distributions
    add("MatrixGamma('X', <a>, <b>, <s>)", a=["1", "k", "-1"], b=["2", "0", "x"],
        s=["I2", "Q2", "[[1, 2], [2, 1]]", "[[1, 0]]", "MatrixSymbol('s', 2, 2)", "V", "1"])
    add("Wishart('X', <n>, <s>)", n=["1", "k", "0"], s=["I2", "[[1, 2], [2, 1]]", "MatrixSymbol('s', 2, 2)"])
    add("MatrixNormal('X', <m>, <s>, <t>)", m=["I2", "[[1, 2]]", "MatrixSymbol('m', 2, 2)"],
        s=["I2", "[[1]]", "[[1, 2], [2, 1]]"], t=["Q2", "[[0, 1], [1, 0]]", "MatrixSymbol('t', 2, 2)"])
    add("MatrixStudentT('X', <n>, <m>, I2, <t>)", n=["1", "x", "-1"], m=["I2", "[[1, 2]]"], t=["Q2", "[[1]]"])
    dists = ["WG", "WW", "WN", "WT"]
    add("<w>.<a>", w=dists, a=["shape", "symbol", "name", "rows", "args", "T", "is_square", "free_symbols"])
    add("<w>.pspace.<a>", w=dists, a=["distribution", "domain", "symbol", "args", "value"])
    add("<w>.pspace.distribution.<a>", w=dists, a=["dimension", "set", "args"])
    add("density(<w>)(<m>)", w=dists, m=[
        "I2", "Q2", "MatrixSymbol('x', 2, 2)", "[[1, 0], [0, x]]", "1", "MatrixSymbol('x', 2, 1)"])
    add("density(<w>)", w=dists)
    add("<w>[<i>]", w=dists + ["R2"], i=["0, 0", "1, 0", "n, 0", "5, 0", "0"])

    # symbolic expectations of matrices
    exprs = ["X", "v", "A*X", "X + Z", "A*X + D*Z", "A*X + v", "2*X", "A*D*X", "X.T", "v.T", "A*V*D", "A*V", "V",
             "X*Z.T", "(X + Z)*(X - Z).T"]
    for f in ("Expectation", "ExpectationMatrix", "Variance", "VarianceMatrix"):
        add(f"{f}(<e>)", e=exprs)
        add(f"{f}(<e>).<a>", e=exprs, a=["expand()", "shape"])
    for f in ("Covariance", "CrossCovarianceMatrix"):
        pairs = ["X, Z", "X, X", "Z, X", "v, X", "v, v", "A*X, Z", "X, A*Z", "A*X, D*Z", "X + Z, X", "A*X + D*Z, Z",
                 "A*X + v, D.T*Z + v", "X, V", "X.T, Z.T", "v.T, v.T", "2*X, 3*Z"]
        add(f"{f}(<p>)", p=pairs)
        add(f"{f}(<p>).<a>", p=pairs, a=["expand()", "shape"])
    add("<a> <o> <b>", a=["X", "ExpectationMatrix(X)", "VarianceMatrix(X)", "CrossCovarianceMatrix(X, Z)", "V"],
        o=["+", "-", "*"], b=["X", "V", "2", "x", "v.T", "VarianceMatrix(X)"])
    add("<w><a>", w=["V", "VarianceMatrix(X)"], a=["**2", ".T", ".I", "*A", "/2", ".is_square", "[0, 0]"])


# ---------------------------------------------------------------------------
# the values of the programs


def lookup(path):
    module, name = path.rsplit(".", 1)
    return getattr(sys.modules[module], name)


SPACE = {n: lookup(p) for n, p in NAMES.items()}


class Expand(ast.NodeTransformer):
    """Puts the expressions of the variables of SETUP in their place."""

    def visit_Name(self, node):
        if node.id in SETUP:
            return self.visit(ast.parse(SETUP[node.id], mode="eval").body)
        return node


def evaluate(text):
    body = Expand().visit(ast.parse(text, mode="eval"))
    code = compile(ast.fix_missing_locations(body), "<vector>", "eval")
    return plain(eval(code, dict(SPACE)))


def plain(v):
    """The value in the form that `text` of diff_stats_c.rs gives it."""
    if isinstance(v, (list, tuple)):
        return [plain(x) for x in v]
    if isinstance(v, (set, frozenset)):
        return sorted(map(plain, v), key=str)
    if isinstance(v, dict):
        return [[plain(k), plain(x)] for k, x in v.items()]
    if isinstance(v, (Basic, MatrixBase)):
        v = v.xreplace({d: Symbol(d.name + "_dummy") for d in v.atoms(Dummy)})
        try:
            return _Text()._print(v)
        except Exception as exc:  # noqa: BLE001
            raise Skip(f"no encoding: {exc}") from None
    if isinstance(v, str):
        return "'" + v
    if v is None or isinstance(v, (bool, int, float)):
        return v
    raise Skip(f"no encoding for {type(v).__name__}")


class Skip(BaseException):
    """No answer of SymPy: too slow, or without an encoding."""


def alarm(*_):
    raise Skip("too long")


def run(area, doc):
    """Writes the vectors of `programs()` as those of `area`."""
    warnings.simplefilter("ignore")
    signal.signal(signal.SIGALRM, alarm)
    names = {n: [p, isinstance(SPACE[n], type)] for n, p in NAMES.items()}
    vs = [vector("names", [], lambda: None, names=names, setup=SETUP)]
    skipped = {}
    for text in programs():
        signal.alarm(4)
        try:
            v = vector("eval", [text], evaluate)
        except Skip as why:
            skipped.setdefault(str(why), []).append(text)
        else:
            vs.append(v)
        finally:
            signal.alarm(0)
    for why, texts in skipped.items():
        print(len(texts), why, texts[:3])
    write(area, vs, doc)


if __name__ == "__main__":
    run("stats_c", __doc__.split("\n\n")[0].replace("\n", " "))
