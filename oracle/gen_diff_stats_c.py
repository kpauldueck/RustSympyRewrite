"""Differential vectors for the stochastic processes, the joint distributions
and the random matrices of `sympy.stats`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_stats_c.py

Writes oracle/diff/core_stats_c.json, replayed by
crates/rsympy-core/tests/diff_stats_c.rs. Each vector is one Python
expression, written as a tree of calls in the parameter `run`; its names are
those of `NAMES` and of the variables of `SETUP`, whose expressions are put in
their place. A Dummy in an answer (the index of a Sum) is written as the
Symbol `<name>_dummy`.
"""

import ast
import signal
import sys

from sympy import Dummy
from sympy.core.basic import Basic
from sympy.printing.repr import ReprPrinter
import sympy.stats.random_matrix_models  # noqa: F401

import exprenc
from exprenc import vector, write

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
        "StochasticStateSpaceOf")},
    **{n: JOINT + n for n in (
        "JointRV", "MultivariateNormal", "MultivariateT", "NormalGamma",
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
    return list(dict.fromkeys(out))


# ---------------------------------------------------------------------------
# the programs as trees, and their values

SIGNS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.Pow: "**", ast.BitAnd: "&",
         ast.BitOr: "|", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=",
         ast.USub: "-", ast.Invert: "~"}


def tree(node):
    match node:
        case ast.Constant(value=v):
            return exprenc.value(v)
        case ast.Name(id=n) if n in SETUP:
            return tree(ast.parse(SETUP[n], mode="eval").body)
        case ast.Name(id=n):
            return {"name": NAMES[n]}
        case ast.List(elts=v):
            return {"list": [tree(x) for x in v]}
        case ast.Tuple(elts=v):
            return {"tuple": [tree(x) for x in v]}
        case ast.Attribute(value=v, attr=a):
            return {"attribute": a, "of": tree(v)}
        case ast.Subscript(value=v, slice=i):
            return {"item": tree(i), "of": tree(v)}
        case ast.BinOp(left=a, op=op, right=b):
            return {"binary": SIGNS[type(op)], "of": [tree(a), tree(b)]}
        case ast.Compare(left=a, ops=[op], comparators=[b]):
            return {"binary": SIGNS[type(op)], "of": [tree(a), tree(b)]}
        case ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=v)):
            return exprenc.value(-v)
        case ast.UnaryOp(op=op, operand=a):
            return {"unary": SIGNS[type(op)], "of": tree(a)}
        case ast.Call(func=ast.Attribute(value=v, attr=a), args=args, keywords=[]):
            return {"method": a, "of": tree(v), "args": [tree(x) for x in args]}
        case ast.Call(func=f, args=args, keywords=kw):
            return {"call": tree(f), "args": [tree(x) for x in args],
                    "kw": {k.arg: tree(k.value) for k in kw}}
    raise TypeError(ast.dump(node))


def lookup(path):
    module, name = path.rsplit(".", 1)
    return getattr(sys.modules[module], name)


SPACE = {n: lookup(p) for n, p in NAMES.items()}


class Expand(ast.NodeTransformer):
    def visit_Name(self, node):
        if node.id in SETUP:
            return self.visit(ast.parse(SETUP[node.id], mode="eval").body)
        return node


def evaluate(text):
    body = Expand().visit(ast.parse(text, mode="eval"))
    code = compile(ast.fix_missing_locations(body), "<vector>", "eval")
    return plain(eval(code, dict(SPACE)))


def plain(v):
    if isinstance(v, (list, tuple)):
        return type(v)(plain(x) for x in v)
    if isinstance(v, (set, frozenset)):
        return sorted(map(plain, v), key=str)
    if isinstance(v, Basic):
        # (compared as text on neither side: Dummies are named)
        return v.xreplace({d: exprenc.sp.Symbol(d.name + "_dummy") for d in v.atoms(Dummy)})
    return v


# ---------------------------------------------------------------------------
# the text of the objects of sympy.stats: classes by their whole path


class Path:
    def __init__(self, path):
        self.path = path

    def __getattr__(self, name):
        path = f"{self.path}.{name}"
        if path in sys.modules:
            return Path(path)
        return exprenc._raw(getattr(sys.modules[self.path], name))


exprenc._RAW_NS["sympy"] = Path("sympy")


def empty_printer(self, e):
    t = type(e)
    if t.__module__.startswith(STATS):
        return f"{t.__module__}.{t.__name__}({', '.join(map(self._print, e.args))})"
    return ReprPrinter.emptyPrinter(self, e)


exprenc._Encoder.emptyPrinter = empty_printer


class TooLong(BaseException):
    pass


def alarm(*_):
    raise TooLong


def main():
    signal.signal(signal.SIGALRM, alarm)
    vs = []
    skipped = {}
    for text in programs():
        signal.alarm(4)
        try:
            v = vector("run", [], lambda text=text: evaluate(text), python=text,
                       run=tree(ast.parse(text, mode="eval").body))
        except TooLong:
            skipped.setdefault("too long", []).append(text)
        except Exception as exc:  # noqa: BLE001: an answer without an encoding
            skipped.setdefault(f"{type(exc).__name__}: {exc}"[:90], []).append(text)
        else:
            vs.append(v)
        finally:
            signal.alarm(0)
    for why, texts in skipped.items():
        print(len(texts), why, texts[:3])
    write("stats_c", vs, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    main()
