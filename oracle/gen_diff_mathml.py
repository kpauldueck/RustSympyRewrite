"""Vectors for `sympy.printing.mathml` and the part of `xml.dom.minidom` it
uses.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_mathml.py [COUNT SEED DIR]

Writes oracle/diff/core_mathml.json, replayed by
crates/rsympy-core/tests/diff_mathml.rs. With arguments it writes COUNT random
expressions into DIR instead, for a stress run (RSYMPY_DIFF_DIR). The ops:

- `both`: an object and settings; what `doprint` gives for the Content and the
  Presentation printer (`!TypeError` is an exception);
- `pretty`: the same for `toprettyxml()`;
- `print_mathml`: an object, whether the printer is the Presentation one, and
  settings; what goes to stdout;
- `tree`: `_print(e)`, read node by node;
- `method`: a printer (`presentation` or not), its settings, the name of a
  method and its arguments;
- `dom`: calls on the nodes of a document, by their numbers.
"""

import contextlib
import io
import random
import sys

import sympy as sp
import sympy.physics.quantum as quantum
import sympy.vector as vec
from sympy import Eq, Float, Function, MatrixSymbol, Rational, S, Symbol, pi, symbols
from sympy.matrices import expressions as mex
from sympy.physics.quantum import constants, gate, qubit, spin, state
from sympy.physics.units import meter, speed_of_light
from sympy.printing.mathml import MathMLContentPrinter, MathMLPresentationPrinter, print_mathml
from sympy.stats import Normal
from sympy.stats.rv import RandomSymbol

import exprenc
from areaenc import vector, write

PRINTERS = (MathMLContentPrinter, MathMLPresentationPrinter)
VECTORS = []
SEEN = set()
LEFT_OUT = []


def add(op, args, f):
    try:
        v = vector(op, args, f)
    except (AssertionError, TypeError, ValueError) as exc:
        LEFT_OUT.append((op, exc))
        return
    if repr(v) not in SEEN and "New_(" not in repr(v):
        SEEN.add(repr(v))
        VECTORS.append(v)


def each(f):
    """`f` of both printers, exceptions as texts."""
    out = []
    for cls in PRINTERS:
        try:
            out.append(f(cls))
        except Exception as exc:  # noqa: BLE001: the exception is the answer
            out.append(f"!{type(exc).__name__}")
    return tuple(out)


def both(e, **settings):
    add("both", [e, settings], lambda e, st: each(lambda cls: cls(st).doprint(e)))


def pretty(e, **settings):
    add("pretty", [e, settings], lambda e, st: each(lambda cls: cls(st)._print(e).toprettyxml()))


def printed(e, **settings):
    def run(e, presentation, settings):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            assert print_mathml(e, printer=("content", "presentation")[presentation], **settings) is None
        return out.getvalue()
    for presentation in (False, True):
        add("print_mathml", [e, presentation, settings], run)


def walk(node):
    attributes = [(k, node.attributes[k].value) for k in node.attributes.keys()] if node.attributes else []
    return (node.nodeType, node.nodeName, node.nodeValue, attributes,
            [walk(x) for x in node.childNodes])


def tree(e):
    add("tree", [e], lambda e: each(lambda cls: walk(cls()._print(e))))


def method(presentation, name, *args, **settings):
    def run(presentation, settings, name, args):
        printer = PRINTERS[presentation](settings)
        out = getattr(printer, name)(*args)
        return out.toxml() if hasattr(out, "toxml") else out
    add("method", [presentation, settings, name, list(args)], run)


def dom(steps):
    """`steps` are `(node, name, args)`, where the nodes are their numbers in
    a list that each answer goes to; it starts with the printer's document and
    a plain one."""
    def run(steps):
        from xml.dom.minidom import Document
        nodes = [MathMLContentPrinter().dom, Document()]
        out = []
        for at, name, args in steps:
            if nodes[at] is None:
                raise RecursionError
            args = [nodes[a] if isinstance(a, int) and not name.endswith("Data") else a for a in args]
            got = getattr(nodes[at], name)
            got = got(*args) if name[:3] not in ("nod", "dat", "fir", "las", "nex", "pre", "par", "own", "len", "tag") else got
            nodes.append(got if hasattr(got, "nodeType") else None)
            out.append(got.toxml() if hasattr(got, "nodeType") else got)
        return [*out, *(n.toxml() for n in nodes if n is not None)]
    try:
        run(steps)
    except Exception as exc:  # noqa: BLE001
        if type(exc).__module__ == "xml.dom" or isinstance(exc, RecursionError):
            return  # (no such exceptions in Rust; a node inside itself)
    add("dom", [steps], run)


# ---------------------------------------------------------------------------
# expressions

x, y, z = symbols("x y z")
n, m = symbols("n m", integer=True)
p = Symbol("p", positive=True)
nc, nd = symbols("A B", commutative=False)
f, g = Function("f"), Function("g")
A, B = MatrixSymbol("A", n, n), MatrixSymbol("B_1", n, n)
M = sp.ImmutableMatrix([[x, 1], [y/2, -z]])
C = vec.CoordSys3D("C")
D = C.create_new("D", transformation="cylindrical")


def raw(cls, *args):
    return cls(*args, evaluate=False)


NAMES = ["x", "alpha", "x_1", "x^2", "y_a_b", "z__1__2", "omega_i^j", "Gamma__1_2_3", "a<b", "a&b", "x'", "q0", "beta1",
         "lambda", "Psi_", "\u03b1_1", "x_{ij}", "xbar", "", "_"]

SUMS = [
    raw(sp.Add, x, x), raw(sp.Add, x, -y, -y), raw(sp.Add, x, y, y), raw(sp.Add, -x, -y, -y), raw(sp.Add, x, -y, y, y), raw(sp.Add, x, -y, y),
    raw(sp.Add, x, x, x), raw(sp.Add, 0, x), x - y, x - y - z, -x - y, -x + y, x**2 - x + 1, x + 1.5, x - Rational(1, 2), 1 - x*y/3, raw(sp.Add, 1, 2), raw(sp.Add, 1, -2),
    sp.O(x**2) + x, x + sp.I*y, x**3 + x**2*y - x*y**2 + sp.sin(x),
]
PRODUCTS = [
    -x, 2*x, -2*x*y, x*y*z, x*(y + z), -x*(y + z), x/y, -x/y, x/(2*y), 3*x/(4*y), (x + 1)/(y - 1), 1/(x*y), raw(sp.Mul, 2, 3), raw(sp.Mul, x, x), raw(sp.Mul, -1, x),
    raw(sp.Mul, x, raw(sp.Pow, y, -1)), 2*(x + y), nc*nd, nd*nc*x, nc*nd**-1, 1.5*x, sp.I*x, -sp.I, pi*x/2, sp.sqrt(2)*x, x*sp.exp(-x),
    2*sp.Integral(x, x), x*sp.Sum(x, (x, 1, n)), sp.Derivative(f(x), x)*2, x*sp.Abs(y), x*sp.Piecewise((1, x > 0), (2, True)),
]
POWERS = [
    x**2, x**-1, x**-2, x**y, x**-y, (-x)**2, (x + y)**2, (x*y)**n, raw(sp.Pow, -1, x), S(2)**x, Rational(1, 2)**x, raw(sp.Pow, Rational(1, 2), 2), x**Rational(1, 2), x**Rational(-1, 2),
    x**Rational(1, 3), x**Rational(-1, 5), x**Rational(2, 3), x**Rational(-2, 3), x**1.5, x**(y/2), (x**y)**z, f(x)**2, sp.sin(x)**-1, sp.exp(x)**2, sp.exp(x + 1), sp.exp(-x), sp.exp(sp.exp(x)),
    raw(sp.Pow, x, 1), raw(sp.Pow, x, 0), 2**Rational(1, 3), (x + 1)**Rational(1, 4), sp.root(x, 7, 1), raw(sp.Pow, sp.E, x),
]
NUMBERS = [
    S(0), S(7), S(-7), S(10)**30, Rational(1, 3), Rational(-22, 7), Float("1.0"), Float("0.1"), Float("-3.25"), Float("1e100"), Float("-1.5e-30"), Float("1.23456789012345678901234567890", 30),
    Float("1", 3), Float("inf"), Float("-inf"), Float("nan"), Float("1e5"), Float("123456789012345678.0"), pi, sp.E, sp.I, sp.oo, -sp.oo, sp.zoo, sp.nan, S.EulerGamma, S.GoldenRatio, S.Catalan, S.TribonacciConstant,
]
CALCULUS = [
    sp.Integral(x, x), sp.Integral(x + 1, (x, 0, 1)), sp.Integral(x*y, x, y), sp.Integral(x*y*z, x, y, z), sp.Integral(x, (x, y)), sp.Integral(x*y, (x, 0, y), y), sp.Integral(f(x, y, z, n), x, y, z, n),
    sp.Integral(sp.Integral(x, x), y), sp.Integral(x*y*z, (x, 0, 1), (y, 0, 1), (z, x, sp.oo)), sp.Sum(x**2, (x, 1, n)), sp.Sum(x + y, (x, 1, n)), sp.Sum(x*y, (x, 1, n), (y, 0, sp.oo)), sp.Product(x, (x, 1, n)),
    sp.Derivative(f(x), x), sp.Derivative(f(x), (x, 2)), sp.Derivative(f(x, y), x, y), sp.Derivative(f(x, y), (x, 2), y, (x, 3)), sp.Derivative(f(x), (x, n)), sp.Derivative(x**2 + 1, x), sp.Derivative(f(x) + g(y), x),
    sp.Limit(sp.sin(x)/x, x, 0), sp.Limit(1/x, x, 0, "-"), sp.Limit(x, x, sp.oo), sp.Subs(f(x), x, 0), sp.Lambda(x, x**2), sp.Lambda((x, y), x + y), sp.Lambda(((x, y), z), x), sp.S.IdentityFunction, sp.O(x**2), sp.O(x, (x, sp.oo)),
    sp.fourier_transform(f(x), x, y), sp.LaplaceTransform(f(x), x, y),
]
ONE = [sp.sin, sp.cos, sp.tan, sp.cot, sp.sec, sp.csc, sp.asin, sp.acos, sp.atan, sp.acot, sp.asec, sp.acsc, sp.sinh, sp.cosh, sp.tanh, sp.coth, sp.sech, sp.csch, sp.asinh, sp.acosh, sp.atanh,
       sp.acoth, sp.asech, sp.acsch, sp.log, sp.exp, sp.LambertW, sp.gamma, sp.loggamma, sp.digamma, sp.zeta, sp.dirichlet_eta, sp.elliptic_k, sp.elliptic_e, sp.fresnels, sp.fresnelc, sp.erf, sp.Ei, sp.Si, sp.li,
       sp.Heaviside, sp.DiracDelta, sp.floor, sp.ceiling, sp.frac, sp.re, sp.im, sp.arg, sp.sign, sp.conjugate, sp.adjoint, sp.transpose, sp.Abs, sp.factorial, sp.factorial2, sp.subfactorial, sp.bell, sp.bernoulli, sp.catalan,
       sp.euler, sp.fibonacci, sp.lucas, sp.tribonacci, sp.harmonic, sp.stieltjes, sp.totient, sp.reduced_totient, sp.primenu, sp.primeomega, sp.airyai, sp.sinc, sp.E1]
TWO = [sp.atan2, sp.LambertW, sp.polylog, sp.zeta, sp.lowergamma, sp.uppergamma, sp.polygamma, sp.beta, sp.elliptic_f, sp.elliptic_e, sp.elliptic_pi, sp.expint, sp.binomial, sp.RisingFactorial, sp.FallingFactorial, sp.KroneckerDelta,
       sp.LeviCivita, sp.chebyshevt, sp.chebyshevu, sp.legendre, sp.laguerre, sp.hermite, sp.hermite_prob, sp.besselj, sp.hankel1, sp.jn, sp.bernoulli, sp.euler, sp.fibonacci, sp.tribonacci, sp.stieltjes, sp.Heaviside, sp.Max, sp.Min, sp.Mod,
       sp.DiracDelta, sp.harmonic, sp.log]
THREE = [sp.lerchphi, sp.SingularityFunction, sp.elliptic_pi, sp.gegenbauer, sp.assoc_legendre, sp.assoc_laguerre, sp.mathieus, sp.mathieuc, sp.mathieusprime, sp.mathieucprime, sp.bell, sp.Max, sp.Min]
SETS = [
    S.EmptySet, S.UniversalSet, S.Integers, S.Naturals, S.Naturals0, S.Reals, S.Complexes, S.Rationals, sp.Interval(0, 1), sp.Interval.open(x, y), sp.Interval.Ropen(0, sp.oo), sp.Interval.Lopen(-1, 1),
    sp.FiniteSet(1, 2, x), sp.FiniteSet(sp.FiniteSet(x), y), raw(sp.Union, sp.Interval(0, 1), S.Integers), raw(sp.Intersection, sp.Interval(0, 1), sp.FiniteSet(x)), raw(sp.Complement, S.Reals, sp.FiniteSet(0)),
    raw(sp.SymmetricDifference, S.Reals, S.Integers), sp.ProductSet(S.Reals, S.Integers), sp.Interval(0, 1)**2, raw(sp.Union, raw(sp.Intersection, S.Reals, S.Integers), raw(sp.Complement, S.Reals, S.Integers)),
    raw(sp.Intersection, raw(sp.Union, S.Reals, S.Integers), sp.ProductSet(S.Reals, S.Reals)), sp.Contains(x, S.Integers), sp.ImageSet(sp.Lambda(x, x**2), S.Integers), sp.ConditionSet(x, x > 0, S.Reals), sp.AccumBounds(-1, 1),
    sp.Range(0), sp.Range(1, 4), sp.Range(0, 10, 2), sp.Range(0, sp.oo, 3), sp.Range(-sp.oo, 2), sp.Range(sp.oo, 1, -2), sp.Range(-sp.oo, sp.oo), sp.Range(sp.oo, -sp.oo, -1), sp.Range(n, n + 2), sp.PowerSet(sp.FiniteSet(1)), sp.ComplexRegion(sp.Interval(0, 1)*sp.Interval(0, 2)),
]
LOGIC = [
    x & y, x | y, ~x, x ^ y, x >> y, sp.Equivalent(x, y), sp.Nand(x, y), sp.ITE(x, y, z), (x & y) | ~z, ~(x | y), (x | y) & (y | z), raw(sp.Not, x > y), (x > 0) & (y < 1), S.true, S.false, raw(sp.Xor, x, y, z & x),
    Eq(x, y), sp.Ne(x, y), x < y, x <= y, x > y, x >= y, Eq(f(x), x**2), sp.Piecewise((x, x > 0), (y, True)), sp.Piecewise((x, x > 0), (y, x < -1)), sp.Piecewise((x, (x > 0) & (y > 0)), (y, x < -1), (0, True)),
    sp.Q.prime(x), sp.Implies(x, sp.And(y, z)),
]
MATRICES = [
    M, sp.ImmutableMatrix(0, 0, []), sp.ImmutableMatrix([[1, 2, 3]]), sp.ImmutableSparseMatrix(2, 2, {(0, 0): x}), A, B, A*B, 2*A, -A, -2*A*B, x*y*A, A + B, A - B, A**2, A.T, A.I, mex.Adjoint(A), mex.Transpose(A*B), mex.Inverse(A + B),
    mex.Adjoint(A*B), (A + B)**3, mex.MatPow(A, n), (A + B)*A, A[0, 1], mex.matexpr.MatrixElement(A*B, S(0), S(1)), (A + B)[0, 0], sp.Identity(3), sp.ZeroMatrix(2, 2), sp.OneMatrix(2, 3), sp.HadamardProduct(A, B), sp.HadamardProduct(A + B, B), mex.HadamardPower(A, 2),
    mex.HadamardProduct(A*B, B), sp.Determinant(A), sp.Trace(A), sp.KroneckerProduct(A, B), sp.BlockMatrix([[A, B]]), sp.BlockDiagMatrix(A, B), sp.DiagMatrix(MatrixSymbol("v", n, 1)), mex.MatMul(M, A), mex.MatMul(-1, A, B), mex.MatMul(-x, A),
]
OTHER = [
    sp.Tuple(), sp.Tuple(x), sp.Tuple(x, sp.Tuple(y, 1)), sp.Dict({x: y}), sp.IndexedBase("A")[n], sp.IndexedBase("A")[n, m], sp.IndexedBase("A_b", (3, 3)), sp.Idx(n, 5), sp.IndexedBase("A")[sp.Idx("i", 3)], f(x), f(x, y)*2, f(),
    Function("alpha")(x), Function("f_1")(x), Function("sin")(x), Function("Add")(x, y), Function("gamma")(x), Function("Function")(x), sp.Dummy("d", dummy_index=3), sp.Wild("w"), sp.Poly(x**2 + 1, x), sp.core.symbol.Str("t"), sp.meijerg([], [], [1], [], x),
    sp.hyper([1], [2], x), sp.appellf1(1, 2, 3, 4, x, y), sp.Ynm(n, m, x, y), sp.jacobi(n, x, y, z), sp.Point(1, 2), sp.Segment((0, 0), (1, 1)), sp.Circle((0, 0), x), sp.CRootOf(x**5 - x + 1, 0), sp.UnevaluatedExpr(x + 1), sp.SeqFormula(x**2, (x, 0, 5)),
    sp.combinatorics.Permutation(1, 2, 0), RandomSymbol(Symbol("R_1")), Normal("N", 0, 1), Normal("N", 0, 1) + 1, meter, 5*meter/x, speed_of_light, S.EmptySequence,
]
QUANTUM = [
    constants.hbar, constants.hbar*x, quantum.HilbertSpace(), quantum.ComplexSpace(2), quantum.ComplexSpace(n + 1), quantum.L2(sp.Interval(0, 1)), quantum.FockSpace(), quantum.ComplexSpace(2)*quantum.FockSpace(), quantum.ComplexSpace(2)**3,
    quantum.ComplexSpace(2) + quantum.FockSpace(), quantum.Dagger(nc), quantum.Dagger(x), quantum.Dagger(nc*nd), quantum.Dagger(quantum.Operator("O")), quantum.Operator("O"), quantum.HermitianOperator("H_1"), quantum.Commutator(nc, nd),
    quantum.AntiCommutator(nc, nd), quantum.TensorProduct(nc, nd), state.Ket("psi"), state.Bra("psi"), state.Bra("a")*state.Ket("b"), state.Ket("a")*state.Bra("b"), qubit.Qubit("01"), gate.HadamardGate(0), gate.CNOT(0, 1), spin.JzKet(1, 1),
    quantum.Dagger(sp.adjoint(nc) + 1), sp.adjoint(nc)*2,
]
VECTORS_3D = [
    C.i, C.k, -C.j, C.x, C.x*C.i, 2*C.i, C.i + C.j, C.i - C.j, x*C.i - C.j + (y + 1)*C.k, C.i + D.i, 2*C.j - D.k + C.i, vec.Vector.zero, C.x**2*C.y, D.r, D.theta*D.j, C.i*C.x + 3*C.k, -C.i - C.j, -C.i + 2*D.j,
    vec.Cross(C.i, C.j), vec.Cross(C.i + C.j, C.x*C.k), vec.Dot(C.i, C.x*C.j), vec.Dot(C.i + C.k, C.j), vec.Curl(C.x*C.i), vec.Curl(C.i + C.j), vec.Divergence(C.x*C.i), vec.Gradient(C.x), vec.Gradient(C.x + C.y), vec.Laplacian(C.x*C.y),
    vec.Laplacian(C.x), 2*vec.Curl(C.i), x*vec.Dot(C.i, C.j), vec.Cross(C.i, vec.Curl(C.j)), C.i.outer(C.j) + 2*C.k.outer(C.k), 2*C.i.outer(C.j), C, C.origin, vec.Gradient(C.x) + vec.Gradient(C.y), vec.Vector.zero.outer(C.i),
]
PYTHON = [0, 5, -12, True, False, None, 1.5, "text", "", [], [x, 1], [x, [y, None]], (), (x,), (x, 1, (y, 2)), {}, {x: 1}, [True], (None,), ("a",), ["a"], (1.5,)]


def families():
    yield from SUMS + PRODUCTS + POWERS + NUMBERS + CALCULUS + SETS + LOGIC + MATRICES + OTHER + QUANTUM + VECTORS_3D
    for fs, args in ((ONE, [(x,), (n + 1,)]), (TWO, [(x, y), (n, x + 1)]), (THREE, [(x, y, z), (n, m, x)])):
        for h in fs:
            for a in args:
                try:
                    yield h(*a)
                except (TypeError, ValueError):
                    pass


SETTINGS = [
    {"order": "old"}, {"order": "none"}, {"order": "lex"}, {"order": "rev-lex"}, {"order": "grlex"}, {"fold_short_frac": True}, {"fold_short_frac": False}, {"fold_frac_powers": True}, {"ln_notation": True}, {"root_notation": False},
    {"mul_symbol": "times"}, {"mul_symbol": "dot"}, {"mul_symbol": "ldot"}, {"mul_symbol": "&#x2A;"}, {"mul_symbol": 1}, {"mat_symbol_style": "bold"}, {"mat_delim": ""}, {"mat_delim": "("}, {"mul_symbol_mathml_numbers": "*"},
    {"disable_split_super_sub": True}, {"root_notation": False, "fold_frac_powers": True}, {"fold_func_brackets": True}, {"symbol_names": {x: "xx"}}, {"inv_trig_style": "full"}, {"long_frac_ratio": 2}, {"encoding": "ascii"},
    {"fold_short_frac": True, "mul_symbol": "times", "order": "none"},
]


def random_expression(r, depth):
    if depth == 0 or r.random() < 0.12:
        return r.choice([x, y, z, n, p, Symbol(r.choice(NAMES)), S(r.randint(-4, 9)), Rational(r.randint(-9, 9), r.randint(1, 7)), pi, sp.I, Float(r.choice(["0.5", "-1.25", "3e-20"]))])
    e = lambda: random_expression(r, depth - 1)  # noqa: E731
    evaluate = r.random() < 0.6
    kind = r.randint(0, 11)
    if kind < 3:
        return sp.Add(*(e() for _ in range(r.randint(2, 4))), evaluate=evaluate)
    if kind < 6:
        return sp.Mul(*(e() for _ in range(r.randint(2, 3))), evaluate=evaluate)
    if kind < 8:
        return sp.Pow(e(), r.choice([S(2), S(-1), Rational(1, 2), Rational(-1, 3), Rational(-2, 3), n, -x, e()]), evaluate=evaluate)
    if kind == 8:
        return r.choice(ONE[:28])(e(), evaluate=False)
    if kind == 9:
        return r.choice([sp.Integral(e(), (x, 0, 1)), sp.Derivative(f(x)*e(), x), sp.Sum(e(), (n, 0, 3)), sp.Limit(e(), x, 0)])
    if kind == 10:
        return f(e(), e())
    return sp.Max(e(), x, evaluate=False) if evaluate else sp.Abs(e(), evaluate=False)


def random_expressions(count, seed):
    r = random.Random(seed)
    while count:
        try:
            e = random_expression(r, r.randint(1, 4))
        except (TypeError, ValueError, AttributeError):  # (sec(pi).is_real raises the last)
            continue
        count -= 1
        yield e, r.choice(SETTINGS) if r.random() < 0.5 else {}


def random_steps(r):
    """Calls that put nodes into each other and change them."""
    steps = [(0, "createElement", ["a"]), (0, "createElement", ["b:c"]), (0, "createTextNode", ["x<&\""]), (1, "createTextNode", ["y<&\">\n"]), (1, "createElement", ["d"])]
    for _ in range(r.randint(4, 16)):
        at = r.randrange(2, 2 + len(steps))
        node = lambda: r.randrange(2, 2 + len(steps))  # noqa: E731
        steps.append(r.choice([
            lambda: (at, "appendChild", [node()]), lambda: (at, "appendChild", [node()]), lambda: (at, "appendChild", [node()]), lambda: (r.randint(0, 1), "createTextNode", [r.choice(["", "t", "\u03b1&"])]),
            lambda: (at, "insertBefore", [node(), r.choice([node(), None])]), lambda: (at, "removeChild", [node()]), lambda: (at, "replaceChild", [node(), node()]), lambda: (at, "setAttribute", [r.choice("kl"), "v<\">\t&\n"]),
            lambda: (at, "getAttribute", [r.choice("kl")]), lambda: (at, "hasAttribute", ["k"]), lambda: (at, "removeAttribute", ["k"]), lambda: (at, "cloneNode", [r.random() < 0.5]), lambda: (at, "normalize", []), lambda: (at, "hasChildNodes", []),
            lambda: (at, "toprettyxml", ["  ", "\n"]), lambda: (at, "toprettyxml", []), lambda: (at, "nodeName", []), lambda: (at, "nodeValue", []), lambda: (at, "firstChild", []), lambda: (at, "lastChild", []), lambda: (at, "nextSibling", []),
            lambda: (at, "previousSibling", []), lambda: (at, "parentNode", []), lambda: (at, "ownerDocument", []), lambda: (r.randint(0, 1), "appendChild", [node()]), lambda: (at, "appendData", ["z"]), lambda: (at, "insertData", [r.randint(0, 3), "in"]),
            lambda: (at, "deleteData", [r.randint(0, 3), r.randint(0, 3)]), lambda: (at, "replaceData", [r.randint(0, 3), r.randint(0, 3), "re"]), lambda: (at, "substringData", [r.randint(0, 3), r.randint(0, 9)]), lambda: (at, "tagName", []), lambda: (at, "data", []),
        ])())
    return steps


def methods():
    for presentation in (False, True):
        for e in [x, S(3), Rational(1, 2), x + y, x*y, x**2, sp.sin(x), f(x), M, Eq(x, y), S.EmptySet, sp.Integral(x, x), 1, True, None, Float(1.5)]:
            method(presentation, "mathml_tag", e)
            method(presentation, "_print", e)
        method(presentation, "mathml_tag", x*y, mul_symbol="dot")
        for o in ["text", 1.5, {x: y}, x**2, [x], (x, 1)]:
            method(presentation, "_print", o)
            method(presentation, "emptyPrinter", o)
        for name in NAMES:
            method(presentation, "_split_super_sub", name)
            method(presentation, "_split_super_sub", name, disable_split_super_sub=True)
        for e in [x + y, x - y + 1, x**2 + x*y + 3]:
            for order in (None, "lex", "rev-lex", "none", "old"):
                method(presentation, "_as_ordered_terms", e, order)
                method(presentation, "_print_Add", e, order)
        method(presentation, "_as_ordered_terms", x + y, order="none")
        for name, e in [("Symbol", x), ("Mul", 2*x), ("Mul", -x/y), ("Pow", sp.sqrt(x)), ("Integer", S(3)), ("Rational", Rational(1, 2)), ("Relational", x < y), ("Function", f(x)), ("int", 4), ("list", [x]), ("tuple", (x, y)), ("Union", SETS[14])]:
            method(presentation, "_print_" + name, e)
    for name in ["_l_paren", "_r_paren", "_l_brace", "_r_brace", "_comma", "_bar", "_semicolon"]:
        method(True, name)
    for args in [(), (x,), (x, 1, y + 1)]:
        method(True, "_paren_comma_separated", *args)
        method(True, "_paren_bar_separated", *args)
    for e in [x, x + y, x*y, x**2, S(-1), Rational(1, 2)]:
        for level in (0, 40, 50, 1000):
            for strict in (False, True):
                method(True, "parenthesize", e, level, strict)
    for e in [Rational(1, 2), Rational(-3, 4)]:
        for folded in (None, True):
            method(True, "_get_printed_Rational", e, folded)
    method(True, "_print_Symbol", Symbol("x_1"), "bold")
    method(True, "_print_operator_after", "!", x + 1)
    method(True, "_print_re_im", "R", x)
    method(True, "_print_number_function", sp.fibonacci(n, x), "Q")


def main():
    if len(sys.argv) > 1:
        import pathlib
        count, seed, where = sys.argv[1:]
        exprenc.DIFF = pathlib.Path(where)
        for e, st in random_expressions(int(count), int(seed)):
            both(e, **st)
        r = random.Random(int(seed))
        for _ in range(int(count)):
            dom(random_steps(r))
    else:
        r = random.Random(20261224)
        every = list(families())
        for i, e in enumerate(every):
            both(e)
            if i % 9 == 0:
                tree(e)
            if i % 11 == 0:
                pretty(e)
        for o in [x + 1, M, 3, True, "x**2 + y_1", x*y, S.EmptySet, 1.5]:
            printed(o)
            printed(o, order="rev-lex", mul_symbol="dot")
        printed(x, nope=1)
        for name in NAMES:
            both(Symbol(name))
            both(MatrixSymbol(name, 2, 2), mat_symbol_style="bold")
        for o in PYTHON:
            both(o)
        for st in [*SETTINGS, {"nope": 1}]:
            changed = [e for e in every if differs(e, st)]
            for e in r.sample(changed, min(len(changed), 7)) + r.sample(every, 1):
                both(e, **st)
        for e, st in random_expressions(90, 5):
            both(e, **st)
        for _ in range(260):
            dom(random_steps(r))
        methods()
    write("mathml", VECTORS, "sympy.printing.mathml: both printers, and xml.dom.minidom")
    for op, exc in LEFT_OUT:
        print("left out:", op, repr(exc)[:150])


def differs(e, st):
    """Whether these settings change what is printed."""
    return each(lambda cls: cls(st).doprint(e)) != each(lambda cls: cls().doprint(e))


if __name__ == "__main__":
    main()
