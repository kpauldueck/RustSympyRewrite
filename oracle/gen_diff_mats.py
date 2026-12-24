"""Differential vectors for the derivatives of matrix expressions, the array expressions they go through, and the rarer classes and functions of `sympy.matrices` and `sympy.ntheory`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_mats.py

Writes oracle/diff/core_mats.json, replayed by
crates/rsympy-core/tests/diff_mats.rs. The vectors are like those of
`gen_diff_matrices.py` (which has the harness), with the names of `NAMES`
besides; op `str` is the `str` of the value, for answers with a Dummy.

`MATS_COUNT` and `MATS_SEED` make a larger or a different corpus.
"""

import json
import os
import random
import re
import signal
import subprocess
import sys

import sympy as sp

import gen_diff_matrices as harness
from exprenc import write

COUNT = int(os.environ.get("MATS_COUNT", "2400"))
R = random.Random(int(os.environ.get("MATS_SEED", "20261223")))
harness.R = random.Random(R.random())

# the names of the vectors that are not in `from sympy import *`, by path (a
# vector's `imports` has those it uses)
ARRAYS = "sympy.tensor.array.expressions."
NAMES = [(path.rsplit(".", 1)[1], path) for path in [
    *(f"{ARRAYS}array_expressions.{n}" for n in (
        "ArraySymbol", "ArrayElement", "ZeroArray", "OneArray", "ArrayTensorProduct", "ArrayAdd", "PermuteDims",
        "ArrayDiagonal", "ArrayElementwiseApplyFunc", "ArrayContraction", "Reshape", "_array_tensor_product",
        "_array_contraction", "_array_diagonal", "_permute_dims", "_array_add", "get_rank", "get_shape",
        "nest_permutation")),
    f"{ARRAYS}from_matrix_to_array.convert_matrix_to_array",
    *(f"{ARRAYS}from_array_to_matrix.{n}" for n in (
        "convert_array_to_matrix", "_remove_trivial_dims", "_array2matrix", "_array_diag2contr_diagmatrix",
        "identify_hadamard_products", "identify_removable_identity_matrices", "remove_identity_matrices",
        "_array_contraction_to_diagonal_multiple_identity", "_combine_removed")),
    f"{ARRAYS}arrayexpr_derivatives.array_derive",
    f"{ARRAYS}from_array_to_indexed.convert_array_to_indexed",
    f"{ARRAYS}from_indexed_to_array.convert_indexed_to_array",
    "sympy.tensor.array.array_derivatives.ArrayDerivative",
    "sympy.combinatorics.permutations.Permutation",
    "sympy.ntheory.elliptic_curve.EllipticCurve",
    *(f"sympy.ntheory.primetest.{n}" for n in (
        "is_fermat_pseudoprime", "is_euler_jacobi_pseudoprime", "_lucas_extrastrong_params",
        "_lucas_lehmer_primality_test", "is_gaussian_prime")),
    "sympy.ntheory.residue_ntheory.sqrt_mod_iter",
    "sympy.matrices.dense.randMatrix",
    "sympy.matrices.matrixbase.DeferredVector",
    "sympy.matrices.expressions.companion.CompanionMatrix",
    "sympy.matrices.expressions.fourier.DFT",
    "sympy.matrices.expressions.fourier.IDFT",
    "sympy.matrices.expressions.permutation.MatrixPermute",
    "sympy.matrices.expressions.factorizations.lu",
    "sympy.matrices.expressions.factorizations.qr",
    "sympy.matrices.expressions.factorizations.eig",
    "sympy.matrices.expressions.factorizations.svd",
]]
PRELUDE = [
    ("K", "MatrixSymbol('K', n, n)"), ("u", "MatrixSymbol('u', n, 1)"), ("w", "MatrixSymbol('w', n, 1)"),
    ("s", "Symbol('s')"), ("f", "Function('f')"), ("k", "Symbol('k', integer=True)"), ("l", "Symbol('l', integer=True)"),
]

CASES = []


def case(code, op="eval", **names):
    CASES.append([op, code, PRELUDE_NAMES + [[k, t] for k, t in names.items()]])


PRELUDE_NAMES = [list(p) for p in PRELUDE]

# ---------------------------------------------------------------------------
# matrix expressions, by shape

SCALARS = ["s", "2", "-1", "s**2", "Rational(1, 2)", "f(s)", "3", "sin(s)"]


def square(depth, atoms=("G", "H", "K")):
    k = R.random() if depth else 0
    sub = lambda: square(depth - 1, atoms)  # noqa: E731
    if k < 0.35:
        return R.choice([*atoms, *atoms, "Identity(n)"])
    if k < 0.5:
        return f"({sub()})*({sub()})"
    if k < 0.62:
        return f"({sub()} + {sub()})"
    if k < 0.72:
        return f"({sub()}).T"
    if k < 0.77:
        return f"{R.choice(SCALARS)}*({sub()})"
    if k < 0.81:
        return f"({row(depth - 1, atoms)})[0, 0]*({sub()})" if R.random() < 0.2 else f"({column(depth - 1, atoms)})*({row(depth - 1, atoms)})"
    if k < 0.85:
        return f"({sub()}).I"
    if k < 0.89:
        return f"({sub()})**{R.choice([2, 2, 3])}"
    if k < 0.93:
        return f"hadamard_product({sub()}, {sub()})"
    if k < 0.95:
        return f"HadamardPower({R.choice(atoms)}, {R.choice(['2', '3', 's', 'Rational(1, 2)', '-1'])})"
    if k < 0.97:
        return f"({sub()}).applyfunc({R.choice(['sin', 'exp', 'log', 'Lambda(s, s**2 + 1)'])})"
    return f"Trace({sub()})*({sub()})"


def column(depth, atoms=("G", "H", "K")):
    k = R.random() if depth else 0
    if k < 0.45:
        return R.choice(["u", "w", "u"])
    if k < 0.8:
        return f"({square(depth - 1, atoms)})*({column(depth - 1, atoms)})"
    if k < 0.9:
        return f"({column(depth - 1, atoms)} + {column(depth - 1, atoms)})"
    if k < 0.95:
        return f"({column(depth - 1, atoms)}).applyfunc({R.choice(['sin', 'exp', 'cos'])})"
    return f"{R.choice(SCALARS)}*({column(depth - 1, atoms)})"


def row(depth, atoms=("G", "H", "K")):
    return f"({column(depth, atoms)}).T"


def one(depth):
    k = R.random()
    form = f"({row(depth - 1)})*({column(depth - 1)})"
    if k < 0.6:
        return form
    if k < 0.75:
        return f"({form})**{R.choice(['2', 'Rational(1, 2)', '-1', 's'])}"
    if k < 0.9:
        return f"({form}).applyfunc({R.choice(['sin', 'exp', 'log'])})"
    return f"({form})*({form})"


def matrix(depth):
    return R.choice([square, square, column, row, one, one])(depth)


def scalar(depth):
    return R.choice(["Trace({})", "Trace({})", "2*Trace({})", "Trace({})**2", "Trace({}) + s", "Determinant({})"]).format(square(depth))


# ---------------------------------------------------------------------------
# array expressions with axes of length n

def with_rank(want):
    """Some matrices with `want` axes, a few of length one."""
    parts = []
    while want:
        if want >= 2 and R.random() < 0.97:
            parts.append(R.choice(["G", "H", "K", "G", "Identity(n)", "u", "w", "u.T", "Identity(1)"]))
            want -= 2
        else:
            parts.append(R.choice(["ArraySymbol('t', (n,))", "ZeroArray(n)", "OneArray(n)", "OneArray(1)"]))
            want -= 1
    if R.random() < 0.15:
        parts.insert(R.randrange(len(parts) + 1), "s")
    return parts


def lengths(parts):
    out = []
    for p in parts:
        out += {"u": ["n", "1"], "w": ["n", "1"], "u.T": ["1", "n"], "Identity(1)": ["1", "1"], "s": [], "OneArray(1)": ["1"],
                "ArraySymbol('t', (n,))": ["n"], "ZeroArray(n)": ["n"], "OneArray(n)": ["n"]}.get(p, ["n", "n"])
    return out


def groups(sizes, pairs=True):
    """Disjoint groups of axes of one length."""
    free = list(range(len(sizes)))
    R.shuffle(free)
    out = []
    for _ in range(R.randint(1, max(1, len(sizes) // 2))):
        if not free:
            break
        first = free.pop()
        same = [i for i in free if sizes[i] == sizes[first]]
        n = R.choice([1, 1, 1, 2, 3]) if pairs else R.choice([1, 1, 2])
        group = [first] + same[:n]
        for i in group[1:]:
            free.remove(i)
        if len(group) > 1:
            out.append(tuple(group))
    return out


def array(depth=2):
    parts = with_rank(R.choice([2, 3, 4, 4, 4, 5, 6, 6]))
    sizes = lengths(parts)
    raw = R.random() < 0.4
    name = (lambda a, b: a if raw else b)
    code = f"{name('ArrayTensorProduct', '_array_tensor_product')}({', '.join(parts)})" if len(parts) > 1 else parts[0]
    for _ in range(R.randint(0, depth)):
        k = R.random()
        if k < 0.45:
            g = groups(sizes)
            if g:
                code = f"{name('ArrayContraction', '_array_contraction')}({code}, {', '.join(map(str, g))})"
                gone = {i for t in g for i in t}
                sizes = [x for i, x in enumerate(sizes) if i not in gone]
        elif k < 0.7:
            g = [tuple(sorted(t)) for t in groups(sizes, pairs=False)]
            if g:
                code = f"{name('ArrayDiagonal', '_array_diagonal')}({code}, {', '.join(map(str, g))})"
                gone = {i for t in g for i in t}
                sizes = [x for i, x in enumerate(sizes) if i not in gone] + [sizes[t[0]] for t in g]
        elif len(sizes) > 1:
            p = R.sample(range(len(sizes)), len(sizes))
            code = f"{name('PermuteDims', '_permute_dims')}({code}, {p})"
            sizes = [sizes[i] for i in p]
        if not sizes:
            break
    return code, sizes


def array_case():
    code, sizes = array(3)
    k = R.random()
    if k < 0.15:
        return case(code)
    if k < 0.4:
        return case(f"convert_array_to_matrix({code})")
    if k < 0.5:
        return case(f"_remove_trivial_dims({code})")
    if k < 0.6:
        return case(f"{code}.doit()")
    if k < 0.65:
        return case(f"[get_rank({code}), get_shape({code})]")
    if k < 0.72:
        return case(f"nest_permutation({code})")
    if k < 0.8:
        return case(f"_array2matrix({code})")
    if k < 0.88:
        indices = "[" + ", ".join(["i", "j", "k", "l", "m", "n", "p", "r"][:len(sizes)]) + "]"
        return case(f"convert_array_to_indexed({code}, {indices})", "str")
    if k < 0.94:
        return case(f"array_derive({code}, {R.choice(['G', 'H', 'u'])})")
    f = R.choice(["_array_diag2contr_diagmatrix", "identify_hadamard_products", "identify_removable_identity_matrices",
                  "remove_identity_matrices", "_array_contraction_to_diagonal_multiple_identity"])
    return case(f"{f}({code})")


def indexed_case():
    """A sum over elements, as an array."""
    names = ["i", "j", "k", "l"]
    factors = []
    for _ in range(R.randint(1, 4)):
        kind = R.random()
        if kind < 0.8:
            factors.append(f"{R.choice('GHK')}[{R.choice(names)}, {R.choice(names)}]")
        elif kind < 0.9:
            factors.append(f"KroneckerDelta({R.choice(names)}, {R.choice(names)})")
        else:
            factors.append(R.choice(["s", "2", "u[i, 0]", f"sin(G[{R.choice(names)}, {R.choice(names)}])"]))
    body = "*".join(factors)
    if R.random() < 0.25:
        body = f"{body} + {R.choice('GHK')}[{R.choice(names)}, {R.choice(names)}]"
    used = [x for x in names if any(f"[{x}," in p or f", {x}]" in p or f"({x}," in p or f", {x})" in p for p in [body])]
    summed = R.sample(used, R.randint(0, len(used)))
    if summed:
        body = f"Sum({body}, {', '.join(f'({x}, 0, n - 1)' for x in summed)})"
    left = [x for x in used if x not in summed]
    k = R.random()
    if k < 0.5:
        return case(f"convert_indexed_to_array({body})", "str")
    if k < 0.7:
        return case(f"convert_indexed_to_array({body}, [{', '.join(left)}])", "str")
    if k < 0.9:
        return case(f"MatrixExpr.from_index_summation({body})", "str")
    args = ", ".join(left[:2])
    return case(f"MatrixExpr.from_index_summation({body}, {args or 'i'})", "str")


def derivative_case():
    k = R.random()
    if k < 0.5:
        e, x = matrix(R.choice([1, 2, 2, 3])), R.choice(["G", "G", "H", "u", "u", "w"])
    elif k < 0.62:
        e, x = scalar(R.choice([1, 2, 2])), R.choice(["G", "G", "H", "u"])
    elif k < 0.75:
        e, x = matrix(R.choice([1, 2, 2, 3])), R.choice(["s", "s", "G[i, j]", "n", "f(s)"])
    elif k < 0.85:
        return case(f"convert_matrix_to_array({matrix(R.choice([1, 2, 3]))})", "str")
    else:
        return case(f"convert_array_to_matrix(convert_matrix_to_array({matrix(R.choice([1, 2, 3]))}))", "str")
    if R.random() < 0.05:
        return case(f"({e}).diff({x}, evaluate=False)", "str")
    if R.random() < 0.08:
        return case(f"({e}).diff({x}, {R.choice(['2', 'G', 's', 'u'])})", "str")
    return case(f"({e}).diff({x})", "str")


# ---------------------------------------------------------------------------
# rarer classes and functions

PERMUTATIONS = ["Permutation([1, 2, 0])", "Permutation([0, 1, 2])", "Permutation([2, 1, 0])", "Permutation(0, 1)(2)", "Permutation([1, 0, 3, 2])"]
POLYS = ["Poly(x**3 + 2*x**2 + 3*x + 4, x)", "Poly(x - y, x)", "Poly(2*x + 1, x)", "Poly(x**2 + y*x + 1, x)", "Poly(1, x)", "Poly(x*y + 1, x, y)"]

RARE = [
    ("DeferredVector('X')", "DeferredVector('X')[3]", "DeferredVector('X')[-1]", "repr(DeferredVector('X'))", "str(DeferredVector('X'))", "DeferredVector('X') == DeferredVector('X')", "DeferredVector('X') == Symbol('X')", "Matrix(DeferredVector('X'))",
     "[DeferredVector('X')[0]]", "DeferredVector('X') + 1", "sorted([DeferredVector('b'), x, DeferredVector('a')], key=default_sort_key)"),
    ("CompanionMatrix({p})", "CompanionMatrix({p}).shape", "CompanionMatrix({p}).as_explicit()", "CompanionMatrix({p})[1, 0]", "CompanionMatrix({p})[i, j]",
     "Matrix.companion({p})", "SparseMatrix.companion({p})", "CompanionMatrix({p}).T", "CompanionMatrix({p})*CompanionMatrix({p})"),
    ("PermutationMatrix({q})", "PermutationMatrix({q}).shape", "PermutationMatrix({q}).as_explicit()", "PermutationMatrix({q})[0, 1]", "PermutationMatrix({q})[i, j]",
     "PermutationMatrix({q}).T", "PermutationMatrix({q}).I", "PermutationMatrix({q})**2", "PermutationMatrix({q})**-1", "PermutationMatrix({q}).det()",
     "Determinant(PermutationMatrix({q})).doit()", "PermutationMatrix({q}).rewrite(BlockDiagMatrix)", "PermutationMatrix({q}).is_Identity", "PermutationMatrix({q}).doit()",
     "PermutationMatrix({q})*A", "(PermutationMatrix({q})*PermutationMatrix({q})).doit()", "MatrixPermute(A, {q})", "MatrixPermute(A, {q}, 1)", "MatrixPermute(A, {q}).doit()",
     "MatrixPermute(A, {q})[0, 1]", "MatrixPermute(A, {q}, 1)[i, j]", "MatrixPermute(A, {q}).rewrite(MatMul)", "MatrixPermute(A, {q}, 1).rewrite(MatMul)",
     "MatrixPermute(Matrix([[1, 2, 3], [4, 5, 6], [7, 8, x]]), {q}).doit()", "A.permute({q})", "A.permute({q}, 1)", "MatrixPermute(MatrixPermute(A, {q}), {q}).doit()", "MatrixPermute(A, {q}, 2)"),
    ("DFT({d})", "IDFT({d})", "DFT({d}).shape", "DFT({d}).as_explicit()", "IDFT({d}).as_explicit()", "DFT({d})[1, 1]", "DFT({d})[i, j]", "DFT({d}).I", "IDFT({d}).I", "DFT({d})*IDFT({d})",
     "ask(Q.unitary(DFT({d})))", "ask(Q.invertible(DFT({d})))"),
    ("lu({m})", "qr({m})", "eig({m})", "svd({m})", "lu({m})[0].shape", "qr({m})[1].shape", "ask(Q.lower_triangular(lu({m})[0]))", "ask(Q.orthogonal(qr({m})[0]))",
     "ask(Q.diagonal(svd({m})[1]))", "ask(Q.upper_triangular(qr({m})[1]))"),
    ("randMatrix(3, seed=3)", "randMatrix(2, 3, seed=5)", "randMatrix(3, 3, 1, 2, seed=8)", "randMatrix(4, 4, seed=4, percent=50)", "randMatrix(3, symmetric=True, seed=4)",
     "randMatrix(3, 4, symmetric=True, seed=1)", "randMatrix(6, 6, seed=9, percent=20)", "randMatrix(4, symmetric=True, seed=4, percent=70)", "randMatrix(9, 9, -5, 5, seed=2, percent=10)",
     "randMatrix(2, 2, 5, 1, seed=1)"),
    ("{M}.is_positive_definite", "{M}.is_positive_semidefinite", "{M}.is_negative_definite", "{M}.is_negative_semidefinite", "{M}.is_strongly_diagonally_dominant",
     "{M}.bidiagonalize()", "{M}.bidiagonalize(upper=False)", "{M}.bidiagonal_decomposition()", "{M}.bidiagonal_decomposition(upper=False)", "{M}.upper_hessenberg_decomposition()"),
    ("{M}.rref(iszerofunc=lambda e: e == 0)", "{M}.rank(iszerofunc=lambda e: e == 0)", "{M}.det(iszerofunc=lambda e: e == 0)", "{M}.nullspace(simplify=lambda e: e.expand())",
     "{M}.rref(simplify=lambda e: e.expand())", "{M}.LUdecomposition(iszerofunc=lambda e: e.is_zero)", "{M}.LUdecomposition_Simple(rankcheck=True)", "{M}.echelon_form(iszerofunc=lambda e: e == 0)",
     "{M}.inv(iszerofunc=lambda e: e == 0)", "{M}.columnspace(simplify=True)", "{M}.applyfunc(lambda e: e + 1)", "{M}.is_symmetric(simplify=lambda e: e)", "{M}.connected_components()",
     "{M}.strongly_connected_components()", "{M}.connected_components_decomposition()", "{M}.strongly_connected_components_decomposition()", "{M}.strongly_connected_components_decomposition(lower=False)",
     "{M}.replace(lambda e: e.is_Integer, lambda e: e + 1)", "{M}.subs(1, x)", "{M}.normalized()", "Abs({M})", "{M}.args", "{M}.is_real", "{M}.I", "{M}.pinv_solve(ones({M}.rows, 1))"),
    ("refine({m}.T, {a})", "refine({m}.I, {a})", "refine(Determinant({m}), {a})", "refine(re({m}[0, 1]), {a})", "refine({m}[0, 1], {a})", "refine({m}[1, 0], {a})", "refine({m}[i, j], {a})",
     "refine({m}*{m}.T, {a})", "refine({m}*{m}.I, {a})", "refine({m}.T*{m}, {a})", "({m}*{m}.T).sort_key()", "({m}.I + {m}).sort_key('grlex')"),
    ("BlockMatrix([[A, B], [B, A]]).T", "BlockMatrix([[A, B], [B, A]]).I", "block_collapse(BlockMatrix([[A, B], [B, A]])*BlockMatrix([[A, B], [B, A]]))", "BlockMatrix([[A, B], [B, A]])._blockmul(BlockMatrix([[A], [B]]))",
     "BlockMatrix([[A, B], [B, A]])._blockadd(BlockMatrix([[A, B], [B, A]]))", "BlockMatrix([[A, B], [B, A]]).diff(x)", "BlockMatrix([[x*A, B]]).diff(x)", "BlockDiagMatrix(A, B)._blockmul(BlockDiagMatrix(B, A))",
     "BlockMatrix([[A, B], [B, A]])._blockmul(A)", "BlockDiagMatrix(A, B).get_diag_blocks()", "FunctionMatrix(3, 3, Lambda((i, j), i*j)).trace()", "Trace(FunctionMatrix(3, 3, Lambda((i, j), i + j))).doit()",
     "FunctionMatrix(3, 3, lambda i, j: i - j)", "Trace(G).rewrite(Sum)", "Trace(A).as_explicit()", "KroneckerProduct(E2, E2 + E2).expand(kroneckerproduct=True)", "KroneckerProduct(E2 + D*C, E2).expand(kroneckerproduct=True)",
     "MatAdd.identity", "MatMul.identity", "DiagonalOf(A).shape", "DiagonalOf(MatrixSymbol('Q', n, m)).shape", "DiagonalMatrix(MatrixSymbol('Q', n, m)).shape"),
]
FILL = {
    "p": POLYS, "q": PERMUTATIONS, "d": ["2", "3", "n", "4", "1"], "m": ["A", "G", "A", "C"],
    "a": ["Q.symmetric(A)", "Q.orthogonal(A)", "Q.unitary(A)", "Q.singular(A)", "Q.invertible(A)", "Q.unit_triangular(A)", "Q.symmetric(G)", "Q.orthogonal(G)"],
}


def number_theory():
    for _ in range(12):
        a, b = R.choice([(0, 1), (-1, 9), (-2, 1), (-43, 166), (4, 4), (0, 4), (-1, 0), (R.randint(-9, 9), R.randint(-9, 9))])
        c = R.choice([f"EllipticCurve({a}, {b})"] * 3 + [f"EllipticCurve({a}, {b}, {R.randint(-2, 2)}, {R.randint(-2, 2)}, {R.randint(-2, 2)})"])
        for t in ("discriminant", "j_invariant", "is_singular", "characteristic", "order", "rank", "points()", "minimal().discriminant", "minimal().x"):
            case(f"{c}.{t}")
        case(f"len({c}.torsion_points())")
        case(f"{c}.torsion_points()[-1].order()")
        case(f"(0, 1) in {c}")
        m = R.choice([2, 3, 5, 7, 11, 13, 15, 23])
        c = f"EllipticCurve({a}, {b}, {R.choice([0, 0, 1, 2])}, 0, {R.choice([0, 0, 1])}, modulus={m})"
        for t in ("discriminant", "j_invariant", "points()", "order", "rank", "points_x(1)", "minimal().points()", "torsion_points()"):
            case(f"{c}.{t}")
        case(f"({R.randrange(m)}, {R.randrange(m)}) in {c}")
        case(f"{c}(*sorted({c}.points())[0]).order()")
    for k in ("p + p", "p + q", "2*p + q", "-p + q", "p - q", "3*p - 2*q", "p*0", "p*-3", "4*q"):
        k = re.sub(r"\b[pq]\b", lambda m: {"p": "EllipticCurve(-1, 9)(0, 3)", "q": "EllipticCurve(-1, 9)(-1, 3)"}[m[0]], k)
        for x in "xy":
            case(f"QQ.to_sympy(({k}).{x})")
        case(f"({k}).order()")
    case("EllipticCurve(-1, 9)(0, 4)")
    for _ in range(40):
        n, a = R.randint(-3, 700), R.choice([0, 1, 2, 3, 5, 7, 10, -2])
        case(f"is_fermat_pseudoprime({n}, {a})")
        case(f"is_euler_jacobi_pseudoprime({n}, {a})")
        case(f"_lucas_extrastrong_params({2*R.randint(1, 3000) + 1})")
        case(f"is_gaussian_prime({R.randint(-9, 9)} + {R.randint(-9, 9)}*I)")
        case(f"list(sqrt_mod_iter({R.randint(-20, 90)}, {R.randint(2, 300)}, {R.choice(['Integer', 'int', 'ZZ'])}))")
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 89, 107):
        case(f"_lucas_lehmer_primality_test({p})")


def fill(template):
    code = template
    for k, v in FILL.items():
        code = code.replace("{" + k + "}", R.choice(v))
    if "{M}" in code:
        code = code.replace("{M}", harness.explicit(R.choice([1, 2, 2, 3]), pool=R.choice([harness.INTS, harness.RATS, harness.INTS, ["1", "0", "x", "2", "y"]]) if "bidiag" not in code else harness.INTS))
    return code


def cases():
    for templates in RARE:
        for t in templates:
            for _ in range(1 if "{" not in t else 4):
                case(fill(t))
    number_theory()
    for _ in range(COUNT * 45 // 100):
        derivative_case()
    for _ in range(COUNT * 40 // 100):
        array_case()
    for _ in range(COUNT * 15 // 100):
        indexed_case()


# ---------------------------------------------------------------------------

def child():
    signal.signal(signal.SIGVTALRM, harness.timeout)
    harness.run("eval", "1", [])  # makes the names
    for name, path in NAMES:
        module, attribute = path.rsplit(".", 1)
        harness.BASE[name] = getattr(__import__(module, fromlist=[attribute]), attribute)
    json.dump([harness.run(*c) for c in json.load(sys.stdin)], sys.stdout)


def main():
    cases()
    unique = {json.dumps(c): c for c in CASES}
    feed = json.dumps(list(unique.values()))
    procs = [subprocess.Popen([sys.executable, __file__, "--child"], env=dict(os.environ, PYTHONHASHSEED=seed),
                              text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) for seed in harness.SEEDS]
    for proc in procs:  # (each child reads everything before it writes)
        proc.stdin.write(feed)
        proc.stdin.close()
    answers = [json.loads(proc.stdout.read()) for proc in procs]
    for proc in procs:
        assert proc.wait() == 0
    kept = [vs[0] for vs in zip(*answers) if vs[0] is not None and all(v == vs[0] for v in vs)]
    for v in kept:
        v["params"]["names"] = v["params"]["names"][len(PRELUDE):]
        used = set(re.findall(r"\w+", v["args"][0]["str"]))
        v["params"]["imports"] = [path for name, path in NAMES if name in used]
    print(f"{len(unique)} cases, {len(kept)} with one answer")
    write("mats", kept, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    if "--child" in sys.argv:
        child()
    elif os.environ.get("PYTHONHASHSEED") == "0":
        main()
    else:
        sys.exit(subprocess.call([sys.executable, __file__], env=dict(os.environ, PYTHONHASHSEED="0")))
