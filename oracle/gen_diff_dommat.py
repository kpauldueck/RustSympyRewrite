"""Differential vectors for `sympy.polys.matrices` (DomainMatrix, DDM, SDM, normal forms, lll, linsolve) and for what `sympy.matrices` computes with polynomials (eigenvalues, Jordan forms, exp, log, det, inv, decompositions).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_dommat.py

Writes oracle/diff/core_dommat.json, replayed by
crates/rsympy-core/tests/diff_dommat.rs. Every vector is Python source, read
by `parse_expr` with the names of `PRELUDE`, the ones of `HIDDEN` (which
`from sympy import *` does not bring in) and the vector's own ones
(`params["names"]`, a list of `[name, source]`). The one op is `eval`: the
value, with the class of each matrix in it.

The sources are templates filled with matrices over several domains, at
random with a fixed seed. Every case is run under the hash seeds of `SEEDS`,
and only the ones with one answer are kept. `DOMMAT_COUNT` and `DOMMAT_SEED`
make a larger or a different corpus.
"""

import importlib
import json
import os
import random
import signal
import subprocess
import sys
import warnings

import sympy as sp
from sympy.core.basic import Basic
from sympy.matrices.matrixbase import MatrixBase
from sympy.parsing.sympy_parser import parse_expr
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.ddm import DDM
from sympy.polys.matrices.domainscalar import DomainScalar
from sympy.polys.matrices.sdm import SDM

from exprenc import fresh_state, value, write

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "suite"))
from codec import Codec, Unencodable, type_path  # noqa: E402
from gen_diff_matrices import Endless, Skip, enc, timeout  # noqa: E402

SEEDS = ("0", "1", "3")
COUNT = int(os.environ.get("DOMMAT_COUNT", "500"))
LIMIT = 10  # seconds for a case, far from what any takes (at most 1.5)
# Cases that take SymPy more than two seconds: (code, M). By name, so that the
# load of the machine does not decide which vectors there are.
ENDLESS = {
    ("(M*t).exp()", "SparseMatrix([[-1, 1, 0], [3, 1, 2], [1, 1, -1]])"),
    ("M.pinv(method='ED')", "Matrix([[-4, I, 1 + I, 3], [I, 1, -1, I], [1, -3*I, 2 - I, -2], [0, -2, -3*I, -1]])"),
    ("M**n", "Matrix([[0, 1, 0], [0, 2, 3], [-1, 0, 1]])"),
    ("M.diagonalize(sort=True)", "Matrix([[-1, 1, 1, 1], [1, 0, 0, -1], [3, 0, 1, 1], [3, 0, 0, 0]])"),
    ("M.diagonalize()", "ImmutableMatrix([[1, 3, -1, 1], [1, 3, 1, 1], [-1, 0, -1, 1], [1, 1, 1, 0]])"),
    ("M**Rational(1, 2)", "Matrix([[0, 0, 0, 3], [1, -1, 0, -1], [3, 0, 2, 3], [-1, 1, 3, 3]])"),
    ("M**n", "SparseMatrix([[5, -1, -2], [-2, 3, 1], [-1, -2, Rational(5, 4)]])"),
    ("M.log()", "Matrix([[1, 1, 1, -1], [1, 2, 2, -1], [-1, 1, 1, 3], [-1, 3, 1, 0]])"),
    ("M.exp()", "SparseMatrix([[1, 2], [1/x, 0]])"),
    ("M.pow(3, method='jordan')", "Matrix([[-2, 0, 3], [Rational(1, 2), 2, 1], [-4, -4, -4]])"),
    ("M.exp()", "ImmutableSparseMatrix([[3, -1, 1], [-1, 3, 2], [1, 2, 0]])"),
    ("M.is_diagonalizable()", "SparseMatrix([[0, 1, 1, 0], [3, -1, 0, 0], [0, 1, 0, 3], [0, 3, 1, -1]])"),
    ("M**n", "Matrix([[2, 0, 2, -1], [0, 3, 1, 1], [-1, 1, 3, 0], [1, 3, 1, 1]])"),
    ("M.log()", "ImmutableMatrix([[-1, 2, 3], [1, 1, 0], [0, 1, 0]])"),
    ("M**n", "ImmutableMatrix([[1, -1, 2], [1, 3, 0], [1, -1, 0]])"),
    ("M.is_diagonalizable()", "ImmutableSparseMatrix([[1, 1 + I, 2], [1 + I, 1, -1], [2, 1, 1 + I]])"),
}
LONG = 20_000  # characters of an answer
R = random.Random(int(os.environ.get("DOMMAT_SEED", "20261223")))

# (diff_dommat.rs has its own copy)
PRELUDE = [
    ("x", "Symbol('x')"), ("y", "Symbol('y')"), ("z", "Symbol('z')"),
    ("r", "Symbol('r', real=True)"), ("p", "Symbol('p', positive=True)"),
    ("n", "Symbol('n', integer=True, positive=True)"), ("t", "Symbol('t')"),
]
HIDDEN = {
    "DomainMatrix": "sympy.polys.matrices.domainmatrix.DomainMatrix",
    "DDM": "sympy.polys.matrices.ddm.DDM",
    "SDM": "sympy.polys.matrices.sdm.SDM",
    "linear": "sympy.polys.matrices.linsolve._linsolve",
    "snf": "sympy.polys.matrices.normalforms.smith_normal_form",
    "snd": "sympy.polys.matrices.normalforms.smith_normal_decomp",
    "is_snf": "sympy.polys.matrices.normalforms.is_smith_normal_form",
    "invf": "sympy.polys.matrices.normalforms.invariant_factors",
    "hnf": "sympy.polys.matrices.normalforms.hermite_normal_form",
    "msnf": "sympy.matrices.normalforms.smith_normal_form",
    "msnd": "sympy.matrices.normalforms.smith_normal_decomp",
    "minvf": "sympy.matrices.normalforms.invariant_factors",
    "mhnf": "sympy.matrices.normalforms.hermite_normal_form",
}

# ---------------------------------------------------------------------------
# matrices of polys.matrices

INTS = ["0", "0", "0", "1", "1", "2", "-1", "3", "-2", "5", "-4"]
RATS = [*INTS, "Rational(1, 2)", "Rational(-2, 3)", "Rational(5, 4)"]
GAUSS = [*INTS, "I", "1 + I", "2 - I", "-3*I"]
POLYS = ["0", "0", "1", "2", "x", "x + 1", "-x", "x**2", "2*x - 1", "-1"]
FRACS = [*POLYS, "1/x", "x/(x + 1)", "Rational(1, 2)"]
TWO = ["0", "1", "x", "y", "x + y", "x*y", "-2", "y**2"]
ROOTS = ["0", "0", "1", "-1", "sqrt(2)", "1 + sqrt(2)", "2", "Rational(1, 2)", "2*sqrt(2)"]
FLOATS = ["0", "1.5", "2.0", "-0.5", "0.25", "1.0", "3.0"]
EXS = ["0", "1", "sin(x)", "exp(x)", "x", "pi", "x + 1", "2"]

DOMAINS = [
    ("ZZ", INTS), ("ZZ", INTS), ("ZZ", INTS), ("QQ", RATS), ("QQ", RATS), ("QQ", RATS),
    ("ZZ_I", GAUSS), ("QQ_I", GAUSS), ("ZZ[x]", POLYS), ("QQ[x]", POLYS), ("QQ[x, y]", TWO),
    ("QQ.frac_field(x)", FRACS), ("ZZ.frac_field(x)", FRACS), ("GF(7)", INTS), ("GF(2)", INTS),
    ("QQ.algebraic_field(sqrt(2))", ROOTS), ("RR", FLOATS), ("EX", EXS), ("EXRAW", EXS),
]


def rows(m, n, pool, nice=0.15):
    entry = [[R.choice(pool) for _ in range(n)] for _ in range(m)]
    k = R.random()
    if m > 1 and k < nice:  # dependent rows
        entry[-1] = list(entry[0])
    elif m == n and k < 2 * nice:  # symmetric
        entry = [[entry[min(a, b)][max(a, b)] for b in range(n)] for a in range(m)]
    elif m == n and k < 3 * nice:  # triangular
        entry = [[entry[a][b] if a <= b else "0" for b in range(n)] for a in range(m)]
    elif m == n and k < 3.4 * nice:  # blocks
        entry = [[entry[a][b] if (a < m - 1) == (b < n - 1) else "0" for b in range(n)]
                 for a in range(m)]
    return entry


def listing(entry):
    return "[" + ", ".join("[" + ", ".join(row) + "]" for row in entry) + "]"


def shape(square):
    m = R.choice([1, 2, 2, 3, 3, 3, 4])
    if square or R.random() < 0.6:
        return m, m
    return m, R.choice([1, 2, 3, 4, 5])


def domain_matrix(k, pool, m, n):
    fmt = R.choice(["", ", fmt='dense'", ", fmt='sparse'"])
    return f"DomainMatrix.from_Matrix(Matrix({listing(rows(m, n, pool))}){fmt})" \
           f".convert_to({k})"


DM_ANY = """A.rref() | A.rref(method='GJ') | A.rref(method='FF') | A.rref(method='CD')
A.rref(method='GJ_dense') | A.rref(method='FF_dense') | A.rref(method='CD_dense')
A.to_field().rref() | A.rref_den() | A.rref_den(method='FF') | A.rref_den(method='CD')
A.rref_den(keep_domain=False) | A.nullspace() | A.nullspace(divide_last=True) | A.to_field().nullspace()
A.columnspace() | A.rowspace() | A.to_field().columnspace() | A.to_field().rowspace()
A.rank() | A.to_field().rank() | A.to_Matrix() | A.to_list() | A.to_list_flat() | A.to_dok() | A.to_dod()
A.to_flat_nz() | A.transpose() | A.primitive() | A.content() | A.cancel_denom(A.domain.one)
A.clear_denoms() | A.clear_denoms(convert=True) | A.clear_denoms_rowwise() | A.clear_denoms_rowwise(convert=True)
A.neg() | -A | A + A | A - A | A.to_sparse() | A.to_dense() | A.to_ddm() | A.to_sdm()
A.is_zero_matrix | A.is_upper | A.is_lower | A.is_diagonal | A.is_square | A.shape | A.domain
A.nnz() | A.diagonal() | A.lu() | A.to_field().lu() | A.to_field().qr() | A.fflu() | A.hstack(A) | A.vstack(A)
A * A.transpose() | A.transpose() * A | A.rmul(A.domain.one) | A.mul_elementwise(A) | A.extract([0], [0])
A.extract([-1, 0], [0]) | A[0, 0] | A[0, :] | A[:, 0] | A[-1, -1] | A == A.to_sparse() | A.unify(A.to_field())
A.to_field() | A.convert_to(QQ) | A.convert_to(EX) | A.to_sparse().unify(A.to_dense(), fmt='dense') | A.copy()
A.rep.rref() | A.rep.nullspace() | A.to_field().rep.nullspace() | A.to_field().rep.particular() | A.rep.to_ddm()
A.rep.to_sdm() | A.rep.transpose() | A.rep.is_upper() | A.rep.is_lower() | A.rep.nnz() | A.to_field().rep.lu()
A.rep.to_dok() | A.rep.to_list_flat() | str(A) | repr(A) | str(A.rep) | repr(A.rep) | list(A.iter_values()) | list(A.iter_items())
A.to_sdm().rref() | A.to_ddm().rref() | A.to_field().to_ddm().rref() | A.to_field().to_sdm().rref() | A.rep.neg()"""
DM_SQUARE = """A.det() | A.to_field().det() | A.charpoly() | A.to_field().charpoly() | A.charpoly_base() | A.charpoly_berk()
A.charpoly_factor_list() | A.charpoly_factor_blocks() | A.inv() | A.to_field().inv() | A.to_field().inv()
A.inv_den() | A.inv_den(method='rref') | A.inv_den(method='charpoly') | A.adjugate() | A.adj_det()
A.adj_poly_det() | A.pow(0) | A.pow(1) | A.pow(2) | A**3 | A**4 | A*A | A.scc()
A.eval_poly([A.domain.one, A.domain.zero, A.domain.one]) | A.rep.charpoly() | A.rep.det() | A.to_field().rep.inv()
A.to_ddm().det() | A.to_ddm().charpoly() | A.to_sdm().charpoly() | A.rep.scc() | A + A.transpose()
A.solve_den(A) | A.solve_den_rref(A) | A.solve_den_charpoly(A) | A.solve_den_charpoly(A, check=False)
A.to_field().to_dense().det() | A.to_field().to_sparse().inv() | A.det()*A.det()"""
DM_TWO = """A + B | A - B | A*B.transpose() | A.unify(B) | A.hstack(B) | A.vstack(B) | A.mul_elementwise(B) | A == B
A.transpose()*B | A.to_dense() + B.to_dense() | A.to_sparse().matmul(B.transpose().to_sparse())"""
DM_SOLVE = """A.to_field().lu_solve(b.to_field()) | A.solve_den(b) | A.solve_den(b, method='rref') | A.solve_den(b, method='charpoly')
A.solve_den_rref(b) | A.solve_den_charpoly(b) | A.to_field()._solve(b.to_field()) | A*b | A.hstack(b).to_field().rref()"""
DM_ZZ = """A.lll() | A.lll(delta=QQ(5, 6)) | A.lll_transform() | A.to_sparse().lll() | snf(A) | snd(A) | invf(A) | is_snf(A)
hnf(A) | hnf(A, D=ZZ(12)) | hnf(A, D=ZZ(30), check_rank=True) | is_snf(snf(A))"""


def split(text):
    return [t.strip() for line in text.splitlines() for t in line.split(" | ")]


CASES = []


def case(code, names):
    if not (len(names) == 1 and (code, names[0][1]) in ENDLESS):
        CASES.append(["eval", code, names])


def dm_cases(count):
    kinds = [(split(DM_ANY), 5), (split(DM_SQUARE), 4), (split(DM_TWO), 1), (split(DM_SOLVE), 1), (split(DM_ZZ), 1)]
    weights = [w for _, w in kinds]
    for _ in range(count):
        which = R.choices(range(len(kinds)), weights)[0]
        k, pool = ("ZZ", INTS) if which == 4 else R.choice(DOMAINS)
        m, n = shape(which in (1, 3))
        names = [["A", domain_matrix(k, pool, m, n)]]
        if which == 2:
            names.append(["B", domain_matrix(*R.choice([(k, pool), R.choice(DOMAINS)]), m, n)])
        elif which == 3:
            names.append(["b", domain_matrix(k, pool, m, R.choice([1, 1, 2]))])
        case(R.choice(kinds[which][0]), names)


# ---------------------------------------------------------------------------
# sympy.matrices

CLASSES = ["Matrix", "Matrix", "Matrix", "ImmutableMatrix", "SparseMatrix", "ImmutableSparseMatrix"]
SYMS = ["0", "0", "1", "2", "x", "y", "x + 1", "-x", "r", "p", "x**2", "Rational(1, 2)"]
SMALL = ["0", "0", "1", "1", "2", "-1", "3"]
POOLS = [SMALL, SMALL, SMALL, SMALL, INTS, RATS, RATS, GAUSS, SYMS, FRACS, ROOTS, FLOATS, EXS,
         [*SMALL, "x"], [*SMALL, "r"], [*SMALL, "I"], [*SMALL, "sqrt(2)"]]

EIGEN = """M.eigenvals() | M.eigenvals(multiple=True) | M.eigenvals(rational=False) | M.eigenvects() | M.left_eigenvects()
M.eigenvals(error_when_incomplete=False) | M.is_diagonalizable() | M.is_diagonalizable(reals_only=True)
M.diagonalize() | M.diagonalize(reals_only=True) | M.diagonalize(normalize=True) | M.diagonalize(sort=True)
M.jordan_form() | M.jordan_form(calc_transform=False) | M.charpoly(x) | M.charpoly() | M.charpoly(t).as_expr()
M.singular_values() | M.condition_number() | M.is_positive_definite | M.is_positive_semidefinite
M.is_negative_definite | M.is_negative_semidefinite | M.is_indefinite | exp(M) | M.exp() | M.log() | log(M)
M**n | M**Rational(1, 2) | M**-1 | M**-2 | M**5 | M**10 | (M*t).exp() | M.eigenvects(multiple=False)
M.is_nilpotent() | M.norm(2) | M.norm(-2) | M.pow(3, method='cayley') | M.pow(3, method='jordan') | M.pow(6, method='multiply')
M.eigenvals(cubics=False) | M.eigenvals(quartics=False) | (M.T*M).eigenvals() | (M + M.T).is_positive_definite"""
DETINV = """M.det() | M.det(method='bareiss') | M.det(method='berkowitz') | M.det(method='lu') | M.det(method='domain-ge')
M.det(method='bird') | M.det(method='laplace') | M.inv() | M.inv(method='GE') | M.inv(method='LU') | M.inv(method='ADJ')
M.inv(method='CH') | M.inv(method='LDL') | M.inv(method='QR') | M.inv(method='BLOCK') | M.inv(method='DM') | M.inv(method='DMNC')
M.inverse_GE() | M.inverse_ADJ() | M.inverse_LU() | M.inverse_CH() | M.inverse_LDL() | M.inverse_QR() | M.inverse_BLOCK()
M.adjugate() | M.cofactor_matrix() | M.cofactor(0, 0) | M.minor(0, 0) | M.per() | M.trace() | M.inv_mod(7)
M.berkowitz_det() | M.berkowitz_charpoly(x) | M.upper_hessenberg_decomposition() | (M*M.T).cholesky() | (M*M.T).LDLdecomposition()
(M*M.H).LDLdecomposition() | (M + M.T).LDLdecomposition(hermitian=False) | (M*M.T).cholesky(hermitian=False) | M.inv(method='XX')"""
SHAPED = """M.rref() | M.rref(pivots=False) | M.rref(normalize_last=False) | M.rank() | M.nullspace() | M.columnspace() | M.rowspace()
M.echelon_form() | M.is_echelon | M.LUdecomposition() | M.LUdecomposition_Simple() | M.LUdecompositionFF() | M.QRdecomposition()
M.rank_decomposition() | M.pinv() | M.pinv(method='ED') | M.singular_values() | M.to_DM() | M.to_DM(field=True)
M.to_DM(extension=True) | M.T*M | M*M.T | M.singular_value_decomposition() | GramSchmidt(M.columnspace())"""
MZZ = """msnf(M) | msnf(M, domain=ZZ) | msnd(M, domain=ZZ) | minvf(M) | minvf(M, domain=ZZ) | mhnf(M) | mhnf(M, D=12)
M.inv_mod(5) | M.inv_mod(6)"""
MSOLVE = """M.solve(b) | M.LUsolve(b) | M.gauss_jordan_solve(b) | M.LDLsolve(b) | M.QRsolve(b) | M.solve_least_squares(b)
M.solve(b, method='GJ') | M.solve(b, method='LU') | M.solve(b, method='CRAMER') | M.cramer_solve(b) | M.pinv_solve(b)
M.solve_least_squares(b, method='QR') | M.row_join(b).rref() | M.cholesky_solve(b) | M.solve(b, method='CH')"""


def explicit(m, n, pool):
    return f"{R.choice(CLASSES)}({listing(rows(m, n, pool))})"


def matrix_cases(count):
    kinds = [(split(EIGEN), 6), (split(DETINV), 3), (split(SHAPED), 2), (split(MZZ), 1), (split(MSOLVE), 1)]
    weights = [w for _, w in kinds]
    for _ in range(count):
        which = R.choices(range(len(kinds)), weights)[0]
        pool = R.choice([INTS, POLYS]) if which == 3 else R.choice(POOLS)
        m, n = shape(which in (0, 1, 4))
        if which == 0:
            m = n = R.choice([1, 2, 2, 2, 3, 3, 3, 4])
            if m == 4 or m == 3 and pool in (SYMS, FRACS, ROOTS, EXS):  # (these take minutes)
                pool = SMALL
        names = [["M", explicit(m, n, pool)]]
        if which == 4:
            names.append(["b", explicit(m, R.choice([1, 1, 2]), pool)])
        case(R.choice(kinds[which][0]), names)


JORDAN = [
    "[[2, 1], [0, 2]]", "[[2, 1, 0], [0, 2, 1], [0, 0, 2]]", "[[2, 0, 0], [0, 2, 1], [0, 0, 2]]",
    "[[6, 5, -2, -3], [-3, -1, 3, 3], [2, 1, -2, -3], [-1, 1, 5, 5]]",
    "[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0]]", "[[0, 1], [-1, 0]]", "[[1, 1], [1, 0]]",
    "[[5, 4, 2, 1], [0, 1, -1, -1], [-1, -1, 3, 0], [1, 1, -1, 2]]", "[[x, 1], [0, x]]", "[[0, x], [x, 0]]",
    "[[0, -r], [r, 0]]", "[[p, 1, 0], [0, p, 1], [0, 0, p]]", "[[0, 0], [0, 0]]", "[[1, 0], [0, -1]]",
    "[[3, -1, 1], [2, 0, 1], [1, -1, 2]]", "[[-3, -3, 3], [3, -1, 3], [-1, -1, 1]]", "[[1, x], [0, 1]]",
]


def fixed_cases():
    for m in JORDAN:
        for code in ("M.jordan_form()", "M.exp()", "(M*t).exp()", "M**n", "M.eigenvects()", "M.log()", "M**Rational(1, 2)"):
            case(code, [["M", f"Matrix({m})"]])
    for code in ("DomainMatrix.eye(3, QQ)", "DomainMatrix.eye((2, 3), ZZ)", "DomainMatrix.zeros((2, 3), QQ)",
                 "DomainMatrix.ones((2, 2), ZZ)", "DomainMatrix.diag([ZZ(1), ZZ(2)], ZZ)",
                 "DomainMatrix.diag([ZZ(1), ZZ(2)], ZZ, (3, 4))", "DomainMatrix.from_list_sympy(1, 2, [[x, 1]])",
                 "DomainMatrix.from_dict_sympy(2, 2, {0: {1: x}})", "DomainMatrix.from_dict_sympy(2, 2, {2: {1: x}})",
                 "DomainMatrix.from_list([[1, 2], [3, 4]], ZZ)", "DomainMatrix([[1, 2]], (2, 1), ZZ)",
                 "DomainMatrix({0: {0: ZZ(1)}}, (2, 2), ZZ)", "DomainMatrix({0: {3: ZZ(1)}}, (2, 2), ZZ)",
                 "DDM([[ZZ(1), ZZ(2)]], (1, 2), ZZ)", "DDM([[ZZ(1)], [ZZ(2), ZZ(3)]], (2, 1), ZZ)",
                 "SDM({0: {1: QQ(1, 2)}}, (2, 2), QQ)", "SDM.eye((3, 3), QQ)", "DDM.eye(2, ZZ)", "SDM.zeros((0, 3), QQ)",
                 "DomainMatrix.zeros((0, 0), QQ).det()", "DomainMatrix.zeros((0, 0), ZZ).charpoly()",
                 "DomainMatrix.zeros((0, 3), QQ).rref()", "DomainMatrix.zeros((3, 0), QQ).nullspace()",
                 "DomainMatrix.zeros((0, 0), QQ).inv()", "Matrix(0, 0, []).det()", "Matrix(0, 0, []).eigenvals()",
                 "Matrix(0, 0, []).inv()", "Matrix(0, 0, []).jordan_form()", "Matrix(0, 0, []).exp()",
                 # NameError: SymPy forgets to bind the function
                 *(f"Matrix({m}).{f}(simplify=lambda e: e)" for m in ("[[1, 2], [3, 4]]", "[[1, x], [1, 1]]", "0, 0, []")
                   for f in ("eigenvects", "left_eigenvects", "eigenvals"))):
        case(code, [])


LINEAR = ["x + y - 1", "x - y", "2*x + z", "x + y + z - 3", "x - Rational(1, 2)", "3*y - z + 2", "x + r*y", "r*x - 1",
          "x*y - 1", "sqrt(2)*x - y", "x + I*y - 2", "S(0)", "S(1)", "z", "x/r + y", "x*(y + 1) - x*y - 2", "1.5*x - 3", "Eq(x, y + 2)"]


def linear_cases(count):
    for _ in range(count):
        eqs = ", ".join(R.sample(LINEAR, R.choice([1, 2, 2, 3, 3, 4])))
        case(f"linear([{eqs}], {R.choice(['[x, y, z]', '[z, y, x]', '[x, y]', '[x]', '[y, x, z, t]'])})", [])


def cases():
    fixed_cases()
    dm_cases(COUNT)
    matrix_cases(COUNT)
    linear_cases(COUNT // 20)


# ---------------------------------------------------------------------------
# answers


def coded(v):
    try:
        return {"str": f"{type_path(type(v))} {Codec().text(v)}"}
    except Unencodable:
        raise Skip from None


def text(v):
    """The value as JSON; diff_dommat.rs has the same function."""
    if isinstance(v, (DomainMatrix, DDM, SDM, DomainScalar)) and v.domain == sp.EXRAW:
        if isinstance(v, DomainScalar):
            return {"list": [{"str": "EXRAW scalar"}, text(v.element)]}
        rep = v.rep if isinstance(v, DomainMatrix) else v
        name = f"EXRAW {type(v).__name__} {rep.fmt}"
        items = {(i, j): e for i, row in rep.to_dod().items() for j, e in row.items()}
        return {"list": [{"str": name}, text(v.shape), text(dict(sorted(items.items())))]}
    if isinstance(v, (DDM, SDM)):  # (a list, a dict)
        return coded(v)
    if isinstance(v, MatrixBase):
        if v.atoms(sp.Dummy):
            raise Skip
        return {"str": enc(v)}
    if isinstance(v, Basic):
        if v.atoms(sp.Dummy) and not isinstance(v, sp.Poly):
            raise Skip
        if isinstance(v, sp.Poly) and any(g.atoms(sp.Dummy) for g in v.gens):
            return text(v.all_coeffs())
        return {"str": enc(v)}
    if v is None or isinstance(v, (bool, int, float)):
        return value(v)
    if isinstance(v, str):
        return {"str": "'" + v}
    if isinstance(v, (list, tuple)):
        return {"list": [text(e) for e in v]}
    if type(v) is dict:  # (a PolyElement is one, too)
        return {"list": [{"list": [text(k), text(e)]} for k, e in v.items()]}
    return coded(v)


BASE = {}  # the names of PRELUDE and HIDDEN


def run(op, code, names):
    vec = {"op": op, "args": [{"str": code}], "params": {"names": names}}
    fresh_state()
    signal.setitimer(signal.ITIMER_VIRTUAL, LIMIT)
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("error", sp.utilities.exceptions.SymPyDeprecationWarning)
            if not BASE:
                for name, target in HIDDEN.items():
                    module, attr = target.rsplit(".", 1)
                    BASE[name] = getattr(importlib.import_module(module), attr)
                for name, source in PRELUDE:
                    BASE[name] = parse_expr(source, BASE, transformations=())
            scope = dict(BASE)
            for name, source in names:
                scope[name] = parse_expr(source, scope, transformations=())
            vec["out"] = text(parse_expr(code, scope, transformations=()))
            if len(json.dumps(vec["out"])) > LONG:
                return None
    except (Skip, Endless, sp.utilities.exceptions.SymPyDeprecationWarning, RecursionError):
        return None
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        vec["out"] = {"error": type(exc).__name__}
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)
    return vec


def child():
    signal.signal(signal.SIGVTALRM, timeout)
    json.dump([run(*c) for c in json.load(sys.stdin)], sys.stdout)


def main():
    cases()
    unique = {json.dumps(c): c for c in CASES}
    feed = json.dumps(list(unique.values()))
    procs = []
    for seed in SEEDS:
        procs.append(subprocess.Popen(
            [sys.executable, __file__, "--child"], env=dict(os.environ, PYTHONHASHSEED=seed),
            text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE))
    for proc in procs:  # (each child reads everything before it writes)
        proc.stdin.write(feed)
        proc.stdin.close()
    answers = [json.loads(proc.stdout.read()) for proc in procs]
    for proc in procs:
        assert proc.wait() == 0
    kept = [vs[0] for vs in zip(*answers) if vs[0] is not None and all(v == vs[0] for v in vs)]
    print(f"{len(unique)} cases, {len(kept)} with one answer")
    write("dommat", kept, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    if "--child" in sys.argv:
        child()
    elif os.environ.get("PYTHONHASHSEED") == "0":
        main()
    else:
        sys.exit(subprocess.call([sys.executable, __file__],
                                 env=dict(os.environ, PYTHONHASHSEED="0")))
