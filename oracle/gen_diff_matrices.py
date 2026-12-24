"""Differential vectors for `sympy.matrices`: the explicit matrices (dense, sparse, mutable and immutable) and the matrix expressions.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_matrices.py

Writes oracle/diff/core_matrices.json, replayed by
crates/rsympy-core/tests/diff_matrices.rs. Every vector is Python source,
read by `parse_expr` with the names of `PRELUDE` and the vector's own ones
(`params["names"]`, a list of `[name, source]`): naming a matrix lets an
expression change it in place and then look at it, as in
`[M.row_swap(0, 1), M]`. Ops:

- `eval`: the value, with the class of each matrix in it;
- `print`: `str`, `srepr` and `latex` of the value.

The sources are templates (`METHODS`, `BINARY`, ...) filled with matrices of
every class from a pool, at random with a fixed seed. Every case is run under
the hash seeds of `SEEDS`, and only the ones with one answer are kept.
`MATRICES_COUNT` and `MATRICES_SEED` make a larger or a different corpus.
"""

import json
import os
import random
import signal
import subprocess
import sys
import warnings

import sympy as sp
from sympy.core.basic import Basic
from sympy.core.kind import Kind
from sympy.matrices.matrixbase import MatrixBase
from sympy.parsing.sympy_parser import parse_expr

from exprenc import fresh_state, value, write

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "suite"))
from codec import _Text  # noqa: E402

SEEDS = ("0", "1", "3")
COUNT = int(os.environ.get("MATRICES_COUNT", "2200"))
LIMIT = 4  # seconds for a case, far from what any but the endless ones take
R = random.Random(int(os.environ.get("MATRICES_SEED", "20261104")))

# (diff_matrices.rs has its own copy)
PRELUDE = [
    ("x", "Symbol('x')"), ("y", "Symbol('y')"), ("z", "Symbol('z')"),
    ("r", "Symbol('r', real=True)"), ("p", "Symbol('p', positive=True)"),
    ("n", "Symbol('n', integer=True, positive=True)"),
    ("m", "Symbol('m', integer=True, positive=True)"),
    ("i", "Symbol('i', integer=True)"), ("j", "Symbol('j', integer=True)"),
    ("nc", "Symbol('nc', commutative=False)"),
    ("A", "MatrixSymbol('A', 3, 3)"), ("B", "MatrixSymbol('B', 3, 3)"),
    ("C", "MatrixSymbol('C', 3, 2)"), ("D", "MatrixSymbol('D', 2, 3)"),
    ("E2", "MatrixSymbol('E2', 2, 2)"), ("v", "MatrixSymbol('v', 3, 1)"),
    ("G", "MatrixSymbol('G', n, n)"), ("H", "MatrixSymbol('H', n, n)"),
    ("X", "MatrixSymbol('X', n, m)"), ("Y", "MatrixSymbol('Y', m, n)"),
]

# ---------------------------------------------------------------------------
# explicit matrices

CLASSES = ["Matrix", "Matrix", "ImmutableMatrix", "SparseMatrix", "ImmutableSparseMatrix"]
INTS = ["0", "0", "0", "1", "1", "2", "-1", "3", "-2", "5"]
RATS = INTS + ["Rational(1, 2)", "Rational(-2, 3)", "Rational(5, 4)"]
SYMS = ["0", "0", "1", "2", "x", "y", "x + 1", "x*y", "-x", "r", "p", "x**2", "Rational(1, 2)"]
MIXED = SYMS + ["I", "1 + I", "sqrt(2)", "pi", "sin(x)", "exp(x)", "1/x", "1.5", "0.0",
                "2*I*x", "r + I*p", "oo", "nan", "nc", "A[0, 1]"]
POOLS = [INTS, INTS, RATS, SYMS, SYMS, MIXED]


def explicit(rows=None, cols=None, pool=None, cls=None):
    rows = R.choice([1, 2, 2, 3, 3, 3, 4]) if rows is None else rows
    cols = rows if cols is None else cols
    pool = pool or R.choice(POOLS)
    cls = cls or R.choice(CLASSES)
    k = R.random()
    entry = [[R.choice(pool) for _ in range(cols)] for _ in range(rows)]
    if rows == cols and k < 0.1:  # symmetric
        entry = [[entry[min(a, b)][max(a, b)] for b in range(cols)] for a in range(rows)]
    elif k < 0.2:  # triangular
        entry = [[e if a <= b else "0" for b, e in enumerate(row)] for a, row in enumerate(entry)]
    elif k < 0.25:
        return f"{cls}({rows}, {cols}, [{', '.join(e for row in entry for e in row)}])"
    if not rows or not cols:
        return f"{cls}({rows}, {cols}, [])"
    return f"{cls}([{', '.join('[' + ', '.join(row) + ']' for row in entry)}])"


SPECIAL = [
    "eye(3)", "eye(2, 3)", "zeros(2)", "zeros(3, 2)", "ones(2, 3)", "diag(1, 2, x)",
    "diag([1, 2], [3])", "diag([[1, 2], [3, 4]], 5)", "Matrix(0, 0, [])", "Matrix(0, 3, [])",
    "SparseMatrix(2, 0, [])", "Matrix([1, 2, 3])", "Matrix([[1, 2, 3]])", "Matrix()",
    "SparseMatrix(3, 3, {(0, 1): x, (2, 2): 5})", "ImmutableSparseMatrix(2, 2, {(1, 0): 0.0})",
    "Matrix(2, 2, lambda i, j: i + 2*j)", "rot_axis1(x)", "rot_axis2(pi/3)", "rot_axis3(x)",
    "Matrix.eye(2)", "SparseMatrix.zeros(2, 3)", "ImmutableMatrix.ones(2)", "Matrix.diag(1, x)",
    "SparseMatrix.diag(1, [2, 3])", "Matrix.jordan_block(3, x)", "SparseMatrix.jordan_block(2, 5)",
    "Matrix.jordan_block(size=2, eigenvalue=x, band='lower')", "Matrix.wilkinson(1)",
    "hessian(x**2*y + y**3, (x, y))", "hessian(x*y*z, [x, y, z], [x + y])",
    "wronskian([sin(x), cos(x)], x)", "casoratian([x**2, x], x)", "casoratian([2**n, n], n)",
    "Matrix([x*y, y**2]).jacobian([x, y])", "Matrix([x*y, x]).jacobian(Matrix([x, y]))",
    "GramSchmidt([Matrix([1, 2]), Matrix([3, 4])])", "matrix_multiply_elementwise(eye(2), ones(2))",
    "Matrix([Matrix([[1, 2]]), Matrix([[3, 4]])])", "Matrix([[eye(2), zeros(2)], [ones(2), eye(2)]])",
    "Matrix([[1, 2], [3]])", "Matrix(2, 2, [1, 2, 3])", "Matrix(2, -1, [])", "Matrix(2.5, 2, [])",
    "Matrix([[], []])", "Matrix(3, 1, [x, y, z])", "Matrix(eye(2))", "SparseMatrix(Matrix([[0, 1]]))",
    "ImmutableMatrix(SparseMatrix([[0, 1]]))", "Matrix((1, 2))", "Matrix(((1, 2), (3, 4)))",
    "eye(-1)", "eye(0)", "diag()", "diag(1, 2, rows=3, cols=2)", "diag([1, 2, 3], strict=True)",
    "diag(*[1, 2, 3], cols=4)", "diag([[1, 2]], strict=True)", "symarray('a', 2)", "Matrix(A)", "Matrix(C)",
    "SparseMatrix(A*B)", "ImmutableMatrix(A + B)", "Matrix(BlockMatrix([[A, C]]))", "ones(0, 2)",
    "rot_givens(0, 1, x, 3)", "rot_ccw_axis1(x)", "rot_ccw_axis3(x)", "Matrix.vstack(eye(2), ones(1, 2))",
    "Matrix.hstack(eye(2), ones(2, 1))", "SparseMatrix.hstack(eye(2), ones(3, 1))",
    "Matrix.companion(Poly(x**2 + 1, x))", "zeros(2, 3) == Matrix(2, 3, [0]*6)", "eye(2) == SparseMatrix.eye(2)",
    "kronecker_product(eye(2), Matrix([[x, 1]]))", "hadamard_product(eye(2), Matrix([[x, 1], [2, 3]]))",
]

# M is a square matrix (or, in SHAPED, any)
SHAPED = """
M.T; M.H; M.C; M.shape; M.rows; M.cols; len(M); M.is_square; M.is_symmetric(); M.is_hermitian;
M.is_upper; M.is_lower; M.is_zero_matrix; M.is_diagonal(); M.is_Identity; M.is_symbolic(); M.has(x); M.has(Symbol)
M.is_echelon; M.free_symbols; M.atoms(); M.atoms(Symbol); M.tolist(); M.flat(); M.values(); M.todok()
M[0]; M[-1]; M[1]; M[0, 0]; M[-1, -1]; M[0, :]; M[:, 0]; M[:, -1]; M[5]; M[5, 0]; M[0, 5]; M[:, :]; M[:2, :1]
M[1:, :]; M[::2, :]; M[[0], :]; M[:, [0, 0]]; M[:2]; M[::-1, ::-1]; M[[0, 1], [1, 0]]; M[i, 0]; M[i, j]; M[0, i]
M[x, 0]; M[0.0, 0]; M[Integer(0), 0]; M.row(0); M.col(-1); M.row(7); M.col(7); M.vec(); M.vec().T
M.rank(); M.rref(); M.rref(pivots=False); M.echelon_form(); M.nullspace(); M.columnspace(); M.rowspace(); M.rowspace(simplify=True)
M.applyfunc(sin); M.evalf(); M.evalf(3); M.n(5); M.expand(); M.doit(); M.subs(x, 2); M.subs({x: y, y: x}); M.subs(x, 0)
M.xreplace({x: y}); M.diff(x); M.conjugate(); M.adjoint(); M.transpose(); M.as_real_imag(); M.as_immutable(); M.as_mutable()
M.copy(); M.reshape(1, len(M)); M.reshape(len(M), 1); M.reshape(5, 7); M.norm(); M.norm(1); M.norm(oo); M.norm(-oo); M.norm('fro')
M.norm(2); M.norm(3); abs(M); -M; +M; M*2; 2*M; M*x; x*M; M/2; M/x; M*0; 0*M; M*nc; nc*M; 1.5*M; M*0.0; M/3; M*Rational(1, 3)
M + 1; 1 + M; M - x; x - M; M**1; M**x; 2/M; M*oo; M == 3; M != M; M == M.T; M == M.as_immutable(); M.equals(M)
M.row_del(0); M.col_del(-1); M.row_del(9); M.row_insert(1, M[0, :]); M.col_insert(0, M[:, 0]); M.row_insert(-1, M)
M.row_join(M); M.col_join(M); M.row_join(Matrix([1])); M.col_join(eye(5)); M.permute([[0, 1]]); M.permute_rows([[1, 0]])
M.permute_cols([[0, 1]]); M.elementary_row_op('n->kn', 0, 2); M.elementary_row_op('n<->m', 0, 1)
M.elementary_row_op('n->n+km', 0, x, 1); M.elementary_col_op('n->kn', row=0, k=x); M.elementary_col_op('n<->m', 0, 1)
M.multiply_elementwise(M); M.dot(M); M.dot([1, 2, 3]); M.rot90(); M.rot90(2); M.rot90(-1); M.get_diag_blocks()
M.diagonal(); M.diagonal(1); M.diagonal(-1); M.diagonal(7); M.is_weakly_diagonally_dominant; M.is_strongly_diagonally_dominant
M.is_upper_hessenberg; M.is_lower_hessenberg; M.is_anti_symmetric(); M.is_nilpotent(); M.simplify(); bool(M); hash(M) == 1
M.condition_number(); M.pinv(); M.gauss_jordan_solve(M[:, 0]); M.singular_values(); M.kind; M.foo; M.trace(); M.D; M.dual()
Matrix(M); SparseMatrix(M); ImmutableMatrix(M); type(M); isinstance(M, MatrixBase); re(M); im(M); Abs(M); M.func; M.args
M.rref(normalize_last=False); M.rank_decomposition(); M.lower_triangular(); M.upper_triangular(); M.upper_triangular(1)
M.lower_triangular(-1); M.limit(x, 0); M.integrate(x); M.is_real; M.is_commutative; M.extract([0], [0]); M.extract([0, -1], [0, 0])
M.extract([5], [0]); M.replace(x, y); M.normalized(); M.nnz(); M.cross(M); M.LUdecomposition(); M.LUdecomposition_Simple()
M.fill(x); M.iter_values(); M.iter_items(); M.as_explicit(); M.col_list(); M.row_list(); M.is_Matrix; M.is_MatrixExpr; M.QRdecomposition()
"""
SQUARE = """
M.det(); M.det(method='berkowitz'); M.det(method='bareiss'); M.det(method='lu'); M.det(method='laplace'); M.det(method='bird'); M.det('foo')
M.trace(); trace(M); det(M); M.inv(); M.inv(method='GE'); M.inv(method='LU'); M.inv(method='ADJ'); M.inv(method='QR'); M.inv(method='CH')
M.inv(method='LDL'); M.inv(method='BLOCK'); M.inv(method='foo'); M**2; M**3; M**-1; M**0; M**-2; M**5; M**Rational(1, 2)
M.adjugate(); M.cofactor(0, 0); M.cofactor_matrix(); M.minor(0, 1); M.minor_submatrix(0, 0); M.LUdecomposition()
M.LUdecompositionFF(); M.QRdecomposition(); M.LDLdecomposition(); M.LDLdecomposition(hermitian=False); M.cholesky()
M.cholesky(hermitian=False); M.LUsolve(M[:, 0]); M.QRsolve(M[:, 0]); M.gauss_jordan_solve(eye(3)[:, 0]); M.LDLsolve(M[:, 0])
M.cholesky_solve(M[:, 0]); M.diagonal_solve(M[:, 0]); M.lower_triangular_solve(M[:, 0]); M.upper_triangular_solve(M[:, 0])
M.solve(M[:, 0]); M.solve(M[:, 0], method='LU'); M.solve_least_squares(M[:, 0]); M.inverse_ADJ(); M.inverse_GE(); M.inverse_LU()
M.charpoly(); M.eigenvals(); M.is_positive_definite; M.is_diagonalizable(); M.connected_components(); M.strongly_connected_components()
M.connected_components_decomposition(); M.strongly_connected_components_decomposition(); M.upper_hessenberg_decomposition()
M.exp(); exp(M); M.I; Inverse(M); Transpose(M); Adjoint(M); Trace(M); Determinant(M); MatPow(M, 2); M.per(); M.vech(); M.vech(diagonal=False)
M.pow(2); M.is_nilpotent(); M*M; M*M.T; M.T*M; M + M.T; M - M.inv(); M @ M; M.berkowitz(); M.eye(2); M.zeros(2); M.jordan_form()
M.diagonalize(); M.bidiagonalize(); M.hermitian_product(M); M._eval_matrix_exp_jblock(); M._eval_matrix_log_jblock(); M.inv(try_block_diag=True)
M.cramer_solve(M[:, 0]); M.rank(iszerofunc=lambda x: x == 0); M.det(iszerofunc=lambda x: x == 0); M % 3; Mod(M, 2); M.analytic_func(x, x)
"""
IN_PLACE = """
M.row_swap(0, 1); M.col_swap(0, 1); M.row_del(0); M.col_del(0); M.fill(x); M.zip_row_op(0, 1, lambda v, u: v + 2*u); M.row_op(0, lambda v, j: v*2)
M.col_op(1, lambda v, i: v + i); M.row_mult(0, 3); M.row_add(0, 1, x); M.copyin_matrix((slice(0, 1), slice(0, 1)), Matrix([[7]])); M.copyin_list((0, slice(0, 2)), [8, 9])
M.simplify(); M.row_swap(0, 9); M.__setitem__((0, 0), x); M.__setitem__(1, 0); M.__setitem__((0, slice(None)), M[1, :]); M.__setitem__((slice(0, 1), 0), [5]); M.scalar_multiply(2)
"""

# ---------------------------------------------------------------------------
# matrix expressions

THREE = ["A", "B", "A.T", "A.I", "A**2", "A*B", "A + B", "2*A", "-B", "x*A", "Identity(3)", "ZeroMatrix(3, 3)",
         "OneMatrix(3, 3)", "C*D", "A*B + B*A", "(A + B)*A", "Adjoint(A)", "Transpose(A*B)", "Inverse(A*B)",
         "HadamardProduct(A, B)", "HadamardPower(A, 2)", "HadamardPower(A, x)", "DiagMatrix(v)", "DiagonalMatrix(A)",
         "v*v.T", "MatPow(A, 3)", "A**x", "A**-2", "A**0", "FunctionMatrix(3, 3, Lambda((i, j), i + j))",
         "Matrix([[1, 0, x], [0, 2, 0], [y, 0, 3]])", "ImmutableMatrix([[1, 2, 0], [0, 1, 0], [0, 0, 1]])", "eye(3)",
         "SparseMatrix(3, 3, {(0, 0): 1})", "BlockMatrix([[E2, D[:2, 0:1]], [D[:1, :2], Matrix([[x]])]])", "A[:, :]",
         "MatMul(A, B)", "MatMul(2, A)", "MatAdd(A, B)", "MatAdd(A, A)", "MatMul(A, A.I)", "MatMul(A, Identity(3))", "zeros(3)",
         "A.T.T", "(2*A).T", "(x*A).I", "A.conjugate()", "PermutationMatrix(Permutation([1, 2, 0]))", "BlockDiagMatrix(E2, Matrix([[1]]))",
         "MatMul(Identity(3), ZeroMatrix(3, 3))", "A.applyfunc(sin)", "I*A", "A - A", "A*0", "A/2", "Trace(A)*B", "Determinant(B)*A"]
SYMBOLIC = ["G", "H", "G.T", "G.I", "G**2", "G*H", "G + H", "3*G", "X*Y", "Identity(n)", "ZeroMatrix(n, n)", "OneMatrix(n, n)",
            "G*H.T", "(G + H)**2", "X*X.T", "Inverse(G)", "G**m", "HadamardProduct(G, H)", "-G", "x*G + y*H", "G**-1*H", "G*G.I*H",
            "MatAdd(G, H, G)", "MatMul(G, 2, H)", "(G*H).T", "(G*H).I", "Trace(H)*G", "G - 2*H", "G**(m + 1)*G", "DiagonalMatrix(G)"]
OTHER = ["C", "D", "X", "Y", "v", "E2", "C.T", "D.T*3", "v.T", "ZeroMatrix(3, 2)", "ZeroMatrix(n, m)", "OneMatrix(2, 3)", "C*E2", "KroneckerProduct(E2, E2)",
         "A[:2, :]", "G[:, 0:1]", "BlockMatrix([[A, C]])", "BlockMatrix([[A], [D]])", "BlockMatrix([[A, C], [D, E2]])", "Matrix([1, 2, 3])", "Matrix([[1, 2, 3]])",
         "BlockMatrix([[Identity(n), X], [Y, Identity(m)]])", "KroneckerProduct(A, E2)", "DotProduct(v, v)", "DiagonalOf(A)", "DiagonalMatrix(C)",
         "BlockDiagMatrix(A, E2)", "FunctionMatrix(2, 3, Lambda((i, j), i*j))", "X + X", "ZeroMatrix(0, 0)", "GenericIdentity()", "GenericZeroMatrix()"]
UNARY = """
Z; Z.T; Z.I; Z.shape; Z.doit(); Z.doit(deep=False); Z.as_explicit(); Z.as_mutable(); Z.is_square; Z.rows; Z.cols; Z[0, 0]; Z[i, j]; Z[0, 1]; Z[i, i]; Z[9, 9]; Z[0]; Z[4]; Z[-1, -1]
Z**2; Z**-1; Z**0; Z**x; Z**Rational(1, 2); -Z; 2*Z; Z*x; Z/2; Z*0; Z + 1; 0 + Z; Z*nc; abs(Z); Z.args; Z.func; Z.free_symbols; Z.atoms(); Z.is_commutative
Trace(Z); Trace(Z).doit(); det(Z); Determinant(Z).doit(); trace(Z); Transpose(Z); Transpose(Z).doit(); Adjoint(Z); Adjoint(Z).doit(); Inverse(Z); Inverse(Z).doit()
Z.adjoint(); Z.transpose(); Z.conjugate(); Z.inverse(); Z.expand(); Z.subs(x, 2); Z.subs(A, B); Z.subs(A, eye(3)); Z.subs(n, 3); Z.xreplace({A: B}); Z.subs(G, H); Z.has(A)
Z[:, 0]; Z[0, :]; Z[:2, :2]; Z[::2, ::2]; Z[1:, 1:]; Z.equals(Z); Z == Z; Z == A; Z != 1; Z.as_coeff_Mul(); Z.as_coeff_mmul(); Z.as_real_imag(); re(Z); im(Z); Z.kind; Z.is_Identity; Z.is_ZeroMatrix
Z.diff(x); Z.diff(A[0, 0]); diff(Z, x); hadamard_power(Z, 2); hadamard_power(Z, y); HadamardPower(Z, 1); Z.applyfunc(sin); Z.applyfunc(Lambda(x, x**2)); DiagMatrix(Z); DiagonalMatrix(Z); DiagonalOf(Z)
block_collapse(Z); block_collapse(Z*Z); Z.is_zero; Z.is_real; bool(Z); Z.as_coeff_add(); Z.as_ordered_terms(); Z.count_ops(); Z.is_Matrix; Z.is_MatrixExpr; Z.is_Mul; Z.is_Add; Z.sort_key(); Z.as_base_exp()
Z.could_extract_minus_sign(); Z.simplify(); Z.as_explicit().T; Z.T.as_explicit(); (Z*Z).as_explicit(); (Z + Z).doit(); (Z*Z).doit(); (Z*Z.I).doit(); (Z.T*Z).T; Z.is_symmetric(); Z.vec(); Z.det(); Z.trace(); Z.permute([1, 0, 2]); Z.blocks; Z.foo; Z.name
"""
BINARY = """
Z + W; Z - W; Z*W; W*Z; Z @ W; Z == W; Z != W; Z.T*W; Z*W.T; Z*W*Z; Z + W + Z; 2*Z + 3*W; x*Z - x*W; Z*(W + Z); (Z + W)*(Z - W); (Z*W)**2; (Z*W).T; (Z*W).I; Z.I*W; Z**2*W**2
MatAdd(Z, W); MatMul(Z, W); MatAdd(Z, W).doit(); MatMul(Z, W).doit(); MatMul(Z, W, evaluate=True); MatAdd(Z, W, evaluate=True); Add(Z, W); Mul(Z, W); Mul(2, Z, W); Mul(Z, x, W); Mul(Z, W, evaluate=False); Add(Z, W, evaluate=False)
HadamardProduct(Z, W); hadamard_product(Z, W); HadamardProduct(Z, W).doit(); KroneckerProduct(Z, W); kronecker_product(Z, W); KroneckerProduct(Z, W).doit(); KroneckerProduct(Z, W).T; KroneckerProduct(Z, W)*KroneckerProduct(W, Z)
Trace(Z*W); Trace(Z + W).doit(); Trace(2*Z*W).doit(); det(Z*W); Determinant(Z*W).doit(); (Z*W)[0, 1]; (Z + W)[i, j]; (Z*W)[i, j]; (Z*W).as_explicit(); (Z + W).as_explicit(); (Z*W).doit(); (Z - W).doit(); (Z*W).expand(); ((Z + W)*Z).expand()
BlockMatrix([[Z, W]]); BlockMatrix([[Z, W], [W, Z]]); BlockMatrix([[Z, W], [W, Z]]).T; block_collapse(BlockMatrix([[Z, W], [W, Z]])**2); BlockDiagMatrix(Z, W); BlockDiagMatrix(Z, W).I; block_collapse(BlockDiagMatrix(Z, W)*BlockDiagMatrix(W, Z)); BlockMatrix([[Z, W], [W, Z]])[0, 1]
Z*W + W*Z; Z*W - W*Z; (Z*W + Z*W).doit(); Z.multiply_elementwise(W); DotProduct(Z, W); Z**W; Z/W; Z.subs(A, W); Eq(Z, W); Z.equals(W); [Z, W].index(W); Tuple(Z, W); (x*Z)*(y*W); (Z*W).args; (Z + W).args; default_sort_key(Z) < default_sort_key(W); Z*x*W*y; Z % W; Z < W
trace(Z*W*Z); Trace(Z.T*W).doit(); (2*Z)*(3*W); MatMul(Z, W, 2, x).doit(); MatMul(MatMul(Z, W), Z).doit(); MatAdd(MatAdd(Z, W), Z).doit(); (Z*W).as_coeff_matrices(); (x*Z*W).as_coeff_mmul(); BlockMatrix([[Z, W]]).blocks; BlockMatrix([[Z], [W]]).shape; BlockMatrix([[Z, W], [W, Z]]).as_explicit()
"""


def split(text):
    return [t.strip() for t in text.replace("\n", ";").split(";") if t.strip()]


CASES = []


def case(code, op="eval", **names):
    CASES.append([op, code, [[k, t] for k, t in names.items()]])


# too slow with symbols in the matrix
HEAVY = ("least_squares", "QR", "exp(M)", "M.exp", "eigenvals", "jordan_form", "diagonalize", "bidiag", "M**-2", "M**5",
         "Rational", "singular", "condition", "pinv", "norm(2)", "hessenberg_d", "M.inv", "M.I", "solve", "cholesky", "is_positive",
         "charpoly", "inverse_", "M**-1", "LDL", "nullspace", "analytic")


ENDLESS = ("Rational", "M.exp", "exp(M)", "bidiag", "jordan_form", "diagonaliz")


def square_for(code):
    if any(h in code for h in ENDLESS):
        return explicit(R.choice([1, 2, 2]), pool=INTS)
    if any(h in code for h in HEAVY) and R.random() < 0.8:
        return explicit(R.choice([1, 2, 2, 3]), pool=R.choice([INTS, RATS]))
    return explicit(R.choice([1, 2, 2]) if any(h in code for h in HEAVY) else None)


def matrix_expr():
    k = R.random()
    if k < 0.5:
        return R.choice(THREE)
    if k < 0.75:
        return R.choice(SYMBOLIC)
    if k < 0.95:
        return R.choice(OTHER)
    return R.choice(THREE + SYMBOLIC) if k < 0.97 else explicit(3)


def expr_for(code):
    """A matrix for a UNARY template: the entries of A**x do not end."""
    z = matrix_expr()
    entries = ("as_mutable", "as_explicit", "[4]")
    return "A" if z == "A**x" and any(e in code for e in entries) else z


def pair():
    k = R.random()
    if k < 0.45:
        return R.choice(THREE), R.choice(THREE)
    if k < 0.75:
        return R.choice(SYMBOLIC), R.choice(SYMBOLIC)
    if k < 0.9:
        return matrix_expr(), matrix_expr()
    return explicit(3), R.choice(THREE)


def cases():
    for code in SPECIAL:
        case(code)
        case(code, "print")
    for code in THREE + SYMBOLIC + OTHER:
        for op in ("eval", "print"):
            case(code, op)
    shaped, square, in_place = split(SHAPED), split(SQUARE), split(IN_PLACE)
    unary, binary = split(UNARY), split(BINARY)
    decks = [
        (3, shaped, lambda c: case(c, M=explicit(R.randint(1, 3), R.randint(1, 4), pool=INTS if any(h in c for h in HEAVY) else None))),
        (4, square, lambda c: case(c, M=square_for(c))),
        (1, in_place, lambda c: case(f"[{c}, M]", M=explicit(R.randint(1, 3), R.randint(1, 3)))),
        (5, unary, lambda c: case(c, Z=expr_for(c))),
        (4, binary, lambda c: case(c, **dict(zip("ZW", pair())))),
        (1, ["M"], lambda c: case(c, "print", M=explicit(R.randint(1, 3), R.randint(1, 4)))),
        (1, split("Z*W; Z + W; Z*W.T; (Z + W)*Z; x*Z - W; Trace(Z*W); Z**2*W; HadamardProduct(Z, W); (Z*W)[i, j]; KroneckerProduct(Z, W)"),
         lambda c: case(c, "print", **dict(zip("ZW", pair())))),
        (2, split("M + N; M - N; M*N; M @ N; M == N; M.T*N; N*M; M.multiply_elementwise(N); M.row_join(N); M.col_join(N); M.dot(N); M.cross(N); M.solve(N); M.LUsolve(N); M.equals(N); [M.row_join(N), type(M*N)]; "
                  "M.gauss_jordan_solve(N); M.QRsolve(N); M.pinv_solve(N); kronecker_product(M, N); hadamard_product(M, N); MatMul(M, N); MatAdd(M, N); MatMul(M, N).doit(); MatAdd(M, N).doit(); M*A*N; M + A + N; Matrix([[M, N]]); diag(M, N); M.col_insert(1, N); M.row_insert(1, N)"),
         lambda c: case(c, M=explicit(3, R.choice([3, 3, 2, 1])), N=explicit(3, R.choice([3, 3, 1, 2])))),
    ]
    filled = []
    for weight, deck, make in decks:
        order = []
        for _ in range(int(COUNT * weight / 21)):
            if not order:
                order = R.sample(deck, len(deck))
            make(order.pop())
    return filled


# ---------------------------------------------------------------------------
# answers

class Skip(Exception):
    pass


class Endless(BaseException):
    pass


def timeout(*_):
    raise Endless


def enc(e):
    return _Text()._print(e)


def text(v):
    """An answer, with the class of each matrix."""
    if isinstance(v, MatrixBase) and not isinstance(v, Basic):
        if v.atoms(sp.Dummy):
            raise Skip
        return {"str": enc(v)}
    if isinstance(v, Basic):
        if v.atoms(sp.Dummy):
            raise Skip
        return {"str": enc(v)}
    if v is None or isinstance(v, (bool, int, float)):
        return value(v)
    if isinstance(v, str):
        return {"str": "'" + v}
    if isinstance(v, (list, tuple)):
        return {"list": [text(e) for e in v]}
    if isinstance(v, dict):
        return {"list": [{"list": [text(k), text(e)]} for k, e in v.items()]}
    if isinstance(v, (set, frozenset)):
        return {"list": sorted((text(e) for e in v), key=json.dumps)}
    if isinstance(v, type):
        return {"str": f"class {v.__name__}"}
    if isinstance(v, Kind):
        return {"str": f"kind {v}"}
    raise Skip


BASE = {}  # the names of PRELUDE


def run(op, code, names):
    vec = {"op": op, "args": [{"str": code}], "params": {"names": names}}
    fresh_state()
    signal.setitimer(signal.ITIMER_VIRTUAL, LIMIT)
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("error", sp.utilities.exceptions.SymPyDeprecationWarning)
            if not BASE:
                for name, source in PRELUDE:
                    BASE[name] = parse_expr(source, BASE, transformations=())
            scope = dict(BASE)
            for name, source in names:
                scope[name] = parse_expr(source, scope, transformations=())
            v = parse_expr(code, scope, transformations=())
            if op == "str":
                vec["out"] = {"str": sp.sstr(v)}
            elif op == "print":
                if isinstance(v, Basic) and v.atoms(sp.Dummy):
                    return None
                vec["out"] = {"list": [{"str": f(v)} for f in (sp.sstr, sp.srepr, sp.latex)]}
            else:
                vec["out"] = text(v)
    except (Skip, Endless, sp.utilities.exceptions.SymPyDeprecationWarning):
        return None
    except RecursionError:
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
    write("matrices", kept, __doc__.split("\n\n")[0].replace("\n", " "))


if __name__ == "__main__":
    if "--child" in sys.argv:
        child()
    elif os.environ.get("PYTHONHASHSEED") == "0":
        main()
    else:
        sys.exit(subprocess.call([sys.executable, __file__],
                                 env=dict(os.environ, PYTHONHASHSEED="0")))
