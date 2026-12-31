"""Generate test vectors for Python code that uses numpy.

    python oracle/gen_diff_numpy_code.py

Writes oracle/diff/numpy_code.json: for each line of `CODE`, what Python prints
for `repr` of its last expression, or the class of the error. rsympy runs the
same code with its own numpy (`crates/rsympy/tests/numpy_code.rs`).

Run with a Python that has numpy, or nothing is written. (numpy's own fast
versions of functions are switched off: see `gen_diff_numpy.py`.)
"""

import json
import os
import pathlib
import sys
import warnings

os.environ["NPY_DISABLE_CPU_FEATURES"] = "X86_V3 X86_V4 AVX512_ICL AVX512_SPR"

try:
    import numpy  # noqa: F401
except ImportError:
    print("numpy is not here: the vectors stay as they are")
    sys.exit(0)

OUT = pathlib.Path(__file__).with_name("diff") / "numpy_code.json"
BEFORE = """
import numpy as np
from sympy import *
from sympy.abc import x, y, z
a = np.array([[1, 2], [3, 4]])
f = np.array([1.5, -2.0, 0.25])
s = np.array([x, y, 2*x])
"""

# (`;` stands between statements; the last is an expression)
CODE = """
a
f
s
str(a)
str(f)
str(s)
a.shape, a.ndim, a.size, a.dtype
a.T
a + 1
a * 2.0
a / 2
a // 2
a % 2
a ** 2
2 ** a
-a
a @ a
a @ [1, 2]
a == 2
a != a.T
a < 3
f > 0
s + 1
s * x
x * s
x + a
1 / s
s ** 2
s - s
s == x
x == s
s[0] == x
a[0]
a[0, 1]
a[:, 1]
a[-1, ::-1]
a[a > 1]
a[[0, 0], [1, 0]]
a[None].shape
a[..., 0]
type(a[0, 1])
type(f[0])
type(f)
f[0]
f[0] + 1
f[0] * x
x * f[0]
f[0] == 1.5
a[0, 0] == 1
a[0, 0] / 2
a[0, 0] + 1
int(a[0, 0])
float(f[1])
str(f[0])
repr(a[0, 0])
abs(f)
abs(f[1])
round(f[0])
list(a)
list(f)
f.tolist()
len(a)
[i for i in f]
sum(f)
max(f), min(f)
np.sum(a), np.sum(a, axis=0), a.sum(axis=1)
np.prod(a), np.mean(a), np.std(a), np.var(a)
a.max(), a.min(axis=0), a.argmax()
np.sin(f)
np.exp(1)
np.cos(0.5)
np.log(2)
np.sqrt(a)
np.sin(s)
np.exp(s)
np.cos(Matrix([[x, y]]))
np.array([1, 2.5])
np.array([1, 2], dtype=float)
np.array([1, 2], dtype='float32')
np.array([1 + 2j, 3])
np.array([True, False])
np.array([])
np.array(5)
np.array([[1, 2], [3]], dtype=object)
np.array([x, 1.5, 2])
np.array(Matrix([[x, 1], [2, y]]))
np.array(Matrix([[1, 2], [3, 4]]))
np.array(Matrix([[1, 2], [3, 4]])).astype(float)
np.array(Matrix([[1, 2], [3, 4]]), dtype=np.float64)
np.array(Array([1, 2]))
np.array((1, 2, 3))
np.array(range(4))
np.arange(5)
np.arange(0, 1, 0.25)
np.arange(1, 4, dtype=float)
np.linspace(0, 1, 5)
np.linspace(0, 1, 4)
np.zeros(3), np.ones((2, 2)), np.eye(2), np.identity(2)
np.zeros((2, 2), dtype=int)
np.full((2, 2), 7)
np.full(2, x)
np.empty((1, 2), dtype=object)
np.zeros_like(a), np.ones_like(f)
np.dot(a, a), np.dot(f, f)
np.dot([x, y], [1, 2])
np.kron(a, np.eye(2))
np.outer(f, [1, 2])
np.trace(a), a.trace()
np.diag([1, 2]), np.diag(a)
np.diagonal(a), np.diagflat([1, 2])
np.transpose(a)
np.reshape(a, (4,)), a.reshape(1, -1), a.ravel(), a.flatten()
np.concatenate([a, a]), np.vstack([f, f]), np.hstack([f, f]), np.stack([f, f], axis=1)
np.where(f > 0, f, 0)
np.where(a > 1)
np.select([f > 1, f < 0], [f, -f], default=10)
np.allclose(f, f + 1e-9), np.isclose(f, 1.5), np.array_equal(a, a)
np.isnan(np.array([np.nan, 1.0])), np.isinf(np.inf), np.isfinite(1.0)
np.pi, np.e, np.inf, np.nan, np.euler_gamma
np.all(a > 0), np.any(a > 3)
np.count_nonzero(a)
np.real(np.array([1 + 2j])), np.imag(1 + 2j), np.conjugate(np.array([1 + 2j]))
np.linalg.norm(f), np.linalg.det(a), np.linalg.matrix_rank(a)
np.linalg.solve(a, [1, 2])
np.linalg.inv(a)
np.linalg.matrix_power(a, 3)
np.einsum('ij,jk', a, a), np.einsum('ii', a)
np.multiply.reduce(a), np.add.reduce(a), np.add.reduce(a, axis=1)
np.maximum(f, 0), np.minimum(1, f), np.maximum.reduce([1, 5, 2])
np.logical_and.reduce((f > 0, f < 1)), np.logical_or(f > 0, f < 1), np.logical_not(f > 0)
np.multiply.outer([1, 2], [3, 4])
np.vectorize(lambda t: t + 1)(a)
np.vectorize(lambda t, u: t*u)(f, 2)
np.vectorize(lambda t: 2*t)(3)
np.fromfunction(lambda i, j: i + j, (2, 2))
list(np.ndenumerate(a))
list(np.ndindex(2, 2))
np.finfo(float).eps, np.finfo(np.float32).nmant, np.finfo(float).max
np.float64(2), np.float64(1.5) * 2, np.int32(3), np.int64(3) + 2, np.complex128(1 + 2j), np.float32(0.1)
np.float32(0.1) + np.float64(0.1), np.float32(0.1) + 1.5, np.int8(100) + 1
type(np.float32(1) + 1), type(np.int32(1) + np.int64(1)), type(np.int64(1) / 2)
np.float64(1) == 1, np.float64(1) < 2, np.int64(3) == Integer(3), Integer(3) == np.int64(3)
isinstance(np.float64(1), float), isinstance(np.int64(1), int), isinstance(a, np.ndarray), isinstance(a[0, 0], np.integer), isinstance(f[0], np.floating)
isinstance(x, np.ndarray), isinstance(np.float64(1), np.number), isinstance([1], np.ndarray)
np.dtype(float), np.dtype('int32'), a.dtype == int, a.dtype == np.int64, s.dtype == object, a.dtype.kind, f.dtype.name
hasattr(a, 'shape'), hasattr(a, 'foo'), hasattr(np.float64(1), 'dtype')
bool(np.array([1])), bool(np.array(0))
bool(a)
a[5]
a @ f
a + f
np.array([[1, 2], [3]])
np.array(x)
np.array(x).item()
float(np.array(2.5)), int(np.array(3))
b = a.copy(); b[0, 0] = 9; b, a
b = a.copy(); b[0] = [7, 8]; b
b = a.copy(); b[b > 2] = 0; b
b = a[0]; b[0] = 5; r = a.copy(); a[0, 0] = 1; r
b = a.copy(); b += 1; b
b = np.zeros(2); b[0] = 3; b
b = np.empty(2, dtype=object); b[0] = x; b
Matrix(a)
Matrix(f)
Matrix(s)
Matrix([a[0], a[1]])
ImmutableMatrix(a)
SparseMatrix(a)
Matrix(np.array([[1.5, 2], [3, 4]]))
Matrix([[1, 2], [3, 4]]) * a
a * Matrix([[1, 2], [3, 4]])
a + Matrix([[1, 2], [3, 4]])
Matrix([[1, 2], [3, 4]]) + a
Matrix([[1, 2], [3, 4]]) - np.eye(2)
Matrix([[1, 2], [3, 4]]) * 1.0 == Matrix(a)
Array(a), Array(s)
sympify(a)
sympify(np.array(1)), sympify(np.array(1.5))
sympify(np.float64(1.5)), sympify(np.int64(2)), sympify(np.complex128(1 + 2j)), sympify(np.float32(0.1)), sympify(np.bool_(True))
srepr(sympify(np.float32(0.1))), srepr(sympify(np.float64(0.1))), srepr(sympify(np.float16(0.1)))
x + np.float64(1.5), x * np.int64(2), np.int64(2) * x, x ** np.int64(2), np.float64(2) ** x
Rational(1, 2) + np.int64(1), Float(1.5) * np.float32(2)
sqrt(np.int64(4)), sin(np.float64(0.5)), Max(np.int64(1), 2)
x.subs(x, np.int64(3)), (x + y).subs({x: np.float64(1.5), y: 1})
lambdify(x, sin(x) + 1, 'numpy')(f)
lambdify(x, sin(x) + 1)(f)
lambdify(x, sin(x) + 1, 'numpy')(0.5)
lambdify(x, x**2)(3)
lambdify((x, y), Matrix([[x, y], [y, x]]))(1, 2)
lambdify((x, y), Matrix([[x, y], [y, x]]), 'numpy')(1.5, 2)
lambdify(x, Piecewise((x, x > 0), (-x, True)), 'numpy')(f)
lambdify(x, Max(x, 0), 'numpy')(f)
lambdify(x, exp(-x**2)*pi, 'numpy')(f)
lambdify(x, [x, x + 1], 'numpy')(f)
lambdify(x, (x > 1) & (x < 2), 'numpy')(f)
lambdify(x, x*I, 'numpy')(f)
lambdify(x, Heaviside(x), 'numpy')(f)
lambdify(x, sqrt(x), 'numpy')(4)
lambdify(x, Abs(x) + sign(x), 'numpy')(f)
lambdify(x, 1/x, np)(f)
matrix2numpy(Matrix([[1, x]]))
list2numpy([x, y, 1])
symarray('b', 3), symarray('c', (2, 2))
np.matrix([[1, 2], [3, 4]]), np.matrix(a) * np.matrix(a), np.matrix(a).T
np.matrix([[1, 2]]) + 1, np.matrix(a) ** 2
np.array([1, 2, 3]) @ np.array([1, 2, 3])
np.block([[a, a], [a, a]])
np.sort([3, 1, 2]), np.argsort([3, 1, 2])
np.cumsum([1, 2, 3])
np.round(f), np.round(2.567, 2), np.floor(f), np.ceil(f), np.trunc(f)
np.sign(f), np.power(2, f), np.mod(5, 3), np.arctan2(1, 2), np.hypot(3, 4)
np.logaddexp(1, 2), np.logaddexp2(1, 2), np.expm1(0.1), np.log1p(0.1), np.log2(8), np.log10(1000)
np.heaviside(f, 0.5), np.sinc(f), np.square(a), np.reciprocal(2.0)
np.deg2rad(180), np.rad2deg(np.pi), np.radians(90), np.degrees(1)
np.clip(f, 0, 1), np.tile([1, 2], 2), np.repeat([1, 2], 2), np.resize([1, 2], 3)
np.meshgrid([1, 2], [3, 4])
np.expand_dims(f, 0), np.squeeze([[1]]), np.atleast_1d(1), np.atleast_2d(f)
np.array([1e10, 1.0]), np.array([1e-10, 1.0]), np.array([0.1, 0.123456789])
np.array([[1.5, 2.25], [100.0, 3.0]])
np.arange(2000)
np.array([1, 2], dtype=np.uint8) - 3
np.array(['a'], dtype=object)
np.sum([x, y, z]), np.prod([x, y])
np.add(s, 1), np.multiply(s, s), np.negative(s), np.absolute(s), np.conjugate(s)
s.dot([1, 2, 3]), s.sum(), s.reshape(3, 1)
np.array([x, y]).dot(np.array([y, x]))
np.array([Rational(1, 2), 1]).astype(float)
np.array([x]).astype(float)
np.sin(np.array(['a'], dtype=object))
f.astype(int), a.astype(complex), a.astype('float32')
np.isscalar(1.5), np.isscalar(np.float64(1)), np.isscalar(a), np.isscalar(x)
np.random.seed(0); np.random.random(2)
np.random.seed(0); np.random.rand(2, 2), np.random.randn(2), np.random.randint(0, 10, 3), np.random.uniform(-1, 1)
np.random.default_rng(5).normal(size=2), np.random.default_rng(5).random()
diff(x**2, x).subs(x, f[0])
np.testing.assert_allclose([1.0], [1.0 + 1e-9])
np.testing.assert_allclose([1.0], [1.1])
np.testing.assert_array_equal(a, a)
from mpmath import mp; mp.re(np.float64(-2)), mp.sqrt(np.float32(0.1)), mp.sin(np.int64(2))
from mpmath import mp; mp.im(mp.sqrt(np.complex128(-1-0j))), mp.exp(np.float64(1))
from mpmath import mp; mp.mpf(np.int32(3))
from mpmath import mp; mp.mpf(np.float32(0.1))
from mpmath import mp; mp.fsum([np.float64(0.5), 1]), mp.findroot(mp.cos, np.float64(1.5))
"""


def answers(before_all, line):
    """What the last expression of the line gives."""
    scope = {}
    exec(before_all, scope)
    *before, last = line.split("; ")
    try:
        for code in before:
            exec(code, scope)
        return repr(eval(last, scope))
    except Exception as e:
        return {"error": type(e).__name__}


def write(path, before, code):
    warnings.simplefilter("ignore")
    lines = code.strip().split("\n")
    out = {"before": before.strip().split("\n"), "code": [[line.split("; "), answers(before, line)] for line in lines]}
    rows = ",\n".join(json.dumps(row) for row in out["code"])
    path.write_text('{"before": ' + json.dumps(out["before"]) + ',\n"code": [\n' + rows + "\n]}\n")


if __name__ == "__main__":
    write(OUT, BEFORE, CODE)
