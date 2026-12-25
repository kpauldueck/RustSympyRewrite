"""Generate test vectors for Python code that uses scipy.

    python oracle/gen_diff_scipy_code.py

Writes oracle/diff/scipy_code.json, as `gen_diff_numpy_code.py` does for numpy:
what Python prints for `repr` of the last expression of each line of `CODE`,
or the class of the error (`crates/rsympy/tests/numpy_code.rs` replays both).

Run with a Python that has scipy, or nothing is written.
"""

import os
import pathlib
import sys

os.environ["NPY_DISABLE_CPU_FEATURES"] = "X86_V3 X86_V4 AVX512_ICL AVX512_SPR"
sys.path += [str(pathlib.Path(__file__).with_name(d)) for d in (".numpy", ".scipy")]

try:
    import scipy  # noqa: F401
except ImportError:
    print("scipy is not here: the vectors stay as they are")
    sys.exit(0)

import gen_diff_numpy_code

OUT = pathlib.Path(__file__).with_name("diff") / "scipy_code.json"
BEFORE = """
import numpy as np
import scipy
import scipy.stats
from sympy import *
from sympy.abc import x, y, z, n
from sympy.stats import *
from scipy import sparse, special, integrate, optimize
a = sparse.csr_matrix([[1, 2], [0, 4]])
b = sparse.csc_matrix([[0, 1.5], [2, 0]])
c = sparse.coo_matrix([[1j, 0], [0, 1]])
f = np.array([1.5, 2.0, 0.25])
r = np.random.RandomState(7)
"""

# (the last digits of the functions that scipy takes from AMOS and Boost can
# differ: see `gen_diff_scipy_special.py`; `;` stands between statements; the last is an expression)
CODE = """
scipy.__version__
scipy.version.version
scipy.constants.golden_ratio
special.gamma(0.5)
special.gamma(3)
special.gamma(f)
special.gamma([1, 2, 3])
special.erf(f)
special.jv(1, f)
special.jv([[0], [1]], f)
special.spherical_jn(0, 1.5)
special.spherical_yn(2, f)
special.sici(1.5)
special.fresnel(f)[0]
special.airy(1.0)
special.lambertw(1.0)
special.lambertw([1, -0.1], -1)
special.zeta(3)
special.zeta(3, 2)
special.polygamma(1, 2.0)
special.polygamma(1, f)
special.factorial(5)
special.factorial(-1)
special.eval_legendre(3, 0.5)
special.eval_legendre(3, [0.5, 0.25])
special.eval_jacobi(2, 1.0, 0.5, 0.3)
special.betainc(2, 2.0, 0.5)
special.gamma(x)
special.gamma()
a
b
c
a.shape, a.dtype, a.nnz, a.format
c.dtype
a.todense()
a.toarray()
(a*b).todense()
a*b
a@a
b*b
c*c
a*c
a + b
(a + b).toarray()
a - a
(a - b).toarray()
2*a
(2*a).toarray()
a/2
-a
a.T
b.T
c.T
a.conjugate().transpose()
c.conj().toarray()
a**2
(a**3).toarray()
a**0
a[0, 1]
a[1, 1], a[1, 0]
c[0, 0]
l = sparse.lil_matrix((2, 3)); l[0, 1] = 5; l
l = sparse.lil_matrix((2, 3)); l[0, 1] = 5; l.todense()
sparse.coo_matrix(([1, 2, 3], ([0, 1, 1], [0, 1, 1])), shape=(2, 3)).toarray()
sparse.eye(3)
sparse.eye(3).toarray()
sparse.eye(2, 3, format='csr').toarray()
sparse.kron(a, b)
sparse.kron(a, b).toarray()
sparse.kron(sparse.eye(3), sparse.eye(3))
sparse.kron(a, b, 'csr')
isinstance(a, sparse.spmatrix), sparse.issparse(a), sparse.issparse(f)
a*np.array([1, 2])
a.tocoo()
a.tocsc()
(a != a).nnz
a.trace()
a.sum()
a.diagonal()
from scipy.sparse.linalg import inv; inv(b)
from scipy.sparse.linalg import inv; inv(b).toarray()
a*sparse.eye(3)
a + sparse.eye(3)
a + 1
integrate.quad(lambda t: t**2, 0, 1)
integrate.quad(np.exp, -np.inf, 0)
integrate.quad(lambda t, k: k*t, 0, 1, args=(3,))
integrate.quad(lambda t: t, 1, 0)
integrate.quad(lambda t: t, 1, 1)
integrate.nquad(lambda s, t: s*t, [[0, 1], [0, 2]])
integrate.nquad(lambda s, t: s*t, [lambda t: [0, t], [0, 2]])
optimize.brentq(lambda t: t**2 - 2, 0, 2)
optimize.brentq(lambda t: t**2 + 2, 0, 2)
optimize.newton(lambda t: t**2 - 2, 1.0)
optimize.newton(lambda t: t**2 - 2, 1.0, lambda t: 2*t)
optimize.newton(lambda t: t**2 + 2, 1.0)
scipy.stats.norm.rvs(size=3, random_state=r)
scipy.stats.norm.rvs(1, 2, size=(2, 2), random_state=r)
scipy.stats.norm.rvs(random_state=5)
scipy.stats.norm.rvs(loc=1, scale=-1, random_state=r)
np.random.seed(3); scipy.stats.expon.rvs(scale=2, size=3)
scipy.stats.uniform.rvs(1, 2, size=3, random_state=r)
scipy.stats.cauchy.rvs(size=4, random_state=r)
scipy.stats.chi2.rvs(3, size=3, random_state=r)
scipy.stats.gamma.rvs(2.5, 0, 2, size=3, random_state=r)
scipy.stats.lognorm.rvs(s=0.5, loc=0, scale=2.0, size=3, random_state=r)
scipy.stats.pareto.rvs(3, size=3, random_state=r)
scipy.stats.t.rvs(4, size=3, random_state=r)
scipy.stats.beta.rvs(2, 3, size=3, random_state=r)
scipy.stats.beta.rvs(2, size=3, random_state=r)
scipy.stats.geom.rvs(0.25, size=5, random_state=r)
scipy.stats.geom.rvs(0.25, random_state=r)
scipy.stats.logser.rvs(0.5, size=5, random_state=r)
scipy.stats.nbinom.rvs(5, 0.5, size=5, random_state=r)
scipy.stats.poisson.rvs(3, size=5, random_state=r)
scipy.stats.poisson.rvs(-3, size=5, random_state=r)
scipy.stats.skellam.rvs(1, 2, size=5, random_state=r)
scipy.stats.yulesimon.rvs(2, size=5, random_state=r)
scipy.stats.zipf.rvs(3, size=5, random_state=r)
scipy.stats.rv_discrete(values=([1, 2, 5], [0.25, 0.25, 0.5])).rvs(size=6, random_state=r)
scipy.stats.rv_discrete(values=([1, 2, 5], [0.25, 0.25, 0.4])).rvs(size=6, random_state=r)
scipy.stats.multivariate_normal.rvs([1, 2], [[2, 0], [0, 1]], size=2, random_state=r)
scipy.stats.multivariate_normal.rvs(0.5, 2, random_state=r)
scipy.stats.dirichlet.rvs([1, 2, 3], size=2, random_state=r)
scipy.stats.multinomial.rvs(5, [0.5, 0.25, 0.25], size=2, random_state=r)
scipy.stats.wishart.rvs(4, [[2, 1], [1, 3]], size=2, random_state=r)
scipy.stats.wishart.rvs(4, [[2, 1], [1, 3]], random_state=r)
scipy.stats.matrix_normal.rvs(np.zeros((2, 2)), [[1, 0], [0, 1]], [[2, 1], [1, 2]], size=2, random_state=r)
sample(Normal('X', 0, 1), seed=3)
sample(Normal('X', 0, 1), size=(2, 2), seed=3)
sample(ChiNoncentral('X', 2, 1), seed=3)
sample(Gamma('X', 2, 1), size=3, seed=3)
sample(Beta('X', 2, 1), size=3, seed=3)
sample(StudentT('X', 2), size=3, seed=3)
sample(Exponential('X', 2), size=3, seed=3)
sample(Triangular('X', 0, 3, 1), size=2, seed=3)
sample(Logistic('X', 1, 1), size=1, seed=3)
sample(Poisson('X', 2), size=5, seed=3)
sample(Geometric('X', Rational(1, 3)), size=5, seed=3)
sample(Die('X', 6), size=5, seed=3)
sample(Bernoulli('X', 0.25), size=5, seed=3)
sample(Binomial('X', 5, 0.25), size=5, seed=3)
sample(Hermite('X', 1, 2), size=3, seed=3)
sample(MultivariateNormal('X', [0, 1], [[1, 0], [0, 1]]), size=2, seed=3)
sample(Multinomial('X', 5, 0.25, 0.75), size=2, seed=3)
np.random.seed(3); sample(Wishart('W', 3, [[2, 1], [1, 2]]))
lambdify(x, gamma(x))(2.5)
lambdify(x, erf(x)*besselj(1, x))(f)
lambdify(x, Integral(exp(-x**2), (x, 0, 1)) + x)(1)
lambdify(x, Integral(x*y, (x, 0, 1), (y, 0, 2)))(1)
lambdify(x, polygamma(1, x))(2.0)
lambdify(x, LambertW(x))(1.0)
lambdify(x, airyai(x) + airybiprime(x))(1.0)
lambdify(x, Si(x) + Ci(x))(1.0)
lambdify(x, fresnels(x))(1.0)
lambdify(x, legendre(3, x), 'scipy')(0.5)
lambdify((n, x), hermite(n, x), 'scipy')(3, 0.5)
lambdify((x, y), beta(x, y), 'scipy')(3, 0.5)
lambdify(x, jn(1, x), 'scipy')(1.5)
lambdify(x, zeta(x), 'scipy')(3.0)
from sympy.codegen.scipy_nodes import cosm1; lambdify(x, cosm1(x), 'scipy')(1e-9)
lambdify(x, GoldenRatio*x, 'scipy')(1)
lambdify([], SparseMatrix([[1, 0], [0, 2]]), 'scipy')()
lambdify([], SparseMatrix([[1, 0], [0, 2]]), 'scipy')().toarray()
jn_zeros(1, 4, method='scipy')
from sympy.physics.quantum.matrixutils import *; to_scipy_sparse(Matrix([[1, 2], [3, 4]]))
from sympy.physics.quantum.matrixutils import *; matrix_tensor_product(a, b)
from sympy.physics.quantum.matrixutils import *; matrix_dagger(c).toarray()
from sympy.physics.quantum.matrixutils import *; matrix_zeros(2, 2, format='scipy.sparse')
from sympy.physics.quantum.matrixutils import *; matrix_eye(2, format='scipy.sparse')
from sympy.physics.quantum.gate import X; from sympy.physics.quantum.represent import represent; represent(X(0), nqubits=2, format='scipy.sparse').toarray()
from sympy.physics.quantum.gate import X, Y, Z; from sympy.physics.quantum.identitysearch import *; is_scalar_sparse_matrix((X(0), Y(0), Z(0)), 1, False)
from sympy.physics.quantum.gate import X, Y; from sympy.physics.quantum.identitysearch import *; is_scalar_sparse_matrix((X(0), Y(0)), 1, False)
from sympy.physics.quantum.gate import X; from sympy.physics.quantum.identitysearch import *; is_scalar_sparse_matrix((X(0), X(0)), 1, True)
from sympy.physics.quantum.gate import X, Y, Z; from sympy.physics.quantum.identitysearch import *; is_scalar_matrix((X(0), Y(0), Z(0)), 1, True)
from sympy.physics.quantum.density import Density, entropy; from sympy.physics.quantum.spin import JzKet; from sympy.physics.quantum.represent import represent; entropy(represent(Density([JzKet(S.Half, S.Half), 0.5], [JzKet(S.Half, -S.Half), 0.5]), format='scipy.sparse'))
"""

if __name__ == "__main__":
    gen_diff_numpy_code.write(OUT, BEFORE, CODE)
