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
import warnings
def heard(f, *filters):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter('always')
        for kind, category in filters:
            warnings.simplefilter(kind, category)
        got = f()
    return got, [(v.category.__name__, str(v.message)) for v in w]
grow = lambda **kw: integrate.odeint(lambda u, t: u**2, 1.0, [0, 0.5, 2, 3], **kw)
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
rob = lambda t, u: [-0.04*u[0] + 1e4*u[1]*u[2], 0.04*u[0] - 1e4*u[1]*u[2] - 3e7*u[1]**2, 3e7*u[1]**2]; s = integrate.solve_ivp(rob, (0, 40), [1, 0, 0], method='LSODA'); (s.nfev, s.njev, s.nlu, len(s.t), np.round(s.y[:, -1], 6))
rob = lambda t, u: [-0.04*u[0] + 1e4*u[1]*u[2], 0.04*u[0] - 1e4*u[1]*u[2] - 3e7*u[1]**2, 3e7*u[1]**2]; s = integrate.solve_ivp(rob, (0, 40), [1, 0, 0], method='BDF'); (s.nfev, s.njev, s.nlu, len(s.t), np.round(s.y[:, -1], 6))
rob = lambda t, u: [-0.04*u[0] + 1e4*u[1]*u[2], 0.04*u[0] - 1e4*u[1]*u[2] - 3e7*u[1]**2, 3e7*u[1]**2]; s = integrate.solve_ivp(rob, (0, 40), [1, 0, 0], method='Radau'); (s.nfev, s.njev, s.nlu, len(s.t), np.round(s.y[:, -1], 6))
integrate.solve_ivp(lambda t, u: -u, (0, 1), [1.0])
integrate.solve_ivp(lambda t, u: -u, (1, 0), [1.0], method='RK23').t
integrate.solve_ivp(lambda t, u: -u, (0, 1), [1.0], method='DOP853', rtol=1e-10, atol=1e-12).nfev
integrate.solve_ivp(lambda t, u: 1j*u, (0, 1), [1.0 + 0j]).y[:, -1]
integrate.solve_ivp(lambda t, u: -u, (0, 1), [1]).y.dtype
integrate.solve_ivp(lambda t, u: -u, (0, 1), [1.0], t_eval=[0, 0.5, 1]).t
integrate.solve_ivp(lambda t, u: -u, (0, 1), [1.0], t_eval=[0, 0.5, 2])
integrate.solve_ivp(lambda t, u: -u, (0, 1), [1.0], max_step=-1)
integrate.solve_ivp(lambda t, u: -u, (0, 1), [1.0], first_step=5)
integrate.solve_ivp(lambda t, u: -u, (0, 1), 1.0)
integrate.solve_ivp(lambda t, u: -u, (0, 1), [1.0], args=5)
integrate.solve_ivp(lambda t, u, k: -k*u, (0, 1), [1.0], args=(2,)).nfev
integrate.solve_ivp(lambda t, u: -u, (0, 1), [1.0], atol=[1, 2])
s = integrate.solve_ivp(lambda t, u: [u[1], -u[0]], (0, 10), [0, 1], events=lambda t, u: u[0]); np.round(s.t_events[0], 2)
ev = [lambda t, u: u[1]]; s = integrate.solve_ivp(lambda t, u: [u[1], -u[0]], (0, 10), [0, 1], events=ev, dense_output=True); (np.round(s.sol(1.5), 3), s.sol.t_min, s.sol.t_max, s.sol.n_segments)
s = integrate.solve_ivp(lambda t, u: [u[1], -u[0]], (0, 1), [0, 1], dense_output=True, method='BDF').sol; np.round(s([0.1, 0.2, 0.9]), 3)
q = integrate.RK45(lambda t, u: -u, 0, [1.0], 1); q.step(); (q.t, q.status, q.step_size, q.nfev, q.direction, q.n)
q = integrate.RK45(lambda t, u: -u, 0, [1.0], 1); q.step(); q.dense_output()(q.t/2)
q = integrate.Radau(lambda t, u: -u, 0, [1.0], 1); q.step(); (q.status, q.nfev, q.njev, q.nlu, q.J, q.h_abs)
q = integrate.BDF(lambda t, u: -u, 0, [1.0], 1); q.step(); (q.status, q.nfev, q.njev, q.nlu, q.order)
q = integrate.LSODA(lambda t, u: -u, 0, [1.0], 1); q.step(); (q.status, q.nfev, q.njev)
integrate.odeint(lambda u, t: -u, 1.0, [0, 1, 2]).shape
np.round(integrate.odeint(lambda u, t: [u[1], -u[0]], [0, 1], [0, 1, 2]), 6)
integrate.odeint(lambda u, t: -u, 1.0, [0, 1, 2], full_output=True)[1]['nst']
sorted(integrate.odeint(lambda u, t: -u, 1.0, [0, 1, 2], full_output=True)[1])
integrate.odeint(lambda u, t: -u, 1.0, [0, 1, 2], full_output=True)[1]['message']
integrate.odeint(lambda u, t: [1, 2, 3], [1.0, 2.0], [0, 1])
integrate.odeint(lambda u, t: -u, [1.0], [0, 1, 0.5])
integrate.odeint(lambda u, t: -u, [1.0], [0, 1], rtol=[1, 2])
np.round(integrate.odeint(lambda u, t, k: -k*u, [1.0], [0, 1], args=(2,)), 6)
integrate.trapezoid([1, 2, 3])
integrate.trapezoid([1, 2, 3], dx=2)
integrate.trapezoid([1, 2, 3], x=[4, 6, 8])
integrate.trapezoid(np.arange(6).reshape(2, 3), axis=0)
integrate.simpson([1, 2, 3, 4])
integrate.simpson([1, 4, 9, 16, 25], x=[1, 2, 3, 4, 5])
integrate.simpson([1, 4, 9], x=[1, 2, 4])
integrate.cumulative_trapezoid([1, 2, 3, 4], initial=0)
integrate.cumulative_trapezoid([1, 2, 3, 4], [1, 2, 4, 8])
integrate.cumulative_trapezoid([1, 2, 3, 4], initial=5)
integrate.cumulative_simpson([1, 4, 9, 16], dx=1)
integrate.romb([0, 1, 4, 9, 16])
integrate.romb([0, 1, 4, 9])
np.round(integrate.dblquad(lambda y, x: x*y**2, 0, 2, 0, 1)[0], 10)
np.round(integrate.dblquad(lambda y, x: x*y, 0, 1, lambda x: x, lambda x: 2*x)[0], 10)
np.round(integrate.tplquad(lambda z, y, x: x*y*z, 1, 2, 2, 3, 0, 1)[0], 10)
np.round(integrate.nquad(lambda x, y: x + y, [[0, 1], [0, 2]])[0], 10)
optimize.fsolve(lambda v: v**2 - 2, 1.0)
optimize.fsolve(lambda v: [v[0]*np.cos(v[1]) - 4, v[1]*v[0] - v[1] - 5], [1, 1])
optimize.fsolve(lambda v: v**2 - 2, 1.0, full_output=True)[2:]
optimize.fsolve(lambda v: v**2 - 2, 1.0, full_output=True)[1]['nfev']
optimize.fsolve(lambda v, a: v**2 - a, 1.0, args=(9,))
optimize.fsolve(lambda v: [1, 2, 3], [1, 1])
optimize.fsolve(lambda v: [v[0] - 1], [1, 1])
optimize.root(lambda v: [v[0] + v[1] - 3, v[0] - v[1] - 1], [0, 0]).x
optimize.root(lambda v: [v[0] + v[1] - 3, v[0] - v[1] - 1], [0, 0]).success
np.round(optimize.root(lambda v: [v[0]**2 - 4, v[1] - 1], [1, 0], method='lm').x, 8)
optimize.root(lambda v: v, 1.0, method='bad')
optimize.brentq(lambda v: v**2 - 2, 0, 2)
optimize.brenth(lambda v: v**2 - 2, 0, 2)
optimize.bisect(lambda v: v**2 - 2, 0, 2)
optimize.ridder(lambda v: v**2 - 2, 0, 2)
optimize.toms748(lambda v: v**2 - 2, 0, 2)
optimize.brentq(lambda v: v**2 + 2, 0, 2)
optimize.brentq(lambda v: v**2 - 2, 0, 2, xtol=0)
optimize.brentq(lambda v: v**2 - 2, 0, 2, maxiter=3)
optimize.brentq(lambda v: v**2 - 2, 0, 2, maxiter=3, disp=False)
optimize.brentq(lambda v: v**2 - 2, 0, 2, full_output=True)[1]
optimize.newton(lambda v: v**2 - 2, 1.0)
optimize.newton(lambda v: v**2 - 2, 1.0, fprime=lambda v: 2*v)
optimize.newton(lambda v: v**2 - 2, 1.0, fprime=lambda v: 2*v, fprime2=lambda v: 2)
optimize.newton(lambda v: v**2 - np.array([2.0, 3.0]), [1.0, 1.0])
optimize.newton(lambda v: v**2 + 2, 1.0, maxiter=4)
optimize.newton(lambda v: v**2 - 2, 1.0, tol=-1)
optimize.root_scalar(lambda v: v**2 - 2, bracket=[0, 2], method='brentq')
optimize.root_scalar(lambda v: v**2 - 2, x0=1, fprime=lambda v: 2*v).method
optimize.root_scalar(lambda v: v**2 - 2, x0=1, x1=2)
optimize.root_scalar(lambda v: v**2 - 2, method='bisect')
optimize.root_scalar(lambda v: v**2 - 2)
optimize.fixed_point(lambda v: np.cos(v), 1.0)
p, pc = optimize.curve_fit(lambda t, a, b: a*t + b, [0., 1, 2, 3], [1., 3, 5, 8]); (np.round(p, 6), np.round(pc, 6))
np.round(optimize.curve_fit(lambda t, a, b: a*np.exp(-b*t), [0., 1, 2, 3], [4., 2, 1, 0.6])[0], 5)
np.round(optimize.curve_fit(lambda t, a, b: a*np.exp(-b*t), [0., 1, 2, 3], [4., 2, 1, 0.6], bounds=(0, [3, 2]))[0], 5)
np.round(optimize.curve_fit(lambda t, a, b: a*t + b, [0., 1, 2, 3], [1., 3, 5, 8], sigma=[1, 1, 1, 2])[1], 6)
np.round(optimize.curve_fit(lambda t, a, b: a*t + b, [0., 1, 2, 3], [1., 3, 5, 8], jac=lambda t, a, b: np.array([t, 0*t + 1]).T)[0], 6)
optimize.curve_fit(lambda t, a, b: a*t + b, [0., 1], [1., 3, 5])
optimize.curve_fit(lambda t, a, b: a*t + b, [0., 1, np.nan], [1., 3, 5])
optimize.curve_fit(lambda t, a, b: a*t + b, [], [])
optimize.curve_fit(lambda t, a, b: a*t + b, [0., 1, np.nan], [1., 3, 5], nan_policy='omit')[1]
np.round(optimize.leastsq(lambda p: [p[0] - 1, p[1] + 2, p[0]*p[1]], [0, 0])[0], 5)
np.round(optimize.least_squares(lambda p: [p[0] - 1, p[1] + 2, p[0]*p[1]], [0, 0]).x, 5)
np.round(optimize.least_squares(lambda p: [p[0] - 1, p[1] + 2, p[0]*p[1]], [0, 0], method='dogbox', bounds=([-1, -1], 1)).x, 5)
np.round(optimize.least_squares(lambda p: [p[0] - 1, p[1] + 2, 9*p[0]], [0, 0], loss='soft_l1', f_scale=0.1).x, 4)
optimize.least_squares(lambda p: p, [0, 0], bounds=([1, 1], [2, 2]))
optimize.least_squares(lambda p: p, [0, 0], jac='bad')
optimize.least_squares(lambda p: p, [0, 0], loss='bad')
optimize.minimize(lambda v: (v[0] - 1)**2 + 3*v[1]**2, [0, 1], jac=lambda v: np.array([2*(v[0] - 1), 6*v[1]])).nit
r = optimize.minimize(lambda v: (v[0] - 1)**2 + 3*v[1]**2, [0, 1]); (np.round(r.x, 5), r.success, r.status, r.message)
np.round(optimize.minimize(lambda v: (v[0] - 1)**2 + 3*v[1]**2, [0, 1], method='CG').x, 5)
optimize.minimize(lambda v: (v[0] - 1)**2 + 3*v[1]**2, [0, 1], method='Nelder-Mead')
optimize.minimize(lambda v: (v[0] - 1)**2 + 3*v[1]**2, [0, 1], method='Powell').nfev
np.round(optimize.minimize(lambda v: (v[0] - 1)**2 + 3*v[1]**2, [0, 1], bounds=[(0, 0.5), (None, None)]).x, 5)
np.round(optimize.minimize(lambda v: (v[0] - 1)**2 + 3*v[1]**2, [0, 1], constraints={'type': 'eq', 'fun': lambda v: v[0] + v[1] - 3}).x, 5)
np.round(optimize.minimize(lambda v: (v[0] - 1)**2 + 3*v[1]**2, [0, 1], constraints=optimize.LinearConstraint([[1, 1]], 3, 4)).x, 5)
np.round(optimize.minimize(lambda v: (v[0] - 1)**2, 5.0, method='Newton-CG', jac=lambda v: 2*(v - 1)).x, 5)
optimize.minimize(lambda v: (v[0] - 1)**2, 5.0, method='Newton-CG')
optimize.minimize(lambda v: (v[0] - 1)**2, [[5.0]])
optimize.minimize(lambda v: v[0]**2, [1.0], method='SLSQP', options={'maxiter': 0}).message
optimize.minimize_scalar(lambda v: (v - 2)**2).x
optimize.minimize_scalar(lambda v: (v - 2)**2, bounds=(0, 1))
optimize.minimize_scalar(lambda v: (v - 2)**2, method='golden').nfev
optimize.minimize_scalar(lambda v: (v - 2)**2, method='bounded')
optimize.bracket(lambda v: (v - 2)**2)
optimize.fmin(lambda v: (v[0] - 2)**2, [0.0], disp=False)
np.round(optimize.fmin_bfgs(lambda v: (v[0] - 2)**2, [0.0], disp=False), 5)
optimize.fminbound(lambda v: (v - 2)**2, 0, 5)
optimize.brent(lambda v: (v - 2)**2)
optimize.golden(lambda v: (v - 2)**2, full_output=True)[2]
optimize.rosen([1.5, 2, 3])
optimize.rosen_der(np.array([1.5, 2, 3]))
optimize.rosen_hess(np.array([1.5, 2, 3]))
optimize.approx_fprime([1.0, 2.0], lambda v: v[0]*v[1])
optimize.check_grad(lambda v: v[0]**2, lambda v: 2*v, [1.5]) < 1e-6
optimize.Bounds([0, 0], [1, 2])
optimize.Bounds([0, 0], [1, 2]).residual([0.5, 0.5])
optimize.OptimizeResult(x=1, fun=2)
optimize.OptimizeResult(x=1, fun=2).nothing
scipy.constants.c
scipy.constants.physical_constants['electron mass']
scipy.constants.value('elementary charge')
scipy.constants.unit('proton mass')
scipy.constants.precision('proton mass')
scipy.constants.find('boltzmann')
scipy.constants.convert_temperature([-40, 40], 'Celsius', 'Kelvin')
scipy.constants.convert_temperature(1, 'Nope', 'Kelvin')
(scipy.constants.h, scipy.constants.k, scipy.constants.N_A, scipy.constants.g, scipy.constants.eV, scipy.constants.mile)
r = heard(grow); (np.round(r[0][:2], 5), r[1])
r = heard(lambda: grow(full_output=True)); (r[0][1]['message'], r[0][1]['nst'][:2], r[1])
heard(lambda: grow()[:2].round(5), ('ignore', integrate.ODEintWarning))[1]
heard(lambda: grow()[:2].round(5), ('ignore', UserWarning))[1]
heard(lambda: grow()[:2].round(5), ('ignore', Warning))[1]
heard(grow, ('error', integrate.ODEintWarning))
heard(lambda: warnings.warn('a', optimize.OptimizeWarning), ('ignore', integrate.ODEintWarning))[1]
heard(lambda: warnings.warn('a', optimize.OptimizeWarning), ('ignore', UserWarning))[1]
heard(lambda: warnings.warn('a'), ('ignore', optimize.OptimizeWarning))[1]
heard(lambda: warnings.warn('a', Warning))[1]
heard(lambda: warnings.warn('a', Warning), ('error', Warning))
heard(lambda: warnings.warn(integrate.ODEintWarning('b')))[1]
heard(lambda: warnings.warn('a', ValueError))
(issubclass(integrate.ODEintWarning, Warning), issubclass(integrate.ODEintWarning, UserWarning))
isinstance(integrate.ODEintWarning('b'), Warning), isinstance(UserWarning('b'), Warning), isinstance(ValueError('b'), Exception)
from scipy.optimize import *; (brentq(lambda v: v - 1, 0, 3), np.round(fsolve(lambda v: v - 2, 1.0), 6))
from scipy.integrate import *; (trapezoid([1, 2, 4]), quad(lambda v: v, 0, 1)[0])
from scipy.constants import *; (c, h, N_A, mile, value('electron mass'))
from scipy.special import *; (gamma(5), np.round(erf(0.5), 9))
import scipy.nosuch
scipy.stats.norm.nosuch
"""

if __name__ == "__main__":
    gen_diff_numpy_code.write(OUT, BEFORE, CODE)
