"""Statistics, matrices, control, optimisation, chemistry, geometry, learning."""

# %% control engineering
from sympy import *
from sympy.physics.control import *
from sympy.physics.control.control_plots import pole_zero_numerical_data, step_response_numerical_data, bode_magnitude_numerical_data
s = symbols('s')
K, Kp, Ki, Kd, tau, wn, z = symbols('K K_p K_i K_d tau omega_n zeta', positive=True)
G = TransferFunction(K, tau*s + 1, s)
C = TransferFunction(Kd*s**2 + Kp*s + Ki, s, s)
L = Series(C, G)
cl = Feedback(L)
T = cl.doit().simplify()
T.expand()
T.num, T.den
P2 = TransferFunction(wn**2, s**2 + 2*z*wn*s + wn**2, s)
P2.poles()
P2.is_stable()
P2.dc_gain()
sys1 = TransferFunction(10, s*(s + 1)*(s + 5), s)
cl1 = Feedback(sys1).doit()
cl1.is_stable()
[N(p, 6) for p in cl1.poles()]
pole_zero_numerical_data(TransferFunction(s + 1, s**2 + 4*s + 5, s))
ss = StateSpace(Matrix([[0, 1], [-2, -3]]), Matrix([0, 1]), Matrix([[1, 0]]), Matrix([0]))
ss.rewrite(TransferFunction)
ss.is_controllable(), ss.is_observable()
ss.controllability_matrix()
TransferFunction(s + 3, s**3 + 4*s**2 + 5*s + 2, s).rewrite(StateSpace)
Parallel(G, P2).doit()
TransferFunctionMatrix([[G, P2], [P2, G]])
step = inverse_laplace_transform(P2.to_expr().subs({z: Rational(1, 2), wn: 2})/s, s, symbols('t', positive=True))
simplify(step)
bilinear(TransferFunction(1, s + 1, s), symbols('T'))
xs, ys = step_response_numerical_data(TransferFunction(1, s**2 + s + 1, s), upper_limit=5, adaptive=False, n=6)
[round(float(v), 6) for v in ys]
from sympy.physics.control.routh_table import RouthHurwitz
RouthHurwitz(s**3 + 3*s**2 + 2*s + K, s)

# %% large symbolic matrices
from sympy import *
n = 6
A = Matrix(n, n, lambda i, j: Symbol(f'a{i}{j}') if abs(i - j) <= 1 else 0)
d = A.det()
len(Add.make_args(expand(d)))
Ai = A[:4, :4].inv()
simplify(Ai[0, 0])
H = Matrix(8, 8, lambda i, j: Rational(1, i + j + 1))
H.det()
H.inv()[7, 7]
H.LUsolve(ones(8, 1)).T
V = Matrix(5, 5, lambda i, j: Symbol(f'x{i}')**j)
factor(V.det())
B = Matrix(12, 12, lambda i, j: (i*j + 3*i - j) % 7 - 3)
B.rank(), B.det()
B.rref()[1]
[v.T for v in B.nullspace()]
B.charpoly().as_expr()
Q, R = Matrix([[1, 2], [3, 4], [5, 6]]).QRdecomposition()
Q, R
S = Matrix([[4, 2, 2], [2, 5, 1], [2, 1, 6]])
S.cholesky()
S.LDLdecomposition()
S.is_positive_definite
Lm, U, perm = Matrix([[0, 1, 2], [3, 4, 5], [6, 7, 9]]).LUdecomposition()
Lm*U
Matrix([[3, 1], [1, 3], [1, 1]]).singular_values()
Us, Sg, Vs = Matrix([[1, 2], [2, 1]]).singular_value_decomposition()
Matrix([[1, 2], [3, 4], [5, 6]]).pinv()
Matrix([[2, -1], [1, 3], [0, 1]]).solve_least_squares(Matrix([1, 2, 3]))
x = symbols('x')
W = wronskian([sin(x), cos(x), exp(x)], x)
simplify(W)
BlockMatrix([[Identity(2), ZeroMatrix(2, 2)], [MatrixSymbol('Z', 2, 2), Identity(2)]]).inverse()
block_collapse(BlockMatrix([[MatrixSymbol('A', 2, 2), MatrixSymbol('B', 2, 2)], [ZeroMatrix(2, 2), MatrixSymbol('D', 2, 2)]])**2)
SparseMatrix(100, 100, {(i, i): i + 1 for i in range(100)}).det()
kronecker_product(Matrix([[1, 2], [3, 4]]), eye(2))
from sympy.polys.matrices import DomainMatrix
dm = DomainMatrix.from_Matrix(randMatrix(20, seed=3, min=-9, max=9)).convert_to(QQ)
dm.det()
dm.inv().to_Matrix()[0, 0]
Matrix([[1.5, 2.0], [2.0, -1.0]]).eigenvals()
Matrix([[2.0, 1.0, 0.0], [1.0, 3.0, 1.0], [0.0, 1.0, 4.0]]).eigenvects()
Matrix([[1.0, 2.0], [3.0, 4.0]]).inv()
Matrix([[1.0, 2.0], [3.0, 4.0]]).exp()

# %% matrix calculus, regression
from sympy import *
n, m, k = symbols('n m k', integer=True, positive=True)
X = MatrixSymbol('X', n, m)
b = MatrixSymbol('beta', m, 1)
y = MatrixSymbol('y', n, 1)
W = MatrixSymbol('W', m, m)
loss = (y - X*b).T*(y - X*b)
g = diff(loss, b)
g.doit().expand()
diff(Trace(W*X.T*X), W)
diff(b.T*W*b, b)
diff(Determinant(W), W)
diff(Inverse(W), W)
A = MatrixSymbol('A', 3, 3)
(A*A.T).T
Trace(A + A.T).doit()
A.as_explicit()
Matrix(A).det()
refine(Transpose(W), Q.symmetric(W))
Xd = Matrix([[1, 0], [1, 1], [1, 2], [1, 3]])
yd = Matrix([1, 3, 4, 8])
bh = (Xd.T*Xd).inv()*Xd.T*yd
H = Xd*(Xd.T*Xd).inv()*Xd.T
H**2 == H, H.trace()
res = yd - Xd*bh
(res.T*res)[0]

# %% neural network gradients
from sympy import *
import numpy as np
w = symbols('w1:10')
x1, x2, t = symbols('x1 x2 t')
sg = lambda u: 1/(1 + exp(-u))
h1 = sg(w[0]*x1 + w[1]*x2 + w[2])
h2 = sg(w[3]*x1 + w[4]*x2 + w[5])
o = sg(w[6]*h1 + w[7]*h2 + w[8])
E = (o - t)**2/2
G = [diff(E, wi) for wi in w]
f = lambdify((w, x1, x2, t), [E] + G, 'numpy', cse=True)
p = np.arange(1, 10)/10
for _ in range(20):
    tot = np.zeros(9)
    for a, b, c in ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)):
        tot += np.array(f(p, a, b, c)[1:])
    p = p - 0.5*tot
np.round(p, 8)
u = symbols('u')
simplify(diff(sg(u), u) - sg(u)*(1 - sg(u)))
z = symbols('z1:4')
sm = [exp(zi)/sum(exp(zj) for zj in z) for zi in z]
Js = Matrix(sm).jacobian(z)
simplify(Js[0, 1] + sm[0]*sm[1])
simplify(diff(log(1 + exp(u)), u))
series(tanh(u), u, 0, 8)

# %% probability and statistics
from sympy import *
from sympy.stats import *
mu, mu2 = symbols('mu mu_2', real=True)
sg, sg2, lam, a, b = symbols('sigma sigma_2 lambda a b', positive=True)
x, y, z = symbols('x y z', real=True)
X = Normal('X', mu, sg)
E(X), variance(X), simplify(skewness(X)), simplify(kurtosis(X))
simplify(P(X > mu + sg))
N(P(Normal('Z', 0, 1) > 2))
Y = Exponential('Y', lam)
simplify(density(Y + 1)(z))
moment_generating_function(X)(z)
characteristic_function(Y)(z)
G = Gamma('G', a, b)
simplify(E(G)), simplify(variance(G))
B = Beta('B', a, b)
simplify(E(B))
xs = symbols('x1:4', real=True)
like = prod([density(X)(xi) for xi in xs])
ll = expand_log(log(like), force=True)
mle = solve([diff(ll, mu), diff(ll, sg)], [mu, sg], dict=True)
[simplify(m) for m in mle[0].values()]
D1, D2 = Die('D1', 6), Die('D2', 6)
density(D1 + D2).dict
P(D1 + D2 > 8, D1 > 3)
E(D1*D2)
covariance(D1, D1 + D2)
correlation(D1, D1 + D2)
Pn = Poisson('Pn', 4)
E(Pn), P(Pn > 2).evalf()
Bn = Binomial('Bn', 10, Rational(1, 3))
P(Bn >= 5)
quantile(Normal('Q', 0, 1))(Rational(1, 2))
median(Y)
t_ = StudentT('t', 5)
density(t_)(z)
N(P(ChiSquared('c', 3) > 7.81))
M = MultivariateNormal('M', [0, 0], [[1, Rational(1, 2)], [Rational(1, 2), 1]])
density(M)(y, z)
marginal_distribution(M, M[0])(y)
from sympy import Interval as Iv
p = symbols('p', positive=True)
post = p**7*(1 - p)**3/integrate(p**7*(1 - p)**3, (p, 0, 1))
integrate(p*post, (p, 0, 1)), solve(diff(log(post), p), p)
T = Matrix([[0.5, 0.2, 0.3], [0.2, 0.5, 0.3], [0.2, 0.3, 0.5]])
C = DiscreteMarkovChain('C', [0, 1, 2], T)
C.stationary_distribution()
P(Eq(C[2], 1), Eq(C[1], 0))
sample_iter(D1) is not None

# %% optimisation with constraints
from sympy import *
x, y, z, l, m = symbols('x y z lambda mu', real=True)
f = x**2 + 2*y**2 + z
g = x + y + z**2 - 1
L = f - l*g
st = solve([diff(L, v) for v in (x, y, z, l)], [x, y, z, l], dict=True)
[f.subs(s).evalf(10) for s in st]
c = x**4 + y**4 - 4*x*y + 1
cr = solve([diff(c, x), diff(c, y)], [x, y])
Hs = hessian(c, (x, y))
[(p, Hs.subs(dict(zip((x, y), p))).is_positive_definite) for p in cr if all(v.is_real for v in p)]
r, h, V = symbols('r h V', positive=True)
A = 2*pi*r**2 + 2*pi*r*(V/(pi*r**2))
rb = solve(diff(A, r), r)
simplify((V/(pi*rb[0]**2))/rb[0])
minimum(x**2 - 4*x + 1, x), maximum(sin(x), x, Interval(0, pi))
from sympy.solvers.simplex import lpmin, lpmax, linprog
lpmax(3*x + 5*y, [x <= 4, 2*y <= 12, 3*x + 2*y <= 18, x >= 0, y >= 0])
linprog([-3, -5], [[1, 0], [0, 2], [3, 2]], [4, 12, 18])
reduce_inequalities([x**2 < 4, x > -1], x)
convex = is_convex(x**4 - x, x)
stationary_points(x**3 - 3*x, x)
function_range(x/(1 + x**2), x, S.Reals)

# %% chemistry: balancing, kinetics, equilibrium
from sympy import *
from sympy.solvers.diophantine import diophantine
a, b, c, d = symbols('a b c d')
M = Matrix([[3, 0, -1, 0], [8, 0, 0, -2], [0, 2, -2, -1]])
nv = M.nullspace()[0]
co = nv*ilcm(*[v.q for v in nv])
Ka, Kw, Ca, h = symbols('K_a K_w C_a h', positive=True)
eq = Poly(h**3 + Ka*h**2 - (Ka*Ca + Kw)*h - Ka*Kw, h)
rs = [r for r in nroots(eq.subs({Ka: 1.8e-5, Kw: 1e-14, Ca: 0.1}), n=15) if r > 0]
-log(rs[0], 10).evalf()
hq = solve(h**2 + Ka*h - Ka*Ca, h)
E1, E2, S, k1, km1, k2, ES, Et = symbols('E_1 E_2 S k_1 k_m1 k_2 ES E_t', positive=True)
ss = solve(k1*(Et - ES)*S - (km1 + k2)*ES, ES)[0]
v = simplify(k2*ss)
Km = symbols('K_m', positive=True)
simplify(v.subs(km1, Km*k1 - k2))
T, R, Ea, A = symbols('T R E_a A', positive=True)
ar = A*exp(-Ea/(R*T))
solve(Eq(ar.subs(T, 310)/ar.subs(T, 300), 2), Ea)
N(solve(Eq(ar.subs(T, 310)/ar.subs(T, 300), 2), Ea)[0].subs(R, 8.314), 6)
al, be = symbols('alpha beta')
hm = Matrix(6, 6, lambda i, j: al if i == j else be if (i - j) % 6 in (1, 5) else 0)
hm.eigenvals()
hm.subs({al: 0, be: 1}).eigenvects()
diophantine(3*symbols('x', integer=True) + 5*symbols('y', integer=True) - 1)

# %% robotics and quaternions
from sympy import *
from sympy.algebras.quaternion import Quaternion
q0, q1, q2, q3, th = symbols('q0:4 theta', real=True)
q = Quaternion(q0, q1, q2, q3)
R = simplify(q.to_rotation_matrix())
q.norm()
(q*q.conjugate()).simplify() if hasattr(q, 'simplify') else q*q.conjugate()
r = Quaternion.from_axis_angle((0, 0, 1), th)
trigsimp(Quaternion.rotate_point((1, 0, 0), r))
r.to_axis_angle()
rot_axis3(th)*rot_axis1(th)
(rot_axis3(th).T*rot_axis3(th)).applyfunc(simplify)
L1, L2, x, y, t1, t2 = symbols('L1 L2 x y t1 t2', real=True)
fk = Matrix([L1*cos(t1) + L2*cos(t1 + t2), L1*sin(t1) + L2*sin(t1 + t2)])
J = fk.jacobian([t1, t2])
simplify(J.det())
ct2 = simplify(solve(expand_trig(expand(fk.dot(fk))).simplify() - (x**2 + y**2), cos(t2)))
w = symbols('w1:4')
Sk = Matrix(w).skew() if hasattr(Matrix(w), 'skew') else Matrix([[0, -w[2], w[1]], [w[2], 0, -w[0]], [-w[1], w[0], 0]])
Rod = eye(3) + sin(th)*Sk + (1 - cos(th))*Sk**2
simplify(Rod.subs({w[0]: 0, w[1]: 0, w[2]: 1}) - rot_axis3(th).T)

# %% fluids, elasticity and finite elements
from sympy import *
x, y, r, R, mu, G, L, E, nu, h = symbols('x y r R mu G L E nu h', positive=True)
u = Function('u')
pois = dsolve(Eq((r*u(r).diff(r)).diff(r)/r, -G/mu), u(r))
C1, C2 = symbols('C1 C2')
sol = pois.rhs.subs(C2, 0)
sol = sol.subs(C1, solve(sol.subs(r, R), C1)[0])
Qf = simplify(integrate(2*pi*r*sol, (r, 0, R)))
xi, et = symbols('xi eta')
Nn = [(1 + a*xi)*(1 + b*et)/4 for a, b in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
sum(Nn).simplify()
B = Matrix(3, 8, lambda i, j: 0)
for i, nf in enumerate(Nn):
    B[0, 2*i] = diff(nf, xi)
    B[1, 2*i + 1] = diff(nf, et)
    B[2, 2*i] = diff(nf, et)
    B[2, 2*i + 1] = diff(nf, xi)
D = E/(1 - nu**2)*Matrix([[1, nu, 0], [nu, 1, 0], [0, 0, (1 - nu)/2]])
Ke = (B.T*D*B).applyfunc(lambda e: integrate(integrate(expand(e), (xi, -1, 1)), (et, -1, 1)))
simplify(Ke)
Kn = Ke.subs({E: 1, nu: Rational(1, 3)})
Kn.rank(), sorted(Kn.eigenvals().items(), key=lambda p: float(p[0]))
le = symbols('l_e', positive=True)
H = [1 - 3*x**2/le**2 + 2*x**3/le**3, x - 2*x**2/le + x**3/le**2, 3*x**2/le**2 - 2*x**3/le**3, -x**2/le + x**3/le**2]
Kb = Matrix(4, 4, lambda i, j: integrate(diff(H[i], x, 2)*diff(H[j], x, 2), (x, 0, le)))
psi = Function('psi')
U = 1 - 1/r**2
s = Matrix([[symbols('s11'), symbols('s12')], [symbols('s12'), symbols('s22')]])
list(s.eigenvals())
ph = symbols('phi')
Rt = Matrix([[cos(ph), sin(ph)], [-sin(ph), cos(ph)]])
simplify(Rt*s*Rt.T)

# %% inverse problems with symbolic tools a script uses
from sympy import *
from sympy.abc import x, y, a, b
import math, itertools, functools, operator, collections
from fractions import Fraction
from decimal import Decimal
data = {"m": 2.5, "k": [1, 2, 3]}
e = sum(c*x**i for i, c in enumerate(data["k"]))/data["m"]
sympify(Fraction(1, 3)) + sympify(Decimal('0.25'))
functools.reduce(operator.mul, [x + i for i in range(4)]).expand()
tab = {p: isprime(p) for p in itertools.takewhile(lambda v: v < 12, itertools.count(2))}
math.sin(Rational(1, 2)), float(pi), complex(1 + I), int(Rational(7, 2))
"%.6f" % N(E)
f"{N(pi, 8)} {float(pi):.3e} {Rational(1, 3)}"
w = Wild('w', exclude=[x])
(3*x**2).match(w*x**2)
(sin(x)**2 + cos(y)).replace(sin, cos).xreplace({x: a})
expr = (x + y)**3
[expr.coeff(x, i) if i else expr.subs(x, 0) for i in range(4)]
for arg in postorder_traversal(sin(x*y) + 1):
    print(arg, arg.func.__name__)
import pickle
pickle.loads(pickle.dumps(expr)) == expr
srepr(expr)
Poly(expr, x, y).as_dict()
collections.Counter(type(n).__name__ for n in preorder_traversal(expr))
solve_univariate_inequality(x**2 - 3*x + 2 > 0, x, relational=False)
@cacheit
def stir(n, k):
    return 1 if n == k == 0 else 0 if 0 in (n, k) else k*stir(n - 1, k) + stir(n - 1, k - 1)

[stir(5, k) for k in range(6)]
class Lang(Function):
    @classmethod
    def eval(cls, arg):
        if arg.is_zero:
            return S.Zero

    def fdiff(self, argindex=1):
        return 1/self.args[0]**2 - 1/sinh(self.args[0])**2

    def _eval_evalf(self, prec):
        return (coth(self.args[0]) - 1/self.args[0])._eval_evalf(prec)

Lang(0), Lang(x).diff(x), Lang(2).evalf()
try:
    solve(sin(x) + x*exp(x) - 1, x)
except NotImplementedError as err:
    print('no closed form')
print(pretty(Integral(exp(-x**2), (x, -oo, oo)), use_unicode=False))
