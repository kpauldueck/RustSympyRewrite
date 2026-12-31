"""From formulas to numbers: lambdify, generated code, precision, NumPy and SciPy."""

# %% lambdify with arrays
import numpy as np
import sympy as sp
x, y, a, b = sp.symbols('x y a b')
expr = sp.exp(-a*x**2)*sp.cos(b*x) + sp.sqrt(1 + y**2)
f = sp.lambdify((x, y, a, b), expr, 'numpy')
xs = np.linspace(-1, 1, 7)
f(xs, xs, 1.0, 2.0)
grad = [sp.diff(expr, v) for v in (x, y)]
gf = sp.lambdify((x, y, a, b), grad)
gf(0.5, 0.25, 1.0, 2.0)
hf = sp.lambdify((x, y, a, b), sp.hessian(expr, (x, y)))
hf(0.5, 0.25, 1.0, 2.0)
X, Y = np.meshgrid(np.linspace(0, 1, 3), np.linspace(0, 1, 2))
f(X, Y, 0.5, 1.5)
import inspect
print(inspect.getsource(f))
f2 = sp.lambdify([x, (y, a)], x*y + a, modules=['numpy'])
f2(1.5, (2, 3))
f3 = sp.lambdify({'x': x}.values(), sp.sin(x))
f3(1.0)
pw = sp.lambdify(x, sp.Piecewise((x**2, x < 0), (sp.sin(x), x < 1), (1, True)))
pw(np.array([-1.0, 0.5, 2.0]))
mx = sp.lambdify((x, y), sp.Max(x, y, 0.3) + sp.Min(x, y))
mx(np.array([0.1, 0.6]), np.array([0.2, 0.5]))
sp.lambdify(x, sp.Heaviside(x) + sp.sign(x))(np.array([-2.0, 0.0, 2.0]))
sp.lambdify(x, [x, [x**2, sp.sin(x)]], 'math')(2)
sp.lambdify(x, sp.gamma(x) + sp.erf(x) + sp.besselj(1, x), 'scipy')(np.array([0.5, 1.5]))
sp.lambdify(x, sp.zeta(x), 'mpmath')(3)
cse_f = sp.lambdify((x, y), [sp.sin(x + y)**2 + sp.cos(x + y), sp.sin(x + y)], cse=True)
cse_f(0.1, 0.2)
print(inspect.getsource(cse_f))
sp.lambdify(x, sp.Matrix([x, x**2]))(3.0).shape
sp.lambdify((x, y), x & y)(True, False)
sp.lambdify(x, sp.Mod(x, 3) + sp.floor(x) + sp.Abs(x))(np.array([4.5, -1.5]))
sp.lambdify(x, sp.I*x + sp.conjugate(x))(1 + 2j)

# %% least squares fit
import numpy as np
from scipy.optimize import curve_fit, minimize, brentq, fsolve, root
from sympy import symbols, exp, lambdify, diff, Matrix, hessian, simplify, log
t, A, k, c = symbols('t A k c')
model = A*exp(-k*t) + c
f = lambdify((t, A, k, c), model, 'numpy')
td = np.linspace(0, 4, 9)
yd = np.array([3.02, 2.21, 1.69, 1.36, 1.13, 0.94, 0.87, 0.77, 0.74])
popt, pcov = curve_fit(f, td, yd, p0=(2, 1, 0.5))
np.round(popt, 5)
r = symbols('y0:9')
S = sum((model.subs(t, float(ti)) - yi)**2 for ti, yi in zip(td, yd))
g = [diff(S, v) for v in (A, k, c)]
gS = lambdify([(A, k, c)], g)
fS = lambdify([(A, k, c)], S)
res = minimize(fS, (2, 1, 0.5), jac=gS)
np.round(res.x, 4)
sol = fsolve(lambda v: gS(v), (2.3, 1, 0.5))
np.round(sol, 5)

# %% C and Fortran code
from sympy import *
from sympy.utilities.codegen import codegen, make_routine
from sympy.printing import fcode, rust_code, julia_code, octave_code, jscode, cxxcode, mathematica_code, rcode, pycode, glsl_code, maple_code
x, y, z, dt = symbols('x y z dt')
n, m = symbols('n m', integer=True)
i, j = Idx('i', n), Idx('j', m)
A = IndexedBase('A', shape=(n, m))
xv = IndexedBase('x', shape=(m,))
yv = IndexedBase('y', shape=(n,))
[(cn, cc), (hn, hh)] = codegen(('matvec', Eq(yv[i], A[i, j]*xv[j])), 'C99', 'matvec', header=False, empty=True)
print(cc)
print(hh)
[(fn, fc), (hn, hh)] = codegen(('matvec', Eq(yv[i], A[i, j]*xv[j])), 'F95', 'matvec', header=False, empty=False)
print(fc)
e = sqrt(x**2 + y**2)*exp(-z)/pi + Piecewise((x, x > 0), (y**3, True))
for printer in (ccode, cxxcode, fcode, rust_code, julia_code, octave_code, jscode, mathematica_code, rcode, pycode, glsl_code, maple_code):
    print(printer(e))
print(ccode(e, assign_to='r', standard='C89'))
print(fcode(e, assign_to='r', standard=95, source_format='free'))
M = Matrix([[x, sin(y)], [x*y, 1/z]])
print(ccode(M, assign_to=MatrixSymbol('M', 2, 2)))
print(octave_code(M, assign_to='M'))
print(julia_code(M))
print(codegen([('f', sin(x)*y), ('g', cos(x))], 'F95', 'two', header=False)[0][1])
print(codegen(('h', [Eq(symbols('o1'), x + y), Eq(symbols('o2'), x*y)]), 'C99', 'multi', header=False)[0][1])
print(codegen(('h', [x + y, M]), language='Octave', header=False)[0][1])
print(codegen(('h', x**2 + y), language='Julia', header=False)[0][1])
print(codegen(('h', x**2 + y), language='Rust', header=False)[0][1])
print(ccode(x**3 + x**Rational(1, 2) + Rational(2, 3)*y, user_functions={'f': 'g'}))
from sympy.codegen.rewriting import optimize, optims_c99, create_expand_pow_optimization
print(ccode(optimize(exp(x) - 1 + log(1 + y)/log(2), optims_c99)))
print(ccode(create_expand_pow_optimization(4)(x**4 + y**5)))
from sympy.codegen.ast import CodeBlock, Assignment, For, Variable, FunctionPrototype, FunctionDefinition, Return, real, While, aug_assign, Declaration, Pointer, float32
body = CodeBlock(Assignment(z, x + y), Assignment(x, z**2), aug_assign(y, '+', 1))
print(ccode(body))
print(ccode(FunctionDefinition(real, 'area', [Variable(x, real)], [Return(pi*x**2)])))
print(fcode(For(Symbol('k', integer=True), Range(0, 10), [aug_assign(x, '+', Symbol('k', integer=True))]), source_format='free', standard=95))
from sympy.codegen.algorithms import newtons_method, newtons_method_function
print(ccode(newtons_method(cos(x) - x**3, x)))
print(ccode(newtons_method_function(cos(x) - x**3, x)))
print(pycode(newtons_method_function(cos(x) - x**3, x)))

# %% common subexpressions of a large Jacobian
from sympy import *
q = symbols('q1:7')
def dh(th, d, a, al):
    return Matrix([[cos(th), -sin(th)*cos(al), sin(th)*sin(al), a*cos(th)], [sin(th), cos(th)*cos(al), -cos(th)*sin(al), a*sin(th)], [0, sin(al), cos(al), d], [0, 0, 0, 1]])
d1, a2, a3, d4, d5, d6 = symbols('d1 a2 a3 d4 d5 d6')
T = dh(q[0], d1, 0, pi/2)*dh(q[1], 0, a2, 0)*dh(q[2], 0, a3, 0)*dh(q[3], d4, 0, pi/2)*dh(q[4], d5, 0, -pi/2)*dh(q[5], d6, 0, 0)
p = T[:3, 3]
p.applyfunc(trigsimp)
J = p.jacobian(q)
repl, red = cse(J)
len(repl)
repl
red
count_ops(J), count_ops(repl) + count_ops(red)
fJ = lambdify(q + (d1, a2, a3, d4, d5, d6), J, cse=True)
import numpy as np
np.round(fJ(0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.089, -0.425, -0.392, 0.109, 0.095, 0.082), 6)
simplify(T[:3, :3].T*T[:3, :3])

# %% numbers to many digits
from sympy import *
N(pi, 60)
N(E**pi - pi, 50)
N(exp(pi*sqrt(163)), 50)
N(zeta(3), 60)
N(EulerGamma + Catalan + GoldenRatio, 50)
Sum(1/factorial(symbols('n')), (symbols('n'), 0, oo)).evalf(40)
x, n = symbols('x n')
Integral(exp(-x**2), (x, -oo, oo)).evalf(30)
Integral(sin(x)/x, (x, 0, oo)).evalf(20)
Integral(1/(1 + x**3), (x, 0, 1)).evalf(50)
Sum(1/n**2, (n, 1, oo)).evalf(30)
Sum((-1)**n/(2*n + 1), (n, 0, oo)).evalf(30)
Product(1 - 1/(4*n**2), (n, 1, oo)).evalf(15)
nsolve(cos(x) - x, x, 0.7, prec=50)
nsolve([x**2 + symbols('y')**2 - 4, x*symbols('y') - 1], [x, symbols('y')], [2, 0.5], prec=30)
(sin(10**20)).evalf(20)
(cos(1)**2 + sin(1)**2 - 1).evalf()
(sqrt(2) + sqrt(3) - sqrt(5 + 2*sqrt(6))).evalf()
Float('1e-1000')*Float('1e1000')
Float('0.1', 30) + Float('0.2', 30)
nsimplify(0.8660254037844386, [sqrt(3)])
nsimplify(4.242640687119286, tolerance=1e-10, full=True)
nsimplify(pi.evalf(30)**2/6, [pi])
Rational('0.1') + Rational(1, 3)
gamma(Rational(1, 3)).evalf(40)
besselj(2, Rational(7, 2)).evalf(30)
airyai(-2).evalf(30)
hyper([Rational(1, 2), 1], [Rational(3, 2)], -Rational(1, 3)).evalf(30)
polylog(2, Rational(1, 3)).evalf(30)
elliptic_k(Rational(1, 2)).evalf(30)
LambertW(1).evalf(40)
erfinv(Rational(1, 2)).evalf(30)
expint(1, 2).evalf(25)
Si(3).evalf(25), Ci(3).evalf(25)
li(100).evalf(25)
loggamma(50).evalf(25)
(1 + I).evalf(30)**10
binomial(100, 50).evalf(20)
harmonic(1000).evalf(30)
import mpmath
mpmath.mp.dps = 30
mpmath.quad(lambda t: mpmath.exp(-t**2), [0, 1])
mpmath.findroot(lambda t: mpmath.cos(t) - t, 0.7)
mpmath.nsum(lambda k: 1/k**2, [1, mpmath.inf])
mpmath.diff(mpmath.sin, 1)
mpmath.polyroots([1, 0, -2, 5])
mpmath.identify(1.4142135623730951)
mpmath.hyp2f1(1, 2, 3, 0.5)
mpmath.odefun(lambda x, y: y, 0, 1)(1)
mpmath.matrix([[1, 2], [3, 4]])**-1
mpmath.taylor(mpmath.exp, 0, 5)

# %% finite difference schemes
from sympy import *
from sympy.calculus.finite_diff import finite_diff_weights, apply_finite_diff, differentiate_finite
x, h, t, dt = symbols('x h t dt')
f, u = symbols('f u', cls=Function)
finite_diff_weights(2, [-h, 0, h], 0)[-1][-1]
finite_diff_weights(1, [-2*h, -h, 0, h, 2*h], 0)[1][-1]
finite_diff_weights(4, range(-3, 4), 0)[4][-1]
f(x).diff(x).as_finite_difference([x - h, x, x + h])
f(x).diff(x, 2).as_finite_difference(h)
differentiate_finite(f(x)*u(x), x)
sch = u(x, t + dt) - u(x, t) - dt*(u(x + h, t) - 2*u(x, t) + u(x - h, t))/h**2
def taylor(e, order=4):
    a, b = Wild('a'), Wild('b')
    return e.replace(lambda s: isinstance(s, AppliedUndef) and s.func == u, lambda s: sum(binomial(k, l)*Derivative(u(x, t), *([(x, l)] if l else []), *([(t, k - l)] if k - l else []))*(s.args[0] - x)**l*(s.args[1] - t)**(k - l)/factorial(k) if k else u(x, t) for k in range(order + 1) for l in range(k + 1)))
from sympy.core.function import AppliedUndef
te = expand(taylor(sch)/dt)
te
xi, r = symbols('xi r', real=True)
G = 1 + r*(exp(I*xi) - 2 + exp(-I*xi))
simplify(G.rewrite(cos))
Gs = simplify(expand(G, complex=True))
solveset(Eq(Gs.subs(xi, pi), -1), r)
xs = [0, 1, 2, 4]
ys = [1, 3, 2, 5]
expand(interpolate(list(zip(xs, ys)), x))
apply_finite_diff(1, xs, ys, 1)
interpolating_spline(3, x, xs, ys)
bspline_basis_set(2, range(5), x)

# %% Butcher table, Gauss quadrature, Pade
from sympy import *
from sympy.integrals.quadrature import gauss_legendre, gauss_hermite, gauss_laguerre, gauss_chebyshev_t, gauss_lobatto, gauss_jacobi
gauss_legendre(5, 20)
gauss_hermite(4, 15)
gauss_laguerre(3, 15)
gauss_lobatto(4, 15)
gauss_jacobi(2, Rational(1, 2), 1, 12)
c2, c3, a32, b1, b2, b3 = symbols('c2 c3 a32 b1 b2 b3')
conds = [b1 + b2 + b3 - 1, b2*c2 + b3*c3 - Rational(1, 2), b2*c2**2 + b3*c3**2 - Rational(1, 3), b3*a32*c2 - Rational(1, 6)]
s = solve(conds, [b1, b2, b3, a32], dict=True)
[factor(v) for v in s[0].values()]
[v.subs({c2: Rational(1, 2), c3: 1}) for v in s[0].values()]
z = symbols('z')
A = Matrix([[0, 0, 0, 0], [Rational(1, 2), 0, 0, 0], [0, Rational(1, 2), 0, 0], [0, 0, 1, 0]])
b = Matrix([1, 2, 2, 1])/6
R = simplify(1 + z*(b.T*(eye(4) - z*A).inv()*ones(4, 1))[0])
nroots(Poly(R - 1, z))
p = symbols('p0:3')
q = symbols('q1:3')
P = sum(p[i]*z**i for i in range(3))
Q = 1 + sum(q[i]*z**(i + 1) for i in range(2))
ser = series(exp(z), z, 0, 5).removeO()
eq = Poly(expand(P - Q*ser), z)
pad = solve([eq.coeff_monomial(z**i) for i in range(5)], p + q)
factor((P/Q).subs(pad))
roots(legendre(4, z), z)
[integrate(legendre(i, z)*legendre(3, z), (z, -1, 1)) for i in range(5)]

# %% interval bounds and error propagation
from sympy import *
from sympy.stats.error_prop import variance_prop
from sympy.stats import Variance
x, y, a = symbols('x y a', real=True)
v1 = variance_prop(x*y)
v2 = variance_prop(exp(-2*x) + y)
v3 = variance_prop(a*x/y, consts=(a,))
R, V, Id = symbols('R V I_d', positive=True)
sV, sI = symbols('sigma_V sigma_I', positive=True)
f = V/Id
err = sqrt(diff(f, V)**2*sV**2 + diff(f, Id)**2*sI**2)
rel = simplify(err/f)
latex(rel)
err.subs({V: 12.0, Id: 0.5, sV: 0.1, sI: 0.01})
Matrix([f]).jacobian([V, Id])
