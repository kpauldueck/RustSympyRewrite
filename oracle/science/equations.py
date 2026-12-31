"""Differential equations and what comes with them."""

# %% ordinary equations of a course
from sympy import *
x = symbols('x')
y = Function('y')
odes = [y(x).diff(x) + y(x)*tan(x) - sin(2*x), x*y(x).diff(x) - y(x) - x*sqrt(x**2 + y(x)**2)/x, y(x).diff(x) - y(x)**2*(1 + x), y(x).diff(x, 2) - 4*y(x).diff(x) + 4*y(x) - exp(2*x)*x, x**2*y(x).diff(x, 2) + x*y(x).diff(x) - y(x) - x**3, y(x).diff(x, 3) - y(x), y(x).diff(x, 2) + y(x) - sec(x), y(x).diff(x) + y(x)/x - y(x)**3, (2*x*y(x) + 3) + (x**2 - 1)*y(x).diff(x), y(x).diff(x, 4) - 2*y(x).diff(x, 2) + y(x)]
for o in odes:
    s = dsolve(o, y(x))
    print(classify_ode(o, y(x))[:3], s, checkodesol(o, s))
dsolve(x**2*y(x).diff(x, 2) + x*y(x).diff(x) + (x**2 - 4)*y(x), y(x))
dsolve(y(x).diff(x, 2) - x*y(x), y(x))
dsolve((1 - x**2)*y(x).diff(x, 2) - 2*x*y(x).diff(x) + 6*y(x), y(x), hint='2nd_power_series_ordinary')
dsolve(y(x).diff(x) - sin(x*y(x)), y(x), hint='1st_power_series', n=5)

# %% logistic growth and SIR
from sympy import *
t, K, r, P0 = symbols('t K r P_0', positive=True)
P = Function('P')
s = dsolve(Eq(P(t).diff(t), r*P(t)*(1 - P(t)/K)), P(t))
s
C1 = symbols('C1')
c = solve(s.rhs.subs(t, 0) - P0, C1)
simplify(s.rhs.subs(C1, c[0]))
s2 = dsolve(Eq(P(t).diff(t), r*P(t)*(1 - P(t)/K)), P(t), ics={P(0): P0})
simplify(s2.rhs)
limit(s2.rhs, t, oo)
solve(diff(s2.rhs, t, 2), t)
S, I_, R, beta, gam, mu, N0 = symbols('S I R beta gamma mu N', positive=True)
f = Matrix([mu*N0 - beta*S*I_/N0 - mu*S, beta*S*I_/N0 - (gam + mu)*I_, gam*I_ - mu*R])
eq = solve(list(f), [S, I_, R], dict=True)
eq
J = f.jacobian([S, I_, R])
J0 = J.subs({S: N0, I_: 0, R: 0})
J0.eigenvals()
R0 = simplify(beta/(gam + mu))
Je = simplify(J.subs({S: N0*(gam + mu)/beta, I_: solve(f[0].subs(S, N0*(gam + mu)/beta), I_)[0]}))
cp = factor(Je.charpoly().as_expr())
from scipy.integrate import solve_ivp
import numpy as np
F = lambdify((t, [S, I_, R]), list(f.subs({mu: 0, beta: 0.3, gam: 0.1, N0: 1000})))
out = solve_ivp(F, (0, 60), [999, 1, 0], t_eval=[0, 20, 40, 60], rtol=1e-8, atol=1e-8)
np.round(out.y, 3)

# %% linear systems and matrix exponential
from sympy import *
t = symbols('t')
x, y, z = symbols('x y z', cls=Function)
eqs = [Eq(x(t).diff(t), 3*x(t) - 2*y(t)), Eq(y(t).diff(t), 2*x(t) - y(t) + exp(t))]
s = dsolve(eqs, [x(t), y(t)])
checksysodesol(eqs, s)
s1 = dsolve(eqs, [x(t), y(t)], ics={x(0): 1, y(0): 0})
A = Matrix([[0, 1, 0], [0, 0, 1], [-6, -11, -6]])
E1 = simplify((A*t).exp())
simplify(diff(E1, t) - A*E1)
B = Matrix([[1, -2], [2, 1]])
simplify((B*t).exp())
(Matrix([[2, 1, 0], [0, 2, 1], [0, 0, 2]])*t).exp()
P, J = A.jordan_form()
k1, k2, k3 = symbols('k1:4', positive=True)
a, b, c = symbols('A B C', cls=Function)
chain = [Eq(a(t).diff(t), -k1*a(t)), Eq(b(t).diff(t), k1*a(t) - k2*b(t)), Eq(c(t).diff(t), k2*b(t))]
sc = dsolve(chain, ics={a(0): 1, b(0): 0, c(0): 0})
[simplify(e) for e in sc]
tmax = solve(diff(sc[1].rhs, t), t)
simplify(tmax[0]) if tmax else None

# %% Lotka-Volterra and bifurcations
from sympy import *
x, y, a, b, c, d, r = symbols('x y a b c d r', real=True)
F = Matrix([a*x - b*x*y, -c*y + d*x*y])
fp = solve(F, [x, y])
J = F.jacobian([x, y])
[J.subs(dict(zip((x, y), p))).eigenvals() for p in fp]
V = d*x - c*log(x) + b*y - a*log(y)
simplify(Matrix([V]).jacobian([x, y])*F)
g = r*x - x**3
solve(g, x)
[solve(g.diff(x).subs(x, s) > 0, r) for s in (0,)]
s, rh, bb, z = symbols('sigma rho beta z', positive=True)
L = Matrix([s*(y - x), x*(rh - z) - y, x*y - bb*z])
fx = solve(L, [x, y, z])
JL = L.jacobian([x, y, z])
cp = JL.subs({x: 0, y: 0, z: 0}).charpoly()
factor(cp.as_expr())
p2 = JL.subs({x: sqrt(bb*(rh - 1)), y: sqrt(bb*(rh - 1)), z: rh - 1}).charpoly()
cs = [simplify(q) for q in p2.all_coeffs()]
hopf = solve(cs[1]*cs[2] - cs[3], rh)
[h.subs({s: 10, bb: Rational(8, 3)}) for h in hopf]

# %% heat and wave equation by separation
from sympy import *
x, t, L, k, lam = symbols('x t L k lambda', positive=True)
n = symbols('n', integer=True, positive=True)
X = Function('X')
sx = dsolve(X(x).diff(x, 2) + lam**2*X(x), X(x))
from sympy.solvers.pde import pde_separate, pdsolve, checkpdesol, classify_pde
u, T = symbols('u T', cls=Function)
pde_separate(Eq(u(x, t).diff(t), k*u(x, t).diff(x, 2)), u(x, t), [X(x), T(t)])
f = x*(L - x)
bn = simplify(2/L*integrate(f*sin(n*pi*x/L), (x, 0, L)))
sol = Sum(bn*sin(n*pi*x/L)*exp(-k*(n*pi/L)**2*t), (n, 1, oo))
simplify(sol.args[0].diff(t) - k*sol.args[0].diff(x, 2))
sum(bn.subs(n, i)*sin(i*pi*x/L) for i in range(1, 6)).subs({L: 1, x: Rational(1, 2)}).evalf()
fourier_series(x*(pi - x), (x, 0, pi)).truncate(4)
fs = fourier_series(Piecewise((-1, x < 0), (1, True)), (symbols('x'), -pi, pi))
G = exp(-x**2/(4*k*t))/sqrt(4*pi*k*t)
simplify(G.diff(t) - k*G.diff(x, 2))
integrate(G, (x, 0, oo))
X1, Y1 = symbols('x y')
F = Function('F')
s = pdsolve(2*F(X1, Y1).diff(X1) + 3*F(X1, Y1).diff(Y1) + F(X1, Y1) - X1*Y1, F(X1, Y1))
checkpdesol(2*F(X1, Y1).diff(X1) + 3*F(X1, Y1).diff(Y1) + F(X1, Y1) - X1*Y1, s)
classify_pde(X1*F(X1, Y1).diff(X1) - Y1*F(X1, Y1).diff(Y1))

# %% transforms
from sympy import *
t, s, w, a, b = symbols('t s omega a b', positive=True)
x = symbols('x', real=True)
laplace_transform(t**2*exp(-a*t)*sin(b*t), t, s)
laplace_transform(Heaviside(t - 2)*(t - 2), t, s)
laplace_transform(cosh(a*t) - DiracDelta(t - 1), t, s, noconds=True)
inverse_laplace_transform((s + 3)/((s + 1)*(s**2 + 4)), s, t)
inverse_laplace_transform(exp(-2*s)/(s*(s + 1)), s, t)
inverse_laplace_transform(1/(s**2 + 2*s + 5)**2, s, t)
fourier_transform(exp(-a*x**2), x, w)
fourier_transform(exp(-a*Abs(x)), x, w)
inverse_fourier_transform(sqrt(pi)*exp(-pi**2*w**2), w, x)
mellin_transform(exp(-t), t, s)
hankel_transform(exp(-a*t), t, w, 0)
sine_transform(exp(-a*t), t, w)
cosine_transform(1/sqrt(t), t, w)
Y = Function('Y')
y = Function('y')
from sympy.integrals.laplace import laplace_correspondence, laplace_initial_conds
L = laplace_transform(y(t).diff(t, 2) + 3*y(t).diff(t) + 2*y(t) - exp(-3*t), t, s, noconds=True)
L = laplace_correspondence(L, {y: Y})
L = laplace_initial_conds(L, t, {y: [1, 0]})
Ys = solve(L, Y(s))[0]
apart(Ys, s)
inverse_laplace_transform(Ys, s, t)

# %% variations and brachistochrone
from sympy import *
from sympy.calculus.euler import euler_equations
x, g, c = symbols('x g c', positive=True)
y = Function('y')
Lg = sqrt((1 + y(x).diff(x)**2)/(2*g*y(x)))
e = euler_equations(Lg, y(x), x)[0]
simplify(e)
H = simplify(Lg - y(x).diff(x)*Lg.diff(y(x).diff(x)))
sl = solve(Eq(H, c), y(x).diff(x))
th, R = symbols('theta R', positive=True)
X, Y = R*(th - sin(th)), R*(1 - cos(th))
yp = simplify(diff(Y, th)/diff(X, th))
simplify((H.subs(y(x).diff(x), symbols('p')).subs(y(x), Y)).subs(symbols('p'), yp))
S = simplify(integrate(sqrt((diff(X, th)**2 + diff(Y, th)**2)/(2*g*Y)).simplify(), (th, 0, pi)))
soap = dsolve(Eq(y(x).diff(x), sqrt(y(x)**2/c**2 - 1)), y(x))

# %% power series and special functions
from sympy import *
x, z = symbols('x z')
n = symbols('n', integer=True, nonnegative=True)
H = [hermite(k, x) for k in range(6)]
[integrate(hermite(2, x)*hermite(k, x)*exp(-x**2), (x, -oo, oo)) for k in range(4)]
simplify(diff(besselj(0, x), x))
besselsimp(besselj(Rational(1, 2), x))
series(besselj(1, x), x, 0, 8)
series(gamma(x), x, 0, 3)
series(tan(x)/x, x, 0, 8)
series(log(sin(x)/x), x, 0, 8)
series(sqrt(x**2 + x), x, oo, 4)
series(exp(sin(x)), x, 0, 7)
limit((1 + 1/x)**x, x, oo)
limit(x*(sqrt(x**2 + 1) - x), x, oo)
expand_func(gamma(x + 3))
hyperexpand(hyper([1, 1], [2], z))
hyperexpand(meijerg([[], []], [[0], []], z))
Ynm(2, 1, symbols('theta', real=True), symbols('phi', real=True)).expand(func=True)
assoc_legendre(3, 2, x)
integrate(x**3/(exp(x) - 1), (x, 0, oo))
integrate(exp(-x**2)*log(x), (x, 0, oo))
integrate(besselj(0, x)*exp(-x), (x, 0, oo))
integrate(1/(x**4 + 1), (x, 0, oo))
integrate(log(x)/(1 + x**2), (x, 0, oo))
integrate(sin(x)**2/x**2, (x, -oo, oo))
residue(1/(z**2 + 1)**2, z, I)
gosper_sum(n*2**n, (n, 0, symbols('m', integer=True)))
summation(1/(n**2 + 1), (n, 0, oo))
summation(x**n/factorial(n), (n, 0, oo))
rsolve(Function('y')(n + 2) - Function('y')(n + 1) - Function('y')(n), Function('y')(n), {Function('y')(0): 0, Function('y')(1): 1})
