# %% solve_ivp, all methods
import numpy as np
from scipy.integrate import solve_ivp
def lotka(t, z, a, b, c, d):
    x, y = z
    return [a*x - b*x*y, -c*y + d*x*y]
rk = solve_ivp(lotka, [0, 5], [10, 5], args=(1.5, 1, 3, 1))
rk
r23 = solve_ivp(lotka, [0, 5], [10, 5], args=(1.5, 1, 3, 1), method='RK23', rtol=1e-6, atol=1e-8)
r23.y[:, -1], r23.nfev, r23.njev, r23.t.shape
dop = solve_ivp(lotka, [0, 5], [10, 5], args=(1.5, 1, 3, 1), method='DOP853', t_eval=np.linspace(0, 5, 6))
dop.y, dop.nfev, dop.t
rad = solve_ivp(lotka, [0, 5], [10, 5], args=(1.5, 1, 3, 1), method='Radau')
rad.y[:, -1], rad.nfev, rad.njev, rad.nlu
bdf = solve_ivp(lotka, [0, 5], [10, 5], args=(1.5, 1, 3, 1), method='BDF')
bdf.y[:, -1], bdf.nfev, bdf.njev, bdf.nlu
lso = solve_ivp(lotka, [0, 5], [10, 5], args=(1.5, 1, 3, 1), method='LSODA')
lso.y[:, -1], lso.nfev, lso.njev, lso.nlu, lso.t.shape
print(lso)
print(rk)
lso.message, lso.success, lso.status

# %% solve_ivp, dense output and events
import numpy as np
from scipy.integrate import solve_ivp
def cannon(t, y): return [y[1], -0.5]
def hit_ground(t, y): return y[0]
hit_ground.terminal = True
hit_ground.direction = -1
def apex(t, y): return y[1]
s = [solve_ivp(cannon, [0, 100], [0, 10], events=(hit_ground, apex), dense_output=True)][0]
s.t_events
np.round(s.y_events, 9)
s.t
s.sol(s.t_events[1][0])
s.sol(np.linspace(0, 30, 4))
s.message
s.sol
for m in ('RK23', 'RK45', 'DOP853', 'Radau', 'BDF', 'LSODA'):
    q = solve_ivp(lambda t, y: -y + np.sin(t), (0, 3), [1.0], method=m, dense_output=True)
    print(m, q.status, q.nfev, q.njev, q.nlu, len(q.t), float(q.sol(1.7)[0]))

# %% solve_ivp, stiff with a Jacobian
import numpy as np
from scipy.integrate import solve_ivp
def rob(t, y): return [-0.04*y[0] + 1e4*y[1]*y[2], 0.04*y[0] - 1e4*y[1]*y[2] - 3e7*y[1]**2, 3e7*y[1]**2]
def jac(t, y): return [[-0.04, 1e4*y[2], 1e4*y[1]], [0.04, -1e4*y[2] - 6e7*y[1], -1e4*y[1]], [0, 6e7*y[1], 0]]
for m in ('Radau', 'BDF', 'LSODA'):
    q = solve_ivp(rob, (0, 100), [1, 0, 0], method=m, jac=jac, rtol=1e-6, atol=1e-9)
    print(m, q.nfev, q.njev, q.nlu, q.y[:, -1])
q = solve_ivp(lambda t, y: 1j*y, (0, 2), [1 + 0j], method='RK45')
q.y[:, -1]
q = solve_ivp(lambda t, y: 1j*y, (0, 2), [1 + 0j], method='BDF')
q.y[:, -1], q.nfev
solve_ivp(rob, (0, 100), [1, 0, 0], method='nope')
solve_ivp(rob, (0, 1), [[1, 0, 0]])
solve_ivp(rob, (1, 0), [1, 0, 0], max_step=0.1).t
solve_ivp(lambda t, y: A @ y, (0, 1), [1, 0], vectorized=True)
A = np.array([[0, 1], [-1, 0]])
solve_ivp(lambda t, y: A @ y, (0, 1), [1, 0], vectorized=True, method='Radau').y[:, -1]
solve_ivp(lambda t, y: A @ y, (0, 1), [1, 0], jac=A, method='BDF', first_step=0.01).y[:, -1]

# %% odeint
import numpy as np
from scipy.integrate import odeint
def pend(y, t, b, c):
    theta, omega = y
    return [omega, -b*omega - c*np.sin(theta)]
t = np.linspace(0, 10, 11)
sol = odeint(pend, [np.pi - 0.1, 0.0], t, args=(0.25, 5.0))
sol
sol, info = odeint(pend, [np.pi - 0.1, 0.0], t, args=(0.25, 5.0), full_output=True)
sorted(info)
info['nst'], info['nfe'], info['nje'], info['nqu'], info['mused'], info['message']
info['tcur'], info['hu']
info['lenrw'], info['leniw'], info['imxer']
odeint(lambda t, y: -2*y, 1.0, [0, 0.5, 1], tfirst=True)
odeint(lambda y, t: -1000*(y - np.cos(t)), 0, [0, 0.1, 1], rtol=1e-8, atol=1e-10)
odeint(pend, [1, 0], t[:3], args=(0.25, 5.0), Dfun=lambda y, t, b, c: [[0, 1], [-c*np.cos(y[0]), -b]])
odeint(pend, [1, 0], t[:3], args=(0.25, 5.0), hmax=0.1, tcrit=[0.5])
odeint(pend, [1, 0], 1.0)

# %% fsolve and root
import numpy as np
from scipy.optimize import fsolve, root, root_scalar
def f(x): return [x[0]*np.cos(x[1]) - 4, x[1]*x[0] - x[1] - 5]
r = fsolve(f, [1, 1])
r
np.isclose(f(r), [0.0, 0.0])
fsolve(lambda x: x**2 - 2, 1.0)
x, info, ier, msg = fsolve(lambda x: x + 2*np.cos(x), 0.3, full_output=True)
x, ier, msg, info['nfev']
sorted(info)
fsolve(lambda x: x**2 + 1, 1.0, full_output=True)[2:]
fsolve(f, [1, 1], fprime=lambda x: [[np.cos(x[1]), -x[0]*np.sin(x[1])], [x[1], x[0] - 1]], full_output=True)[1]['njev']
s = root(f, [1, 1])
print(s)
s.x, s.success, s.status, s.nfev, s.message, s.method
root(f, [1, 1], method='lm').x
root(f, [1, 1], method='df-sane', options={'maxfev': 30}).x
root(f, [1, 1], method='nothing')
root(f, [1, 1], jac=lambda x: np.array([[np.cos(x[1]), -x[0]*np.sin(x[1])], [x[1], x[0] - 1]])).njev
fsolve(lambda x: [x[0], x[1], 1], [1, 1])
root_scalar(lambda x: x**3 - 1, bracket=[0, 3], method='brentq')
root_scalar(lambda x: x**3 - 1, x0=0.2, fprime=lambda x: 3*x**2, method='newton')
root_scalar(lambda x: x**3 - 1, x0=0.2, x1=3)
root_scalar(lambda x: (x**3 - 1, 3*x**2, 6*x), x0=0.2, fprime=True, fprime2=True, method='halley')
for m in ('bisect', 'ridder', 'brentq', 'brenth', 'toms748'):
    print(m, root_scalar(lambda x: np.cos(x) - x, bracket=(0, 1), method=m))

# %% one variable root finders
import numpy as np
from scipy.optimize import bisect, ridder, brentq, brenth, newton, toms748, fixed_point, minimize_scalar, bracket, brent, golden, fminbound
g = lambda x: x**3 - 2*x - 5
bisect(g, 2, 3), ridder(g, 2, 3), brentq(g, 2, 3), brenth(g, 2, 3), toms748(g, 2, 3)
brentq(g, 2, 3, full_output=True)[1]
brentq(g, 3, 4)
newton(g, 2), newton(g, 2, fprime=lambda x: 3*x**2 - 2)
newton(g, 2, full_output=True)
newton(lambda x: x**2 - np.array([1., 2., 3.]), np.ones(3), fprime=lambda x: 2*x)
newton(lambda x: x**2 + 1, 1.0, maxiter=5)
fixed_point(np.cos, 1.0), fixed_point(lambda x, c: np.sqrt(c/(x + 1)), [1.2, 1.3], args=(np.array([10., 12.]),))
h = lambda x: (x - 2)*x*(x + 2)**2
minimize_scalar(h)
print(minimize_scalar(h))
minimize_scalar(h, bounds=(-3, -1), method='bounded')
minimize_scalar(h, bracket=(0, 1), method='golden')
bracket(h)
brent(h), golden(h), fminbound(h, 0, 2)

# %% curve_fit and least_squares
import numpy as np
from scipy.optimize import curve_fit, leastsq, least_squares
def model(x, a, b, c): return a*np.exp(-b*x) + c
x = np.linspace(0, 4, 20)
y = model(x, 2.5, 1.3, 0.5) + 0.05*np.sin(17*x)
p, cov = curve_fit(model, x, y)
p
cov
curve_fit(model, x, y, p0=[2, 1, 0], sigma=0.1 + 0*x, absolute_sigma=True)
curve_fit(model, x, y, bounds=(0, [3., 1., 0.5]))
p, cov, out, msg, ier = curve_fit(model, x, y, full_output=True)
sorted(out), out['nfev'], msg, ier
curve_fit(lambda x, a, b: a*x + b, [1, 2, 3], [2, 4, 6.5])
curve_fit(model, x, y, method='trf')[0]
curve_fit(model, x, y, method='dogbox')[0]
curve_fit(model, x, y, jac=lambda x, a, b, c: np.stack([np.exp(-b*x), -a*x*np.exp(-b*x), 1 + 0*x], axis=1))[0]
curve_fit(lambda x, *p: x, x, y)
curve_fit(model, [1, 2], [1, 2])
leastsq(lambda p: p[0]*x + p[1] - y, [0, 0])
def rosen(x): return np.array([10*(x[1] - x[0]**2), 1 - x[0]])
print(least_squares(lambda p: p[0]*x + p[1] - y, [0, 0]))
for m in ('trf', 'dogbox', 'lm'):
    r = least_squares(rosen, [2, 2], method=m)
    print(m, r.x, r.nfev, r.njev, r.status)
least_squares(rosen, [2, 2], bounds=([-np.inf, 1.5], np.inf)).x
for loss in ('soft_l1', 'huber', 'cauchy', 'arctan'):
    r = least_squares(lambda p: p[0]*x + p[1] - y, [0, 0], loss=loss, f_scale=0.1)
    print(loss, r.x, r.nfev)
least_squares(rosen, [2, 2], jac='3-point').x
least_squares(rosen, [2, 2], x_scale='jac').x

# %% minimize without constraints
import numpy as np
from scipy.optimize import minimize, rosen, rosen_der, rosen_hess, rosen_hess_prod
x0 = [1.3, 0.7, 0.8, 1.9, 1.2]
# (slopes from differences have 8 digits, and the last ones change the path)
def show(r, digits=3): print(np.round(r.x, digits), round(float(r.fun), digits), r.message, r.success, r.status, sorted(r))
show(minimize(rosen, x0))
minimize(rosen, x0, method='Nelder-Mead', tol=1e-6)
minimize(rosen, x0, method='Powell')
for m in ('CG', 'BFGS', 'L-BFGS-B', 'SLSQP'): show(minimize(rosen, x0, method=m))
for m in ('CG', 'BFGS', 'L-BFGS-B', 'SLSQP', 'Newton-CG', 'trust-ncg', 'dogleg'):
    r = minimize(rosen, x0, method=m, jac=rosen_der, hess=rosen_hess if m in ('Newton-CG', 'trust-ncg', 'dogleg') else None)
    print(m, r.x, r.nit, r.nfev, r.njev, r.message)
minimize(rosen, x0, method='Newton-CG', jac=rosen_der, hessp=rosen_hess_prod).x
minimize(lambda x: (x - 3)**2, 0)
print(minimize(lambda x: (x[0] - 3)**2 + 1, [0.5]))
print(minimize(lambda x: (x[0] - 3)**2 + 1, [0.5], method='L-BFGS-B'))
minimize(lambda x, a: (x[0] - a)**2 + x[1]**2, [0, 1], args=(2,)).x
show(minimize(rosen, x0, options={'maxiter': 3}), 5)
minimize(rosen, x0, jac=rosen_der, options={'maxiter': 3})
minimize(rosen, x0, method='nothing')
minimize(rosen, x0, method='L-BFGS-B', jac=rosen_der).hess_inv.todense()
path = []
show(minimize(rosen, [0, 0], method='BFGS', callback=lambda x: path.append(x.copy())))
len(path), path[3]

# %% minimize with constraints
import numpy as np
from scipy.optimize import minimize, Bounds, LinearConstraint, NonlinearConstraint
fun = lambda x: (x[0] - 1)**2 + (x[1] - 2.5)**2
cons = ({'type': 'ineq', 'fun': lambda x: x[0] - 2*x[1] + 2},
        {'type': 'ineq', 'fun': lambda x: -x[0] - 2*x[1] + 6},
        {'type': 'ineq', 'fun': lambda x: -x[0] + 2*x[1] + 2})
bnds = ((0, None), (0, None))
minimize(fun, (2, 0), method='SLSQP', bounds=bnds, constraints=cons)
print(minimize(fun, (2, 0), bounds=((0, 0.5), (0, None))))
minimize(fun, (2, 0), constraints={'type': 'eq', 'fun': lambda x: x[0] + x[1] - 1}).x
minimize(fun, (2, 0), bounds=Bounds([0, 0], [1, 1])).x
minimize(fun, (2, 0), method='SLSQP', constraints=LinearConstraint([[1, 1]], -np.inf, 1)).x
np.round(minimize(fun, (2, 0), method='SLSQP', constraints=NonlinearConstraint(lambda x: x[0]**2 + x[1]**2, 0, 1)).x, 6)
minimize(fun, (2, 0), method='Nelder-Mead', bounds=((0, 0.5), (0, 1))).x
minimize(fun, (2, 0), method='Powell', bounds=((0, 0.5), (0, 1))).x

# %% older minimizers
import numpy as np
from scipy.optimize import fmin, fmin_powell, fmin_cg, fmin_bfgs, fmin_l_bfgs_b, fmin_slsqp, fmin_ncg, approx_fprime, check_grad, line_search, rosen, rosen_der, rosen_hess
fmin(rosen, [0, 1], disp=False)
fmin(lambda x: (x - 1)**2, 0)
fmin_powell(rosen, [0, 1], disp=False)
fmin_cg(rosen, [0, 1], rosen_der, disp=False)
fmin_bfgs(rosen, [0, 1], fprime=rosen_der)
fmin_l_bfgs_b(rosen, [0, 1], rosen_der)
np.round(fmin_l_bfgs_b(rosen, [0, 1], approx_grad=True)[0], 4)
fmin_slsqp(rosen, [0, 1], fprime=rosen_der, iprint=0)
fmin_ncg(rosen, [0, 1], rosen_der, fhess=rosen_hess, disp=False)
approx_fprime([1.5, 2.0], rosen, 1e-8)
check_grad(rosen, rosen_der, [1.5, 2.0])
line_search(rosen, rosen_der, np.array([1.5, 2.0]), np.array([-1.0, 0.0]))

# %% quadrature
import numpy as np
from scipy.integrate import trapezoid, simpson, cumulative_trapezoid, cumulative_simpson, romb, quad, dblquad, tplquad
x = np.linspace(0, np.pi, 9)
y = np.sin(x)
trapezoid(y, x), simpson(y, x=x), romb(y, dx=np.pi/8)
cumulative_trapezoid(y, x, initial=0)
cumulative_simpson(y, x=x)
trapezoid([1, 2, 3]), trapezoid([[0, 1, 2], [3, 4, 5]], axis=0)
simpson(y[:-1], x=x[:-1])
quad(lambda x: np.exp(-x**2), -np.inf, np.inf)
dblquad(lambda y, x: x*y**2, 0, 2, 0, 1)
dblquad(lambda y, x: x*y, 0, 1, lambda x: x, lambda x: 2 - x)
tplquad(lambda z, y, x: x*y*z, 1, 2, 2, 3, 0, 1)

# %% gradient and polyfit
import numpy as np
f = np.array([1, 2, 4, 7, 11, 16])
np.gradient(f), np.gradient(f, 2)
np.gradient(f, np.array([0., 1., 1.5, 3.5, 4., 6.]))
np.gradient(f, edge_order=2)
np.gradient(np.array([[1, 2, 6], [3, 4, 5]], dtype=float))
np.gradient(np.array([[1, 2, 6], [3, 4, 5]], dtype=float), axis=1)
np.gradient([1.0])
x = np.array([0.0, 1.0, 2.0, 3.0, 4.0, 5.0])
y = np.array([0.0, 0.8, 0.9, 0.1, -0.8, -1.0])
z = np.polyfit(x, y, 3)
z
np.polyval(z, 2.5), np.polyval([1, 2, 3], [0, 1, 2])
p = np.poly1d(z)
p(0.5), p.order, p.coeffs
print(np.poly1d([1, 2, 3]))
np.poly1d([1, 2, 3])
np.polyfit(x, y, 1, full=True)
np.polyfit(x, y, 1, cov=True)
np.polyfit(x, y, 1, w=[1, 1, 2, 2, 1, 1])
np.roots([1, -3, 2]), np.poly([1, 2]), np.polyder([1, 2, 3]), np.polyint([2, 2])
np.polymul([1, 1], [1, -1]), np.polyadd([1, 1], [1, 2, 3]), np.polysub([1], [1, 2]), np.polydiv([1, 0, -1], [1, 1])
np.interp(2.5, x, y), np.interp([-1, 0.5, 9], x, y)
np.convolve([1, 2, 3], [0, 1, 0.5]), np.trapezoid(y, x)
np.linalg.lstsq(np.vstack([x, np.ones(6)]).T, y)

# %% scipy.constants
import scipy.constants as const
from scipy import constants
const.c, const.h, const.hbar, const.G, const.g, const.e, const.R, const.k, const.N_A, const.sigma
const.m_e, const.m_p, const.epsilon_0, const.mu_0, const.alpha, const.Rydberg
const.eV, const.calorie, const.atm, const.bar, const.inch, const.mile, const.degree, const.hour, const.kilo, const.nano
constants.value('electron mass'), constants.unit('electron mass'), constants.precision('proton mass')
constants.physical_constants['speed of light in vacuum']
constants.find('Boltzmann')
constants.convert_temperature([-40, 40], 'Celsius', 'Kelvin')
constants.lambda2nu(1e-6)
const.nothing

# %% from SymPy to SciPy
import numpy as np
from sympy import *
from scipy.integrate import solve_ivp, odeint, quad
from scipy.optimize import fsolve, minimize, curve_fit, root_scalar, least_squares
t, x, y, w = symbols('t x y w')
eq = Matrix([y, -sin(x) - y/10])
f = lambdify((t, (x, y)), list(eq), 'numpy')
J = lambdify((t, (x, y)), eq.jacobian([x, y]), 'numpy')
s = solve_ivp(f, (0, 10), [1, 0], jac=J, method='Radau', t_eval=[0, 5, 10])
s.y
solve_ivp(f, (0, 10), [1, 0], jac=J, method='BDF').y[:, -1]
odeint(f, [1, 0], [0, 5, 10], tfirst=True)
g = exp(-x)*sin(3*x) - Rational(1, 5)
fsolve(lambdify(x, g), 0.1), fsolve(lambdify(x, g), 0.9, fprime=lambdify(x, diff(g, x)))
root_scalar(lambdify(x, g), bracket=[0, 0.5]).root
F = (x - 1)**2 + (y + 2)**4 + x*y
minimize(lambdify([(x, y)], F), [0, 0], jac=lambdify([(x, y)], [diff(F, x), diff(F, y)]), method='BFGS').x
minimize(lambdify([(x, y)], F), [0, 0], jac=lambdify([(x, y)], [diff(F, x), diff(F, y)]), hess=lambdify([(x, y)], hessian(F, (x, y))), method='trust-ncg').x
m = lambdify((x, w, y), y*cos(w*x))
xs = np.linspace(0, 3, 30)
curve_fit(m, xs, m(xs, 2.1, 1.3), p0=[2, 1])[0]
quad(lambdify(x, exp(-x**2)*cos(x)), 0, oo)
n = fsolve(lambda v: [v[0] + v[1] - 3, v[0]*v[1] - 2], [0, 5])
[nsimplify(v, tolerance=1e-8) for v in n]
Float(n[0]) + x
c = solve_ivp(f, (0, 10), [1, 0], dense_output=True).sol
c(np.array([1.0, 2.0])), c(3)

# %% rate equations
import numpy as np
from scipy.integrate import solve_ivp, odeint, simpson, cumulative_trapezoid
def sir(t, y, beta, gamma):
    S, I, R = y
    N = S + I + R
    return np.array([-beta*S*I/N, beta*S*I/N - gamma*I, gamma*I])
te = np.linspace(0, 160, 9)
q = solve_ivp(sir, (0, 160), [999, 1, 0], args=(0.3, 0.1), t_eval=te, rtol=1e-8)
q.y.T
np.argmax(q.y[1]), q.y.sum(axis=0), q.y.shape
peak = lambda t, y, b, g: y[1] - 100
peak.direction = -1
e = solve_ivp(sir, (0, 160), [999, 1, 0], args=(0.3, 0.1), events=peak, max_step=1.0)
e.t_events[0], e.y_events[0].shape
o = odeint(lambda y, t: sir(t, y, 0.3, 0.1), [999, 1, 0], te)
np.allclose(o.T, q.y, rtol=1e-4), o[-1]
simpson(q.y[1], x=te), cumulative_trapezoid(q.y[1], te)[-1]
K = np.array([[-2.0, 1, 0], [1, -2, 1], [0, 1, -2]])
heat = lambda t, u: K.dot(u)
solve_ivp(heat, (0, 1), np.array([0, 1.0, 0]), method='BDF', lband=1, uband=1)
solve_ivp(heat, (0, 1), np.array([0, 1.0, 0]), method='LSODA', lband=1, uband=1).y[:, -1]
solve_ivp(heat, (0, 1), np.array([0, 1.0, 0]), method='LSODA', min_step=0.01, first_step=0.1).t
odeint(lambda u, t: heat(t, u), [0, 1, 0], [0, 1], ml=1, mu=1)
def bad(t, y): raise ZeroDivisionError('in the function')
solve_ivp(bad, (0, 1), [1])
odeint(bad, [1], [0, 1])
solve_ivp(lambda t, y: y**2, (0, 2), [1.0]).message
blow = solve_ivp(lambda t, y: y**2, (0, 2), [1.0])
blow.status, blow.success
solve_ivp(heat, (0, 1), [0, 1.0, 0], rtol=-1)
solve_ivp(heat, (0, 1), [0, 1.0, 0], t_eval=[2])
solve_ivp(heat, (0, 1), [0, 1.0, 0], t_eval=[0.5, 0.2])

# %% fitting measurements
import numpy as np
from scipy.optimize import curve_fit, least_squares, leastsq
rs = np.random.RandomState(4)
T = np.array([0.5, 1, 2, 3, 4, 6, 8, 10])
V = np.array([0.38, 0.71, 1.20, 1.48, 1.77, 2.06, 2.21, 2.34])
def mm(S, Vmax, Km): return Vmax*S/(Km + S)
p, c = curve_fit(mm, T, V)
p, np.sqrt(np.diag(c))
r = V - mm(T, *p)
(r**2).sum(), 1 - (r**2).sum()/((V - V.mean())**2).sum()
curve_fit(mm, T, V, p0=[2, 2], sigma=0.05*V)
curve_fit(mm, T, V, p0=[2, 2], sigma=0.05*V, absolute_sigma=True)[1]
curve_fit(mm, T, V, p0=[2, 2], bounds=([0, 0], [2.5, 10]))[0]
curve_fit(mm, T, V, p0=[2, 2], sigma=np.diag(0.01 + 0*T))[0]
curve_fit(mm, T, V, p0=[2])
curve_fit(mm, T, V[:-1])
curve_fit(mm, T, V + np.nan)
def peaks(x, a, b, s): return a*np.exp(-(x - b)**2/(2*s**2))
X = np.linspace(-3, 3, 40)
Y = peaks(X, 2, 0.5, 0.8) + 0.02*rs.randn(40)
p, c = curve_fit(peaks, X, Y)
p
c
a, b = np.polyfit(np.log(T), np.log(V), 1)
a, b, np.exp(b)
A = np.vstack([T, np.ones(len(T))]).T
x, res, rank, sv = np.linalg.lstsq(A, V, rcond=None)
x, res, rank, sv
np.cov(T, V), np.corrcoef(T, V), np.average(V, weights=T)
xdata = np.array([[1., 2, 3, 4, 5], [2., 1, 4, 3, 5]])
curve_fit(lambda X, a, b, c: a*X[0] + b*X[1] + c, xdata, [5., 4, 11, 10, 16])[0]
fit = least_squares(lambda q: mm(T, *q) - V, [1, 1], jac=lambda q: np.array([T/(q[1] + T), -q[0]*T/(q[1] + T)**2]).T)
fit.x, fit.nfev, fit.grad.shape, fit.active_mask
least_squares(lambda q: mm(T, *q) - V, [1, 1], bounds=(2, 1))
least_squares(lambda q: mm(T, *q) - V, [1, 1], method='lm', loss='huber')
leastsq(lambda q: mm(T, *q) - V, [1, 1], Dfun=lambda q: np.array([T/(q[1] + T), -q[0]*T/(q[1] + T)**2]), col_deriv=True)
leastsq(lambda q: q[0]*q[1] - 1, [1, 1])

# %% solvers that give up
import warnings
import numpy as np
from scipy.integrate import *
from scipy.optimize import *
def blow_up(y, t): return y**2
def heard(f):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter('always')
        got = f()
    return got, [(v.category.__name__, str(v.message)) for v in w]
heard(lambda: odeint(blow_up, 1.0, [0, 0.5, 2, 3])[:2])
def stiff(y, t): return [-300*(y[0] - np.cos(t)), y[0] - y[1]]
def short():
    y, info = odeint(stiff, [1, 2], np.linspace(0, 3, 5), mxstep=30, full_output=True)
    return y[:2], info['message'], info['nst'][0], info['hu'][0]
heard(short)
heard(lambda: solve_ivp(lambda t, y: y**2, (0, 2), [1.0]).message)
heard(lambda: curve_fit(lambda x, a, b: a + b, [1, 2, 3], [1, 2, 3])[1])
heard(lambda: fsolve(lambda x: x**2 + 1, 1.0)[0] < 9)
with warnings.catch_warnings():
    warnings.simplefilter('error', ODEintWarning)
    odeint(blow_up, 1.0, [0, 0.5, 2, 3])
