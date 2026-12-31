"""Mechanics and dynamics."""

# %% double pendulum by Lagrange's method, to numbers
from sympy import symbols, sin, cos, simplify, lambdify, Matrix, Function, solve, diff, trigsimp, Rational, pi, expand
from sympy.physics.mechanics import dynamicsymbols, LagrangesMethod, ReferenceFrame, Point, Particle, Lagrangian, find_dynamicsymbols, mechanics_printing, mlatex
import numpy as np
from scipy.integrate import odeint
q1, q2 = dynamicsymbols('theta1 theta2')
q1d, q2d = dynamicsymbols('theta1 theta2', 1)
m1, m2, l1, l2, g = symbols('m1 m2 l1 l2 g', positive=True)
N = ReferenceFrame('N')
O = Point('O')
O.set_vel(N, 0)
A = N.orientnew('A', 'Axis', [q1, N.z])
B = N.orientnew('B', 'Axis', [q2, N.z])
P = O.locatenew('P', l1*A.x)
R = P.locatenew('R', l2*B.x)
P.v2pt_theory(O, N, A)
R.v2pt_theory(P, N, B)
ParP = Particle('ParP', P, m1)
ParR = Particle('ParR', R, m2)
ParP.potential_energy = -m1*g*l1*cos(q1)
ParR.potential_energy = -m2*g*(l1*cos(q1) + l2*cos(q2))
L = Lagrangian(N, ParP, ParR)
simplify(L)
LM = LagrangesMethod(L, [q1, q2], bodies=[ParP, ParR], frame=N)
eqs = LM.form_lagranges_equations()
simplify(eqs)
LM.mass_matrix
LM.mass_matrix_full
LM.forcing
LM.forcing_full
rhs = LM.rhs()
simplify(rhs)
mlatex(simplify(rhs[2]))
op = {q1: 0, q2: 0, q1d: 0, q2d: 0}
lin = LM.linearize(q_ind=[q1, q2], qd_ind=[q1d, q2d], op_point=op, A_and_B=True)
AA = simplify(lin[0])
AA.subs({m1: 1, m2: 1, l1: 1, l2: 1}).eigenvals()
num = {m1: 1, m2: Rational(1, 2), l1: 1, l2: Rational(3, 4), g: Rational(981, 100)}
F = lambdify([[q1, q2, q1d, q2d]], rhs.subs(num), 'numpy')
F([0.1, 0.2, 0.0, 0.0])
sol = odeint(lambda y, t: np.array(F(y), dtype=float).flatten(), [0.1, 0.2, 0, 0], np.linspace(0, 1, 5))
np.round(sol, 5)

# %% double pendulum by hand
from sympy import *
t = symbols('t')
g, L1, L2, M1, M2 = symbols('g L_1 L_2 M_1 M_2', positive=True)
th1, th2 = [Function(n)(t) for n in ('theta_1', 'theta_2')]
x1 = L1*sin(th1)
y1 = -L1*cos(th1)
x2 = x1 + L2*sin(th2)
y2 = y1 - L2*cos(th2)
T = M1*(diff(x1, t)**2 + diff(y1, t)**2)/2 + M2*(diff(x2, t)**2 + diff(y2, t)**2)/2
V = M1*g*y1 + M2*g*y2
Lag = simplify(T - V)
E1 = simplify(diff(diff(Lag, diff(th1, t)), t) - diff(Lag, th1))
E2 = simplify(diff(diff(Lag, diff(th2, t)), t) - diff(Lag, th2))
S1 = solve([E1, E2], [diff(th1, t, 2), diff(th2, t, 2)])
a1 = simplify(S1[diff(th1, t, 2)])
a2 = simplify(S1[diff(th2, t, 2)])
latex(a1)
from sympy.calculus.euler import euler_equations
eu = euler_equations(Lag, [th1, th2], t)
[simplify(e.lhs - (-s)) for e, s in zip(eu, [E1, E2])]
w1, w2 = symbols('omega_1 omega_2')
u1, u2 = symbols('u_1 u_2')
f1 = a1.subs({diff(th1, t): w1, diff(th2, t): w2}).subs({th1: u1, th2: u2})
from sympy.utilities.codegen import codegen
code = codegen(('acc', f1), 'C99', 'pend', header=False)
print(code[0][1])
print(code[1][1])
fast = lambdify((u1, u2, w1, w2, g, L1, L2, M1, M2), f1)
fast(0.3, -0.2, 1.0, 0.5, 9.81, 1.0, 0.7, 2.0, 1.5)

# %% rolling disc by Kane's method
from sympy import symbols, sin, cos, tan, simplify, zeros, trigsimp, eye
from sympy.physics.mechanics import *
q1, q2, q3, u1, u2, u3 = dynamicsymbols('q1 q2 q3 u1 u2 u3')
q1d, q2d, q3d, u1d, u2d, u3d = dynamicsymbols('q1 q2 q3 u1 u2 u3', 1)
r, m, g = symbols('r m g')
N = ReferenceFrame('N')
Y = N.orientnew('Y', 'Axis', [q1, N.z])
L = Y.orientnew('L', 'Axis', [q2, Y.x])
R = L.orientnew('R', 'Axis', [q3, L.y])
w_R_N_qd = R.ang_vel_in(N)
R.set_ang_vel(N, u1*L.x + u2*L.y + u3*L.z)
C = Point('C')
C.set_vel(N, 0)
Dmc = C.locatenew('Dmc', r*L.z)
Dmc.v2pt_theory(C, N, R)
Dmc.a2pt_theory(C, N, R)
I = inertia(L, m/4*r**2, m/2*r**2, m/4*r**2)
kd = [dot(R.ang_vel_in(N) - w_R_N_qd, uv) for uv in L]
ForceList = [(Dmc, -m*g*Y.z)]
BodyD = RigidBody('BodyD', Dmc, R, m, (I, Dmc))
KM = KanesMethod(N, q_ind=[q1, q2, q3], u_ind=[u1, u2, u3], kd_eqs=kd)
fr, frstar = KM.kanes_equations([BodyD], ForceList)
simplify(fr)
simplify(frstar)
MM = KM.mass_matrix
forcing = KM.forcing
rhs = MM.inv()*forcing
rhs.simplify()
rhs
kdd = KM.kindiffdict()
mprint(rhs)
kdd
BodyD.kinetic_energy(N)
simplify(BodyD.angular_momentum(C, N).to_matrix(L))
simplify(BodyD.linear_momentum(N).to_matrix(L))
rh = KM.rhs()
simplify(rh)

# %% cart and pendulum, linearised, controllable
from sympy import *
from sympy.physics.mechanics import *
x, th = dynamicsymbols('x theta')
v, om = dynamicsymbols('v omega')
F = dynamicsymbols('F')
M, m, l, g, b, Ip = symbols('M m l g b I_p', positive=True)
N = ReferenceFrame('N')
A = N.orientnew('A', 'Axis', [th, N.z])
O = Point('O')
O.set_vel(N, 0)
C = O.locatenew('C', x*N.x)
C.set_vel(N, v*N.x)
G = C.locatenew('G', l*A.y)
A.set_ang_vel(N, om*N.z)
G.v2pt_theory(C, N, A)
cart = Particle('cart', C, M)
rod = RigidBody('rod', G, A, m, (inertia(A, 0, 0, Ip), G))
kde = [x.diff() - v, th.diff() - om]
km = KanesMethod(N, q_ind=[x, th], u_ind=[v, om], kd_eqs=kde)
fr, frs = km.kanes_equations([cart, rod], [(C, (F - b*v)*N.x), (G, -m*g*N.y)])
simplify(fr + frs)
lin = km.to_linearizer()
Al, Bl, inp = km.linearize(A_and_B=True, op_point={x: 0, th: 0, v: 0, om: 0, F: 0}, new_method=True)
As = simplify(Al)
Bs = simplify(Bl)
inp
ctrb = Matrix.hstack(*[As**k*Bs for k in range(4)])
simplify(ctrb.det())
ctrb.rank()
factor(As.charpoly().as_expr())
nums = {M: 0.5, m: 0.2, b: 0.1, l: 0.3, g: 9.8, Ip: 0.006}
An = As.subs(nums)
[N_.evalf(8) for N_ in An.eigenvals()]

# %% four-bar linkage constraint
from sympy import *
from sympy.physics.mechanics import *
q1, q2, q3 = dynamicsymbols('q1 q2 q3')
u1, u2, u3 = dynamicsymbols('u1 u2 u3')
l = symbols('l1:5', positive=True)
m = symbols('m1:4', positive=True)
g = symbols('g')
N = ReferenceFrame('N')
A = N.orientnew('A', 'Axis', (q1, N.z))
B = A.orientnew('B', 'Axis', (q2, N.z))
C = B.orientnew('C', 'Axis', (q3, N.z))
A.set_ang_vel(N, u1*N.z)
B.set_ang_vel(A, u2*N.z)
C.set_ang_vel(B, u3*N.z)
P1 = Point('P1')
P2 = P1.locatenew('P2', l[0]*A.x)
P3 = P2.locatenew('P3', l[1]*B.x)
P4 = P3.locatenew('P4', l[2]*C.x)
loop = P4.pos_from(P1) - l[3]*N.x
cons = Matrix([loop.dot(N.x), loop.dot(N.y)])
trigsimp(cons)
Jc = cons.jacobian([q1, q2, q3])
simplify(Jc[:, 1:].det())
dcons = trigsimp(cons.diff(dynamicsymbols._t).subs({q1.diff(): u1, q2.diff(): u2, q3.diff(): u3}))
sol = solve(list(dcons), [u2, u3])
simplify(sol[u2])
P1.set_vel(N, 0)
P2.v2pt_theory(P1, N, A)
P3.v2pt_theory(P2, N, B)
P4.v2pt_theory(P3, N, C)
particles = [Particle('Pa%d' % i, p, mm) for i, (p, mm) in enumerate(zip([P2, P3, P4], m))]
fl = [(p.point, -p.mass*g*N.y) for p in particles]
km = KanesMethod(N, q_ind=[q1], q_dependent=[q2, q3], u_ind=[u1], u_dependent=[u2, u3], kd_eqs=[q1.diff() - u1, q2.diff() - u2, q3.diff() - u3], configuration_constraints=list(cons), velocity_constraints=list(dcons))
fr, frs = km.kanes_equations(particles, fl)
vals = {l[0]: 1, l[1]: 3, l[2]: 2, l[3]: 3, m[0]: 1, m[1]: 1, m[2]: 1, g: 10}
sub = {q1: 1.0, q2: 0.5, q3: 1.5, u1: 1.0, u2: 0.3, u3: 0.2}
fr.subs(vals).subs(sub).evalf(6)
km.mass_matrix.subs(vals).subs(sub).evalf(6)

# %% joints framework, a robot arm
from sympy import *
from sympy.physics.mechanics import *
q1, q2, u1, u2 = dynamicsymbols('q1 q2 u1 u2')
T1, T2 = dynamicsymbols('T1 T2')
l1, l2, m1, m2, I1, I2, g = symbols('l1 l2 m1 m2 I1 I2 g', positive=True)
ground = RigidBody('ground')
a1 = RigidBody('a1', mass=m1, central_inertia=inertia(ReferenceFrame('F1'), 0, 0, I1))
a2 = RigidBody('a2', mass=m2, central_inertia=inertia(ReferenceFrame('F2'), 0, 0, I2))
j1 = PinJoint('j1', ground, a1, coordinates=q1, speeds=u1, child_point=-l1/2*a1.x, joint_axis=ground.z)
j2 = PinJoint('j2', a1, a2, coordinates=q2, speeds=u2, parent_point=l1/2*a1.x, child_point=-l2/2*a2.x, joint_axis=a1.z)
j1.kdes
system = System.from_newtonian(ground)
system.add_joints(j1, j2)
system.apply_uniform_gravity(-g*ground.y)
system.add_actuators(TorqueActuator(T1, ground.z, a1, ground), TorqueActuator(T2, a1.z, a2, a1))
system.validate_system()
eoms = system.form_eoms()
simplify(eoms)
simplify(system.mass_matrix)
simplify(system.forcing)
J = a2.masscenter.pos_from(ground.masscenter).to_matrix(ground.frame).jacobian([q1, q2])
simplify(J)

# %% spinning top and Euler angles
from sympy import *
from sympy.physics.vector import *
phi, theta, psi = dynamicsymbols('phi theta psi')
A, C, M, g, l = symbols('A C M g l', positive=True)
N = ReferenceFrame('N')
B = N.orientnew('B', 'Body', [phi, theta, psi], '313')
w = B.ang_vel_in(N)
R = N.dcm(B)
simplify(R*R.T)
simplify(R.det())
wb = [trigsimp(w.dot(e)) for e in B]
T = simplify(A*(wb[0]**2 + wb[1]**2)/2 + C*wb[2]**2/2)
L = T - M*g*l*cos(theta)
t = dynamicsymbols._t
p_phi = simplify(diff(L, phi.diff(t)))
p_psi = diff(L, psi.diff(t))
pp, ps = symbols('p_phi p_psi')
s = solve([p_phi - pp, p_psi - ps], [phi.diff(t), psi.diff(t)], dict=True)
simplify(s[0][phi.diff(t)])
simplify(diff(diff(L, theta.diff(t)), t) - diff(L, theta))
kinematic_equations(symbols('w1:4'), [phi, theta, psi], 'body', 313)
vlatex(p_phi)
B.partial_velocity(N, phi.diff(t)) if hasattr(B, 'partial_velocity') else None
w.dt(N)
q = Quaternion.from_rotation_matrix(R.subs({phi: 0.3, theta: 0.4, psi: 0.5}))
Quaternion.from_euler([pi/3, pi/4, pi/6], 'ZXZ').to_rotation_matrix()

# %% beam deflection
from sympy import *
from sympy.physics.continuum_mechanics.beam import Beam
E, I, L, P, w = symbols('E I L P w', positive=True)
x = symbols('x')
R1, R2, M1, M2 = symbols('R1 R2 M1 M2')
b = Beam(L, E, I)
b.apply_load(R1, 0, -1)
b.apply_load(R2, L, -1)
b.apply_load(M1, 0, -2)
b.apply_load(-w, 0, 0)
b.apply_load(-P, L/2, -1)
b.bc_deflection = [(0, 0), (L, 0)]
b.bc_slope = [(0, 0)]
b.solve_for_reaction_loads(R1, R2, M1)
b.reaction_loads
b.shear_force()
b.bending_moment()
b.slope()
b.deflection()
simplify(b.deflection().subs(x, L/2).doit())
c = Beam(10, 200*10**9, Rational(8, 10**5))
F1, F2 = symbols('F1 F2')
c.apply_support(0, 'pin')
c.apply_support(10, 'roller')
c.apply_load(-5000, 4, -1)
c.apply_load(-1000, 6, 0, end=10)
R_0, R_10 = symbols('R_0 R_10')
c.solve_for_reaction_loads(R_0, R_10)
c.reaction_loads
c.max_shear_force()
c.max_bmoment()
c.point_cflexure()
c.shear_stress()

# %% orbit of a planet
from sympy import *
t, r0, v0, G, M, m = symbols('t r_0 v_0 G M m', positive=True)
phi = symbols('phi', real=True)
u = Function('u')
h, mu, e = symbols('h mu e', positive=True)
binet = Eq(u(phi).diff(phi, 2) + u(phi), mu/h**2)
s = dsolve(binet, u(phi), ics={u(0): mu*(1 + e)/h**2, u(phi).diff(phi).subs(phi, 0): 0})
r = simplify(1/s.rhs)
r.series(e, 0, 3)
a = simplify((r.subs(phi, 0) + r.subs(phi, pi))/2)
E, M_ = symbols('E M_a')
kepler = Eq(M_, E - e*sin(E))
nsolve(kepler.subs({M_: 1, e: 0.0167}), E, 1, prec=30)
ee = Symbol('e')
approx = M_ + sum(2/Integer(n)*besselj(n, n*ee)*sin(n*M_) for n in range(1, 4))
series(approx, ee, 0, 4)
approx.subs({M_: 1, ee: 0.0167}).evalf(12)
prec = 6*pi*G*M/(symbols('c')**2*symbols('a')*(1 - ee**2))
from scipy.constants import G as Gn, c as cn
float(prec.subs({G: Gn, M: 1.989e30, symbols('c'): cn, symbols('a'): 5.791e10, ee: 0.2056}))*206265*415.2

# %% damped driven oscillator
from sympy import *
t = symbols('t', positive=True)
m, c, k, F0, w = symbols('m c k F_0 omega', positive=True)
x = Function('x')
ode = Eq(m*x(t).diff(t, 2) + c*x(t).diff(t) + k*x(t), F0*cos(w*t))
sol = dsolve(ode.subs({m: 1, c: Rational(1, 2), k: 4, F0: 1}), x(t))
checkodesol(ode.subs({m: 1, c: Rational(1, 2), k: 4, F0: 1}), sol)
sol2 = dsolve(ode.subs({m: 1, c: 2, k: 1, F0: 0}), x(t), ics={x(0): 1, x(t).diff(t).subs(t, 0): 0})
z, w0 = symbols('zeta omega_0', positive=True)
gen = dsolve(x(t).diff(t, 2) + 2*z*w0*x(t).diff(t) + w0**2*x(t), x(t))
X = F0/(k - m*w**2 + I*c*w)
amp = simplify(Abs(X))
ph = simplify(arg(X))
wres = solve(diff(amp**2, w), w)
amp.subs(w, wres[0]).simplify() if wres else None
ser = series(amp, w, 0, 4)
lambdify((w, m, c, k, F0), amp)(1.5, 1, 0.5, 4, 1)

# %% normal modes of coupled masses
from sympy import *
k, m, w = symbols('k m omega', positive=True)
n = 4
K = k*Matrix(n, n, lambda i, j: 2 if i == j else (-1 if abs(i - j) == 1 else 0))
M = m*eye(n)
D = (K - w**2*M).det()
factor(D)
f = solve(D, w)
[simplify(v) for v in f]
[N(v.subs({k: 1, m: 1}), 10) for v in f]
vecs = (K/k).eigenvects()
P, Dg = (K/k).diagonalize()
simplify(P.inv()*(K/k)*P - Dg)
Po, Do = (K/k)[:3, :3].diagonalize(normalize=True)
simplify(Po.T*Po)

# %% muscles and biomechanics
from sympy import *
from sympy.physics.mechanics import *
from sympy.physics.biomechanics import *
q = dynamicsymbols('q')
origin, ins = Point('O'), Point('P')
N = ReferenceFrame('N')
ins.set_pos(origin, q*N.x)
path = LinearPathway(origin, ins)
act = FirstOrderActivationDeGroote2016.with_defaults('muscle')
act.rhs()
F_M_max, l_M_opt, l_T_slack, v_M_max, a_opt, b_fv = symbols('F_M_max l_M_opt l_T_slack v_M_max alpha_opt beta')
mus = MusculotendonDeGroote2016.with_defaults('mus', path, act, tendon_slack_length=l_T_slack, peak_isometric_force=F_M_max, optimal_fiber_length=l_M_opt, maximal_fiber_velocity=v_M_max, optimal_pennation_angle=a_opt, fiber_damping_coefficient=b_fv)
mus.force
mus.rhs()
mus.x
fl = FiberForceLengthActiveDeGroote2016.with_defaults(symbols('l_M_tilde'))
fl.doit()
fl.doit().subs(symbols('l_M_tilde'), 1).evalf()
from sympy import ccode
ccode(fl)
