"""Quantum mechanics, relativity, fields, optics, heat, units."""

# %% harmonic oscillator and ladder operators
from sympy import *
from sympy.physics.quantum import *
from sympy.physics.quantum.boson import *
from sympy.physics.quantum.operatorordering import normal_ordered_form, normal_order
a = BosonOp('a')
ad = Dagger(a)
Commutator(a, ad).doit()
qapply(ad*a*BosonFockKet(3))
normal_ordered_form(a*ad*a*ad, independent=True)
hbar, w, m = symbols('hbar omega m', positive=True)
X = sqrt(hbar/(2*m*w))*(a + ad)
P = I*sqrt(m*w*hbar/2)*(ad - a)
H = expand(P**2/(2*m) + m*w**2*X**2/2)
simplify(normal_ordered_form(H, independent=True))
from sympy.physics.qho_1d import psi_n, E_n, coherent_state
x = symbols('x', real=True)
p0 = psi_n(0, x, m, w)
[integrate(psi_n(i, x, 1, 1)*psi_n(j, x, 1, 1), (x, -oo, oo)) for i in range(3) for j in range(3)]
simplify(integrate(psi_n(1, x, m, w)*x**2*psi_n(1, x, m, w), (x, -oo, oo)))
E_n(3, w)

# %% hydrogen atom
from sympy import *
from sympy.physics.hydrogen import R_nl, E_nl, Psi_nlm, E_nl_dirac
r, Z = symbols('r Z', positive=True)
th, ph = symbols('theta phi', real=True)
[R_nl(n, l, r, 1) for n in range(1, 4) for l in range(n)]
[integrate(R_nl(n, 0, r)**2*r**2, (r, 0, oo)) for n in (1, 2, 3)]
integrate(R_nl(1, 0, r, Z)**2*r**3, (r, 0, oo))
integrate(R_nl(2, 1, r)*r**3*R_nl(1, 0, r), (r, 0, oo))
Psi_nlm(2, 1, 0, r, ph, th, Z)
E_nl(3, Z)
E_nl_dirac(2, 0, True, Z)
psi = R_nl(2, 1, r, 1)
u = r*psi
E2 = simplify((-u.diff(r, 2)/2 + (1/r**2 - 1/r)*u)/u)
P = R_nl(1, 0, r)**2*r**2
solve(diff(P, r), r)
dip = Integral(Psi_nlm(1, 0, 0, r, ph, th)*r*cos(th)*Psi_nlm(2, 1, 0, r, ph, th)*r**2*sin(th), (r, 0, oo), (th, 0, pi), (ph, 0, 2*pi))
simplify(dip.doit())
from sympy.physics.wigner import wigner_3j, wigner_6j, wigner_9j, clebsch_gordan, gaunt, wigner_d_small
wigner_3j(2, 6, 4, 0, 0, 0)
wigner_6j(3, 3, 3, 3, 3, 3)
clebsch_gordan(Rational(3, 2), Rational(1, 2), 2, Rational(1, 2), Rational(1, 2), 1)
gaunt(1, 0, 1, 1, 0, -1)
wigner_d_small(Rational(1, 2), th)

# %% qubits and spin
from sympy import *
from sympy.physics.quantum import *
from sympy.physics.quantum.spin import Jx, Jy, Jz, JzKet, J2, JzKetCoupled, couple, uncouple, Rotation
from sympy.physics.quantum.qubit import Qubit, measure_all, measure_partial, qubit_to_matrix
from sympy.physics.quantum.gate import H, X, Y, Z, CNOT, T, S, SWAP
from sympy.physics.quantum.qft import QFT
from sympy.physics.quantum.density import Density, entropy
bell = qapply(CNOT(1, 0)*H(1)*Qubit('00'))
qubit_to_matrix(bell)
measure_all(bell)
measure_partial(bell, (0,))
ghz = qapply(CNOT(2, 0)*CNOT(2, 1)*H(2)*Qubit('000'))
q = QFT(0, 3).decompose()
represent(q, nqubits=3)
qapply(q*Qubit('110')).doit()
represent(Jx, basis=Jz, j=1)
qapply(Jx*JzKet(1, 1))
qapply(J2*JzKet(Rational(3, 2), Rational(1, 2)))
uncouple(JzKetCoupled(1, 0, (Rational(1, 2), Rational(1, 2))))
Rotation.D(1, 1, 0, pi/3, pi/2, 0).doit()
d = Density([Qubit('00'), 0.5], [Qubit('11'), 0.5])
represent(d, nqubits=2)
rho = Matrix([[Rational(3, 4), 0], [0, Rational(1, 4)]])
simplify(entropy(rho))
from sympy.physics.matrices import msigma, mgamma
[msigma(i)*msigma(j) - msigma(j)*msigma(i) for i, j in ((1, 2), (2, 3), (3, 1))]
B, th = symbols('B theta', real=True)
Hm = B*(cos(th)*msigma(3) + sin(th)*msigma(1))
Hm.eigenvects()
t = symbols('t', real=True)
simplify((-I*t*Hm.subs(th, 0)).exp())
simplify((mgamma(0)*mgamma(1) + mgamma(1)*mgamma(0)))

# %% Schwarzschild metric by hand
from sympy import *
t, r, th, ph = symbols('t r theta phi')
G, M, c, rs = symbols('G M c r_s', positive=True)
xs = [t, r, th, ph]
A, B = [Function(n)(r) for n in 'AB']
g = diag(-A, B, r**2, r**2*sin(th)**2)
gi = g.inv()
def christoffel(g, gi):
    return [[[simplify(sum(gi[i, l]*(diff(g[l, j], xs[k]) + diff(g[l, k], xs[j]) - diff(g[j, k], xs[l])) for l in range(4))/2) for k in range(4)] for j in range(4)] for i in range(4)]
Ga = christoffel(g, gi)
def ricci(Ga):
    return Matrix(4, 4, lambda j, k: simplify(sum(diff(Ga[i][j][k], xs[i]) - diff(Ga[i][j][i], xs[k]) + sum(Ga[i][i][l]*Ga[l][j][k] - Ga[i][k][l]*Ga[l][j][i] for l in range(4)) for i in range(4))))
R = ricci(Ga)
R
s = simplify(R[0, 0]*B + R[1, 1]*A)
f = Function('f')
R2 = R.subs({B: 1/f(r), A: f(r)}).doit().applyfunc(simplify)
dsolve(R2[2, 2], f(r))
gs = g.subs({A: 1 - rs/r, B: 1/(1 - rs/r)}).doit()
Gs = christoffel(gs, gs.inv())
ricci(Gs)
def riemann(a, b, c_, d):
    return simplify(diff(Gs[a][b][d], xs[c_]) - diff(Gs[a][b][c_], xs[d]) + sum(Gs[a][c_][e]*Gs[e][b][d] - Gs[a][d][e]*Gs[e][b][c_] for e in range(4)))
gsi = gs.inv()
K = simplify(sum(gs[a, a]*gsi[b, b]*gsi[c_, c_]*gsi[d, d]*riemann(a, b, c_, d)**2 for a in range(4) for b in range(4) for c_ in range(4) for d in range(4)))

# %% curvature with diffgeom and tensor
from sympy import *
from sympy.diffgeom import *
from sympy.diffgeom.rn import R3_s, R3_r, R2, R2_p
M = Manifold('M', 2)
p = Patch('P', M)
th, ph = symbols('theta phi', real=True)
a = symbols('a', positive=True)
C = CoordSystem('sph', p, [th, ph])
T, F = C.base_scalars()
dT, dF = C.base_oneforms()
TP = TensorProduct
met = a**2*(TP(dT, dT) + sin(T)**2*TP(dF, dF))
ch = metric_to_Christoffel_2nd(met)
ric = metric_to_Ricci_components(met)
simplify(ric)
Differential(sin(T)*dF)
Commutator(C.base_vectors()[0], sin(T)*C.base_vectors()[1])
from sympy.tensor.tensor import *
Lor = TensorIndexType('Lorentz', dummy_name='L', dim=4)
mu, nu, rho, sig = tensor_indices('mu nu rho sigma', Lor)
Fm = TensorHead('F', [Lor, Lor], TensorSymmetry.fully_symmetric(-2))
e = Fm(mu, nu)*Fm(-mu, -nu)
e.canon_bp()
(Fm(mu, nu) + Fm(nu, mu)).canon_bp()
g = Lor.metric
(g(mu, nu)*Fm(-nu, rho)*g(-rho, -mu)).contract_metric(g)
E1, E2, E3, B1, B2, B3 = symbols('E1:4 B1:4')
Fd = Matrix([[0, E1, E2, E3], [-E1, 0, -B3, B2], [-E2, B3, 0, -B1], [-E3, -B2, B1, 0]])
e.replace_with_arrays({Lor: diag(1, -1, -1, -1), Fm(-mu, -nu): Fd})
A = TensorHead('A', [Lor])
xx = TensorHead('x', [Lor])
from sympy.tensor.toperators import PartialDerivative
from sympy.physics.hep.gamma_matrices import GammaMatrix as Gm, LorentzIndex, gamma_trace, simplify_gamma_expression
i0, i1, i2, i3 = tensor_indices('i0:4', LorentzIndex)
gamma_trace(Gm(i0)*Gm(i1))
gamma_trace(Gm(i0)*Gm(i1)*Gm(i2)*Gm(i3))
simplify_gamma_expression(Gm(i0)*Gm(i1)*Gm(-i0))

# %% Maxwell and vector calculus
from sympy import *
from sympy.vector import *
N = CoordSys3D('N')
x, y, z = N.base_scalars()
i, j, k = N.base_vectors()
kx, w, c, E0, mu0, eps0, t = symbols('k omega c E_0 mu_0 epsilon_0 t', positive=True)
E = E0*cos(kx*z - w*t)*i
B = -integrate((curl(E) & j), t)*j
divergence(E), divergence(B)
cv = curl(B) - mu0*eps0*(diff(E, t))
simplify((cv & i)/E)
solve((cv & i).subs(mu0, 1/(eps0*c**2)).simplify(), w)
S = E.cross(B)/mu0
integrate((S & k), (t, 0, 2*pi/w))*w/(2*pi)
phi = 1/sqrt(x**2 + y**2 + z**2)
simplify(divergence(gradient(phi)))
gradient(phi)
simplify(curl(gradient(x**2*y*sin(z))))
F = y*z*i + x*z*j + x*y*k
is_conservative(F), is_solenoidal(F), scalar_potential(F, N)
Sp = N.create_new('S', transformation='spherical')
gradient(Sp.r**2*sin(Sp.theta))
laplacian(1/Sp.r).doit()
simplify(divergence(Sp.r**2*Sp.i))
D = Del()
D.dot(F).doit()
par = ParametricRegion((cos(t), sin(t)), (t, 0, 2*pi))
vector_integrate(-y*i + x*j, par)
from sympy.vector import ImplicitRegion
vector_integrate(N.x*N.y, Polygon((0, 0), (1, 0), (1, 1)))
A = N.orient_new_axis('A', symbols('q'), k)
A.rotation_matrix(N)
express(x*i + y*j, A, variables=True)

# %% charges, fields and circuits
from sympy import *
x, a, q, eps, V0, d, l, rho, z, R = symbols('x a q epsilon V_0 d lambda rho z R', positive=True)
s = symbols('s', real=True)
Ez = simplify(integrate(l*z/(z**2 + s**2)**Rational(3, 2), (s, -a, a))/(4*pi*eps))
limit(Ez, a, oo)
sig = symbols('sigma', positive=True)
disc = integrate(sig*z*s/(2*eps*(z**2 + s**2)**Rational(3, 2)), (s, 0, R))
simplify(disc)
limit(disc, R, oo)
series(simplify(disc), z, oo, 4)
dip = q/(4*pi*eps)*(1/(x - d/2) - 1/(x + d/2))
series(dip, d, 0, 4)
L, C, Rr, w, t = symbols('L C R_r omega t', positive=True)
Zt = Rr + I*w*L + 1/(I*w*C)
simplify(Abs(Zt))
Hs = simplify(1/(I*w*C)/Zt)
simplify(Abs(Hs)**2)
solve(diff(Abs(Zt)**2, w), w)
Q = Function('Q')
qs = dsolve(L*Q(t).diff(t, 2) + Q(t)/C, Q(t), ics={Q(0): q, Q(t).diff(t).subs(t, 0): 0})
i1, i2, i3, R1, R2, R3, e1, e2 = symbols('i1:4 R1:4 e1:3')
mesh = solve([i1 - i2 - i3, e1 - i1*R1 - i3*R3, -e2 - i2*R2 + i3*R3], [i1, i2, i3])
simplify(mesh[i3])
from sympy.physics.continuum_mechanics.truss import Truss
from sympy.physics.continuum_mechanics.cable import Cable
T = Truss()
T.add_node(('A', 0, 0), ('B', 4, 0), ('C', 2, 3))
T.add_member(('AB', 'A', 'B'), ('BC', 'B', 'C'), ('CA', 'C', 'A'))
T.apply_support(('A', 'pinned'), ('B', 'roller'))
T.apply_load(('C', 100, 270))
T.solve()
T.reaction_loads
T.internal_forces

# %% optics
from sympy import *
from sympy.physics.optics import *
f, d, n1, n2, R1, R2 = symbols('f d n1 n2 R1 R2')
M = FreeSpace(d)*ThinLens(f)*FreeSpace(d)
M.A, M.B, M.C, M.D
lens_makers_formula(1.5, 1, 10, -10)
lens_formula(focal_length=10, u=-15)
mirror_formula(focal_length=10, v=20)
refraction_angle(pi/6, 1, 1.5)
brewster_angle(1, 1.5)
critical_angle(1.5, 1)
deviation(pi/6, 1, 1.5)
fresnel_coefficients(0.3, 1, 2)
p = BeamParameter(530e-9, 1, w=1e-3)
p.q.n()
p.w_0.n()
(FreeSpace(5)*p).w.n()
waist2rayleigh(1e-3, 530e-9)
geometric_conj_ab(20, 5)
w1 = TWave(1, 50, 0)
w2 = TWave(1, 50, pi/3)
w1 + w2
from sympy.physics.optics.polarization import *
simplify(half_wave_retarder(pi/4)*jones_vector(0, 0))
stokes_vector(pi/8, 0)
mueller_matrix(linear_polarizer(0))

# %% thermodynamics and statistical physics
from sympy import *
n, R, T, V, a, b, P = symbols('n R T V a b P', positive=True)
vdw = n*R*T/(V - n*b) - a*n**2/V**2
cr = solve([diff(vdw, V), diff(vdw, V, 2)], [V, T], dict=True)
simplify(vdw.subs(cr[0]))
W = integrate(vdw, (V, symbols('V1', positive=True), symbols('V2', positive=True)))
simplify(series(vdw/(n*R*T/V), b, 0, 3))
h, nu, k, c, lam, x = symbols('h nu k c lambda x', positive=True)
Bnu = 2*h*nu**3/c**2/(exp(h*nu/(k*T)) - 1)
tot = integrate(pi*Bnu, (nu, 0, oo))
simplify(tot/T**4)
wien = nsolve(x*exp(x)/(exp(x) - 1) - 5, x, 5, prec=20)
solve(x*exp(x)/(exp(x) - 1) - 5, x)
eps, be, m = symbols('epsilon beta m', positive=True)
v = symbols('v', positive=True)
mb = 4*pi*(m/(2*pi*k*T))**Rational(3, 2)*v**2*exp(-m*v**2/(2*k*T))
simplify(integrate(mb, (v, 0, oo)))
simplify(integrate(v*mb, (v, 0, oo)))
simplify(sqrt(integrate(v**2*mb, (v, 0, oo))))
solve(diff(mb, v), v)
j = symbols('j', integer=True, nonnegative=True)
Zo = summation(exp(-be*h*nu*(j + Rational(1, 2))), (j, 0, oo))
Z1 = exp(-be*h*nu/2)/(1 - exp(-be*h*nu))
U = simplify(-diff(log(Z1), be))
Cv = simplify(diff(U.subs(be, 1/(k*T)), T))
limit(Cv, T, oo)
Z2 = 1 + exp(-be*eps)
simplify(-diff(log(Z2), be))
J, B = symbols('J B', real=True)
Tr = Matrix([[exp(be*(J + B)), exp(-be*J)], [exp(-be*J), exp(be*(J - B))]])
ev = Tr.eigenvals()
Mg = simplify(diff(log(list(ev)[1]), B)/be)

# %% units
from sympy import *
from sympy.physics.units import *
from sympy.physics.units.systems import SI
from sympy.physics.units.systems.si import dimsys_SI, dimsys_default
from sympy.physics.units.util import quantity_simplify, check_dimensions
from sympy.physics.units import Quantity, Dimension
convert_to(65*mile/hour, kilometer/hour).n()
convert_to(speed_of_light, [meter, second])
convert_to(gravitational_constant, [meter, kilogram, second])
E = Rational(1, 2)*(1500*kilogram)*(convert_to(100*kilometer/hour, meter/second))**2
convert_to(E, joule)
convert_to(E, kilo*watt*hour).n(5)
convert_to(3*electronvolt, joule).n()
convert_to(hbar*speed_of_light, [electronvolt, meter]).n(8)
lamC = planck/(9.109e-31*kilogram*speed_of_light)
convert_to(lamC, meter).n()
quantity_simplify(5*kilometer/(20*meter))
convert_to(atmosphere, pascal), convert_to(atm, psi).n()
convert_to(1*molar_gas_constant*300*kelvin/(22.4*liter), [pascal, mole]).n()
SI.get_dimensional_expr(joule/kelvin)
dimsys_SI.get_dimensional_dependencies(SI.get_quantity_dimension(volt))
dimsys_SI.equivalent_dims(force*length, energy)
check_dimensions(meter + centimeter)
knot = Quantity('knot')
knot.set_global_relative_scale_factor(Rational(1852, 3600), meter/second)
convert_to(20*knot, kilometer/hour)
sum_ = 3*meter + 20*centimeter
convert_to(sum_, meter)
simplify(sum_)
sorted([3*meter, 40*centimeter], key=lambda q: float(convert_to(q, meter)/meter))
v, dd, r_, mu_ = symbols('v d rho mu')
Re = (1000*kilogram/meter**3)*(2*meter/second)*(5*centimeter)/(1e-3*pascal*second)
convert_to(Re, [kilogram, meter, second]).n()
from sympy.physics.units.systems.cgs import cgs_gauss
from sympy.physics.units.systems.natural import natural
latex(3*newton*meter**-2)
str(5*kilo*gram)
prefixes = [kilo, mega, milli, micro, nano]
[p.scale_factor for p in prefixes]
kg_ = 70*kilogram
g0 = 9.81*meter/second**2
convert_to(kg_*g0, newton)
