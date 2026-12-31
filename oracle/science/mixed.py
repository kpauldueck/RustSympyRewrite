"""Shorter pieces from many fields."""

# %% astronomy, navigation, geodesy
from sympy import *
ph1, ph2, dl, R = symbols('phi1 phi2 dlambda R', real=True)
hav = 2*R*asin(sqrt(sin((ph2 - ph1)/2)**2 + cos(ph1)*cos(ph2)*sin(dl/2)**2))
hav.subs({ph1: rad(52.52), ph2: rad(48.8566), dl: rad(13.405 - 2.3522), R: 6371}).evalf()
a, e, E, th = symbols('a e E theta', positive=True)
r = a*(1 - e**2)/(1 + e*cos(th))
area = integrate((a*sqrt(1 - e**2))*sqrt(1 - (symbols('u')/a)**2), (symbols('u'), -a, a))
simplify(area)
z = symbols('z')
H0, Om, OL, c = symbols('H_0 Omega_m Omega_Lambda c', positive=True)
Hz = H0*sqrt(Om*(1 + z)**3 + OL)
dc = Integral((c/Hz).subs({H0: 70, Om: 0.3, OL: 0.7, c: 299792.458}), (z, 0, 1)).evalf()
series(1/Hz, z, 0, 3)
t = symbols('t', positive=True)
A = Function('a')
dsolve(Eq(A(t).diff(t), H0*sqrt(OL)*A(t)), A(t))
v, w, cc = symbols('v w c', positive=True)
g = 1/sqrt(1 - v**2/cc**2)
Lz = Matrix([[g, -g*v/cc], [-g*v/cc, g]])
simplify(Lz*Lz.subs(v, -v))
simplify(Lz*Lz.subs(v, w))[0, 0].simplify()
series(g, v, 0, 6)
eta = diag(-1, 1)
simplify(Lz.T*eta*Lz - eta)

# %% signals
from sympy import *
from sympy.discrete.transforms import fft, ifft, ntt, fwht
from sympy.discrete.convolutions import convolution
from sympy.functions.special.delta_functions import Heaviside
fft([1, 2, 3, 4])
ifft(fft([1, 2, 3, 4]))
fft([1, 2, 3, 4, 5, 6, 7, 8], 12)
convolution([1, 2, 3], [4, 5, 6])
n, k, N0 = symbols('n k N', integer=True, positive=True)
w, T = symbols('omega T', real=True)
z = symbols('z')
Hz = (1 + 2*z**-1 + z**-2)/(1 - Rational(1, 2)*z**-1 + Rational(1, 4)*z**-2)
Hs = simplify(Hz)
solve(denom(together(Hz)), z)
apart(Hs/z, z)
Hw = Hz.subs(z, exp(I*w))
Abs(Hw.subs(w, pi/3)).evalf(12)
summation(exp(-I*w*n), (n, 0, N0 - 1))
x = symbols('x')
fourier_series(x**2, (x, -pi, pi)).truncate(5)
fourier_series(Abs(sin(x)), (x, -pi, pi)).truncate(3)
integrate(sinc(x), (x, -oo, oo))
sig = Heaviside(x + 1) - Heaviside(x - 1)
t = symbols('t', real=True)
integrate(sig.subs(x, t)*sig.subs(x, Rational(1, 2) - t), (t, -oo, oo))
simplify(integrate(exp(-I*w*t), (t, -1, 1)))
butter = 1/(1 + sqrt(2)*I*w - w**2)
simplify(Abs(butter)**2)

# %% graph, group and number theory tools
from sympy import *
from sympy.combinatorics import *
from sympy.ntheory import *
from sympy.combinatorics.named_groups import *
G = PermutationGroup(Permutation([1, 2, 3, 0]), Permutation([1, 0, 2, 3]))
G.order(), G.is_solvable, G.is_abelian, G.center().order()
[len(c) for c in G.conjugacy_classes()] and sorted(len(c) for c in G.conjugacy_classes())
[h.order() for h in G.derived_series()]
AlternatingGroup(5).is_simple if hasattr(PermutationGroup, 'is_simple') else None
CubeG = PermutationGroup(Permutation(0, 1, 3, 2)(4, 5, 7, 6), Permutation(0, 1, 5, 4)(2, 3, 7, 6))
CubeG.order()
factorint(2**89 - 1), isprime(2**127 - 1)
factorint(12345678901234567890)
totient(10**6), primitive_root(101), discrete_log(41, 15, 7)
n_order(3, 1000), jacobi_symbol(5, 21), sqrt_mod(2, 113), mobius(30)
npartitions(100), nextprime(10**12), primepi(10**5)
from sympy.ntheory.modular import crt
crt([99, 97, 95], [49, 76, 65])
continued_fraction(sqrt(23)), list(continued_fraction_convergents([1, 2, 2, 2, 2]))
pq = nextprime(10**8)*nextprime(10**8 + 100)
factorint(pq)
egypt = Rational(5, 121)
from sympy.ntheory import egyptian_fraction
egyptian_fraction(egypt)
bernoulli(20), catalan(10), bell(8), fibonacci(100), stirling(8, 3) if 'stirling' in globals() else 0
from sympy.functions.combinatorial.numbers import stirling
stirling(8, 3)
galois = Poly(symbols('x')**4 - 2).galois_group(by_name=True)
minimal_polynomial(sqrt(2) + root(3, 3), symbols('x'))
from sympy.crypto.crypto import *
encipher_rsa(12345, rsa_public_key(3557, 2579, 13)) , decipher_rsa(encipher_rsa(12345, rsa_public_key(3557, 2579, 13)), rsa_private_key(3557, 2579, 13))

# %% logic, sets, piecewise models
from sympy import *
from sympy.logic import *
A, B, C, D = symbols('A B C D')
simplify_logic((A & B) | (A & ~B) | (B & C))
to_cnf((A >> B) & (C | ~D), True)
satisfiable((A | B) & (~A | C) & ~C)
SOPform([A, B, C], [[0, 0, 1], [0, 1, 1], [1, 1, 1]])
list(truth_table(A ^ B, [A, B]))
x = symbols('x', real=True)
tax = Piecewise((0, x < 10000), (Rational(1, 5)*(x - 10000), x < 50000), (8000 + Rational(2, 5)*(x - 50000), True))
tax.subs(x, 60000), diff(tax, x), integrate(tax, (x, 0, 60000))
solve(tax - 5000, x)
piecewise_fold(tax + Piecewise((1, x > 20000), (0, True)))
s = Interval(0, 5) - Interval.open(1, 2)
s.measure, s.boundary, s.closure
Union(Interval(0, 1), Interval(2, 3)).intersect(Interval(Rational(1, 2), Rational(5, 2)))
imageset(x, x**2, Interval(-1, 2))
ConditionSet(x, sin(x) > x/2, Interval(0, 3))
solveset(x**2 > 2, x, S.Reals), solveset(x/(x - 1) >= 2, x, S.Reals)
singularities(1/(x**2 - 4), x), is_increasing(exp(x)), periodicity(sin(2*x) + cos(3*x), x)

# %% splines, regression polynomials, surfaces
from sympy import *
x, y, u, v = symbols('x y u v', real=True)
P0, P1, P2, P3 = [Matrix(p) for p in ((0, 0), (1, 2), (3, 3), (4, 0))]
B = (1 - u)**3*P0 + 3*(1 - u)**2*u*P1 + 3*(1 - u)*u**2*P2 + u**3*P3
B.expand()
d1, d2 = B.diff(u), B.diff(u, 2)
kap = simplify((d1[0]*d2[1] - d1[1]*d2[0])/(d1.dot(d1))**Rational(3, 2))
kap.subs(u, Rational(1, 2)).evalf(15)
Integral(sqrt(d1.dot(d1)), (u, 0, 1)).evalf(15)
a, b = symbols('a b', positive=True)
S = Matrix([(b + a*cos(v))*cos(u), (b + a*cos(v))*sin(u), a*sin(v)])
Su, Sv = S.diff(u), S.diff(v)
nn = Su.cross(Sv).applyfunc(simplify)
E, F, G = [simplify(p.dot(q)) for p, q in ((Su, Su), (Su, Sv), (Sv, Sv))]
E, F, G
nl = simplify(sqrt(simplify(nn.dot(nn))))
L_, M_, N_ = [simplify(S.diff(p, q).dot(nn)/(a*(b + a*cos(v)))) for p, q in ((u, u), (u, v), (v, v))]
Kg = simplify((L_*N_ - M_**2)/(E*G - F**2))
ar = integrate(a*(b + a*cos(v)), (u, 0, 2*pi), (v, 0, 2*pi))
lagr = interpolate({0: 1, 1: 2, 3: 10}, x)
spl = interpolating_spline(3, x, [0, 1, 2, 3, 4], [0, 1, 4, 1, 0])
from sympy.polys.polyfuncs import rational_interpolate
rational_interpolate([(1, -210), (2, -35), (3, 105), (4, 231), (5, 350), (6, 465)], 2)
from sympy.vector import CoordSys3D
from sympy.geometry import *
hull = convex_hull(Point(0, 0), Point(2, 1), Point(1, 3), Point(1, 1), Point(4, 0))
hull.area, hull.centroid
Ellipse(Point(0, 0), 3, 2).circumference.evalf(20)
Plane(Point3D(1, 1, 1), Point3D(2, 3, 4), Point3D(2, 2, 2)).equation()

# %% economics and biology models
from sympy import *
K, L, A, al, r, w, p = symbols('K L A alpha r w p', positive=True)
Y = A*K**al*L**(1 - al)
simplify(diff(Y, K)*K/Y), simplify(diff(Y, L)*L/Y)
foc = solve([p*diff(Y, L) - w], [L], dict=True)
lam, U0, x, y, m, px, py = symbols('lambda U_0 x y m p_x p_y', positive=True)
U = x**al*y**(1 - al)
lagr = log(U) - lam*(px*x + py*y - m)
sol = solve([diff(expand_log(lagr), s) for s in (x, y, lam)], [x, y, lam], dict=True)
S, X, si, T = symbols('S X sigma T', positive=True)
Phi = lambda q: (1 + erf(q/sqrt(2)))/2
d1 = (log(S/X) + (r + si**2/2)*T)/(si*sqrt(T))
C = S*Phi(d1) - X*exp(-r*T)*Phi(d1 - si*sqrt(T))
simplify(diff(C, S))
bs = simplify(-diff(C, T) + si**2*S**2*diff(C, S, 2)/2 + r*S*diff(C, S) - r*C)
C.subs({S: 100, X: 95, r: 0.05, si: 0.2, T: 0.5}).evalf(12)
n = symbols('n', integer=True, positive=True)
i = symbols('i', positive=True)
ann = simplify(summation(1/(1 + i)**symbols('k', integer=True), (symbols('k', integer=True), 1, n)))
V, Kd, h, xx = symbols('V K_d h x', positive=True)
hill = V*xx**h/(Kd**h + xx**h)
simplify(diff(hill, xx).subs(xx, Kd))
limit(hill, xx, oo)
Le = Matrix([[0, 1.5, 1], [0.5, 0, 0], [0, 0.25, 0]])
Le.eigenvals()
u, vv = symbols('u v')
D1, D2, q2, aa, bb = symbols('D_u D_v k a b', positive=True)
fuv, guv = aa - u + u**2*vv, bb - u**2*vv
ss = solve([fuv, guv], [u, vv], dict=True)[0]
J = Matrix([fuv, guv]).jacobian([u, vv]).subs(ss).applyfunc(factor)
tur = (J - q2*diag(D1, D2)).det()
collect(expand(simplify(tur)), q2)

# %% old solutions of textbook differential equations, checked
from sympy import *
x = symbols('x')
f, g = symbols('f g', cls=Function)
for e in (f(x).diff(x) - (x + f(x)), f(x).diff(x)*(1 + x**2) - 1 - f(x)**2, f(x).diff(x, 2) + 2*f(x).diff(x) + 5*f(x) - exp(-x)*cos(2*x), x**2*f(x).diff(x, 2) - 2*x*f(x).diff(x) + 2*f(x) - x**3, f(x).diff(x, 2) - f(x).diff(x)**2, x*f(x).diff(x) + f(x) - f(x)**2*log(x), f(x).diff(x) - (x + f(x))**2, f(x).diff(x) - (f(x)/x + tan(f(x)/x)), x*f(x).diff(x, 2) + f(x).diff(x), f(x).diff(x)**2 - 4*f(x), f(x) - x*f(x).diff(x) - f(x).diff(x)**2):
    try:
        s = dsolve(e, f(x))
        print(e, '|', s, '|', checkodesol(e, s))
    except NotImplementedError:
        print(e, 'not implemented')
dsolve([f(x).diff(x) - g(x), g(x).diff(x) + f(x)], [f(x), g(x)], ics={f(0): 1, g(0): 0})
dsolve(x*(x - 1)*f(x).diff(x, 2) + (3*x - 1)*f(x).diff(x) + f(x), f(x), hint='2nd_hypergeometric')
dsolve(f(x).diff(x, 2) + x*f(x), f(x), hint='2nd_power_series_ordinary', n=8)
dsolve(4*x**2*f(x).diff(x, 2) + 4*x**2*f(x).diff(x) + f(x), f(x), hint='2nd_power_series_regular')
from sympy.solvers.ode import infinitesimals, checkinfsol, homogeneous_order
eq = f(x).diff(x) - x**2*f(x)
infinitesimals(eq)
homogeneous_order(x**2 + x*f(x), x, f(x))

# %% perturbation, asymptotics, dimensional analysis
from sympy import *
ep, t, x, w0 = symbols('epsilon t x omega_0', positive=True)
x0, x1, x2 = symbols('x0:3')
eq = (x0 + ep*x1 + ep**2*x2)**3 - (x0 + ep*x1 + ep**2*x2)*ep - 1
co = Poly(expand(eq), ep).all_coeffs()[::-1][:3]
s0 = 1
s1 = solve(co[1].subs(x0, s0), x1)[0]
s2 = solve(co[2].subs({x0: s0, x1: s1}), x2)[0]
s1, s2
series(erf(x), x, 0, 9)
series(log(x + 1)/x, x, 0, 5)
series(besselj(0, x), x, 0, 8)
aseries = erf(x).series(x, oo, 4)
Ai = airyai(x).series(x, 0, 6)
limit(gamma(x + Rational(1, 2))/(gamma(x)*sqrt(x)), x, oo)
limit((x - sin(x))/x**3, x, 0), limit(x**x, x, 0, '+'), limit(erf(x), x, -oo)
O(x**2) + x + x**3
(1 + x + O(x**3))**3
Dm = Matrix([[1, 0, 1, 1], [-3, 1, 1, -1], [0, 0, -1, -1]])
Dm.nullspace()
fps(exp(x)*sin(x), x).truncate(8)
fps(atan(x), x)
Order(sin(x) + x**3).expr
