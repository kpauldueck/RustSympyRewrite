"""Larger sizes, many digits, rarer functions, and answers checked in a second way."""

# %% special functions to 50 digits
from sympy import *
pts = [Rational(1, 7), Rational(5, 2), -Rational(4, 3), 12, Rational(1, 2) + 2*I]
for f in (gamma, loggamma, digamma, zeta, erf, erfc, erfi, Ei, Si, Ci, Shi, Chi, li, airyai, airybi, airyaiprime, fresnels, fresnelc, LambertW, dirichlet_eta, elliptic_k, elliptic_e, asin, atanh, sinc):
    for p in pts:
        print(f.__name__, p, f(p).evalf(50))
for p in pts:
    print(besselj(Rational(1, 3), p).evalf(40), bessely(2, p).evalf(40), besseli(1, p).evalf(40), besselk(Rational(3, 2), p).evalf(40), hankel1(1, p).evalf(30))
    print(polylog(3, p/20).evalf(40), uppergamma(Rational(3, 2), p).evalf(40), lowergamma(2, p).evalf(40), expint(3, p).evalf(40), polygamma(2, p).evalf(40), zeta(3, p + 2).evalf(40))
    print(jn(2, p).evalf(30), legendre(Rational(5, 2), p/20).evalf(30), hermite(4, p).evalf(30), assoc_laguerre(3, Rational(1, 2), p).evalf(30), gegenbauer(3, Rational(1, 3), p).evalf(30), chebyshevt(7, p).evalf(30))
hyper([Rational(1, 3), Rational(2, 3)], [1], Rational(9, 10)).evalf(40)
hyper([1, 2, 3], [4, 5], -20).evalf(40)
hyper([Rational(1, 2)], [Rational(3, 2)], -100).evalf(40)
hyper([1, 1, 1], [2, 2], 1).evalf(30)
meijerg([[], [1]], [[0, Rational(1, 2)], []], 2).evalf(30)
appellf1(1, Rational(1, 2), Rational(1, 3), 2, Rational(1, 4), Rational(1, 5)).evalf(20)
beta(Rational(1, 3), Rational(2, 5)).evalf(40)
elliptic_f(Rational(1, 2), Rational(1, 3)).evalf(40), elliptic_pi(Rational(1, 4), Rational(1, 3)).evalf(40)
mathieus(1, Rational(1, 2), Rational(1, 3)).evalf(15), mathieuc(1, Rational(1, 2), Rational(1, 3)).evalf(15)
stieltjes(2).evalf(30)
zeta(Rational(1, 2) + 14*I).evalf(40)
gamma(100 + 50*I).evalf(40)
besselj(100, 50).evalf(40)
besselj(0, 10**6).evalf(30)
airyai(100).evalf(30)
erfc(30).evalf(30)
exp(-10**4).evalf(30), log(1 + Rational(1, 10**30)).evalf(20)
N(gamma(Rational(1, 3)), 1000)
N(zeta(3), 1000)
N(erf(1), 500)
N(besselj(1, 2), 300)

# %% oscillating and singular integrals by numbers
from sympy import *
x, y = symbols('x y')
Integral(sin(x**2), (x, 0, 3)).evalf(30)
Integral(exp(-x)*sin(10*x), (x, 0, oo)).evalf(25)
Integral(1/sqrt(x), (x, 0, 1)).evalf(20)
Integral(log(x)*sin(x), (x, 0, 1)).evalf(30)
Integral(1/(1 + x**2), (x, -oo, oo)).evalf(40)
Integral(sqrt(1 - x**2), (x, -1, 1)).evalf(30)
Integral(exp(sin(x)), (x, 0, 2*pi)).evalf(40)
Integral(besselj(0, x)*exp(-x), (x, 0, 10)).evalf(20)
Integral(x**x, (x, 0, 1)).evalf(20)
Integral(Abs(sin(x)), (x, 0, 10)).evalf(10)
Integral(exp(-x**2*(2 + sin(x))), (x, -oo, oo)).evalf(20)
Integral(x**2*log(gamma(x)), (x, 1, 2)).evalf(20)
Integral(x*y, (x, 0, 1), (y, 0, x)).doit()
Integral(exp(-x**4), (x, 0, oo)).evalf(30) - (gamma(Rational(5, 4))).evalf(30)
Sum(1/symbols('n')**3, (symbols('n'), 1, oo)).evalf(40) - zeta(3).evalf(40)
Sum(symbols('n')**2/2**symbols('n'), (symbols('n'), 1, oo)).evalf(40)
Sum(log(symbols('n'))/symbols('n')**2, (symbols('n'), 1, oo)).evalf(15)

# %% matrices of 20 to 60 rows
from sympy import *
from sympy.polys.matrices import DomainMatrix
import random
random.seed(5)
A = Matrix(20, 20, lambda i, j: random.randint(-9, 9))
A.det()
b = Matrix(20, 1, lambda i, j: random.randint(-9, 9))
xs = A.LUsolve(b)
A*xs == b
xs[0]
A.charpoly().all_coeffs()[-1] == A.det()
A.inv()[3, 4]
D = DomainMatrix.from_Matrix(Matrix(60, 60, lambda i, j: random.randint(-99, 99)))
D.convert_to(QQ).det()
D.rank()
D.convert_to(QQ).nullspace().shape
D.convert_to(QQ).lu_solve(DomainMatrix.from_Matrix(Matrix(60, 1, lambda i, j: i))).to_Matrix()[0]
L, d = DomainMatrix.from_Matrix(Matrix(12, 12, lambda i, j: random.randint(-20, 20))).convert_to(ZZ).lll_transform() if hasattr(DomainMatrix, 'lll_transform') else (None, None)
L.to_Matrix()[0, :]
T = Matrix(30, 30, lambda i, j: 2 if i == j else -1 if abs(i - j) == 1 else 0)
T.det(), T.rank()
T.inv()[14, 14]
a, c = symbols('a c')
S = Matrix(10, 10, lambda i, j: a if i == j else c if abs(i - j) == 1 else 0)
factor(S.det(method='berkowitz'))
S.LUsolve(ones(10, 1))[0].together().subs({a: 3, c: 1})
F = Matrix(12, 12, lambda i, j: 1.0/(i + j + 1.5) + (2.0 if i == j else 0))
F.det()
F.inv()[0, 0]
sorted(F.eigenvals(multiple=True))[:3]
F.LUsolve(ones(12, 1)).T
F.norm()
SM = SparseMatrix(200, 200, {(i, j): 4 if i == j else -1 for i in range(200) for j in (i - 1, i, i + 1) if 0 <= j < 200})
SM.nnz()
SM[:40, :40].det()
SM[:50, :50].cholesky()[3, 2]
sol = SM[:60, :60].LDLsolve(ones(60, 1))
sol[30]

# %% big polynomials
from sympy import *
x, y, z = symbols('x y z')
p = expand((1 + x + y + z)**14)
len(p.args)
factor(p)
e = expand((x + y)**200)
e.coeff(x, 100)
q = Poly((x**2 + 3*x + 1)**60 + x, x)
q.degree(), q.LC(), q.is_irreducible
factor(x**200 - 1).func, len(factor(x**200 - 1).args)
r = Poly(prod(x - i for i in range(1, 21)), x)
[N(v, 10) for v in r.nroots(n=20, maxsteps=200)]
r.discriminant()
gcd(expand((x + y + 1)**10*(x - y)), expand((x + y + 1)**8*(x + z)))
resultant(x**8 + y*x**3 - z, x**7 - y + z*x, x)
groebner([x**2 + y*z - 2, x*y + z**2 - 3, x + y**2 - z], x, y, z, order='lex')
apart(1/prod((x - i) for i in range(12)), x)
cancel((x**60 - 1)/(x**12 - 1))
expand(sum(x**i for i in range(300))**2).coeff(x, 299)
len(Add.make_args(expand((sin(x) + cos(y) + z)**20)))
s = series(exp(sin(x))/cos(x), x, 0, 14)
diff(exp(-x**2)*sin(x), x, 12)
integrate(x**20*exp(-x), x)
total = sum(symbols('u0:3000'))
total.subs(symbols('u7'), 0).diff(symbols('u8'))
total.free_symbols == set(symbols('u0:3000'))

# %% solving equations, put back in
from sympy import *
x, y, z, a, b, c, d = symbols('x y z a b c d')
def back(eqs, sols):
    return [[N(e.subs(s), 6, chop=True) if e.subs(s).is_number else simplify(e.subs(s)) for e in eqs] for s in sols]
s = solve([x**2 + y**2 - 5, x*y - 2], [x, y], dict=True)
back([x**2 + y**2 - 5, x*y - 2], s)
s = solve([x + y + z - 6, x*y + y*z + z*x - 11, x*y*z - 6], [x, y, z], dict=True)
back([x + y + z - 6], s)
c3 = solve(x**3 + a*x + b, x)
[simplify(v.subs({a: 1, b: 1}).evalf()**3 + v.subs({a: 1, b: 1}).evalf() + 1) for v in c3]
solve(a*x**4 + b*x**2 + c, x)
q4 = solve(x**4 - 3*x**3 + 2*x - 7, x)
[N(v, 12) for v in q4]
[N(v, 12) for v in solve(x**5 - x - 1, x)]
solve(exp(2*x) - 3*exp(x) + 2, x)
solve(log(x) + log(x - 3) - 1, x)
solve(sin(2*x) - cos(x), x)
solveset(sin(2*x) - cos(x), x, S.Reals)
solve(x*exp(x) - 5, x)
solve(sqrt(x + 3) + sqrt(x - 2) - 5, x)
solve(Abs(x - 3) - 2*x, x)
solve(tan(x) - 1, x)
solveset(exp(x) - 1, x, S.Complexes)
solve([a*x + b*y - 1, c*x + d*y - 2], [x, y])
nsolve([sin(x) + y**2 - 1, x - y], [x, y], [0.5, 0.5])
nsolve((3*x**2 + y - 2, x**2 - y**3), (x, y), (0.7, 0.8), prec=40)
solve(x**2 + 2*x + 5 > 0, x), solve(x**3 - x < 0, x)
v0, th, g, h, t, R = symbols('v_0 theta g h t R', positive=True)
tf = solve(h + v0*sin(th)*t - g*t**2/2, t)
rng = v0*cos(th)*tf[0]
simplify(rng.subs(h, 0))
solve(diff(v0**2*sin(2*th)/g, th), th)
solve(Eq(1/x + 1/y, 1/z), z)
solve(sinh(x) - 1, x)
solve(x**a - b, x)
checksol(x**2 - 2, x, sqrt(2))

# %% integrals checked by numbers
from sympy import *
x = symbols('x')
a = symbols('a', positive=True)
for f in (1/(x**3 + 1), x*exp(-x)*sin(x), sqrt(1 + x**2), 1/(x*sqrt(x**2 - 1)), log(x)**2/x, atan(x), x**2/sqrt(4 - x**2), sec(x)**3, exp(sqrt(x)), 1/(1 + sin(x)), x**3*sqrt(x**2 + 1), tanh(x), 1/(exp(x) + 1), sin(x)**4, sin(3*x)*cos(5*x), x*log(1 + x**2), asin(x), 1/(5 + 4*cos(x)), sqrt(x)/(1 + x), exp(-x**2), sin(x)/x, sin(x**2), x**5/(x**2 + x + 1)):
    F = integrate(f, x)
    print(f, '->', F, N((diff(F, x) - f).subs(x, Rational(6, 5)), 8, chop=True) == 0)
[integrate(f, l) for f, l in ((exp(-a*x**2)*cos(x), (x, -oo, oo)), (x**4/(1 + x**6), (x, 0, oo)), (log(x)/(1 + x)**2, (x, 0, oo)), (1/(1 + x**2)**3, (x, 0, oo)), (x**2*exp(-a*x), (x, 0, oo)), (sqrt(x)*exp(-x), (x, 0, oo)), (exp(-x)/sqrt(x), (x, 0, oo)), (1/sqrt(1 - x**2), (x, 0, 1)), (cos(x)/(1 + x**2), (x, -oo, oo)))]
r, th = symbols('r theta', positive=True)
integrate(r*exp(-r**2), (r, 0, oo), (th, 0, 2*pi))
integrate(integrate(x**2 + symbols('y')**2, (symbols('y'), 0, sqrt(1 - x**2))), (x, 0, 1))

# %% many equations and ordering
from sympy import *
n = 25
xs = symbols(f'x0:{n}')
eqs = [Eq(xs[i]*4 - (xs[i - 1] if i else 0) - (xs[i + 1] if i + 1 < n else 0), i) for i in range(n)]
s = solve(eqs, xs)
s[xs[12]]
s2 = linsolve(eqs, *xs)
list(s2)[0][12] == s[xs[12]]
A, b = linear_eq_to_matrix(eqs, xs)
A.shape, A[3, :].tolist()[0][:6]
Rs = symbols('R1:7', positive=True)
Vn = symbols('V1:5')
V = symbols('V')
kc = [(Vn[0] - V)/Rs[0] + (Vn[0] - Vn[1])/Rs[1], (Vn[1] - Vn[0])/Rs[1] + Vn[1]/Rs[2] + (Vn[1] - Vn[2])/Rs[3], (Vn[2] - Vn[1])/Rs[3] + (Vn[2] - Vn[3])/Rs[4], (Vn[3] - Vn[2])/Rs[4] + Vn[3]/Rs[5]]
nod = solve(kc, Vn)
factor(nod[Vn[3]])
simplify(nod[Vn[0]].subs({r: 1 for r in Rs}))

# %% Python idioms around arrays
import numpy as np
from sympy import *
x, y = symbols('x y')
M = Matrix([[x, y], [1, 2]])
np.array(M).shape
np.array(M.subs({x: 1.5, y: 2})).astype(float)
np.array(Matrix([[1, 2], [3, 4]]).tolist(), dtype=float) @ np.array([1.0, 2.0])
Matrix(np.array([[1, 2], [3, 4]])).det()
Matrix(np.eye(2)*0.5)
f = lambdify((x, y), M, 'numpy')
out = np.stack([f(a, a**2) for a in np.linspace(0, 1, 3)])
out.shape, out[-1].tolist()
np.linalg.solve(f(3.0, 1.0), np.array([1.0, 0.0]))
np.linalg.eigvals(np.array([[2.0, 1.0], [1.0, 3.0]]))
type(lambdify(x, sin(x))(0.5)).__name__
lambdify(x, sin(x))(0.5).dtype
lambdify(x, x + 1)(np.arange(3)).tolist()
lambdify(x, 5)(np.zeros(3))
g = lambdify([(x, y)], x*y)
g((2, 3)), g(np.array([2, 3]))
np.trapezoid(lambdify(x, exp(-x**2))(np.linspace(-3, 3, 101)), np.linspace(-3, 3, 101))
np.polyfit(np.arange(5), np.arange(5)**2, 2).round(8) if hasattr(np, 'polyfit') else None
np.vectorize(lambda v: float(sin(v)))(np.array([0.0, 1.0]))
[float(v) for v in Matrix([1, 2])/3]
np.float64(2.5)*x + np.int64(3)
sympify(np.float64(0.1)), Integer(np.int64(5))
sum(np.array([x, y, 1]))
np.dot(np.array([x, y]), np.array([x, y]))
np.array([1, 2])*x
Array(np.arange(8).reshape(2, 2, 2))
np.gradient(np.array([1.0, 4.0, 9.0, 16.0]))
np.allclose(np.array((M.subs({x: 1, y: 3})).inv(), dtype=float), np.linalg.inv(np.array([[1.0, 3.0], [1.0, 2.0]])))
