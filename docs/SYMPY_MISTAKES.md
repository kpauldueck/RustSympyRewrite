# Mistakes of SymPy

Where SymPy 1.14 gives a wrong answer. rsympy gives the right one to those marked **Fixed**, unless
`rsympy::set_like_sympy(true)` asks for SymPy's. Written by `oracle/sympy_mistakes.py --write`:
change it there. Run without `--write`, the script asks both programs again, with the fixes off and
on, and repeats each proof.

A mistake is on this list only if a calculation without SymPy shows it: quadrature, a sum, a product
or a definition, in mpmath or plain Python. The answer's text is read by mpmath too. Conventions,
such as which branch `asin` has, are no mistakes.

## Integrals

### integral-inverse

`integrate(sqrt(x**2 + 1)/x, x)`

- **SymPy:** `x/sqrt(1 + x**(-2)) - asinh(1/x) + 1/(x*sqrt(1 + x**(-2)))`
- **Proof:** the answer's slope at x = -0.5, against what was integrated: 2.236068 where -2.236068 is right.
- **What is wrong:** right for positive x, wrong sign for negative x.
- **Cause:** the search with Meijer's G functions takes sqrt(x**2) for x.
- **Fixed:** `-asinh(1/sqrt(x**2)) + sqrt(x**2)/sqrt(1 + x**(-2)) + 1/(sqrt(1 + x**(-2))*sqrt(x**2))`.
- **Also:** `integrate(1/(x*sqrt(x**2 + 1)), x)`

### integral-root-sign

`integrate(x*sqrt(4 - 3*x), x)`

- **SymPy:** `Piecewise((2*I*x**2*sqrt(3*x - 4)/5 - 8*I*x*sqrt(3*x - 4)/45 - 64*I*sqrt(3*x - 4)/135, Abs(x) > 4/3), (2*x**2*sqrt(4 - 3 ...`
- **Proof:** the answer's slope at x = -2, against what was integrated: 6.3245553 where -6.3245553 is right.
- **What is wrong:** right for -4/3 < x < 4/3, wrong sign below.
- **Cause:** the piece for `Abs(x) > 4/3` is meant for x > 4/3 only.
- **Fixed:** `2*(4 - 3*x)**(5/2)/45 - 8*(4 - 3*x)**(3/2)/27`.
- **Also:** `integrate(exp(3*x + 3)*sqrt(-3*x - 3), x)`, `integrate(sqrt(2 - 3*x)/(5 - 2*x), x)`, `integrate(sqrt(1 - x)*log(4 - x), x)`

### integral-cubic

`integrate(x/(-3*x**3 + 4*x**2 + x + 4), x)`

- **SymPy:** `-(47/(17244*(719*sqrt(479)/49559256 + 1/2874)**(1/3)) + (719*sqrt(479)/49559256 + 1/2874)**(1/3))*log(x - 107296*(47/(17 ...`
- **Proof:** the answer's slope at x = 2.613, against what was integrated: -0.16287051 where -0.13332445 is right.
- **What is wrong:** wrong everywhere: of the three logarithms for the cubic only one is there.
- **Cause:** whether a pair of complex roots belongs to the cubic is read off 15 digits, and rounding leaves something like 1e-14 in place of 0.
- **Fixed:** `-RootSum(5748*_t**3 - 47*_t - 4, Lambda(_t, _t*log(-107296*_t**2/719 - 958*_t/719 + x + 796/2157)))`.
- **Also:** `integrate(1/((-x**2 - x - 2)*(-2*x**3 - x**2 + x + 3)), x)`

### integral-log-branch

`integrate(log(4*x + 2)/(x + 3), (x, 0, 2*pi))`

- **SymPy:** `-log(3)*log(10) + log(10)*log(3 + 2*pi) - 3*I*pi*log(3) + polylog(2, 6/5) - polylog(2, 6/5 + 4*pi/5) + 3*I*pi*log(3 + 2*pi)`
- **Proof:** the area, by quadrature: (2.5908473 + 14.194877j) where 2.5908473 is right.
- **What is wrong:** a real area comes out complex.
- **Cause:** the antiderivative jumps where polylog has its cut, and only its ends are used.
- **Fixed:** `polylog(2, -4*pi/5 - 1/5) - log(2)*log(3) - polylog(2, -1/5) + log(2)*log(3 + 2*pi) + log(1 + 4*pi)*log(6/5 + 4*pi/5)`.
- **Also:** `integrate(log(5*x + 2)/(-3*x - 3), (x, 1, 2))`, `integrate(log(x)/(x + 4), (x, 1, 4))`

### integral-definite-root

`integrate(sqrt(5 - x)*log(x), (x, 1, 4))`

- **SymPy:** `-20*sqrt(5)*atanh(2*sqrt(5)/5)/3 + 2*log(4/5)/3 + 2*log(5)/3 + 20*sqrt(5)*atanh(sqrt(5)/5)/3 + 88/9`
- **Proof:** the area, by quadrature: -3.6449907 where 3.6449907 is right.
- **What is wrong:** a negative area under a positive function.
- **Cause:** not found yet.
- **Fixed:** `-88/9 - 2*log(4)/3 - 10*sqrt(5)*(-log(2 + sqrt(5)) + log(-2 + sqrt(5)) + I*pi)/3 + 10*sqrt(5)*(-log(1 + sqrt(5)) + log(- ...`.

### integral-tangent-jump

`integrate(Abs(x - 1)/(1 + sin(x)), (x, 1, 4))`

- **SymPy:** `-log(1 + tan(2)**2)*tan(2)/(tan(2) + 1) - 1/(tan(1/2) + 1) - 2*log(tan(1/2) + 1)/(tan(1/2) + 1) - tan(1/2)/(tan(1/2) + 1 ...`
- **Proof:** the area, by quadrature: (6.0386747 + 6.2831853j) where 6.0386747 is right.
- **What is wrong:** 2*pi*I too much.
- **Cause:** log(tan(x/2) + 1) is complex behind x = pi, and only the ends are used.
- **Fixed:** `-log(1 + tan(2)**2)*tan(2)/(tan(2) + 1) - 1/(tan(1/2) + 1) - 2*log(tan(1/2) + 1)/(tan(1/2) + 1) - tan(1/2)/(tan(1/2) + 1 ...`.
- **Also:** `integrate(x/(1 + sin(x)), (x, 1, 4))`, `integrate(x/(1 - cos(x)), (x, 1, 4))`

## Laplace transforms

### laplace-shifted-inverse

`laplace_transform(1/(x + 1), x, s, noconds=True)`

- **SymPy:** `-exp(-s)*Ei(-s)`
- **Proof:** the defining integral at s = 2.7, by quadrature: 0.0012891275 where 0.28542111 is right.
- **What is wrong:** far too small.
- **Cause:** the table says exp(-b*s/a) where exp(b*s/a) belongs.
- **Fixed:** `-exp(s)*Ei(-s)`.
- **Also:** `laplace_transform(1/(2*x + 3), x, s, noconds=True)`

### laplace-shifted-power

`laplace_transform(sqrt(x + 1), x, s, noconds=True)`

- **SymPy:** `(sqrt(s)*exp(-s) + sqrt(pi)*erfc(sqrt(s))/2)*exp(-s)/s**(3/2)`
- **Proof:** the defining integral at s = 2.7, by quadrature: 0.0019431374 where 0.43022308 is right.
- **What is wrong:** far too small.
- **Cause:** the same sign in the row for (a*t + b)**n, and 1/a where a**n belongs.
- **Fixed:** `(sqrt(s)*exp(-s) + sqrt(pi)*erfc(sqrt(s))/2)*exp(s)/s**(3/2)`.
- **Also:** `laplace_transform((x + 1)**(S(5)/2), x, s, noconds=True)`

### laplace-power-over-sum

`laplace_transform(x/(x + 2), x, s, noconds=True)`

- **SymPy:** `expint(2, 2*s)/s`
- **Proof:** the defining integral at s = 2.7, by quadrature: 0.00023319886 where 0.051631723 is right.
- **What is wrong:** far too small.
- **Cause:** the row for t**n/(t + a) lacks the factor exp(a*s).
- **Fixed:** `exp(2*s)*expint(2, 2*s)/s`.
- **Also:** `laplace_transform(x**2/(x + 1), x, s, noconds=True)`

### laplace-three-halves

`laplace_transform((3*x + 1)**(-S(3)/2), x, s, noconds=True)`

- **SymPy:** `-2*sqrt(3)*sqrt(pi)*sqrt(s)*exp(s/3)*erfc(sqrt(3)*sqrt(s)/3)/9 + 2`
- **Proof:** the defining integral at s = 2.7, by quadrature: 1.5044948 where 0.17116144 is right.
- **What is wrong:** too large, right only for a = 1.
- **Cause:** the row for (a*t + b)**(-3/2) forgets to divide 2/sqrt(b) by a.
- **Fixed:** `-2*sqrt(3)*sqrt(pi)*sqrt(s)*exp(s/3)*erfc(sqrt(3)*sqrt(s)/3)/9 + 2/3`.

### laplace-gauss

`laplace_transform(x*exp(-2*x**2), x, s, noconds=True)`

- **SymPy:** `-sqrt(2)*s*erfc(sqrt(2)*s/4)/(16*sqrt(pi)) + 1/4`
- **Proof:** the defining integral at s = 2.7, by quadrature: 0.22616603 where 0.063749673 is right.
- **What is wrong:** too large.
- **Cause:** the row for t*exp(-a*t**2) lacks the factor exp(s**2/(4*a)) and divides by sqrt(pi) in place of multiplying.
- **Fixed:** `-sqrt(2)*sqrt(pi)*s*exp(s**2/8)*erfc(sqrt(2)*s/4)/16 + 1/4`.

### laplace-log

`laplace_transform(log(3*x + 5), x, s, noconds=True)`

- **SymPy:** `3*(log(5) - 3*exp(s/15)*Ei(-s/5)/s)/s`
- **Proof:** the defining integral at s = 2.7, by quadrature: 2.5479858 where 0.66521463 is right.
- **What is wrong:** wrong unless a = b = 1.
- **Cause:** the row for log(a*t + b) has s/(a*b) and s/b where b*s/a belongs, and a factor a**2.
- **Fixed:** `(-exp(5*s/3)*Ei(-5*s/3) + log(5))/s`.
- **Also:** `laplace_transform(log(x + 3), x, s, noconds=True)`

### laplace-bessel

`laplace_transform(besselj(0, sqrt(x**2 + 2*x)), x, s, noconds=True)`

- **SymPy:** `exp(2*s - 2*sqrt(s**2 + 1))/sqrt(s**2 + 1)`
- **Proof:** the defining integral at s = 2.7, by quadrature: 0.24268354 where 0.29032305 is right.
- **What is wrong:** too small.
- **Cause:** the row for besselj(0, a*sqrt(t**2 + b*t)) uses b where b/2 belongs.
- **Fixed:** `exp(s - sqrt(s**2 + 1))/sqrt(s**2 + 1)`.

### laplace-delta-argument

`laplace_transform(DiracDelta(x**2 - 4)*exp(3*x)*sin(x), x, s, noconds=True)`

- **SymPy:** `exp(s)*sin(s)/4`
- **Proof:** delta(x**2 - 4) is delta(x - 2)/4 for x > 0, so the rest counts at x = 2: 1.5898245 where 0.41421198 is right.
- **What is wrong:** the other factor is taken at s in place of 2.
- **Cause:** not found yet.
- **Fixed:** `exp(6)*exp(-2*s)*sin(2)/4`.

### laplace-delta-sign

`laplace_transform(DiracDelta(4 - x**2), x, s, noconds=True)`

- **SymPy:** `-exp(-2*s)/4`
- **Proof:** delta(4 - x**2) is delta(x - 2)/4 for x > 0, as delta is even: -0.0011291452 where 0.0011291452 is right.
- **What is wrong:** wrong sign.
- **Cause:** the slope at the root is taken without its absolute value.
- **Fixed:** `exp(-2*s)/4`.
- **Also:** `laplace_transform(DiracDelta(4 - 2*x)*sin(x), x, s, noconds=True)`

### inverse-laplace-roots

`inverse_laplace_transform((x + 2)/(2*x**2 - 3*x + 3)**2, x, t)`

- **SymPy:** `(-4*t*(-I*sin(sqrt(15)*t) + cos(sqrt(15)*t))**(1/4)*exp(3*t/4)/15 - 4*t*exp(3*t/4)/(15*(-I*sin(sqrt(15)*t) + cos(sqrt(15 ...`
- **Proof:** mpmath's numeric inversion at t = 2.37 (Talbot; Stehfest gives the same): -1.1686513 where 6.438667 is right.
- **What is wrong:** right only for small t.
- **Cause:** exp(I*b*t/4) is written as (cos(b*t) + I*sin(b*t))**(1/4), which jumps.
- **Fixed:** `(-8*t*cos(sqrt(15)*t/4)/15 + 32*sqrt(15)*sin(sqrt(15)*t/4)/225)*exp(3*t/4)*Heaviside(t)/2 + (sqrt(15)*t*exp(3*t/4)*sin(s ...`.

## Differential equations

### dsolve-linear-root

`dsolve(x*f(x).diff(x) + 2*f(x) - sqrt(4 - 3*x), f(x))`

- **SymPy:** `Eq(f(x), (C1 + 6*(4 - 3*x)**(5/2) - 40*(4 - 3*x)**(3/2))/(15*(24*x + (3*x - 4)**2 - 32)))`
- **Proof:** the answer with C1 = 3/7 put into the equation at x = 0.733: 0 is right: -0.72292976 where 0 is right.
- **What is wrong:** the denominator is x**2 written with 3*x - 4, with a wrong constant; SymPy's own `checkodesol` says so too.
- **Cause:** two antiderivatives of one function are mixed that differ by a constant.
- **Fixed:** `Eq(f(x), C1/x**2 + 2*sqrt(4 - 3*x)/5 - 8*sqrt(4 - 3*x)/(45*x) - 64*sqrt(4 - 3*x)/(135*x**2))`.
- **Also:** `dsolve(x*f(x).diff(x) + 4*f(x) - sqrt(2*x + 5), f(x))`

## Series and residues

### residue-coth

`residue(coth(x), x, 0)`

- **SymPy:** `0`
- **Proof:** the integral round a small circle: 0 where 1 is right.
- **What is wrong:** coth(x) is 1/x + x/3 - ....
- **Cause:** the series of coth and csch with few terms loses the pole.
- **Fixed:** `1`.
- **Also:** `residue(csch(x), x, 0)`, `residue(exp(-x)*csch(x), x, 0)`

### series-coth

`series(coth(x**2)*atan(2*x), x, 0, 1)`

- **SymPy:** `O(x)`
- **Proof:** the function times x near 0: 0 where 2 is right.
- **What is wrong:** O(x) says that it goes to 0, but it is 2/x near 0.
- **Cause:** the lost pole of coth, as above.
- **Fixed:** `2/x + O(x)`.

## Equations

### solveset-periodic

`solveset(2*sin(x)**2 - sin(x) - 1, x, Interval.Ropen(0, 2*pi))`

- **SymPy:** `{pi/2}`
- **Proof:** the roots, counted with Newton's method from 200 places: 1 where 3 is right.
- **What is wrong:** 7*pi/6 and 11*pi/6 are missing; over all real numbers SymPy finds them.
- **Cause:** not found yet.
- **Fixed:** `{pi/2, 7*pi/6, 11*pi/6}`.
- **Also:** `solveset(sin(x) - sin(x)**3, x, Interval.Ropen(0, 2*pi))`, `solveset(2*cos(x)**2 + cos(x) - 1, x, Interval.Ropen(0, 2*pi))`, `solveset(2*sin(x)**2 + sin(x) - 1, x, Interval.Ropen(0, 2*pi))`

## Algebra

### resultant-sign

`resultant(x + 1, x**3 + 2, x)`

- **SymPy:** `-1`
- **Proof:** the product of g at the roots of f: -1 where 1 is right.
- **What is wrong:** wrong sign if both degrees are odd and the first is smaller.
- **Cause:** the two are swapped without the factor (-1)**(m*n).
- **Fixed:** `1`.
- **Also:** `resultant(x - 3, x**5 + x, x)`

### asec-csc

`asec(-csc(S(1)/5))`

- **SymPy:** `-1/5 + pi/2`
- **Proof:** mpmath's asec and csc: 1.3707963 where 1.7707963 is right.
- **What is wrong:** the minus is dropped.
- **Cause:** an `if minus:` without its `return`.
- **Fixed:** `1/5 + pi/2`.
- **Also:** `asec(csc(-S(1)/3))`

### floor-near-integer

`floor((7*pi - S(1)/10**9)/pi)`

- **SymPy:** `7`
- **Proof:** mpmath's floor, at 20 digits: 7 where 6 is right.
- **What is wrong:** a number just below 7 is rounded to 7 first.
- **Cause:** `get_integer_part` evaluates it again with as many bits as are needed behind the point, and forgets those before it.
- **Fixed:** `6`.
- **Also:** `ceiling((99*sqrt(2) + S(1)/10**10)/sqrt(2))`, `integrate(1/(2 + cos(x)), x).subs(x, 199*pi - S(1)/10**9) - integrate(1/(2 + cos(x)), x).subs(x, 0)`

### even-zero

`Mul(Symbol('p', integer=True), 0, evaluate=False).is_even`

- **SymPy:** `False`
- **Proof:** p*0 is 0, and 0 is even: 0 where 1 is right.
- **What is wrong:** says that 0 is not even.
- **Cause:** not found yet.
- **Fixed:** `True`.

### weyl-e8

`WeylGroup('E8').matrix_form('r1').det()`

- **SymPy:** `0`
- **Proof:** a reflection has the determinant -1: 0 where -1 is right.
- **What is wrong:** a reflection that squashes space.
- **Cause:** not found yet.
- **Fixed:** `-1`.
- **Also:** `WeylGroup('E6').matrix_form('r1').det()`

## Geometry and statistics

### polygon-distance

`Polygon((2, -4), (5, 0), (5, 5)).distance(Polygon((11, -1), (9, 4), (13, -3)))`

- **SymPy:** `sqrt(17)`
- **Proof:** the smallest distance of a corner from a side, over all pairs: 4.1231056 where 4 is right.
- **What is wrong:** about every fifth pair of convex polygons gets a distance that is too large.
- **Cause:** `(a < b) is True` is never true for values of SymPy, so it goes round one way only.
- **Fixed:** `4`.

### normal-marginal

`X = MultivariateNormal('X', [1, 2, 3, 4], diag(1, 4, 9, 16)); marginal_distribution(X, X[2], X[3])(3, 4)`

- **SymPy:** `exp(-1/8)/(16*pi)`
- **Proof:** independent parts: the product of the two densities: 0.017556718 where 0.013262912 is right.
- **What is wrong:** the parts X[1] and X[3] in place of X[2] and X[3].
- **Cause:** rows are deleted one after the other, each by its old number.
- **Fixed:** `1/(24*pi)`.

## Errors where there is an answer

### poly-minus-zero

`Poly(x + 1, x).sub_ground(0)`

- **SymPy:** `TypeError: bad operand type for unary -: 'list'`
- **Proof:** p - 0 is p: right is Poly(x + 1, x, domain='ZZ').
- **Cause:** `dmp_ground(0, -1)` is a list.
- **Fixed:** `Poly(x + 1, x, domain='ZZ')`.

### bernoulli-float

`bernoulli(Float(3))`

- **SymPy:** `KeyError: 3`
- **Proof:** all odd ones after the first are 0: right is 0.
- **Cause:** a table without odd numbers.
- **Fixed:** `0`.

### eigenvects-simplify

`Matrix([[1, 2], [3, 4]]).eigenvects(simplify=cancel)`

- **SymPy:** `NameError: cannot access free variable 'simpfunc' where it is not associated with a value in enclosing scope`
- **Proof:** without `simplify=` there is an answer: right is the eigenvectors.
- **Cause:** a name that is only given a value if `simplify` is no function.
- **Fixed:** `[(5/2 - sqrt(33)/2, 1, [Matrix([
[-sqrt(33)/6 - 1/2],
[                1]])]), (5/2 + sqrt(33)/2, 1, [Matrix([
[-1/2 + s ...`.

### vector-division

`type(1/CoordSys3D('N').i).__name__`

- **SymPy:** `TypeError`
- **Proof:** nothing can be divided by a vector: right is an error.
- **rsympy** does not copy it: `not ported: the TypeError object that dividing by a vector returns`
- **What is wrong:** gives the error back as the value, in place of raising it.
- **Cause:** `return` for `raise`.
- **Fixed:** `TypeError`.

## The right rows for the Laplace table

Each tried against the integral at four choices of a, b and s.

| Function of t | Transform |
| --- | --- |
| `1/(a*t + b)` | `-exp(b*s/a)*Ei(-b*s/a)/a` |
| `(a*t + b)**(-3/2)` | `2/(a*sqrt(b)) - 2*sqrt(pi*s/a)*exp(b*s/a)*erfc(sqrt(b*s/a))/a` |
| `(a*t + b)**n, n = 1/2` | `a**n*uppergamma(n + 1, b*s/a)*exp(b*s/a)/s**(n + 1)` |
| `t**n/(t + a), n = 1/2` | `a**n*gamma(n + 1)*uppergamma(-n, a*s)*exp(a*s)` |
| `t*exp(-a*t**2)` | `1/(2*a) - sqrt(pi)*s*exp(s**2/(4*a))*erfc(s/sqrt(4*a))/(4*a**(3/2))` |
| `log(a*t + b)` | `(log(b) - exp(b*s/a)*Ei(-b*s/a))/s` |
| `besselj(0, a*sqrt(t**2 + b*t))` | `exp(b*(s - sqrt(s**2 + a**2))/2)/sqrt(s**2 + a**2)` |

## Fixing them

**One switch for a whole calculation.** Mistakes feed each other (a wrong resultant can end in a
wrong integral), so either all fixes are on or none is. They are on by default (Paul, 2026-12-31);
`rsympy::set_like_sympy(true)` turns them off for the calls of a thread. In the code a fix stands
behind `rsympy_num::fixes::on()`, which is off in everything that compares with SymPy. The functions
of `rsympy::raw` start with it off too.

**When a fix may go in:**

1. The mistake is on this list, with its proof.
2. The new answer passes the same proof, and holds on many random cases against mpmath, never
   against SymPy. A right formula alone is not enough.
3. Old against new on the random problems and on all of SymPy's tests: only answers that were wrong
   may change. Each change is looked at.
4. It gets an entry here with the old answer, the new one, the cause and the tests of SymPy that
   expect the wrong one.
5. In doubt it stays out, and the answer stays as SymPy gives it.

**The comparison with SymPy** (`suite`, `direct`, `docs`, `api`) always runs with fixes off, and its
score must not move. `RSYMPY_ASK_FIXES=1` turns the fixes on in the example `ask`, to compare the
answers with and without them. `oracle/fixes_random.py SEED N` tries each fix on random cases.

**How the integrals are fixed.** An antiderivative found with Meijer's G functions is tested before it
is believed: its slope against the integrand, at ten places and on every piece of it. If they differ, other methods get their
turn, and what they find is tested too. If nothing passes, the integral stays unevaluated. This
covers integrals with numbers only: with a letter such as `a` in `sqrt(a - x)` there is nothing to
compare, and the answer stays SymPy's.

## SymPy's tests that fail with the fixes on

`RSYMPY_ASK_FIXES=1 python oracle/direct.py` runs the source of SymPy's tests with the fixes on. These
five fail, and no others should:

- `integrals/tests/test_laplace.py`, `test_laplace_transform`: expects the wrong `-b*exp(-a*s)*Ei(-a*s)`
  for `b/(t + a)` (laplace-shifted-inverse).
- `test_pr_23583`, in `test_integrals.py` and `test_meijerint.py`: its comment says itself that the
  expected integral of `1/sqrt((x - I)**2 - 1)` is wrong. Ours is a logarithm with the right slope.
- `test_beam.py`, `test_variable_moment`: the same deflection, written with
  `SingularityFunction(x, 4, 0)` instead of a `meijerg`.
- `solvers/ode/tests/test_single.py`, `test_Liouville_ODE` (`liouville_08`): contains the integral of
  `exp(-x**3/3)`, which SymPy has on a wrong branch for negative x. Ours has two pieces.

## Misread LaTeX

`parse_latex` takes `x(x+1)` for a function named x, `\sin^2 5` for `sin()**25`, `3\frac{1}{2}` for 3/2
and more. `docs/API.md`, "What SymPy misreads", lists them. `Parser::only`, for what students type,
does not follow it there.

## Noted, but not proved here yet

- `equals`: `(expand((cbrt(3) - sqrt(3)*I)**3)**Rational(1, 3) - cbrt(3) + sqrt(3)*I).equals(0)` is
  False, after up to 21 minutes, and the number is 0. `crates/rsympy/tests/sessions.rs`,
  `sums_of_roots_where_sympy_is_wrong`.
- `Matrix.exp` of `x*Matrix([[-3, 4, 0], [0, 0, 2], [3, 0, 0]])`: a cube root on the wrong branch.
- `(a < b) is True` and `(a < b) is not False` in other places than `Polygon.distance`: `rde.py:412`,
  `gamma_functions.py:1339`, `repmatrix.py:990`, `hyperexpand.py:2386`, a condition in `meijerint`.
- `_solve_system` can drop solutions that it has already found.
- Slips that the port copies, with a comment in the source: `truss.rs` (a label's loads), `arch.rs`
  (an equation with one side), `quantum/cg.rs` (a rule left out), `autolev/commands.rs` (a missing
  plus), `implicitregion.rs` (a point with a whole number), `diagram_drawing.rs` and `plot.rs` (width
  and height, ranges the wrong way round).
- A `Beam.max_deflection` with a distributed load, and `is_convex(cot(x), x, domain=Interval(1, 2))`,
  do not end.
