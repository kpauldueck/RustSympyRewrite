# For scientific work

What a physicist, engineer or statistician gets from rsympy, and what not.
Measured with `oracle/science.py`: 80 whole programs, from the first symbol to
the numbers, run statement by statement in SymPy 1.14 and in rsympy.

**2,863 statements of 64 programs with SymPy: 2 differ, and neither is a wrong
result.** One is a mistake of SymPy's (dividing by a vector) that is refused,
one is a dictionary in another order. SymPy took 116 s, rsympy 4.6 s; no
statement took rsympy more than 0.4 s.

**404 statements of 16 programs with SciPy's solvers**: all do the same steps
and stop at the same place; some numbers differ in the last digits (see
[below](#scipys-solvers)).

This says that the answers are SymPy's. It does not say that SymPy is right:
where SymPy has a mistake, rsympy has the same one here. Outside of comparisons
it gives the right answer to those [known and fixed](SYMPY_MISTAKES.md).

## What works

| Work | Tried with |
|---|---|
| Mechanics | Lagrange and Kane, double pendulum, rolling disc, spinning top, joints of a robot arm, four-bar linkage, linearising, beams, trusses |
| Quantum physics | ladder operators, hydrogen, spin and Clebsch-Gordan, gates and circuits |
| Relativity and fields | Christoffel symbols and curvature by hand and with `diffgeom` and `tensor`, Maxwell, vector calculus in curved coordinates |
| Differential equations | `dsolve` with initial conditions, systems, power series, Laplace, `pdsolve`, recurrences; each solution put back into its equation |
| Control and signals | transfer functions, poles and zeros, Routh, state space, step responses, Fourier series and transforms |
| Statistics | distributions, moments, expectations and probabilities, random samples |
| Data and models | least squares, neural network gradients, `Matrix` calculus, finite elements, finite differences |
| Matrices | symbolic up to 6 by 6, exact numbers up to 60 by 60: inverse, determinant, null space, eigenvalues, Jordan form |
| Many digits | special functions, integrals and sums to 50 digits, constants to 1,000 |
| mpmath | `findroot`, `diff`, `taylor`, `quad` with all its rules, `nsum`, `odefun`, `polyroots`, `identify`, `pslq`, `eig`, `svd`, `lu_solve`, `expm`, `invertlaplace`: 192 calls of 196 print the same digits |
| Numeric solutions | SciPy's `solve_ivp`, `odeint`, `fsolve`, `root`, `brentq`, `curve_fit`, `least_squares`, `minimize`, `quad` and others; NumPy's `gradient`, `polyfit`, `lstsq`, `interp` |
| Numeric code | `lambdify` with NumPy, `cse`, `ccode`, `fcode` and the other printers; units and their conversion |

## From Rust

| Need | Use |
|---|---|
| a formula as a fast function of numbers | `lambdify([&x, &y], [&f, &g])?`, then `eval` or `eval_into` |
| a differential equation, equations, a fit, a minimum, an integral in numbers | `rsympy::scipy`: `odeint`, `fsolve`, `curve_fit`, `minimize`, `brentq`, `quad`, on closures or what `lambdify` gives |
| derivatives for a solver or a fit | `Matrix::jacobian`, then `lambdify` |
| code for another program | `call("ccode", [f.into()])?`, also `fcode`, `rust_code`, `julia_code`, `octave_code` |
| reference frames, bodies, tensors, circuits, anything without a Rust function | `python(program, "the result")?`: a script as SymPy's users write it, run without Python |

[`examples/pendulum.rs`](../crates/rsympy/examples/pendulum.rs) goes the whole
way. It works out the equations of a double pendulum from its energy in 73 ms.
Both accelerations and the energy then take 0.27 microseconds, so 100,000 steps
of Runge and Kutta take 0.1 s, and the energy stays the same to 1.2e-13.

## What is not there

| Missing | Instead |
|---|---|
| in SciPy: `minimize` with `trust-constr`, `COBYLA`, `COBYQA`, `TNC`, `trust-krylov`, `trust-exact`; `root` with Broyden's methods and Krylov's; sparse Jacobians; global optimization, linear programs, boundary value problems; `linalg`, `signal`, `fft`, `interpolate`, `ndimage`, `stats` but for random samples | `minimize` has `BFGS`, `L-BFGS-B`, `SLSQP`, `CG`, `Newton-CG`, `Nelder-Mead`, `Powell`, `dogleg`, `trust-ncg` |
| much of NumPy: what SymPy and the solvers use is there, and some more | Rust's own array crates |
| in mpmath: zeros of zeta and Bessel functions, theta, Struve, Coulomb, parabolic cylinder functions, `whitm`; random numbers | |
| compiling generated code (`autowrap`, `ufuncify`) | write it with `ccode` and compile it yourself |
| windows with plots | Matplotlib's files, `plot` as text |
| NumPy, SciPy and Matplotlib in the functions of the crate | they are off until `numpy::install(true)`; `python` turns on the first two |

What is missing is an error that says so (`Error::NotPorted`), never a guess.

## SciPy's solvers

`from scipy.integrate import solve_ivp` and the others work in a script
([`python`](API.md)). Their Python code is SciPy 1.18.1's own, carried along and
run; the compiled parts (LSODA, MINPACK, L-BFGS-B, SLSQP, the root finders) are
written again in Rust and compared with SciPy's numbers, steps and evaluations.

| Module | What is there |
|---|---|
| `scipy.integrate` | `solve_ivp` with `RK23`, `RK45`, `DOP853`, `Radau`, `BDF`, `LSODA`, events and dense output; `odeint`; `quad`, `dblquad`, `tplquad`, `nquad`; `trapezoid`, `simpson`, `cumulative_trapezoid`, `cumulative_simpson`, `romb` |
| `scipy.optimize` | `fsolve`, `root` (`hybr`, `lm`), `root_scalar`, `brentq`, `brenth`, `bisect`, `ridder`, `toms748`, `newton`, `fixed_point`; `curve_fit`, `leastsq`, `least_squares`; `minimize` (methods above), `minimize_scalar`, the older `fmin*`; `Bounds`, `LinearConstraint`, `NonlinearConstraint`; `rosen`, `approx_fprime`, `check_grad` |
| `scipy.constants` | all constants, `physical_constants`, `value`, `unit`, `precision`, `find`, `convert_temperature` |

- **Last digits can differ.** SciPy adds up vectors in the order that suits the
  processor, rsympy from the first to the last. A minimizer without a gradient
  takes differences over steps of 1e-8, which makes the last digit of the
  function the 8th digit of its slope, so a long search can end a few steps
  earlier or later, as SciPy itself does on another computer. With `jac=` the
  results agree to about 13 digits.
- **When `odeint` gives up** it warns (`ODEintWarning`) and returns the rows so
  far, as in SciPy. The rows that it never reached are `nan` here; SciPy leaves
  whatever the memory held there.
- SciPy's mistakes are copied too. `min_step` of `LSODA` and `hmin` of `odeint`
  do nothing: its compiled code reads the number and forgets it.

## What is slow

- What SymPy itself cannot do in reasonable time is copied: the largest
  deflection of a `Beam` with a distributed load does not end on either side.
  Set a time limit.
- Simulations in a script (`solve_ivp` and so on) run SciPy's own Python code,
  which takes two to four times as long here as in Python. The functions that
  `lambdify` makes are faster than in Python. In Rust, `lambdify` of this crate
  has no Python code in between at all.
- Thousands of digits of `gamma` and `zeta`: 0.4 s for 1,000 digits.
- `simplify` of large expressions is the slowest step of most programs, as in
  SymPy. `cse` or `lambdify` alone do not need it.

## Check it

```sh
cargo build --release -p rsympy --example ask
PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/science.py
```

A new program is a new `# %% name` in `oracle/science/`.
