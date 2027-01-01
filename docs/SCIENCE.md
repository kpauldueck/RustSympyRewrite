# For scientific work

What a physicist, engineer or statistician gets from rsympy, and what not.
Measured with `oracle/science.py`: 64 whole programs, from the first symbol to
the numbers, run statement by statement in SymPy 1.14 and in rsympy.

**2,863 statements, 23 differ. None of them is a wrong result**: 21 need a
function of SciPy or NumPy that is not there, one is a mistake of SymPy's
(dividing by a vector) that is refused, one is a dictionary in another order.
SymPy took 116 s, rsympy 4.6 s; no statement took rsympy more than 0.4 s.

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
| Numeric code | `lambdify` with NumPy, `cse`, `ccode`, `fcode` and the other printers; units and their conversion |

## From Rust

| Need | Use |
|---|---|
| a formula as a fast function of numbers | `lambdify([&x, &y], [&f, &g])?`, then `eval` or `eval_into` |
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
| SciPy's solvers: `solve_ivp`, `odeint`, `curve_fit`, `minimize`, `fsolve`, `scipy.constants` | from Rust, `lambdify` with a crate for that purpose; from a script, mpmath's `odefun` and `findroot`, which are exact but slow |
| most of NumPy, such as `gradient` and `polyfit`: only what SymPy uses is there | Rust's own array crates |
| in mpmath: zeros of zeta and Bessel functions, theta, Struve, Coulomb, parabolic cylinder functions, `whitm`; random numbers | |
| compiling generated code (`autowrap`, `ufuncify`) | write it with `ccode` and compile it yourself |
| windows with plots | Matplotlib's files, `plot` as text |
| NumPy, SciPy and Matplotlib in the functions of the crate | they are off until `numpy::install(true)`; `python` turns on the first two |

What is missing is an error that says so (`Error::NotPorted`), never a guess.

## What is slow

- What SymPy itself cannot do in reasonable time is copied: the largest
  deflection of a `Beam` with a distributed load does not end on either side.
  Set a time limit.
- In a script, functions made by `lambdify` run step by step, as in Python. In
  Rust, `lambdify` of this crate is much faster.
- Thousands of digits of `gamma` and `zeta`: 0.4 s for 1,000 digits.
- `simplify` of large expressions is the slowest step of most programs, as in
  SymPy. `cse` or `lambdify` alone do not need it.

## Check it

```sh
cargo build --release -p rsympy --example ask
PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/science.py
```

A new program is a new `# %% name` in `oracle/science/`.
