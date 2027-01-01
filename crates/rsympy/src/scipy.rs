//! The numeric tools that often come after the algebra, as SciPy has them:
//! differential equations, roots, fitting, minima and integrals of functions
//! of `f64`, with SciPy's methods, its default tolerances and so its answers.
//!
//! The functions are closures, or what [`lambdify`](crate::lambdify) makes of
//! expressions. All of this runs in the calling thread, without a time limit
//! but for that of a [`run`](crate::run) around it. Scripts that [`python`]
//! runs can import the rest: `solve_ivp` with all its methods, `minimize` with
//! constraints, `least_squares` and others.
//!
//! ```
//! use rsympy::{lambdify, parse, scipy, symbols};
//!
//! // a pendulum: theta'' = -sin(theta)
//! let inputs = symbols(["theta", "omega"]);
//! let f = lambdify(&inputs, [parse("omega")?, parse("-sin(theta)")?])?;
//! let states = scipy::odeint(|_, y, dy| f.eval_into(y, dy), &[1.0, 0.0], &[0.0, 5.0, 10.0])?;
//! assert!((states[2][0] - -0.998_949_7).abs() < 1e-6);
//! # Ok::<(), rsympy::Error>(())
//! ```
//!
//! [`python`]: crate::python

use rsympy_scipy::integrate::{self, Interval};
use rsympy_scipy::lbfgsb::{Lbfgsb, Task};
use rsympy_scipy::lsoda::{self, Lsoda, Settings, Stop};
use rsympy_scipy::minpack::{self, Jacobian, Options};
use rsympy_scipy::optimize::{Method, root};

use crate::{Error, ErrorKind, Result};

/// What SciPy's functions stop at if nothing else is asked for.
const TOLERANCE: f64 = 1.49012e-8;

fn raise<T>(kind: ErrorKind, message: impl Into<String>) -> Result<T> {
    Err(Error::Raised {
        kind,
        message: message.into(),
    })
}

/// `scipy.integrate.odeint`: the solution of `dy/dt = f(t, y)` that is `start`
/// at the first of the `times`, at all of them. They must go up or go down.
///
/// `f` gets `t` and `y` (as with `tfirst=True`) and writes the derivatives into
/// its last argument. Stiff equations are recognized and solved with a method
/// that suits them (LSODA).
///
/// It is an error if the solver cannot go on, where SciPy warns and gives
/// numbers that mean nothing.
///
/// ```
/// use rsympy::scipy::odeint;
///
/// let decay = odeint(|_, y, dy| dy[0] = -2.0 * y[0], &[1.0], &[0.0, 1.0])?;
/// assert!((decay[1][0] - (-2.0_f64).exp()).abs() < 1e-7);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn odeint(
    f: impl FnMut(f64, &[f64], &mut [f64]),
    start: &[f64],
    times: &[f64],
) -> Result<Vec<Vec<f64>>> {
    odeint_within(f, start, times, TOLERANCE, TOLERANCE)
}

/// [`odeint`] with other tolerances: each step's error stays below
/// `rtol*abs(y) + atol`.
pub fn odeint_within(
    mut f: impl FnMut(f64, &[f64], &mut [f64]),
    start: &[f64],
    times: &[f64],
    rtol: f64,
    atol: f64,
) -> Result<Vec<Vec<f64>>> {
    let Some(&first) = times.first() else {
        return Ok(vec![]);
    };
    let settings = Settings {
        rtol: vec![rtol],
        atol: vec![atol],
        ..Settings::default()
    };
    let mut solver = Lsoda::new(start.len(), first, settings);
    let mut y = start.to_vec();
    let mut out = vec![];
    for &t in times {
        // (times that are the first one need no step)
        if t != first || solver.steps > 0 {
            let mut matrix = lsoda::Jacobian::Differences;
            let to = lsoda::Task::To(t);
            if let Err(stop) = solver.advance(&mut f, &mut matrix, &mut y, to) {
                let why = match stop {
                    Stop::Steps => "Excess work done on this call (perhaps wrong Dfun type).",
                    Stop::Accuracy => "Excess accuracy requested (tolerances too small).",
                    Stop::Input => "Illegal input detected (internal error).",
                    Stop::Error => "Repeated error test failures (internal error).",
                    Stop::Convergence => {
                        "Repeated convergence failures (perhaps bad Jacobian or tolerances)."
                    }
                    Stop::Weight => "Error weight became zero during problem.",
                };
                let message = format!("{why} It stopped between t = {} and {t}.", solver.tn);
                return raise(ErrorKind::RuntimeError, message);
            }
        }
        out.push(y.clone());
    }
    Ok(out)
}

/// `scipy.optimize.fsolve`: a root of as many equations as unknowns, near
/// `start`. `f` writes the values that shall become 0 into its last argument.
///
/// It is an error if the method does not converge, where SciPy warns.
///
/// ```
/// use rsympy::scipy::fsolve;
///
/// let equations = |v: &[f64], out: &mut [f64]| {
///     out[0] = v[0] * v[1].cos() - 4.0;
///     out[1] = v[0] * v[1] - v[1] - 5.0;
/// };
/// let root = fsolve(equations, &[1.0, 1.0])?;
/// assert!((root[0] - 6.504_097_1).abs() < 1e-6);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn fsolve(mut f: impl FnMut(&[f64], &mut [f64]), start: &[f64]) -> Result<Vec<f64>> {
    let options = options(0.0, start.len());
    let r = minpack::hybrid(&mut f, Jacobian::Differences(0.0), start, &options);
    let why = match r.info {
        1 => return Ok(r.x),
        0 => {
            return raise(
                ErrorKind::TypeError,
                "Improper input parameters were entered.",
            );
        }
        2 => "The number of calls to function has reached the most allowed.",
        3 => "No further improvement in the approximate solution is possible.",
        4 => {
            "The iteration is not making good progress, as measured by the \
              improvement from the last five Jacobian evaluations."
        }
        _ => {
            "The iteration is not making good progress, as measured by the \
              improvement from the last ten iterations."
        }
    };
    raise(ErrorKind::RuntimeError, why)
}

fn options(ftol: f64, n: usize) -> Options {
    Options {
        ftol,
        xtol: TOLERANCE,
        gtol: 0.0,
        evaluations: 200 * (n + 1),
        factor: 100.0,
        scales: None,
    }
}

/// What [`curve_fit`] finds.
#[derive(Clone, Debug, PartialEq)]
pub struct Fit {
    /// The best values of the parameters.
    pub parameters: Vec<f64>,
    /// How they vary together, estimated from the scatter of the data: the
    /// standard error of parameter `i` is `covariance[i][i].sqrt()`. Infinite
    /// where the data do not tell.
    pub covariance: Vec<Vec<f64>>,
}

/// `scipy.optimize.curve_fit`: the parameters for which `model(x, parameters)`
/// comes closest to the data `y`, by least squares, starting at `guess`.
///
/// The items of `xs` can be anything: numbers, or tuples if the model has
/// several variables.
///
/// ```
/// use rsympy::scipy::curve_fit;
///
/// let t = [0.0, 1.0, 2.0, 3.0, 4.0];
/// let y = [5.1, 3.1, 1.8, 1.2, 0.6];
/// let fit = curve_fit(|t, p| p[0] * (-p[1] * t).exp(), &t, &y, &[1.0, 1.0])?;
/// assert!((fit.parameters[1] - 0.508).abs() < 0.001);
/// assert!(fit.covariance[1][1].sqrt() < 0.02);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn curve_fit<X: Copy>(
    mut model: impl FnMut(X, &[f64]) -> f64,
    xs: &[X],
    ys: &[f64],
    guess: &[f64],
) -> Result<Fit> {
    let (m, n) = (ys.len(), guess.len());
    if xs.len() != m {
        let message = format!("there are {} values of x, but {m} of y", xs.len());
        return raise(ErrorKind::ValueError, message);
    }
    if ys.iter().any(|y| !y.is_finite()) {
        return raise(ErrorKind::ValueError, "array must not contain infs or NaNs");
    }
    if n > m {
        let message = format!(
            "Improper input: func input vector length N={n} must not exceed func output vector \
             length M={m}"
        );
        return raise(ErrorKind::TypeError, message);
    }
    let mut f = |p: &[f64], out: &mut [f64]| {
        for ((r, &x), y) in out.iter_mut().zip(xs).zip(ys) {
            *r = model(x, p) - y;
        }
    };
    let options = options(TOLERANCE, n);
    let r = minpack::least_squares(&mut f, Jacobian::Differences(0.0), guess, m, &options);
    let failed = "Optimal parameters not found: ";
    match r.info {
        1..=4 => {}
        0 => return raise(ErrorKind::TypeError, "Improper input parameters."),
        5 => {
            let message = format!(
                "{failed}Number of calls to function has reached maxfev = {}.",
                options.evaluations
            );
            return raise(ErrorKind::RuntimeError, message);
        }
        _ => {
            let message = format!("{failed}no further improvement is possible.");
            return raise(ErrorKind::RuntimeError, message);
        }
    }
    // inverse(transpose(J)*J), from the triangle R of J*P = Q*R, whose own
    // inverse has these columns
    let at = |i: usize, j: usize| r.factors[i + j * m];
    let column = |j: usize| {
        let mut c = vec![0.0; n];
        for i in (0..=j).rev() {
            let known = if i == j { 1.0 } else { 0.0 };
            let sum: f64 = (i + 1..=j).map(|k| at(i, k) * c[k]).sum();
            c[i] = (known - sum) / at(i, i);
        }
        c
    };
    let inverse: Vec<Vec<f64>> = (0..n).map(column).collect();
    let scatter = r.values.iter().map(|r| r * r).sum::<f64>() / (m - n) as f64;
    let mut covariance = vec![vec![0.0; n]; n];
    for (i, &row) in r.order.iter().enumerate() {
        for (j, &column) in r.order.iter().enumerate() {
            let product: f64 = inverse.iter().map(|c| c[i] * c[j]).sum();
            covariance[row][column] = product * scatter;
        }
    }
    if m == n || covariance.iter().flatten().any(|c| !c.is_finite()) {
        covariance = vec![vec![f64::INFINITY; n]; n];
    }
    Ok(Fit {
        parameters: r.x,
        covariance,
    })
}

/// Where [`minimize`] stopped.
#[derive(Clone, Debug, PartialEq)]
pub struct Minimum {
    /// The place.
    pub x: Vec<f64>,
    /// The function there.
    pub value: f64,
    /// Its gradient there.
    pub gradient: Vec<f64>,
    /// How many steps were made.
    pub iterations: usize,
    /// Whether this is a minimum, as far as the method can tell; if not, it
    /// is the best place that it found.
    pub converged: bool,
}

/// `scipy.optimize.minimize(method='L-BFGS-B', jac=True)`: a place where `f` is
/// least, near `start`. `f` gives its value, and writes its gradient into the
/// last argument.
///
/// `bounds` has the least and the greatest value of each variable, infinite if
/// there is none; it can be empty.
///
/// ```
/// use rsympy::{Expr, diff, lambdify, parse, scipy::minimize, symbols};
///
/// let inputs = symbols(["x", "y"]);
/// let f = parse("(x - 1)**2 + (y + 2)**4 + x*y")?;
/// let slopes: Vec<Expr> = inputs.iter().map(|v| diff(&f, v)).collect::<Result<_, _>>()?;
/// let (value, slope) = (lambdify(&inputs, [&f])?, lambdify(&inputs, &slopes)?);
/// let f = |v: &[f64], gradient: &mut [f64]| {
///     slope.eval_into(v, gradient);
///     value.eval(v)[0]
/// };
/// let free = minimize(f, &[0.0, 0.0], &[])?;
/// assert!(free.converged && (free.x[0] - 2.423).abs() < 1e-3);
/// let bound = minimize(f, &[0.0, 0.0], &[(0.0, 1.0), (-5.0, 5.0)])?;
/// assert_eq!(bound.x[0], 1.0);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn minimize(
    mut f: impl FnMut(&[f64], &mut [f64]) -> f64,
    start: &[f64],
    bounds: &[(f64, f64)],
) -> Result<Minimum> {
    /// SciPy's `maxiter` and `maxfun`.
    const MOST: usize = 15000;
    let n = start.len();
    let free = vec![(f64::NEG_INFINITY, f64::INFINITY); n];
    let bounds = if bounds.is_empty() { &free } else { bounds };
    if bounds.len() != n {
        return raise(ErrorKind::ValueError, "length of x0 != length of bounds");
    }
    if bounds
        .iter()
        .any(|(a, b)| a > b || a.is_nan() || b.is_nan())
    {
        let message = "LBFGSB - one of the lower bounds is greater than an upper bound.";
        return raise(ErrorKind::ValueError, message);
    }
    let (lower, upper): (Vec<f64>, Vec<f64>) = bounds.iter().copied().unzip();
    let factr = 2.220446049250313e-9 / f64::EPSILON;
    let mut solver = Lbfgsb::new(&lower, &upper, 10, factr, 1e-5, 20);
    let x = start.iter().zip(bounds);
    let mut x: Vec<f64> = x.map(|(x, (a, b))| x.max(*a).min(*b)).collect();
    let (mut value, mut gradient) = (0.0, vec![0.0; n]);
    let (mut iterations, mut evaluations) = (0, 0);
    let converged = loop {
        match solver.advance(&mut x, &mut value, &mut gradient) {
            Task::Evaluate => {
                value = f(&x, &mut gradient);
                evaluations += 1;
            }
            Task::Iterated => {
                iterations += 1;
                if iterations >= MOST || evaluations > MOST {
                    break false;
                }
            }
            Task::SmallGradient | Task::SmallChange => break true,
            Task::Abnormal | Task::NotFeasible => break false,
        }
    };
    Ok(Minimum {
        x,
        value,
        gradient,
        iterations,
        converged,
    })
}

/// `scipy.optimize.brentq`: a root of `f` between `a` and `b`, where it must
/// have different signs.
///
/// ```
/// let root = rsympy::scipy::brentq(|x| x.cos() - x, 0.0, 1.0)?;
/// assert!((root - 0.739_085_133_215_160_6).abs() < 1e-11);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn brentq(mut f: impl FnMut(f64) -> f64, a: f64, b: f64) -> Result<f64> {
    let mut nan = None;
    let mut f = |x| {
        let y = f(x);
        if y.is_nan() && nan.is_none() {
            nan = Some(x);
        }
        y
    };
    let r = root(Method::Brentq, &mut f, a, b, 2e-12, 4.0 * f64::EPSILON, 100);
    if let Some(x) = nan {
        let message = format!("The function value at x={x} is NaN; solver cannot continue.");
        return raise(ErrorKind::ValueError, message);
    }
    match r {
        None => raise(
            ErrorKind::ValueError,
            "f(a) and f(b) must have different signs",
        ),
        Some(r) if r.converged => Ok(r.x),
        Some(_) => raise(
            ErrorKind::RuntimeError,
            "Failed to converge after 100 iterations.",
        ),
    }
}

/// `scipy.integrate.quad`: the integral of `f` from `a` to `b`, which can be
/// infinite, and an estimate of its error.
///
/// It is an error if the integral seems to diverge or to be too hard, where
/// SciPy warns. If rounding keeps the method from its usual precision, only the
/// estimate tells.
///
/// ```
/// let (area, error) = rsympy::scipy::quad(|x| (-x * x).exp(), 0.0, f64::INFINITY)?;
/// assert!((area - 0.886_226_925_452_758).abs() < 1e-14 && error < 1e-8);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn quad(mut f: impl FnMut(f64) -> f64, a: f64, b: f64) -> Result<(f64, f64)> {
    if a == b {
        return Ok((0.0, 0.0));
    }
    let interval = Interval::new(a.min(b), a.max(b));
    let r = integrate::quad(&mut f, interval, 1.49e-8, 1.49e-8, 50);
    let why = match r.ier {
        0 | 2 => return Ok((if b < a { -r.value } else { r.value }, r.error)),
        1 => "The maximum number of subdivisions (50) has been achieved.",
        3 => "Extremely bad integrand behavior occurs at some points of the integration interval.",
        4 => "The algorithm does not converge.",
        _ => "The integral is probably divergent, or slowly convergent.",
    };
    raise(ErrorKind::RuntimeError, why)
}
