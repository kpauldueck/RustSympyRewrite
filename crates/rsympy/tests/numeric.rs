//! `lambdify` against exact evaluation, `python` and `Matrix::jacobian`.

use rsympy::{Error, ErrorKind, Matrix, evalf, lambdify, parse, python, subs_all, symbols, to_f64};

const TEXTS: &str = "
x + y - 3
x*y/(x + 2) - x/7
-x**2 - y**3 + 5*x
x**(1/3) + sqrt(y)/x
x**-3 + 1/sqrt(y) + y**(-5/2)
x**y - y**x
x**12 + x**-17
(-1)**2*x**pi + E**y
exp(-x**2/2)*log(y + 1)
sin(x)*cos(y) + tan(x*y)
cot(x) + sec(y) + csc(x)
asin(x/10) + acos(y/10) + atan(x)
acot(x) + acot(-x) + asec(x + 1) + acsc(y + 1)
sinh(x) - cosh(y) + tanh(x)
coth(x) + sech(y) + csch(x)
asinh(x) + acosh(y + 1) + atanh(x/10)
acoth(x + 1) + asech(x/10) + acsch(y)
atan2(y, x) + atan2(-y, -x)
sinc(x) + Abs(x - y) + sign(y - x)
floor(x*y) + ceiling(x/y) + frac(x)
Mod(x, y) + Mod(-x, y) + Mod(x, -y)
Max(x, y, 1) - Min(x, y, 1)
Piecewise((x, x < y), (y**2, x > 2*y), (0, True))
Piecewise((1, (x > 1) & (y > 1)), (2, (x > 1) | (y > 1)), (3, True))
Piecewise((1, Ne(x, y)), (2, True)) + Heaviside(x - y)
gamma(x) + gamma(-x) + factorial(y)
loggamma(x + 3) + beta(x, y)
erf(x) + erfc(y)
Ei(x) + Si(y) + Ci(x)
fresnels(x) - fresnelc(y)
airyai(x) + airybi(y) + airyaiprime(y) - airybiprime(x)
besselj(2, x) + bessely(1, y)
besseli(1, x)*besselk(y, x)
polygamma(1, x) + polygamma(0, y)
lowergamma(2, x) + uppergamma(y, x)
binomial(x, 2) + binomial(5, 2)
sin(x + y)**2 + cos(x + y)**2 + (x + y)**5
(x + y)*exp(x + y)/(1 + exp(x + y))
diff(sin(x*y)*exp(x), x, 3)
integrate(x**2*sin(x), x)
sqrt(2)*x + pi*y + EulerGamma + GoldenRatio
";

const PLACES: [[f64; 2]; 4] = [[0.7, 1.9], [2.5, 0.4], [3.25, 6.5], [1.5, 1.25]];

#[test]
fn lambdify_gives_what_exact_evaluation_gives() {
    let [x, y] = symbols(["x", "y"]);
    let mut wrong = vec![];
    for text in TEXTS.trim().lines() {
        let e = parse(text).expect(text);
        let f = lambdify([&x, &y], [&e]).expect(text);
        for place in PLACES {
            // (the places are exact as fractions of powers of two)
            let exact = |v: f64| parse(&format!("Rational('{v}')")).expect("a number");
            let pairs = [(x.clone(), exact(place[0])), (y.clone(), exact(place[1]))];
            let want = subs_all(&e, &pairs)
                .and_then(|e| evalf(e, 30))
                .and_then(to_f64);
            let got = f.eval(&place)[0];
            let same = match &want {
                Ok(want) => (got - want).abs() <= 1e-12 * want.abs().max(1.0),
                Err(_) => got.is_nan(),
            };
            if !same {
                wrong.push(format!("{text} at {place:?}: {got}, not {want:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn lambdify_works_as_doubles_do() {
    let [x, y] = symbols(["x", "y"]);
    let at = |text: &str, v: f64| {
        let f = lambdify([&x], [parse(text).expect(text)]).expect(text);
        f.eval(&[v])[0]
    };
    assert!(at("sqrt(x)", -1.0).is_nan());
    assert!(at("log(x)", -1.0).is_nan());
    assert_eq!(at("1/x", 0.0), f64::INFINITY);
    assert_eq!(at("log(x)", 0.0), f64::NEG_INFINITY);
    assert!(at("Piecewise((1, x > 0))", -1.0).is_nan());
    assert_eq!(at("Piecewise((log(x), x > 0), (0, True))", -1.0), 0.0);
    assert!(at("Max(x, 1)", f64::NAN).is_nan());
    assert!(at("x + oo", 1.0).is_infinite());

    // no inputs, no outputs, an input twice, one that is not used
    assert_eq!(
        lambdify::<rsympy::Expr, _>([], [parse("pi/2").unwrap()])
            .unwrap()
            .eval(&[]),
        [std::f64::consts::FRAC_PI_2]
    );
    assert!(
        lambdify::<_, rsympy::Expr>([&x], [])
            .unwrap()
            .eval(&[1.0])
            .is_empty()
    );
    assert_eq!(
        lambdify([&x, &y], [&y, &x, &y]).unwrap().eval(&[1.0, 2.0]),
        [2.0, 1.0, 2.0]
    );
}

#[test]
fn lambdify_says_what_it_cannot_do() {
    let [x, _] = symbols(["x", "y"]);
    let error = |text: &str| lambdify([&x], [parse(text).expect(text)]).expect_err(text);
    let kind = |e: Error| match e {
        Error::Raised { kind, .. } => kind,
        e => panic!("{e}"),
    };
    assert_eq!(kind(error("x + y")), ErrorKind::NameError);
    assert_eq!(kind(error("f(x)")), ErrorKind::ValueError);
    assert_eq!(
        kind(error("Integral(sin(sin(x)), x)")),
        ErrorKind::ValueError
    );
    assert!(!matches!(error("I*x"), Error::NotPorted(_)));
    assert!(matches!(
        error("hyper([1, x], [2], x)"),
        Error::NotPorted(_)
    ));
}

#[test]
fn an_input_can_be_a_function_or_its_derivative() {
    let t = symbols(["t"]);
    let q = parse("q(t)").unwrap();
    let v = rsympy::diff(&q, &t[0]).unwrap();
    let e = parse("sin(q(t))*Derivative(q(t), t)**2 + t").unwrap();
    let f = lambdify([&t[0], &q, &v], [&e]).unwrap();
    assert!((f.eval(&[0.5, 1.0, 3.0])[0] - (9.0 * 1f64.sin() + 0.5)).abs() < 1e-15);
}

#[test]
fn one_function_serves_many_threads() {
    let [x, y] = symbols(["x", "y"]);
    let f = lambdify([&x, &y], [parse("exp(x)*y + x").unwrap()]).unwrap();
    std::thread::scope(|s| {
        for k in 0..4 {
            let f = &f;
            s.spawn(move || {
                for i in 0..1000 {
                    let x = f64::from(k * i) / 1000.0;
                    assert!((f.eval(&[x, 2.0])[0] - (x.exp() * 2.0 + x)).abs() < 1e-12);
                }
            });
        }
    });
}

#[test]
fn the_program_of_a_script_leaves_nothing_behind() {
    let sum = python("a = 1\nb = a + 1", "a + b")
        .unwrap()
        .into_expr()
        .unwrap();
    assert_eq!(sum.to_string(), "3");
    assert!(python("", "a").is_err());
    let e = python("raise ValueError('no')", "1").expect_err("raises");
    assert!(
        matches!(
            e,
            Error::Raised {
                kind: ErrorKind::ValueError,
                ..
            }
        ),
        "{e}"
    );
    let m = "import numpy as np\nfrom sympy import Matrix\nm = Matrix(np.eye(2, dtype=int))";
    let m: Matrix = python(m, "m").unwrap().into_matrix().unwrap();
    assert_eq!(m, Matrix::identity(2).unwrap());
}

#[test]
fn code_for_other_programs() {
    let e = parse("sqrt(x)*y**2").unwrap();
    let code = |name: &str| match rsympy::call(name, [e.clone().into()]).expect(name) {
        rsympy::Value::Text(code) => code,
        v => panic!("{v:?}"),
    };
    assert_eq!(code("ccode"), "sqrt(x)*pow(y, 2)");
    assert_eq!(code("rust_code"), "x.sqrt()*y.powi(2)");
    assert_eq!(code("octave_code"), "sqrt(x).*y.^2");
    assert_eq!(code("julia_code"), "sqrt(x) .* y .^ 2");
    assert_eq!(code("fcode"), "      sqrt(x)*y**2");
}

/// The functions of `rsympy::scipy` and the same in Python, which
/// `oracle/diff/scipy_code.json` compares with SciPy.
#[test]
fn rust_and_python_solve_alike() {
    use rsympy::{python, scipy};
    let python = |code: &str| -> Vec<f64> {
        let before = "
import numpy as np
from scipy.integrate import odeint, quad
from scipy.optimize import brentq, curve_fit, fsolve, minimize
";
        let wanted = format!("[float(v) for v in np.ravel({code})]");
        let all = python(before, &wanted).unwrap().into_items().unwrap();
        let text = |v: rsympy::Value| v.into_expr().unwrap().to_string();
        all.into_iter().map(|v| text(v).parse().unwrap()).collect()
    };
    let same = |ours: &[f64], code: &str| {
        let theirs = python(code);
        assert_eq!(ours.len(), theirs.len(), "{code}");
        for (x, y) in ours.iter().zip(&theirs) {
            assert!((x - y).abs() <= 1e-13 * y.abs().max(1.0), "{x} {y}: {code}");
        }
    };

    let pendulum = |_: f64, y: &[f64], dy: &mut [f64]| {
        dy[0] = y[1];
        dy[1] = -0.25 * y[1] - 5.0 * y[0].sin();
    };
    let states = scipy::odeint(pendulum, &[3.0, 0.0], &[0.0, 0.0, 1.0, 5.0]).unwrap();
    same(
        &states.concat(),
        "odeint(lambda y, t: [y[1], -0.25*y[1] - 5*np.sin(y[0])], [3, 0], [0, 0, 1, 5])",
    );
    let back = scipy::odeint(|t, _, dy| dy[0] = t, &[1.0], &[2.0, 0.0]).unwrap();
    same(&back.concat(), "odeint(lambda y, t: t, 1, [2, 0])");
    let blows_up = scipy::odeint(|_, y, dy| dy[0] = y[0] * y[0], &[1.0], &[0.0, 2.0]);
    assert!(blows_up.is_err());
    assert!(
        scipy::odeint(pendulum, &[3.0, 0.0], &[])
            .unwrap()
            .is_empty()
    );

    let circle = |v: &[f64], out: &mut [f64]| {
        out[0] = v[0] * v[0] + v[1] * v[1] - 4.0;
        out[1] = v[0] - v[1];
    };
    same(
        &scipy::fsolve(circle, &[1.0, 0.5]).unwrap(),
        "fsolve(lambda v: [v[0]*v[0] + v[1]*v[1] - 4, v[0] - v[1]], [1, 0.5])",
    );
    let none = scipy::fsolve(|v, out| out[0] = v[0] * v[0] + 1.0, &[1.0]);
    assert_eq!(none.unwrap_err().python_name(), Some("RuntimeError"));

    let (x, y) = ([0.0, 1.0, 2.0, 3.0, 4.0], [5.1, 3.1, 1.8, 1.2, 0.6]);
    let fit = scipy::curve_fit(|t, p| p[0] * (-p[1] * t).exp() + p[2], &x, &y, &[1.0; 3]);
    let fit = fit.unwrap();
    let call = "curve_fit(lambda t, a, b, c: a*np.exp(-b*t) + c, [0., 1, 2, 3, 4], \
                [5.1, 3.1, 1.8, 1.2, 0.6])";
    same(&fit.parameters, &format!("{call}[0]"));
    same(&fit.covariance.concat(), &format!("{call}[1]"));
    let exact = scipy::curve_fit(|t, p| p[0] * t + p[1], &x[..2], &y[..2], &[1.0; 2]);
    assert!(exact.unwrap().covariance[0][0].is_infinite());
    assert!(scipy::curve_fit(|t: f64, p| p[0] * t, &x, &y[..2], &[1.0]).is_err());
    assert!(scipy::curve_fit(|t: f64, _| t, &x[..1], &y[..1], &[1.0; 2]).is_err());

    let valley = |v: &[f64], g: &mut [f64]| {
        let a = v[1] - v[0] * v[0];
        (g[0], g[1]) = (-400.0 * v[0] * a - 2.0 * (1.0 - v[0]), 200.0 * a);
        100.0 * a * a + (1.0 - v[0]) * (1.0 - v[0])
    };
    let python = "minimize(lambda v: (100*(v[1] - v[0]*v[0])*(v[1] - v[0]*v[0]) + (1 - v[0])*(1 - v[0]), \
                  [-400*v[0]*(v[1] - v[0]*v[0]) - 2*(1 - v[0]), 200*(v[1] - v[0]*v[0])]), \
                  [-1.2, 1], jac=True, method='L-BFGS-B'";
    let free = scipy::minimize(valley, &[-1.2, 1.0], &[]).unwrap();
    assert!(free.converged);
    same(&free.x, &format!("{python}).x"));
    same(&[free.iterations as f64], &format!("{python}).nit"));
    let bounds = [(f64::NEG_INFINITY, 0.5), (0.0, 2.0)];
    let bound = scipy::minimize(valley, &[-1.2, 1.0], &bounds).unwrap();
    same(
        &bound.x,
        &format!("{python}, bounds=[(None, 0.5), (0, 2)]).x"),
    );
    assert!(scipy::minimize(valley, &[-1.2, 1.0], &[(1.0, 0.0), (0.0, 2.0)]).is_err());
    assert!(scipy::minimize(valley, &[-1.2, 1.0], &[(0.0, 1.0)]).is_err());

    let root = scipy::brentq(|x| x * x * x - 2.0, 0.0, 2.0).unwrap();
    same(&[root], "brentq(lambda x: x*x*x - 2, 0, 2)");
    assert!(scipy::brentq(|x| x * x + 2.0, 0.0, 2.0).is_err());
    assert!(scipy::brentq(|_| f64::NAN, 0.0, 2.0).is_err());

    let (value, error) = scipy::quad(|x| x.sqrt(), 2.0, 0.0).unwrap();
    same(&[value, error], "quad(lambda x: np.sqrt(x), 2, 0)");
    assert!(scipy::quad(|x| 1.0 / x, 0.0, 1.0).is_err());
}
