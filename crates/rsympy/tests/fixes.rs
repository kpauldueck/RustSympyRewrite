//! The fixes of SymPy's mistakes, and the switch that turns them off
//! (`docs/SYMPY_MISTAKES.md`). `oracle/sympy_mistakes.py` has the proofs.

use rsympy::{evaluate, like_sympy, run, set_like_sympy, solveset, symbol};

/// The call, SymPy's wrong answer and the right one.
const FIXED: &[(&str, &str, &str)] = &[
    (
        "laplace_transform(1/(x + 1), x, s, noconds=True)",
        "-exp(-s)*Ei(-s)",
        "-exp(s)*Ei(-s)",
    ),
    (
        "laplace_transform(DiracDelta(4 - x**2), x, s, noconds=True)",
        "-exp(-2*s)/4",
        "exp(-2*s)/4",
    ),
    ("resultant(x + 1, x**3 + 2, x)", "-1", "1"),
    ("floor((7*pi - S(1)/10**9)/pi)", "7", "6"),
    ("asec(-csc(S(1)/5))", "-1/5 + pi/2", "1/5 + pi/2"),
    ("residue(coth(x), x, 0)", "0", "1"),
    (
        "solveset(2*sin(x)**2 - sin(x) - 1, x, Interval.Ropen(0, 2*pi))",
        "{pi/2}",
        "{pi/2, 7*pi/6, 11*pi/6}",
    ),
    (
        "Polygon((2, -4), (5, 0), (5, 5)).distance(Polygon((11, -1), (9, 4), (13, -3)))",
        "sqrt(17)",
        "4",
    ),
    (
        "integrate(1/(x*sqrt(x**2 + 1)), x)",
        "-asinh(1/x)",
        "-asinh(1/sqrt(x**2))",
    ),
    (
        "integrate(exp(3*x + 3)*sqrt(-3*x - 3), x)",
        "sqrt(3)*I*sqrt(x + 1)*exp(3*x + 3)/3 - sqrt(pi)*erf(sqrt(3)*I*sqrt(x + 1))/6",
        "sqrt(-3*x - 3)*exp(3*x + 3)/3 + sqrt(pi)*erfc(sqrt(-3*x - 3))/6",
    ),
];

fn ask(call: &str) -> String {
    let answer = evaluate(call).and_then(|v| v.into_expr());
    answer.expect("an answer").to_string()
}

#[test]
fn right_by_default_and_like_sympy_on_request() {
    assert!(!like_sympy());
    for (call, sympy, right) in FIXED {
        set_like_sympy(false);
        assert_eq!(ask(call), *right, "{call}");
        set_like_sympy(true);
        assert_eq!(ask(call), *sympy, "{call}");
        // (no answer is remembered from the other mode)
        set_like_sympy(false);
        assert_eq!(ask(call), *right, "{call}, again");
    }
    // where SymPy raises
    assert_eq!(ask("bernoulli(Float(3))"), "0");
    set_like_sympy(true);
    assert!(evaluate("bernoulli(Float(3))").is_err());
}

#[test]
fn the_switch_holds_for_its_thread() {
    set_like_sympy(true);
    let call = "resultant(x + 1, x**3 + 2, x)";
    let other = std::thread::spawn(move || ask(call));
    assert_eq!(other.join().expect("no panic"), "1");
    assert_eq!(ask(call), "-1");
    let inside = run(move || Ok(ask(call))).expect("an answer");
    assert_eq!(inside, "-1");
}

/// A homework problem through the typed functions.
#[test]
fn no_solution_is_lost() {
    let parse = |text: &str| rsympy::parse(text).expect("a formula");
    let turn = parse("Interval.Ropen(0, 2*pi)");
    let found = solveset(parse("2*cos(x)**2 + cos(x) - 1"), symbol("x"), turn);
    assert_eq!(found.expect("a set").to_string(), "{pi/3, pi, 5*pi/3}");
}

/// The value of an answer, real and imaginary.
fn number(call: &str) -> (f64, f64) {
    let of = |part: &str| {
        let text = ask(&format!("{part}(N({call}))"));
        text.parse().expect("a number")
    };
    (of("re"), of("im"))
}

/// Areas that SymPy gets wrong, by quadrature.
#[test]
fn areas_are_right() {
    for (call, right) in [
        ("integrate(x/(1 + sin(x)), (x, 1, 4))", 9.019789658537),
        (
            "integrate(Abs(x - 1)/(1 + sin(x)), (x, 1, 4))",
            6.038674726695,
        ),
        ("integrate(log(x)/(x + 4), (x, 1, 4))", 0.374339292),
        ("integrate(sqrt(5 - x)*log(x), (x, 1, 4))", 3.644990680),
        ("integrate(x*sqrt(40 - x), (x, -60, 0))", -16031.810270010),
        ("integrate(x**2*exp(-x**4), (x, -1, 1))", 0.453391944451),
    ] {
        let (re, im) = number(call);
        assert!(
            (re - right).abs() < 1e-7 && im.abs() < 1e-7,
            "{call}: {re}, {im}"
        );
        set_like_sympy(true);
        let (re, im) = number(call);
        assert!(
            (re - right).hypot(im) > 1e-3,
            "{call}, like SymPy: {re}, {im}"
        );
        set_like_sympy(false);
    }
}

#[test]
fn right_answers_stay() {
    // an antiderivative with a value at 0 keeps it
    assert_eq!(ask("integrate(x**2*exp(-x**4), x).subs(x, 0)"), "0");
    // many poles of a tangent, over none of which the antiderivative jumps
    let (re, im) = number("integrate(1/(2 + cos(x)), (x, 0, 10000))");
    assert!(
        (re - 5773.629128884).abs() < 1e-6 && im == 0.0,
        "{re}, {im}"
    );
}
