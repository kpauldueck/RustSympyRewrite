//! `rsympy::check`: right answers agree, wrong ones do not, and what cannot be
//! told is not called wrong.

use rsympy::check::{self, Verdict};
use rsympy::{
    Error, Expr, Fact, Side, integrate, integrate_between, parse, set_like_sympy, set_time_limit,
    solve, symbol, symbol_with,
};

fn p(text: &str) -> Expr {
    parse(text).unwrap()
}

fn x() -> Expr {
    symbol("x")
}

fn agrees(what: &str, verdict: rsympy::Result<Verdict>) {
    let verdict = verdict.unwrap();
    assert!(verdict.agrees(), "{what}: {verdict}");
}

fn contradicted(what: &str, verdict: rsympy::Result<Verdict>) {
    let verdict = verdict.unwrap();
    assert!(verdict.is_contradicted(), "{what}: {verdict}");
}

fn unclear(what: &str, verdict: rsympy::Result<Verdict>) {
    let verdict = verdict.unwrap();
    assert!(
        matches!(verdict, Verdict::CannotTell(_)),
        "{what}: {verdict}"
    );
}

/// Compares two expressions as they are: the first is a sum of one term.
fn same(a: impl Into<Expr>, b: impl Into<Expr>) -> rsympy::Result<Verdict> {
    check::sum(a, symbol("nth"), 1, 1, b)
}

/// SymPy 1.14 gives wrong integrals here, and so does rsympy when it is asked to
/// be like SymPy.
#[test]
fn wrong_integrals_of_sympy() {
    for like_sympy in [true, false] {
        set_like_sympy(like_sympy);
        let judge = if like_sympy { contradicted } else { agrees };
        for e in [
            "sqrt(x**2 + 1)/x",
            "exp(4 - x)*sqrt(4 - x)",
            "1/((-x**2 - x - 2)*(-2*x**3 - x**2 + x + 3))",
        ] {
            let answer = integrate(p(e), x()).unwrap();
            // (the right one is a RootSum, which is not known to `check`)
            let sum = answer.to_string().contains("RootSum");
            let judge = if sum { unclear } else { judge };
            judge(e, check::antiderivative(p(e), x(), answer));
        }
        for (e, from, to) in [
            ("log(4*x + 2)/(x + 3)", "0", "2*pi"),
            ("log(5*x + 2)/(-3*x - 3)", "1", "2"),
        ] {
            let answer = integrate_between(p(e), x(), p(from), p(to)).unwrap();
            judge(e, check::integral(p(e), x(), p(from), p(to), answer));
        }
    }
}

#[test]
fn values_of_functions() {
    for (a, b) in [
        ("(x + 1)**2", "x**2 + 2*x + 1"),
        ("tan(x)", "sin(x)/cos(x)"),
        ("log(x**2)", "2*log(Abs(x))"),
        ("sqrt(x)*sqrt(y**2 + 1)", "sqrt(x*(y**2 + 1))"),
        ("0.1*x + 0.2*x", "0.3*x"),
        ("exp(-200*x**2)", "1/exp(200*x**2)"),
        ("(x**100 - 1)/(x - 1)", "Sum(x**y, (y, 0, 99)).doit()"),
        ("asin(x) + acos(x)", "pi/2"),
        ("log(x, 2)", "log(x)/log(2)"),
        ("Max(x, 1)", "Piecewise((x, x > 1), (1, True))"),
        ("gamma(x + 1)", "x*gamma(x)"),
        ("I*sin(x)", "sinh(I*x)"),
    ] {
        agrees(a, same(p(a), p(b)));
    }
    for (a, b) in [
        ("(x + 1)**2", "x**2 + 1"),
        ("sqrt(x**2)", "-x"),
        ("sin(2*x)", "2*sin(x)"),
        ("x + 1.0e-5", "x"),
        // (differences far below doubles count too)
        ("exp(-800*x**2)", "2*exp(-800*x**2)"),
        ("10**(-30)*x", "0"),
        ("log(x)/log(2)", "log(x)"),
        ("sqrt(2)", "1.41"),
        ("I*x", "-I*x"),
    ] {
        contradicted(a, same(p(a), p(b)));
    }
    unclear("undefined", same(p("1/(x - x*1.0)"), p("0")));
    unclear("not known", same(p("f(x)"), p("f(x)")));
}

#[test]
fn assumptions_are_kept() {
    let positive = symbol_with("t", &[(Fact::Positive, true)]).unwrap();
    let whole = symbol_with("k", &[(Fact::Integer, true)]).unwrap();
    let even = symbol_with("m", &[(Fact::Integer, true), (Fact::Even, true)]).unwrap();
    let root = rsympy::functions::sqrt(positive.powi(2));
    agrees("sqrt(t**2)", same(root.unwrap(), &positive));
    let cos = |n: &Expr| rsympy::functions::cos(n * &p("pi")).unwrap();
    agrees("cos(k*pi)", same(cos(&whole), Expr::from(-1).pow(&whole)));
    agrees("cos(m*pi)", same(cos(&even), 1));
}

#[test]
fn derivatives() {
    for (e, d) in [
        ("sin(x)*exp(x)", "exp(x)*(sin(x) + cos(x))"),
        ("log(x)", "1/x"),
        ("Abs(x)", "sign(x)"),
        ("atan(x) + acot(x)", "0"),
        ("asec(x)", "1/(x**2*sqrt(1 - 1/x**2))"),
        ("besselj(0, x)", "-besselj(1, x)"),
        ("x**a", "a*x**(a - 1)"),
        (
            "Piecewise((x**2, x > 0), (x, True))",
            "Piecewise((2*x, x > 0), (1, True))",
        ),
        ("erf(x)", "2*exp(-x**2)/sqrt(pi)"),
        ("7", "0"),
    ] {
        agrees(e, check::derivative(p(e), x(), p(d)));
    }
    contradicted("sign", check::derivative(p("cos(x)"), x(), p("sin(x)")));
    contradicted("log", check::derivative(p("log(2*x)"), x(), p("1/(2*x)")));
    contradicted(
        "chain",
        check::derivative(p("sin(x**2)"), x(), p("cos(x**2)")),
    );
}

#[test]
fn integrals() {
    for (e, from, to, answer) in [
        ("x**2", "0", "3", "9"),
        ("x**2", "3", "0", "-9"),
        ("1/sqrt(x)", "0", "1", "2"),
        ("1/sqrt(1 - x)", "0", "1", "2"),
        ("log(x)", "0", "1", "-1"),
        (
            "log(5*x - 2)",
            "0",
            "1",
            "-1 + 2*log(2)/5 + 3*log(3)/5 + 2*I*pi/5",
        ),
        ("exp(-a*x)", "0", "oo", "1/a"),
        ("1/(1 + x**2)", "-oo", "oo", "pi"),
        ("sin(x)", "0", "pi", "2"),
        ("sin(x)", "0", "2*pi", "0"),
        ("x**3", "-1", "1", "0"),
        ("Abs(x)", "-1", "1", "1"),
        ("Abs(x - a)", "0", "2*a", "a**2"),
        ("sign(x**2 - 2)", "0", "2", "2 - 2*sqrt(2)"),
        ("Piecewise((x, x < 1), (3, True))", "0", "2", "7/2"),
        ("x*y", "0", "y", "y**3/2"),
        ("exp(x)", "-oo", "0", "1"),
        ("x**a", "0", "1", "1/(a + 1)"),
    ] {
        agrees(e, check::integral(p(e), x(), p(from), p(to), p(answer)));
    }
    for (e, from, to, answer) in [
        ("x**2", "0", "3", "-9"),
        ("exp(-a*x)", "0", "oo", "a"),
        ("Abs(x)", "-1", "1", "0"),
        ("1/(1 + x**2)", "-oo", "oo", "pi/2"),
    ] {
        contradicted(e, check::integral(p(e), x(), p(from), p(to), p(answer)));
    }
    // No integral there, or none that settles.
    for (e, from, to) in [
        ("1/x", "0", "1"),
        ("1/x", "-1", "1"),
        ("1/x**2", "-1", "1"),
        ("1/x", "1", "oo"),
        ("sin(x)", "0", "oo"),
        ("tan(x)", "0", "pi"),
    ] {
        unclear(e, check::integral(p(e), x(), p(from), p(to), 0));
    }
}

#[test]
fn roots() {
    for e in [
        "x**2 - 2",
        "x**2 + x + 1",
        "x**3 - 3*x + 1",
        "a*x**2 + b*x + c",
        "x*exp(x) - 1",
        "x**2 - 1.7*x + 0.3",
        "x**2 - 2.0*x + 1.0",
        "sqrt(x) - 3",
        "sin(x) - 1/2",
        "Eq(2**x, 7)",
        "Eq(x + 2, a)",
        "x**8 - 1",
    ] {
        agrees(e, check::solutions(p(e), x(), &solve(p(e), x()).unwrap()));
    }
    for (e, root) in [
        ("x**2 - 2", "2"),
        ("sqrt(x) + 3", "9"),
        ("x**2 - 2", "1.4142"),
        ("a*x - b", "a/b"),
        ("Eq(x**2, 4)", "-2.001"),
        ("(x - 1)**2", "1.01"),
    ] {
        contradicted(e, check::solutions(p(e), x(), &[p(root)]));
    }
    agrees(
        "rounded",
        check::solutions(p("x**2 - 2"), x(), &[p("1.4142135623731")]),
    );
    unclear("none", check::solutions(p("x**2 - 2"), x(), &[]));
    unclear(
        "a hole",
        check::solutions(p("(x**2 - 1)/(x - 1)"), x(), &[1.into()]),
    );
    unclear(
        "for some a",
        check::solutions(p("sqrt(x) - a"), x(), &[p("a**2")]),
    );
    let verdict = check::solutions(p("x**2 - 2"), x(), &[2.into()]).unwrap();
    assert_eq!(
        verdict.to_string(),
        "contradicted at x = 2: 2 expected, 0 found"
    );
}

#[test]
fn limits() {
    let both = Side::Both;
    for (e, to, side, answer) in [
        ("sin(x)/x", "0", both, "1"),
        ("(1 + 1/x)**x", "oo", both, "E"),
        ("(1 + a/x)**x", "oo", both, "exp(a)"),
        ("x*exp(-x)", "oo", both, "0"),
        ("exp(x)/x**5", "oo", both, "oo"),
        ("log(x)", "0", Side::Right, "-oo"),
        ("Abs(x)/x", "0", Side::Left, "-1"),
        ("(x - sin(x))/x**3", "0", both, "1/6"),
        ("1/x", "0", both, "zoo"),
        ("(x**2 - a**2)/(x - a)", "a", both, "2*a"),
        ("atan(x)", "-oo", both, "-pi/2"),
        ("a*x", "-oo", both, "-oo*sign(a)"),
    ] {
        agrees(e, check::limit(p(e), x(), p(to), side, p(answer)));
    }
    for (e, to, side, answer) in [
        ("sin(x)/x", "0", both, "0"),
        ("Abs(x)/x", "0", both, "1"),
        ("1/x", "0", both, "oo"),
        ("1/x", "0", Side::Right, "7"),
        ("x/(x + 1)", "oo", both, "oo"),
        ("exp(1/x)", "0", Side::Left, "1"),
    ] {
        contradicted(e, check::limit(p(e), x(), p(to), side, p(answer)));
    }
    // It goes to 0, but so slowly that nobody can see it.
    for answer in ["0", "1"] {
        unclear(
            "slow",
            check::limit(p("1/log(x)"), x(), p("oo"), both, p(answer)),
        );
    }
    unclear("never", check::limit(p("sin(x)"), x(), p("oo"), both, 0));
}

#[test]
fn sums() {
    for (e, from, to, answer) in [
        ("x", "1", "100", "5050"),
        ("x", "1", "n", "n*(n + 1)/2"),
        ("2**x", "0", "n - 1", "2**n - 1"),
        ("1/2**x", "0", "oo", "2"),
        ("1/x**2", "1", "oo", "pi**2/6"),
        ("1/(x*(x + 1))", "1", "oo", "1"),
        ("(-1)**(x + 1)/x", "1", "oo", "log(2)"),
        ("1/factorial(x)", "0", "oo", "E"),
        ("x", "3", "2", "0"),
        ("binomial(5, x)", "1", "4", "30"),
        ("1/x**2", "1", "n", "harmonic(n, 2)"),
        // (whose sum is 0)
        ("(5 - 2*x)/3**x", "2", "oo", "0"),
    ] {
        agrees(e, check::sum(p(e), x(), p(from), p(to), p(answer)));
    }
    contradicted("x", check::sum(p("x"), x(), 1, p("n"), p("n**2/2")));
    contradicted(
        "1/x**2",
        check::sum(p("1/x**2"), x(), 1, p("oo"), p("pi**2/8")),
    );
    unclear("1/x", check::sum(p("1/x"), x(), 1, p("oo"), 3));
    unclear("2**x", check::sum(p("2**x"), x(), 1, p("oo"), -1));
}

/// Nothing here may panic, hang or fill the memory.
#[test]
fn nonsense() {
    set_time_limit(Some(std::time::Duration::from_secs(20)));
    let all = [
        "x",
        "nan",
        "zoo",
        "oo",
        "True",
        "x > 1",
        "Matrix([[1, x]])",
        "(1, 2)",
        "exp(exp(exp(x)))",
        "x**x**x**x",
        "9**9**9*x",
        "factorial(x*10**6)",
        "sin(10**400*x)",
        "Integral(f(x), x)",
        "log(0)",
        "1.0e400*x",
        "polylog(3, x**9)",
        "zeta(x)",
        "0**x",
        "{1, x}",
    ]; // fmt: skip
    for a in all {
        for b in all {
            let (Ok(a), Ok(b)) = (parse(a), parse(b)) else {
                continue;
            };
            let answers = [
                same(&a, &b),
                check::antiderivative(&a, x(), &b),
                check::derivative(&a, &b, &b),
                check::solutions(&a, x(), std::slice::from_ref(&b)),
                check::limit(&a, x(), &b, Side::Both, &a),
                check::integral(&a, x(), 0, &b, &a),
                check::sum(&a, x(), 1, &b, &a),
            ];
            for got in answers {
                let fine = matches!(got, Ok(_) | Err(Error::TimeLimit));
                assert!(fine, "{a:?} {b:?}: {got:?}");
            }
        }
    }
    set_time_limit(None);
}
