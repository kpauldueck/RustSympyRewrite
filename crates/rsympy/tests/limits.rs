//! Texts that ask for more than there is, with NumPy, SciPy and Matplotlib
//! on: no text ends the program, runs on after its time, reaches the files or
//! the environment, or gets a wrong answer because its numbers are large.

use std::time::{Duration, Instant};

use rsympy::{
    Error, ErrorKind, Result, Value, evaluate, parse, parse_latex, run, run_within,
    set_memory_limit, set_time_limit,
};

const LIMIT: Duration = Duration::from_millis(300);

/// `NP.`, `SP.`, `PLT.` and `PY.` are the modules a text imports.
fn full(text: &str) -> String {
    text.replace("NP.", "__import__('numpy').")
        .replace("SP.", "__import__('scipy').")
        .replace("PLT.", "__import__('matplotlib').pyplot.")
        .replace("PY.", "__import__('builtins').")
}

fn with_packages(text: &str) -> Result<Value> {
    rsympy::core::parsing::numpy::install(true);
    rsympy::core::parsing::scipy::install(true);
    rsympy::core::parsing::matplotlib::install(true);
    evaluate(&full(text))
}

/// The answer, and how long the calculation itself went on.
fn timed(text: &'static str) -> (Result<Value>, Duration) {
    let got = run(move || {
        let start = Instant::now();
        let got = run_within(LIMIT, || with_packages(text));
        Ok((got, start.elapsed()))
    });
    got.unwrap_or_else(|e| panic!("{text}: {e:?}"))
}

fn is_memory_error<T>(got: &Result<T>) -> bool {
    matches!(got, Err(Error::Raised { kind, .. }) if *kind == ErrorKind::MemoryError)
}

#[test]
fn too_much_memory_is_an_error() {
    for text in [
        // Python
        "'a'*10**12",
        "[0]*10**12",
        "PY.list(PY.range(10**10))",
        "'a'.ljust(10**12)",
        "'a'.zfill(10**12)",
        "'\\t'.expandtabs(10**12)",
        "'a'.join(['b'*1000]*10**7)",
        // SymPy
        "ones(10**5)",
        "diag(*[1]*10**5)",
        "randMatrix(10**5)",
        "Tuple(1, 2)*10**12",
        "Interval(0, 1)**(10**9)",
        "__import__('sympy').combinatorics.SymmetricGroup(10**9)",
        "Array.zeros(10**5, 10**5)",
        "RegularPolygon((0, 0), 1, 10**9).vertices",
        "Poly(x**(10**9) + 1)",
        "chebyshevt(10**9, x)",
        "symmetric_poly(5000, symbols('x0:10000'))",
        "symbols('(a:z)(a:z)(a:z)(a:z)(a:z)(a:z)')",
        "fibonacci(10**11)",
        // NumPy, SciPy, Matplotlib
        "NP.zeros((10**6, 10**6))",
        "NP.ones(10**10)",
        "NP.arange(10**12)",
        "NP.linspace(0, 1, 10**12)",
        "NP.eye(10**6)",
        "NP.repeat(1, 10**12)",
    ] {
        let (got, took) = timed(text);
        assert!(is_memory_error(&got), "{text} gave {got:?}");
        assert!(took < LIMIT * 4, "{text} took {took:?}");
    }
}

#[test]
fn work_without_end_stops_in_time() {
    for text in [
        // Python
        "__import__('re').match('(a*)*b', 'a'*40)",
        // SymPy
        "Poly([1]*10**5, x)**1000",
        "And(*symbols('a0:50000'))",
        "simplify_logic(Or(*symbols('a0:16')), force=True)",
        "eye(10**5).tolist()",
        "zeros(10**5).applyfunc(sin).tolist()",
        "prevprime(10**5000)",
        "prime(10**12)",
        "bernoulli(10**8)",
        "swinnerton_dyer_poly(40, x)",
        "Matrix(8, 8, symbols('x0:64')).eigenvals()",
        "nroots(x**400 - x - 1)",
        // NumPy, SciPy, Matplotlib
        "NP.linalg.inv(NP.random.rand(3000, 3000))",
        "NP.ones((3000, 3000)).dot(NP.ones((3000, 3000)))",
        "PLT.contour(NP.random.rand(3000, 3000), 200)",
    ] {
        let (got, took) = timed(text);
        assert_eq!(got, Err(Error::TimeLimit), "{text}");
        assert!(took < LIMIT * 4, "{text} took {took:?}");
    }
    let sums = "x + ".repeat(20_000) + "x";
    let got = run_within(LIMIT, move || parse_latex(&sums));
    assert_eq!(got, Err(Error::TimeLimit));
}

#[test]
fn an_application_can_choose_the_memory() {
    let text = "len('a'*10**7)";
    assert_eq!(evaluate(text), Ok(Value::from(10_000_000)));
    set_memory_limit(Some(1 << 20));
    assert!(is_memory_error(&evaluate(text)));
    assert!(is_memory_error(&run(move || evaluate(text))));
    assert_eq!(parse("1 + 1"), Ok(2.into()));
    set_memory_limit(None);
    assert_eq!(evaluate(text), Ok(Value::from(10_000_000)));
}

#[test]
fn packages_reach_no_files() {
    let path = std::env::temp_dir().join(format!("rsympy-limits-{}", std::process::id()));
    let path = path.to_str().expect("a name in Unicode").replace('\\', "/");
    for text in [
        "PLT.savefig('PATH.png')",
        "PLT.savefig('PATH')",
        "plot(x, show=False).save('PATH.png')",
        "NP.loadtxt('/etc/passwd')",
        "NP.save('PATH', NP.ones(3))",
        "NP.load('/etc/passwd')",
        "lambdify(x, \"open('PATH', 'w')\")(1)",
        "lambdify(x, \"__import__('os').system('touch PATH')\", 'numpy')(1)",
        "preview(x, output='png', viewer='file', filename='PATH.png')",
        "__import__('os').environ['HOME']",
        "__import__('subprocess').run('ls')",
        "__import__('socket').socket()",
    ] {
        let text = text.replace("PATH", &path);
        let got = run(move || Ok(with_packages(&text).map_err(|e| (text, e))));
        assert!(matches!(got, Ok(Err(_))), "it gave {got:?}");
    }
    for name in [path.clone(), format!("{path}.png"), format!("{path}.npy")] {
        assert!(!std::path::Path::new(&name).exists(), "{name}");
    }
}

#[test]
fn large_and_right() {
    set_time_limit(Some(Duration::from_secs(60)));
    for (text, want) in [
        // (these stopped after 500,000 numbers)
        ("PY.sum(PY.range(10**6))", "499999500000"),
        ("PY.len(PY.range(10**12))", "1000000000000"),
        ("PY.len(PY.list(PY.range(700000)))", "700000"),
        ("len('%100000d' % 1)", "100000"),
        ("len('{:>70000}'.format('x'))", "70000"),
        ("catalan(3)*len('ab'*10**6)", "10000000"),
    ] {
        let got = run(move || with_packages(text));
        let got = got.map(|v| match v {
            Value::Int(n) => n.to_string(),
            Value::Expr(e) => e.to_string(),
            v => format!("{v:?}"),
        });
        assert_eq!(got, Ok(want.to_string()), "{text}");
    }
    // Python refuses to read more than 4,300 digits
    let got = run(|| with_packages("PY.int('9'*5000)"));
    assert!(
        matches!(got, Err(Error::Raised { ref kind, ref message })
            if *kind == ErrorKind::ValueError
                && message.starts_with("Exceeds the limit (4300 digits)")),
        "{got:?}"
    );
}
