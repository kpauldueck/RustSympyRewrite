//! The API as an application uses it: whatever comes in, an answer or an
//! error comes back in time, and the same call gives the same answer.

use std::time::{Duration, Instant};

use rsympy::{
    Error, ErrorKind, Fact, LatexBackend, Matrix, Parser, Value, call, equivalent, evaluate,
    integrate, latex, nroots, parse, parse_latex, pretty, real_roots, run, run_within,
    set_time_limit, solve, solve_system, srepr, symbol, symbol_with, symbols, text, time_limit,
    to_f64, units,
};

const LIMIT: Duration = Duration::from_millis(500);

/// Each of these takes from many seconds to for ever.
const HOSTILE: &[&str] = &[
    "9**9**9",
    "9**9**9**9",
    "10**(10**10)",
    "factorial(10**9)",
    "binomial(10**8, 5*10**7)",
    "expand((a + b + c + d + e)**200)",
    "zeta(10**7)",
    "bernoulli(10**5)",
    "factorint(2**401 - 1)",
    "factor(x**5040 - y**5040)",
    "groebner([x**9*y + z**8 - 1, y**9*z + x**7 - 2, z**9*x + y**8 - 3], x, y, z)",
    "Sum(1/n**2, (n, 1, 10**9)).doit()",
    "expand((x + y + 1)**5000)",
];

#[test]
fn hostile_texts_end_in_time() {
    set_time_limit(Some(LIMIT));
    for text in HOSTILE {
        let start = Instant::now();
        let got = parse(text);
        let took = start.elapsed();
        assert_eq!(got, Err(Error::TimeLimit), "{text}");
        assert!(took < LIMIT * 3, "{text} took {took:?}");
        // The thread works on, whatever became of the other one.
        assert_eq!(parse("1 + 1"), Ok(2.into()), "after {text}");
    }
    set_time_limit(None);
    assert_eq!(time_limit(), None);
}

#[test]
fn a_limit_within_a_limit_can_only_be_shorter() {
    let start = Instant::now();
    let got = run_within(LIMIT, || {
        let inner = run_within(Duration::from_millis(100), || parse("9**9**9"));
        assert_eq!(inner, Err(Error::TimeLimit));
        assert_eq!(parse("2*3"), Ok(6.into()));
        run_within(Duration::from_secs(3600), || parse("9**9**9"))
    });
    assert_eq!(got, Err(Error::TimeLimit));
    assert!(start.elapsed() < LIMIT * 3);
}

#[test]
fn deep_expressions_do_not_overflow_a_small_stack() {
    let small = std::thread::Builder::new().stack_size(256 << 10);
    let work = || {
        set_time_limit(Some(Duration::from_secs(20)));
        for (open, close) in [
            ("(", ")"),
            ("sin(", ")"),
            ("-", ""),
            ("x**(", ")"),
            ("[", "]"),
        ] {
            for n in [50, 5000] {
                let deep = format!("{}x{}", open.repeat(n), close.repeat(n));
                if let Ok(e) = parse(&deep) {
                    assert!(text(&e).is_ok() && latex(&e).is_ok());
                }
            }
        }
        assert!(parse(&vec!["x"; 5000].join("+")).is_ok());
    };
    small
        .spawn(work)
        .expect("a thread")
        .join()
        .expect("no panic");
}

#[test]
fn nonsense_is_an_error() {
    let texts = [
        "",
        " ",
        "(x + ",
        "x +* 2",
        "1/",
        ")",
        "sin(1, 2, 3)",
        "2 x",
        "'",
        "\"\"\"",
        "x..y",
        "$",
        "\\frac",
        "\0",
        "é(",
        "lambda",
        "x = 2",
        "import os",
        "[",
        "{",
        "1, 2",
        "sin",
        "x.nothing",
        "None",
        "π π",
        "0x",
        "1e",
        "f(",
        "Matrix([[1, 2], [3]])",
        "Symbol()",
        "S.nothing",
        "()()",
    ];
    for text in texts {
        let got = parse(text);
        assert!(
            matches!(
                got,
                Err(Error::Unreadable { .. } | Error::OtherKind(_) | Error::NotPorted(_))
            ),
            "{text:?} gave {got:?}"
        );
    }
    for latex in [
        "",
        r"\frac{",
        r"\frac{1}",
        "x +",
        r"\begin{matrix}",
        "$$",
        "}",
        r"\int",
    ] {
        for backend in [LatexBackend::Antlr, LatexBackend::Lark] {
            let got = Parser::new().latex_backend(backend).parse_latex(latex);
            assert!(!matches!(got, Err(Error::Bug(_))), "{latex:?} gave {got:?}");
        }
    }
}

#[test]
fn errors_say_what_is_wrong() {
    let singular = Matrix::new([[1, 2], [2, 4]]).and_then(|m| m.inverse());
    let Err(Error::Raised { kind, message }) = &singular else {
        panic!("{singular:?}");
    };
    assert_eq!(*kind, ErrorKind::NonInvertibleMatrixError);
    assert_eq!(message, "Matrix det == 0; not invertible.");
    let e = singular.unwrap_err();
    assert_eq!(e.python_name(), Some("NonInvertibleMatrixError"));
    assert_eq!(
        e.to_string(),
        "NonInvertibleMatrixError: Matrix det == 0; not invertible."
    );

    let none = solve(parse("x + exp(x) + sin(x)").unwrap(), symbol("x")).unwrap_err();
    assert_eq!(none.python_name(), Some("NotImplementedError"));
    assert!(call("nothing_of_this_name", []).is_err());
    assert!(units::unit("nothing").is_err());
    assert!(Matrix::new([vec![1], vec![1, 2]]).is_err());
    // A mistake in the caller's closure is no reason to end the program.
    let panics = run(|| -> rsympy::Result<()> { panic!("mine") });
    assert_eq!(panics, Err(Error::Bug("mine".into())));
    assert_eq!(parse("1 + 1"), Ok(2.into()));
}

#[test]
fn texts_reach_no_files() {
    let path = std::env::temp_dir().join(format!("rsympy-api-{}", std::process::id()));
    let path = path.to_str().expect("a name in Unicode").replace('\\', "/");
    for text in [
        "open('/etc/passwd').read()".to_string(),
        format!("open('{path}', 'w').write('x')"),
        format!("codegen(('f', x), 'C', '{path}', to_files=True)"),
        "__import__('os').system('true')".to_string(),
        format!("__import__('os').mkdir('{path}')"),
        "__import__('os').listdir('/')".to_string(),
        "list(__import__('os').walk('/etc'))".to_string(),
        "__import__('tempfile').NamedTemporaryFile(delete=False).name".to_string(),
        "__import__('tempfile').mkdtemp()".to_string(),
        "__import__('pathlib').Path('/etc/passwd').read_text()".to_string(),
        format!("vars(__import__('builtins'))['open']('{path}', 'w')"),
        format!("__import__('builtins').open('{path}', 'w')"),
    ] {
        let got = evaluate(&text);
        assert!(got.is_err(), "{text} gave {got:?}");
    }
    let picture = format!(
        "__import__('matplotlib.pyplot', fromlist=['figure']).figure().savefig('{path}.png')"
    );
    let got = run(move || {
        rsympy::core::parsing::matplotlib::install(true);
        let got = rsympy::raw::catch(|| {
            rsympy::raw::sympify_str_with(&picture, rsympy::raw::SympifyOptions::default())
        });
        rsympy::core::parsing::matplotlib::install(false);
        rsympy::core::parsing::numpy::install(false);
        Ok(got.map(|_| ()).map_err(|e| e.to_string()))
    });
    assert_eq!(
        got,
        Ok(Err("RuntimeError: files are not allowed here".to_string()))
    );
    assert!(!std::path::Path::new(&format!("{path}.png")).exists());
    assert!(!std::path::Path::new(&path).exists());
}

#[test]
fn a_strict_parser_lets_nothing_else_through() {
    let strict = Parser::new().only(["x", "y"]);
    let loose = strict.clone().implicit_multiplication();
    for (text, answer) in [
        ("x^2 + y", "x**2 + y"),
        ("1.5e3*x", "1500.0*x"),
        ("log(x, 2)", "log(x)/log(2)"),
        ("3! + pi", "pi + 6"),
        ("x <= 2", "x <= 2"),
    ] {
        assert_eq!(strict.parse(text).unwrap().to_string(), answer);
        assert_eq!(loose.parse(text).unwrap().to_string(), answer);
    }
    assert_eq!(
        loose.parse("2xy sin x").unwrap().to_string(),
        "2*x*y*sin(x)"
    );
    for text in [
        "z",
        "x.func",
        "x.subs(x, 1)",
        "[x]",
        "x[0]",
        "'x'",
        "lambda x: x",
        "x if x else y",
        "solve",
        "S(1)",
        "Symbol('z')",
        "0x10",
        "1_0",
        "f(x)",
        "x | y",
        "x @ y",
        "x; y",
        "xz",
        "eval(x)",
        "x\\\n",
        "{x}",
        "`x`",
        "x # y",
        "1.real",
        "x:y",
    ] {
        for reader in [&strict, &loose] {
            let got = reader.parse(text);
            assert!(
                matches!(got, Err(Error::NotAllowed(_))),
                "{text:?} gave {got:?}"
            );
        }
    }
    assert_eq!(
        strict.parse_latex(r"\frac{x}{y}").unwrap().to_string(),
        "x/y"
    );
    assert!(matches!(
        strict.parse_latex("x + z"),
        Err(Error::NotAllowed(_))
    ));
    assert!(matches!(
        strict.parse_latex("f(x)"),
        Err(Error::NotAllowed(_))
    ));
    let few = strict.functions(["sqrt"]);
    assert!(few.parse("sqrt(x)").is_ok() && few.parse("sin(x)").is_err());
}

#[test]
fn names_mean_what_they_are_given() {
    let x = symbol_with("x", &[(Fact::Positive, true)]).unwrap();
    for reader in [
        Parser::new(),
        Parser::new().implicit_multiplication(),
        Parser::new().only([]),
    ] {
        let reader = reader.name("x", &x);
        assert_eq!(reader.parse("sqrt(x**2)").unwrap(), x);
        assert_eq!(reader.parse_latex("x + 1").unwrap(), &x + 1);
    }
    assert!(symbol_with("x", &[(Fact::Positive, true), (Fact::Negative, true)]).is_err());
}

/// What earlier calls did changes no later answer.
#[test]
fn calls_do_not_depend_on_each_other() {
    let question = || {
        let e = parse("integrate(1/(x**4 + 1), x)")?;
        Ok::<_, Error>((srepr(&e)?, latex(e)?, evaluate("solve(x**3 - x - 1)")?))
    };
    let first = question().unwrap();
    let _ = evaluate("init_printing()");
    let _ = parse("expand((x + y)**30)");
    let _ = run_within(Duration::from_millis(1), || parse("9**9**9"));
    assert_eq!(question().unwrap(), first);
    let others: Vec<_> = (0..3)
        .map(|_| std::thread::spawn(move || question().unwrap()))
        .collect();
    for other in others {
        assert_eq!(other.join().unwrap(), first);
    }
}

#[test]
fn dummies_of_different_calls_differ() {
    let dummy = || call("Dummy", [Value::from("d")]).unwrap();
    let (a, b) = (dummy(), dummy());
    let c = std::thread::spawn(dummy).join().unwrap();
    assert!(a == a && a != b && a != c && b != c);
}

#[test]
fn every_kind_of_answer() {
    let [x, y] = symbols(["x", "y"]);
    let one = Value::from(parse("1").unwrap());
    assert_eq!(evaluate("1, 'a'"), Ok(Value::Tuple(vec![one, "a".into()])));
    assert_eq!(
        evaluate("{x: [None, True]}").map(|v| matches!(v, Value::Dict(_))),
        Ok(true)
    );
    let made = evaluate("Matrix([[x, 1], [0, 2]])")
        .and_then(Value::into_matrix)
        .unwrap();
    assert_eq!(
        made,
        Matrix::new([[x.clone(), 1.into()], [0.into(), 2.into()]]).unwrap()
    );
    assert_eq!(made.get(0, 0), Some(x.clone()));
    assert_eq!(made.get(2, 0), None);
    assert_eq!(made.eigenvectors().unwrap().len(), 2);
    assert_eq!(made.rref().unwrap().1, [0, 1]);
    let b = Matrix::column([&y, &x]).unwrap();
    assert_eq!(
        made.mul(&made.solve(&b).unwrap())
            .unwrap()
            .simplify()
            .unwrap(),
        b
    );
    assert!(latex(&made).unwrap().contains("matrix"));

    let found = solve_system(
        &[parse("x**2 + y**2 - 2").unwrap(), &x - &y],
        &[x.clone(), y],
    );
    assert_eq!(found.unwrap().len(), 2);
    assert_eq!(
        real_roots(parse("x**3 - x").unwrap()).unwrap(),
        [(-1).into(), 0.into(), 1.into()]
    );
    assert_eq!(nroots(parse("x**2 + 1").unwrap(), 10).unwrap().len(), 2);
    assert_eq!(to_f64(1).unwrap(), 1.0);
    assert!(pretty(parse("x/2").unwrap()).unwrap().contains('\n'));
    // SymPy gives sin(2*x + 1)**2/4 or -cos(2*x + 1)**2/4, as its hash seed has it.
    let either = integrate(parse("sin(2*x + 1)*cos(2*x + 1)").unwrap(), &x);
    assert!(either.is_ok(), "{either:?}");
    let unsolved = integrate(parse("sin(sin(x))").unwrap(), &x).unwrap();
    assert_eq!(unsolved.to_string(), "Integral(sin(sin(x)), x)");
}

/// What the homework application does with an answer.
#[test]
fn homework() {
    set_time_limit(Some(Duration::from_secs(20)));
    let lark = Parser::new().latex_backend(LatexBackend::Lark);
    let right = parse_latex(r"\frac{x^2 - 1}{x - 1}").unwrap();
    assert!(equivalent(lark.parse_latex("x + 1").unwrap(), &right).unwrap());
    let reader = Parser::new()
        .implicit_multiplication()
        .exact_decimals()
        .only(["x"]);
    assert!(equivalent(reader.parse("0.5(2x + 2)").unwrap(), &right).unwrap());
    assert!(!equivalent(reader.parse("x - 1").unwrap(), right).unwrap());
    let written = reader.as_written().parse("2x + 3x").unwrap();
    assert_eq!(text(&written).unwrap(), "2*x + 3*x");
}

#[test]
fn errors_say_whose_fault_it_is() {
    let typed = |t: &str| Parser::new().only(["x"]).parse(t).unwrap_err();
    let open = typed("2*(x + 1");
    assert!(open.is_unreadable() && !open.is_too_much());
    assert_eq!(open.position(), Some(2));
    // (`(9!)!` is about 10**1859933; its factorial fits nowhere)
    let huge = typed("factorial(10**30)");
    assert!(huge.is_too_much() && !huge.is_unreadable(), "{huge:?}");
    assert_eq!(huge.position(), None);
}

#[test]
fn compares_in_three_grades() -> rsympy::Result<()> {
    use rsympy::{Comparison, compare};
    let grade = |a: &str, b: &str| compare(parse(a)?, parse(b)?);
    for (a, b) in [
        ("tan(x + 1)**2", "sec(x + 1)**2 - 1"),
        ("sin(8 - 8*x)**2", "(1 - cos(16 - 16*x))/2"),
        ("0.1 + 0.2", "0.3"),
        ("(x**2 - 1)/(x - 1)", "x + 1"),
        ("sin(pi)", "0"),
        ("tan(7*x - 8)**2", "sec(7*x - 8)**2 - 1"),
    ] {
        assert_eq!(grade(a, b)?, Comparison::Equal, "{a}, {b}");
    }
    for (a, b) in [
        ("sqrt(x**2)", "x"),
        ("0.33", "1/3"),
        ("x", "y"),
        ("log(x)", "log(-x)"),
        ("6.6e-34*x", "7e-34*x"),
        ("exp(exp(exp(x)))", "x"),
        ("(x + y + 1)**60", "x"),
    ] {
        assert!(matches!(grade(a, b)?, Comparison::Different(_)), "{a}, {b}");
    }
    assert!(matches!(
        grade("log(x**2)", "2*log(x)")?,
        Comparison::SameValues(1..)
    ));
    // nothing is known where neither has a real value
    let nowhere = grade("sqrt(-1 - x**2)", "sqrt(-2 - x**2)")?;
    assert_eq!(nowhere, Comparison::SameValues(0));
    // whole and positive variables get such numbers
    let n = rsympy::symbol_with("n", &[(rsympy::Fact::Integer, true)])?;
    let powers = compare(rsympy::subs(parse("(-1)**n")?, rsympy::symbol("n"), &n)?, 1)?;
    assert!(matches!(powers, Comparison::Different(_)));
    // an equation is an error, as in `equivalent`
    assert!(compare(parse("x < 2")?, 2).is_err());
    Ok(())
}
