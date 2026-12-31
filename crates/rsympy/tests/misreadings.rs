//! What goes wrong today in the homework application, by section 2 of its
//! audit: a line here for each line there. SymPy's own reading stays what the
//! functions do by default; the options of `Parser` read it as the course
//! does, or refuse it by name.

use rsympy::functions::{e, pi};
use rsympy::sets::singularities;
use rsympy::units::{amount, unit};
use rsympy::*;

/// SymPy's reading, or the name of its error.
fn sympy(text: &str) -> String {
    match parse_latex(text) {
        Ok(e) => e.to_string(),
        Err(e) => e.to_string(),
    }
}

/// A student's answer with these variables.
fn answer(text: &str, variables: &[&str]) -> String {
    let reader = Parser::new().degrees().exact_decimals();
    match reader
        .only(variables.iter().copied())
        .name("e", e())
        .parse_latex(text)
    {
        Ok(e) => e.to_string(),
        Err(e) => e.to_string(),
    }
}

/// The same for what is typed without LaTeX.
fn typed(text: &str) -> String {
    let reader = Parser::new().implicit_multiplication().degrees();
    match reader.exact_decimals().only(["x"]).parse(text) {
        Ok(e) => e.to_string(),
        Err(e) => e.to_string(),
    }
}

#[test]
fn quantities() -> Result<()> {
    let reader = Parser::new()
        .implicit_multiplication()
        .name("km", unit("kilometer")?)
        .name("h", unit("hour")?)
        .name("m", unit("meter")?)
        .name("s", unit("second")?)
        .only([]);
    assert_eq!(reader.parse("12 m/s")?.to_string(), "12*meter/second");
    let speed = amount(reader.parse("90 km/h")?, reader.parse("m/s")?)?;
    assert_eq!(speed, Some(25.into()));
    // (another dimension)
    assert_eq!(amount(reader.parse("90 km")?, reader.parse("m/s")?)?, None);
    // (a unit is no variable of a formula that has none)
    assert_eq!(typed("12 m/s"), "not allowed here: m");
    Ok(())
}

#[test]
fn units_in_latex() -> Result<()> {
    let per_second = unit("meter")? / unit("second")?;
    let reader = Parser::new()
        .name(r"\mathrm{m/s}", per_second.clone())
        .name(r"\mathrm{m/s^2}", per_second / unit("second")?)
        .only([])
        .exact_decimals();
    let speed = reader.parse_latex(r"12\,\mathrm{m/s}")?;
    assert_eq!(speed.to_string(), "12*meter/second");
    let g = reader.parse_latex(r"9.8\,\mathrm{m/s^2}")?;
    assert_eq!(g.to_string(), "49*meter/(5*second**2)");
    assert_eq!(sympy(r"\mathrm{m/s}"), "mathrm*(m/s)");
    assert_eq!(
        answer(r"\mathrm{m/s}", &["m", "s"]),
        r"not allowed here: \mathrm"
    );
    Ok(())
}

#[test]
fn scientific_notation() {
    for text in [r"3.2\times10^{4}", r"3.2\times 10^4", r"3.2 \cdot 10^{4}"] {
        assert_eq!(answer(text, &[]), "32000", "{text}");
    }
    assert_eq!(answer(r"1.5 \cdot 10^{3}", &[]), "1500");
    assert_eq!(typed("3.2*10^4"), "32000");
    assert_eq!(typed("3.2e4"), "32000");
    assert_eq!(
        typed("3.2×10^4"),
        "not allowed here: ×; write * for a product"
    );
}

#[test]
fn percent_and_thousands() {
    assert_eq!(
        answer(r"45\%", &[]),
        r"cannot read this: \% cannot stand here (character 3)"
    );
    assert_eq!(answer("1,200", &[]), "1200");
    assert!(typed("1,200").starts_with("cannot read this"));
}

#[test]
fn numbers_in_latex() {
    assert_eq!(answer(r"\frac{3}{4}", &[]), "3/4");
    assert_eq!(answer(r"\sqrt{2}", &[]), "sqrt(2)");
    // SymPy's pi is a variable here
    assert_eq!(parse_latex(r"2\pi").unwrap().free_symbols().len(), 1);
    let number = Parser::new().only([]).parse_latex(r"2\pi");
    assert_eq!(number, Ok(2 * pi()));
}

#[test]
fn changes() {
    assert_eq!(sympy(r"\Delta x"), "Delta*x");
    assert_eq!(answer(r"\Delta x", &["x"]), r"not allowed here: \Delta");
    assert_eq!(answer(r"\Delta x", &[r"\Delta x"]), r"\Delta x");
    // (one name, so nothing cancels)
    let slope = Parser::new()
        .name(r"\Delta x", symbol("Delta_x"))
        .name(r"\Delta y", symbol("Delta_y"));
    let read = slope.parse_latex(r"\frac{\Delta y}{\Delta x}").unwrap();
    assert_eq!(read.to_string(), "Delta_y/Delta_x");
    assert_eq!(
        slope.parse_latex(r"x + \Delta x^2").unwrap().to_string(),
        "Delta_x**2 + x"
    );
}

#[test]
fn derivative() {
    assert_eq!(sympy(r"\frac{dy}{dx}"), "Derivative(y, x)");
    let refused = answer(r"\frac{dy}{dx}", &["x", "y"]);
    assert_eq!(refused, "not allowed here: Derivative");
    let named = Parser::new().name(r"\frac{dy}{dx}", symbol("slope"));
    let read = named.parse_latex(r"2\frac{dy}{dx} + x").unwrap();
    assert_eq!(read.to_string(), "2*slope + x");
}

#[test]
fn segments() {
    assert_eq!(sympy(r"\overline{AB}"), "conjugate(A*B)");
    let refused = answer(r"\overline{AB}", &["A", "B"]);
    assert_eq!(refused, "not allowed here: conjugate");
    let named = [r"\overline{AB}", r"\overline{BC}"];
    assert_eq!(
        answer(r"2\overline{AB} + \overline{BC}", &named),
        r"2*\overline{AB} + \overline{BC}"
    );

    assert_eq!(sympy("AB"), "A*B");
    assert_eq!(answer("AB", &["AC"]), "not allowed here: B");
    assert_eq!(
        answer(r"\frac{AB}{2} + 3 AC^2", &["AB", "AC"]),
        "AB/2 + 3*AC**2"
    );
    // (a longer word is another one)
    assert_eq!(answer("CAB", &["AB", "C"]), "not allowed here: B");
}

#[test]
fn vectors() {
    assert_eq!(sympy(r"\vec{v}"), "v*vec");
    for (text, command) in [
        (r"\vec{v}", r"\vec"),
        (r"\hat{i}", r"\hat"),
        (r"\mathbf{v}", r"\mathbf"),
        (r"\overrightarrow{AB}", r"\overrightarrow"),
    ] {
        let refused = answer(text, &["v", "i", "A", "B"]);
        assert_eq!(refused, format!("not allowed here: {command}"));
        assert_eq!(answer(&format!("3{text}"), &[text]), format!("3*{text}"));
    }
    assert_eq!(answer(r"3\vec v", &[r"\vec{v}"]), r"3*\vec{v}");
}

#[test]
fn degrees_and_signs_of_geometry() {
    assert_eq!(sympy(r"30^{\circ}"), "30**circ");
    for text in [r"30^{\circ}", r"30^\circ", r"30\degree", "30°"] {
        assert_eq!(answer(text, &[]), "pi/6", "{text}");
    }
    assert_eq!(answer(r"\sin 30^\circ + \cos(60^{\circ})", &[]), "1");
    assert_eq!(answer(r"\frac{90^\circ}{30^\circ}", &[]), "3");
    assert_eq!(answer(r"(x + 10)^{\circ}", &["x"]), "pi*(x + 10)/180");
    assert_eq!(answer(r"x_1^\circ", &["x_1"]), "pi*x_1/180");
    assert_eq!(typed("90°/30°"), "3");
    assert_eq!(typed("sin(30°)"), "1/2");
    assert_eq!(typed("(x + 10)°"), "pi*(x + 10)/180");
    // without the option it is refused
    let refused = Parser::new().only([]).parse_latex(r"30^{\circ}");
    assert_eq!(refused, Err(Error::NotAllowed(r"\circ".into())));
    for command in [r"\angle", r"\triangle", r"\cong", r"\parallel"] {
        let refused = answer(&format!("{command} ABC"), &["A", "B", "C"]);
        assert_eq!(refused, format!("not allowed here: {command}"));
    }
    let angle = answer(r"2\angle ABC", &[r"\angle ABC"]);
    assert_eq!(angle, r"2*\angle ABC");
}

#[test]
fn matrices_limits_and_intervals() {
    for text in [
        r"\begin{pmatrix}1&2\\3&4\end{pmatrix}",
        r"\lim_{x\to0} \frac{\sin x}{x}",
        r"x\in[0,1]",
    ] {
        let reader = Parser::new().only(["x"]);
        let refused = reader.parse_latex(text);
        assert!(matches!(refused, Err(ref e) if e.is_unreadable()), "{text}");
    }
}

#[test]
fn compound_subscripts() {
    assert_eq!(sympy("a_{n-1}"), "a_{n - 1}");
    assert_eq!(sympy("v_{0x}"), "v_{0*x}");
    assert_eq!(answer("a_{n-1} + 3", &["a_{n-1}"]), "a_{n-1} + 3");
    assert_eq!(
        answer(r"\frac{v_{0x}}{2} + v_0", &["v_{0x}", "v_0"]),
        "v_0 + v_{0x}/2"
    );
    assert_eq!(
        answer("a_{n-2}", &["a_{n-1}"]),
        "not allowed here: a_{n - 2}"
    );
    // the same names with and without braces, in LaTeX and in a text
    assert_eq!(answer("x_{1} + 1", &["x_1"]), "x_1 + 1");
    let text = Parser::new().only(["x_1"]).parse("x_1 + 1").unwrap();
    assert_eq!(text.to_string(), "x_1 + 1");
}

#[test]
fn powers_of_e_and_logarithms() -> Result<()> {
    // SymPy's e is a variable
    let read = parse_latex(r"400e^{\ln(0.75)t}")?;
    assert!(read.has(&symbol("e")));
    let reader = Parser::new().exact_decimals().name("e", e()).only(["t"]);
    let read = reader.parse_latex(r"400e^{\ln(0.75)t}")?;
    let key = reader.parse_latex("400(0.75)^t")?;
    // (`simplify` doesn't see that they are the same, in SymPy neither)
    assert!(!equivalent(&read, &key)?);
    let power = call_method(read, "rewrite", ["Pow".into()])?.into_expr()?;
    assert_eq!(power, key);

    // the power stays on the root
    let read = Parser::new().only(["x"]).parse_latex(r"\ln\sqrt{x}^{2}")?;
    assert!(equivalent(read, functions::ln(symbol("x"))?)?);
    Ok(())
}

#[test]
fn domains() -> Result<()> {
    // 2 ln x and ln x^2 are the same only for x > 0
    let two = |reader: &Parser| -> Result<bool> {
        let (a, b) = (
            reader.parse_latex(r"2\ln x")?,
            reader.parse_latex(r"\ln x^{2}")?,
        );
        equivalent(a, b)
    };
    let positive = symbol_with("x", &[(Fact::Positive, true)])?;
    assert!(!two(&Parser::new())?);
    assert!(two(&Parser::new().name("x", positive.clone()))?);

    // sqrt(x^2) is x only for x >= 0
    let root = |reader: &Parser| reader.parse_latex(r"\sqrt{x^2}");
    assert!(!equivalent(root(&Parser::new())?, symbol("x"))?);
    let reader = Parser::new().name("x", positive.clone());
    assert!(equivalent(root(&reader)?, positive)?);

    // a hole doesn't matter to `equivalent`, and `singularities` finds it
    let (a, b) = (parse("(x**2 - 1)/(x - 1)")?, parse("x + 1")?);
    assert!(equivalent(&a, &b)?);
    let x = symbol("x");
    assert_ne!(singularities(a, &x)?, singularities(b, &x)?);
    Ok(())
}

#[test]
fn signs() -> Result<()> {
    let reader = Parser::new().exact_decimals().only([]);
    assert!(!equivalent(reader.parse("-0.5")?, reader.parse("0.5")?)?);
    Ok(())
}

/// What fields for typing formulas write. SymPy's strict reader refuses each
/// text that begins with `\left(`, and both ways of it refuse `\left|`.
#[test]
fn left_and_right() {
    assert!(Parser::new().parse_latex(r"\left|x\right|").is_err());
    for (text, read) in [
        (r"\left(x+1\right)^2", "(x + 1)**2"),
        (r" \left(12x\right) - \left(3x\right)", "-3*x + 12*x"),
        (r"\left[x + 1\right]", "x + 1"),
        (r"3 - \left(x\right)", "3 - x"),
        (r"\left|x - 2\right|", "Abs(x - 2)"),
        (r"2\left| x \right|^2", "2*Abs(x)**2"),
        (r"\left|x-\left|y\right|\right|", "Abs(x - Abs(y))"),
        (r"\left|x\right|\left|y\right|", "Abs(x)*Abs(y)"),
        (r"\lvert x\rvert + |y|", "Abs(x) + Abs(y)"),
        (r"\sqrt{\left|x\right|}", "sqrt(Abs(x))"),
    ] {
        assert_eq!(answer(text, &["x", "y"]), read, "{text}");
    }
    // what is wrong stays so, at its place in the text
    let at = |text: &str| match Parser::new().only(["x"]).parse_latex(text) {
        Err(Error::Unreadable { at, .. }) => at,
        other => panic!("{text}: {other:?}"),
    };
    assert_eq!(at(r"\left(x + 1"), at("     (x + 1"));
    assert_eq!(
        at(r"\left(x\right) + + + / 2"),
        at(r"     (x      ) + + + / 2")
    );
    assert!(answer(r"x \leftarrow 3", &["x"]).starts_with("not allowed"));
    for text in [
        r"\left|x",
        r"x\right|",
        r"\left",
        r"\left(x\right|",
        r"\left.x\right|_{0}",
    ] {
        assert!(
            Parser::new().only(["x"]).parse_latex(text).is_err(),
            "{text}"
        );
    }
}

/// What SymPy's reader takes apart otherwise than a person, found with
/// `oracle/typed_answers.py`: `Parser::only` reads it as it is meant.
#[test]
fn factors_and_digits() {
    let xy = &["x", "y", "x_1", "d"];
    for (text, meant, by_sympy) in [
        ("x(x + 1)", "x*(x + 1)", "x(x + 1)"),
        (r"3x\left(x - 2\right)", "3*x*(x - 2)", "3*x(x - 2)"),
        (r"4x\sqrt{2}", "4*sqrt(2)*x", "4*sqrt(2)"),
        (r"11x\sin 7", "11*x*sin(7)", "11*sin(7)"),
        ("x^23", "3*x**2", "x**23"),
        (r"\sin^2 5 - x", "-x + sin(5)**2", "sin(-x)**25"),
        (r"y\log_2 12", "y*(log(3)/log(2) + 2)", "?"),
        ("[x + 1](x - 1)", "(x - 1)*(x + 1)", "(x - 1)*(x + 1)"),
        (r"\sin[x]y", "y*sin(x)", "sin(x*y)"),
        (r"\sin x \cdot \cos x", "sin(x)*cos(x)", "sin(x*cos(x))"),
        ("x_1(x + 1)", "x_1*(x + 1)", "x_{1}(x + 1)"),
        ("3dx", "3*d*x", "3*dx"),
    ] {
        let read = Parser::new().only(xy.iter().copied()).parse_latex(text);
        assert_eq!(doit(read.unwrap()).unwrap().to_string(), meant, "{text}");
        if by_sympy != "?" {
            assert_eq!(sympy(text), by_sympy, "{text}");
        }
    }
    // SymPy does not read these at all
    assert_eq!(
        answer(r"\sqrt5x + \frac1x + .5", &["x"]),
        "sqrt(5)*x + 1/2 + 1/x"
    );
    assert_eq!(
        answer(r"\operatorname{sin}x + \exponentialE^x", &["x"]),
        "exp(x) + sin(x)"
    );
    assert_eq!(answer(r"x \ne 3", &["x"]), "Ne(x, 3)");
    // `exp(log(x, 3))` is x for SymPy
    assert_eq!(answer(r"e^{\log_3 x}", &["x"]), "x**(1/log(3))");
    // without a variable x it stays a sign
    assert_eq!(answer("3 x 10^4", &["t"]), "3*10**4");
}

#[test]
fn refuses_two_meanings() {
    let unclear = |text: &str| answer(text, &["x"]);
    for text in [
        r"\sin x \cdot 2",
        r"\ln x(x + 1)",
        r"\cos 2\sqrt{x}",
        r"\ln 2/3",
    ] {
        assert!(unclear(text).contains("it is not clear where"), "{text}");
    }
    for text in [r"3\frac{1}{2}", "1/2x", r"1/(x + 1)(x - 1)"] {
        assert!(unclear(text).contains(" can be "), "{text}");
    }
    for text in ["3 1/2", "2e+1x", "sin x*2", "ln x(x + 1)", "ln 2/3"] {
        let read = Parser::new().implicit_multiplication().name("e", e());
        assert!(read.only(["x"]).parse(text).is_err(), "{text}");
    }
    assert_eq!(unclear(r"\sin 2(x + 1)"), "sin(2*(x + 1))");
    assert_eq!(unclear(r"4\frac{8}{3}"), "4*(8/3)");
    assert_eq!(unclear("1/2 + x"), "x + 1/2");
}

#[test]
fn functions_in_text() {
    for (text, meant) in [
        ("2 sin x cos x", "2*sin(x)*cos(x)"),
        ("sin^2 x + cos^2 3x", "sin(x)**2 + cos(3*x)**2"),
        ("sin^2(cos^3(x))", "sin(cos(x)**3)**2"),
        ("sin^-1(x)", "asin(x)"),
        ("tan^(-1) x", "atan(x)"),
        ("sin x^2", "sin(x**2)"),
        ("sin 2(x + 1)", "sin(2*x + 2)"),
        ("ln x + 2*3", "log(x) + 6"),
        ("(sin x)*2", "2*sin(x)"),
    ] {
        assert_eq!(typed(text), meant, "{text}");
    }
}
