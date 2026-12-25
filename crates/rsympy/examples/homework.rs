//! What an application that marks homework does, from the text of a student to
//! an answer in LaTeX, and never a panic:
//!
//!     cargo run --release -p rsympy --example homework
//!
//! With arguments it marks one answer: the right one, then the student's.

use std::time::Duration;

use rsympy::{
    Error, LatexBackend, Matrix, Parser, Result, diff, eq, equivalent, factor, integrate,
    integrate_between, latex, limit, parse, set_time_limit, sets, solve, solve_system, solveset,
    symbols, to_f64, units,
};

/// What the student is told.
#[derive(Debug, PartialEq)]
enum Mark {
    Right,
    Wrong,
    /// The student has to write it otherwise.
    Unreadable(String),
    /// A teacher has to look: it took too long, or rsympy cannot do it.
    Unsure(String),
}

fn mark(right: &str, answer: &str, variables: &[&str]) -> Mark {
    match compare(right, answer, variables) {
        Ok(true) => Mark::Right,
        Ok(false) => Mark::Wrong,
        Err(e) if e.is_unreadable() => Mark::Unreadable(e.to_string()),
        Err(e) => Mark::Unsure(e.to_string()),
    }
}

fn compare(right: &str, answer: &str, variables: &[&str]) -> Result<bool> {
    // (the right answer is ours, so it can be any text of SymPy)
    let right = parse(right)?;
    let reader = Parser::new()
        .only(variables.iter().copied())
        .implicit_multiplication()
        .exact_decimals()
        .latex_backend(LatexBackend::Lark);
    let answer = if answer.contains('\\') {
        reader.parse_latex(answer)?
    } else {
        reader.parse(answer)?
    };
    equivalent(right, answer)
}

/// The steps of a solution, each as LaTeX.
fn worked_solutions() -> Result<Vec<(&'static str, String)>> {
    let [x, y] = symbols(["x", "y"]);
    let parabola = x.powi(2) - 5 * &x + 6;
    let mut steps = vec![
        ("factored", latex(factor(&parabola)?)?),
        ("derivative", latex(diff(&parabola, &x)?)?),
        ("antiderivative", latex(integrate(&parabola, &x)?)?),
        ("area", latex(integrate_between(&parabola, &x, 0, 2)?)?),
        ("limit", latex(limit(parse("sin(x)/x")?, &x, 0)?)?),
    ];
    let roots = solve(eq(&parabola, 0)?, &x)?;
    let roots = roots.iter().map(latex).collect::<Result<Vec<_>>>()?;
    steps.push(("roots", roots.join(", ")));
    let below = solveset(parse("x**2 - 5*x + 6 < 0")?, &x, sets::reals())?;
    steps.push(("where negative", latex(below)?));

    let system = [&x + &y - 3, &x - &y - 1];
    for solution in solve_system(&system, &[x.clone(), y.clone()])? {
        let values = solution
            .pairs()
            .iter()
            .map(|(name, value)| Ok(format!("{} = {}", latex(name)?, latex(value)?)));
        steps.push(("system", values.collect::<Result<Vec<_>>>()?.join(", ")));
    }
    let m = Matrix::new([[2, 1], [1, 2]])?;
    steps.push(("determinant", latex(m.det()?)?));
    steps.push(("inverse", latex(m.inverse()?)?));
    let speed = 36 * units::unit("km")? / units::unit("hour")?;
    let speed = units::convert_to(speed, &[units::unit("m")?, units::unit("s")?])?;
    steps.push(("speed", latex(speed)?));
    steps.push(("in numbers", to_f64(parse("sqrt(2)")?)?.to_string()));
    Ok(steps)
}

fn main() -> Result<()> {
    set_time_limit(Some(Duration::from_secs(5)));
    let given: Vec<String> = std::env::args().skip(1).collect();
    if let [right, answer] = &given[..] {
        println!("{:?}", mark(right, answer, &["x", "y"]));
        return Ok(());
    }
    for answer in [
        "0.5x + 1/2",
        r"\frac{x + 1}{2}",
        "x/2",
        "(x + 1",
        "(z + 1)/2",
        "__import__('os')",
        "9^9^9^9 x",
    ] {
        println!("{answer:20} {:?}", mark("(x + 1)/2", answer, &["x"]));
    }
    for (what, answer) in worked_solutions()? {
        println!("{what:16} {answer}");
    }
    // What rsympy cannot do yet is an error like any other.
    match parse("primepi(10**14)") {
        Err(Error::NotPorted(what)) => println!("not ported yet: {what}"),
        other => println!("{other:?}"),
    }
    Ok(())
}
