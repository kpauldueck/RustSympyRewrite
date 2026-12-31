//! Marks worked homework line by line: the first line that doesn't follow
//! gets a hint. Then a curve as SVG.
//!
//! ```sh
//! cargo run --release -p rsympy --example steps
//! ```

use std::time::Duration;

use rsympy::sets::reals;
use rsympy::{
    Expr, Parser, Result, count_ops, equivalent, latex, parse, run, sample, set_time_limit,
    simplify, solveset, symbol,
};

/// What a line of the work says.
enum Line {
    Term(Expr),
    Equation(Expr, Expr),
}

fn read(line: &str) -> Result<Line> {
    // (as written: `x + x` is not yet `2x`)
    let reader = Parser::new()
        .implicit_multiplication()
        .exact_decimals()
        .as_written()
        .only(["x"]);
    if line.contains('=') {
        let (left, right) = reader.parse_equation(line)?;
        return Ok(Line::Equation(left, right));
    }
    Ok(Line::Term(reader.parse(line)?))
}

/// The hint for a line that doesn't follow from the one before.
fn compare(before: &Line, now: &Line) -> Result<Option<String>> {
    match (before, now) {
        (Line::Term(a), Line::Term(b)) => {
            if equivalent(a, b)? {
                return Ok(None);
            }
            if equivalent(a, difference(&0.into(), b)?)? {
                return Ok(Some("all signs are the wrong way round".into()));
            }
            let more = latex(simplify(difference(b, a)?)?)?;
            Ok(Some(format!("it is ${more}$ more than the line before")))
        }
        (Line::Equation(a, b), Line::Equation(c, d)) => {
            let solutions = |a, b| solveset(difference(a, b)?, symbol("x"), reals());
            let right = solutions(a, b)?;
            if solutions(c, d)? == right {
                return Ok(None);
            }
            let minus = difference(&0.into(), d)?;
            if solutions(c, &minus)? == right {
                return Ok(Some("check the sign of the right side".into()));
            }
            Ok(Some("it has other solutions than the line before".into()))
        }
        _ => Ok(Some("an equation must stay one, and a term too".into())),
    }
}

/// `a - b`. Texts of strangers can make operators fail, which `run` catches.
fn difference(a: &Expr, b: &Expr) -> Result<Expr> {
    let (a, b) = (a.clone(), b.clone());
    run(move || Ok(a - b))
}

/// Whether the last line is an answer.
fn finished(line: &Line) -> Result<bool> {
    match line {
        Line::Equation(left, right) => Ok(*left == symbol("x") && right.free_symbols().is_empty()),
        Line::Term(e) => Ok(count_ops(e)? <= count_ops(simplify(e)?)?),
    }
}

fn mark(problem: &str, work: &str) -> Result<String> {
    let mut before = read(problem)?;
    for (n, text) in work.lines().enumerate() {
        let line = match read(text) {
            Ok(line) => line,
            Err(e) if e.is_unreadable() => return Ok(format!("line {}: {e}", n + 1)),
            Err(e) => return Err(e),
        };
        if let Some(hint) = compare(&before, &line)? {
            return Ok(format!("line {}: {hint}", n + 1));
        }
        before = line;
    }
    Ok(if finished(&before)? {
        "right"
    } else {
        "right so far, but not finished"
    }
    .into())
}

/// The curve of `e` from `from` to `to`, with gaps where it has no value.
fn svg(e: &Expr, from: f64, to: f64, low: f64, high: f64) -> Result<String> {
    let places: Vec<f64> = (0..=300)
        .map(|i| from + (to - from) * f64::from(i) / 300.0)
        .collect();
    let mut path = String::new();
    let mut pen = 'M';
    for (i, y) in sample(e, symbol("x"), &places)?.into_iter().enumerate() {
        match y.filter(|y| (low..=high).contains(y)) {
            Some(y) => {
                path += &format!("{pen}{i} {:.1}", 200.0 * (high - y) / (high - low));
                pen = 'L';
            }
            None => pen = 'M',
        }
    }
    Ok(format!(
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 300 200"><path d="{path}" fill="none" stroke="black"/></svg>"#
    ))
}

fn main() -> Result<()> {
    set_time_limit(Some(Duration::from_secs(5)));
    let linear = "2x + 3 = 7 - 3(x - 7)";
    let square = "(x + 1)^2 - (x - 1)^2";
    let mut all = Vec::new();
    for (problem, work) in [
        (linear, "2x + 3 = 28 - 3x\n5x = 25\nx = 5"),
        (linear, "2x + 3 = 7 - 3x - 21"),
        (linear, "5x = -25"),
        (linear, "2x + 3 = 28 - 3x\n5x = 25"),
        (linear, "0 = 0"),
        (linear, "5x = = 25"),
        (square, "x^2 + 2x + 1 - (x^2 - 2x + 1)\n4x"),
        (square, "x^2 + 2x + 1 - x^2 - 2x + 1\n2"),
        (square, "x^2 + 2x + 1 - (x^2 - 2x + 1)"),
        (square, "x^2 + 2x + 1 - (x^2 - 2x + 1\n4x"),
        (square, "-4x"),
    ] {
        let mark = mark(problem, work)?;
        println!("{problem:22} {:32} {mark}", work.replace('\n', "; "));
        all.push(mark);
    }
    assert_eq!(
        all,
        [
            "right",
            "line 1: it has other solutions than the line before",
            "line 1: check the sign of the right side",
            "right so far, but not finished",
            "line 1: it has other solutions than the line before",
            "line 1: cannot read this: there is a second = in this equation (character 6)",
            "right",
            "line 1: it is $2 - 4 x$ more than the line before",
            "right so far, but not finished",
            "line 1: cannot read this: the bracket ( is not closed (character 16)",
            "line 1: all signs are the wrong way round",
        ]
    );
    let curve = svg(&parse("1/x + x**2")?, -2.0, 3.0, -5.0, 10.0)?;
    println!("{} bytes of SVG", curve.len());
    assert!(curve.matches('M').count() == 2);
    Ok(())
}
