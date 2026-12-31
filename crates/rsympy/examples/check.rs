//! Answers problems and looks at each answer with `rsympy::check`, and with
//! `compare` at forms that are only written in another way.
//!
//! Each line of the input is a problem, its parts with tabs between them:
//!
//! ```text
//! integrate  x*exp(x)                     (or with from and to behind it)
//! diff       x**x
//! simplify   (x**2 - 1)/(x - 1)           (also factor and expand)
//! solve      x**2 - 2
//! limit      sin(x)/x    0
//! sum        1/x**2      1    oo
//! ```
//!
//! The variable is `x`. `oracle/check_problems.py SEED N` writes random ones.
//! The output has a line for each: what the check says, the time it took in
//! ms, the problem and the answer. The counts go to stderr. With the argument
//! `plant`, a mistake is put into every answer first.

use std::collections::BTreeMap;
use std::io::BufRead;
use std::time::{Duration, Instant};

use rsympy::check::{self, Verdict};
use rsympy::{
    Comparison, Error, Expr, Result, Side, compare, diff, expand, factor, integrate,
    integrate_between, limit, parse, run, set_time_limit, simplify, solve, summation, symbol,
    text as text_of,
};

fn main() {
    let plant = std::env::args().nth(1).as_deref() == Some("plant");
    set_time_limit(Some(Duration::from_secs(5)));
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for line in std::io::stdin()
        .lock()
        .lines()
        .map_while(std::io::Result::ok)
    {
        let parts: Vec<&str> = line.split('\t').collect();
        let (result, answer, ms) = match one(&parts, plant) {
            Ok(all) => all,
            Err(Error::TimeLimit) => ("no answer in time".to_string(), String::new(), 0.0),
            Err(e) => (
                format!("no answer: {}", e.to_string().replace('\n', " ")),
                String::new(),
                0.0,
            ),
        };
        let kind = result.split([':', ' ']).next().unwrap_or_default();
        *counts.entry(format!("{} {kind}", parts[0])).or_default() += 1;
        println!("{result}\t{ms:.1}\t{line}\t{answer}");
    }
    for (what, n) in counts {
        eprintln!("{n:6} {what}");
    }
}

/// Something got lost: for an antiderivative a term, elsewhere 1.
fn with_mistake(answer: &Expr) -> Result<Expr> {
    let answer = answer.clone();
    // (`run`, as arithmetic with strange answers can raise)
    run(move || {
        let x = symbol("x");
        let first = answer.args().first().filter(|first| first.has(&x));
        Ok(first.map_or_else(|| &answer + 1, |first| &answer - &(first * 2)))
    })
}

fn one(parts: &[&str], plant: bool) -> Result<(String, String, f64)> {
    let x = symbol("x");
    let text = |i: usize| parts.get(i).copied().unwrap_or("");
    let e = parse(text(1))?;
    let changed = |answer: Expr| {
        if plant {
            with_mistake(&answer)
        } else {
            Ok(answer)
        }
    };
    let start;
    let (verdict, answers) = match (text(0), parts.len()) {
        ("solve", _) => {
            let mut roots = solve(&e, &x)?;
            for root in &mut roots {
                *root = changed(root.clone())?;
            }
            start = Instant::now();
            (check::solutions(&e, &x, &roots).map(said), roots)
        }
        ("limit", _) => {
            let to = parse(text(2))?;
            let answer = changed(limit(&e, &x, &to)?)?;
            start = Instant::now();
            (
                check::limit(&e, &x, to, Side::Right, &answer).map(said),
                vec![answer],
            )
        }
        ("integrate", 4) => {
            let (from, to) = (parse(text(2))?, parse(text(3))?);
            let answer = changed(integrate_between(&e, &x, &from, &to)?)?;
            start = Instant::now();
            (
                check::integral(&e, &x, from, to, &answer).map(said),
                vec![answer],
            )
        }
        ("sum", _) => {
            let (from, to) = (parse(text(2))?, parse(text(3))?);
            let answer = changed(summation(&e, &x, &from, &to)?)?;
            start = Instant::now();
            (
                check::sum(&e, &x, from, to, &answer).map(said),
                vec![answer],
            )
        }
        ("integrate", _) => {
            let answer = changed(integrate(&e, &x)?)?;
            start = Instant::now();
            (
                check::antiderivative(&e, &x, &answer).map(said),
                vec![answer],
            )
        }
        ("diff", _) => {
            let answer = changed(diff(&e, &x)?)?;
            start = Instant::now();
            (check::derivative(&e, &x, &answer).map(said), vec![answer])
        }
        (kind, _) => {
            let answer = changed(match kind {
                "factor" => factor(&e)?,
                "expand" => expand(&e)?,
                _ => simplify(&e)?,
            })?;
            start = Instant::now();
            (rewritten(&e, &answer), vec![answer])
        }
    };
    let ms = start.elapsed().as_secs_f64() * 1e3;
    let verdict = match verdict {
        Err(Error::TimeLimit) => "cannot tell: the check took too long".to_string(),
        other => other?,
    };
    let answers: Result<Vec<_>> = answers.iter().map(text_of).collect();
    Ok((verdict, answers?.join(", "), ms))
}

fn said(verdict: Verdict) -> String {
    verdict.to_string()
}

/// `compare` in the words of the others.
fn rewritten(e: &Expr, answer: &Expr) -> Result<String> {
    Ok(match compare(e, answer)? {
        Comparison::Equal => "agrees for certain".into(),
        Comparison::SameValues(0) => "cannot tell: no values".into(),
        Comparison::SameValues(points) => format!("agrees at {points} points"),
        Comparison::Different(at) => {
            let at: Vec<_> = at.iter().map(|(s, v)| format!("{s} = {v}")).collect();
            format!("contradicted at {}", at.join(", "))
        }
        _ => "cannot tell".into(),
    })
}
