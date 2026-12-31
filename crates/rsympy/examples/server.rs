//! A server that marks homework for hours, in a few minutes: what its first
//! calls cost, and what becomes of its memory and speed.
//!
//!     cargo run --release -p rsympy --example server [SUBMITS] [THREADS]
//!     cargo run --release -p rsympy --example server first parse|submit|warm
//!
//! Every submit is another one. With THREADS, each hundred submits come from a
//! new thread, as in a server that starts one for each student, and so many
//! of them run at a time. `oracle/bench/server.py` judges what this prints: a
//! line for each part of the submits, with the microseconds per submit and the
//! memory that only this process has.

use std::time::{Duration, Instant};

use rsympy::{
    Parser, Result, diff, equivalent, evaluate, factor, integrate, latex, parse, set_time_limit,
    solve, symbol,
};

/// A small generator of numbers (xorshift), the same in each run.
struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[self.below(from.len() as u64) as usize]
    }
}

/// Reads an answer, compares it and shows it.
fn mark(right: &str, answer: &str, name: &str) -> Result<usize> {
    let reader = Parser::new()
        .only(["x", name])
        .implicit_multiplication()
        .exact_decimals();
    let answer = if answer.contains('\\') {
        reader.parse_latex(answer)?
    } else {
        reader.parse(answer)?
    };
    let shown = latex(&answer)?.len();
    Ok(shown + usize::from(equivalent(parse(right)?, answer)?))
}

/// One submit, from the text to LaTeX. The number of characters shown.
fn submit(r: &mut Random) -> Result<usize> {
    let x = symbol("x");
    let (a, b, c) = (r.below(97) + 2, r.below(997) + 1, r.below(9973) + 1);
    let f = r.pick(&["sin", "cos", "exp", "tan", "atan"]);
    let name = format!(
        "{}{}",
        r.pick(&["x", "y", "t", "v", "alpha"]),
        r.below(100_000)
    );
    let marked = |right: String, answer: String| mark(&right, &answer, &name);
    match r.below(11) {
        0 => marked(format!("({a}*x + {b})/{c}"), format!("{a}x/{c} + {b}/{c}")),
        1 => marked(
            format!("(x + {a})*(x - {b})"),
            format!("x^2 + {a}x - {b}x - {a}*{b}"),
        ),
        2 => marked(
            format!("{a}*{name}/{b}"),
            format!("\\frac{{{a} {name}}}{{{b}}}"),
        ),
        3 => marked(format!("{f}({a}*x) + {c}"), format!("{c}.5 + {f}({a}x)")),
        4 => marked(
            format!("sin({name})**2*{a}"),
            format!("{a} - {a}cos({name})^2"),
        ),
        // (what cannot be read)
        5 => marked("x".into(), format!("({a}x + {b}")),
        6 => Ok(latex(diff(&parse(&format!("{f}({a}*x)*(x**2 + {b})"))?, &x)?)?.len()),
        7 => Ok(latex(factor(parse(&format!("x**2 + {}*x + {}", a + b, a * b))?)?)?.len()),
        8 => {
            let roots = solve(parse(&format!("x**2 - {b}*x + {c}"))?, &x)?;
            Ok(roots.iter().map(|e| e.to_string().len()).sum())
        }
        // (code of a teacher, with names of its own)
        9 => {
            let code =
                format!("[{name}**k for {name} in range({a}) for k in (1, 2)][-1] + len('{name}')");
            Ok(latex(evaluate(&code)?)?.len())
        }
        _ => Ok(latex(integrate(
            &parse(&format!("{a}*x**2 + {b}*x*exp({c}*x)"))?,
            &x,
        )?)?
        .len()),
    }
}

/// `n` submits, all of them different ones for each `seed`.
fn submits(seed: u64, n: u64) -> usize {
    set_time_limit(Some(Duration::from_secs(5)));
    let mut r = Random((seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    (0..n).map(|_| submit(&mut r).unwrap_or(1)).sum()
}

/// The KB that only this process has (Linux tells them).
fn memory() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let line = status.lines().find_map(|l| l.strip_prefix("RssAnon:"));
    line.and_then(|l| l.trim().trim_end_matches(" kB").parse().ok())
        .unwrap_or(0)
}

/// The first call of this process, and how long it takes.
fn first(which: &str) {
    if which == "warm" {
        rsympy::warm_up();
        std::thread::sleep(Duration::from_millis(200));
    }
    let start = Instant::now();
    let done = match which {
        "parse" => parse("1").is_ok(),
        _ => mark("(x + 1)/2", "0.5x + 1/2", "y").is_ok(),
    };
    println!("{} us, {done}", start.elapsed().as_nanos() as f64 / 1e3);
}

fn main() {
    let mut given = std::env::args().skip(1).peekable();
    if given.next_if_eq("first").is_some() {
        return first(&given.next().unwrap_or_default());
    }
    let mut next = |other| given.next().and_then(|n| n.parse().ok()).unwrap_or(other);
    let (n, threads): (u64, u64) = (next(10_000), next(0));

    const PARTS: u64 = 20;
    let each = (n / PARTS).max(1);
    for part in 0..PARTS {
        let start = Instant::now();
        let shown: usize = if threads == 0 {
            submits(part << 32, each)
        } else {
            let students = each.div_ceil(100);
            let one = move |k: u64| {
                (k..students)
                    .step_by(threads as usize)
                    .map(|s| {
                        let student = std::thread::spawn(move || submits(part << 32 | s, 100));
                        student.join().unwrap_or(0)
                    })
                    .sum::<usize>()
            };
            let running: Vec<_> = (0..threads)
                .map(|k| std::thread::spawn(move || one(k)))
                .collect();
            running.into_iter().map(|t| t.join().unwrap_or(0)).sum()
        };
        let took = start.elapsed().as_micros() as f64 / each as f64;
        println!(
            "{} submits: {took:.1} us each, {} KB, {shown} characters",
            (part + 1) * each,
            memory()
        );
    }
}
