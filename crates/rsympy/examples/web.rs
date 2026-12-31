//! A whole homework server without a framework: what an application puts
//! around rsympy when strangers type the texts.
//!
//! ```sh
//! cargo run --release -p rsympy --example web [PORT]
//! curl localhost:8080/mark -d 'text=x^2 - 1' -d 'key=(x+1)*(x-1)' -d form=factored
//! ```
//!
//! The only other crate is `cap`, which counts the memory in use, for all
//! threads together. An application should rather take `alloc-metrics` and
//! `set_call_memory_limit`, which made this server a third faster
//! (docs/API.md). It is not used here because it needs a macro crate, and those
//! do not work with the settings in `.cargo/config.toml`.
//!
//! `/read`, `/mark`, `/steps`, `/question` and `/figures` take what a form
//! sends and answer in JSON. `oracle/web_load.py` puts it under load.
//!
//! With a framework like axum everything but `serve` and `fields` stays: the
//! handler gives its calculation to `Desk::calculate` and waits for the answer
//! in a channel, as calculations must not run in the threads of the framework.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::mpsc::{Sender, channel};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use rsympy::sets::{continuous_domain, reals, singularities};
use rsympy::{
    Error, Expr, Matrix, Parser, Result, collect, diff, doit, equivalent, expand, factor,
    functions, integrate, latex, parse, rational, run_within, sample, solve, solve_system,
    solveset, stats, symbol, to_f64,
};

#[global_allocator]
static MEMORY: cap::Cap<std::alloc::System> = cap::Cap::new(std::alloc::System, usize::MAX);

/// What the whole server may use. A hostile text can fill 1 GB in half a second.
const MOST_MEMORY: usize = 1 << 30;

// ---------------------------------------------------------------- the threads

/// Threads that calculate, with a queue in front of them.
struct Lane {
    queue: Mutex<Sender<Box<dyn FnOnce() + Send>>>,
    inside: AtomicUsize,
    /// How many may be inside, those that are calculated included.
    most: usize,
    limit: Duration,
}

impl Lane {
    fn new(threads: usize, most: usize, limit: Duration) -> Lane {
        let (queue, jobs) = channel::<Box<dyn FnOnce() + Send>>();
        let jobs = Arc::new(Mutex::new(jobs));
        for _ in 0..threads {
            let jobs = jobs.clone();
            std::thread::spawn(move || {
                rsympy::set_total_memory_limit(Some(MOST_MEMORY), || MEMORY.allocated());
                loop {
                    let job = jobs.lock().expect("the queue").recv();
                    let Ok(job) = job else { return };
                    job();
                }
            });
        }
        Lane {
            queue: Mutex::new(queue),
            inside: AtomicUsize::new(0),
            most,
            limit,
        }
    }

    fn calculate(&self, f: impl FnOnce() -> Result<Json> + Send + 'static) -> Result<Json> {
        if self.inside.fetch_add(1, Relaxed) >= self.most {
            self.inside.fetch_sub(1, Relaxed);
            return Err(Error::TimeLimit);
        }
        let (tell, told) = channel();
        let limit = self.limit;
        let job = Box::new(move || drop(tell.send(run_within(limit, f))));
        self.queue
            .lock()
            .expect("the queue")
            .send(job)
            .expect("a thread");
        let done = told.recv().expect("an answer");
        self.inside.fetch_sub(1, Relaxed);
        done
    }
}

/// Two lanes. Honest answers take some milliseconds, so what is not finished
/// after 30 starts again behind, where it holds up nobody, and where only a
/// few may wait.
struct Desk {
    front: Lane,
    back: Lane,
}

impl Desk {
    fn new() -> Desk {
        let processors = std::thread::available_parallelism().map_or(4, |n| n.get());
        Desk {
            front: Lane::new(processors, usize::MAX, Duration::from_millis(30)),
            back: Lane::new(1, 4, Duration::from_millis(500)),
        }
    }

    fn calculate(&self, f: impl Fn() -> Result<Json> + Send + Sync + 'static) -> Result<Json> {
        let f = Arc::new(f);
        let again = f.clone();
        match self.front.calculate(move || f()) {
            Err(e) if e.is_too_much() => self.back.calculate(move || again()),
            done => done,
        }
    }
}

// ----------------------------------------------------------- the calculations

/// What a student typed: a term, or an equation.
enum Typed {
    Term(Expr),
    Equation(Expr, Expr),
}

fn read(text: &str, symbols: &str) -> Result<Typed> {
    let reader = Parser::new()
        .only(symbols.split_whitespace())
        .name("e", functions::e());
    if text.contains('=') {
        let (left, right) = reader.parse_latex_equation(text)?;
        return Ok(Typed::Equation(left, right));
    }
    Ok(Typed::Term(reader.parse_latex(text)?))
}

/// The text as it was understood.
fn shown(text: &str, symbols: &str) -> Result<Json> {
    let text = match read(text, symbols)? {
        Typed::Term(e) => latex(e)?,
        Typed::Equation(a, b) => format!("{} = {}", latex(a)?, latex(b)?),
    };
    Ok(Json::new().text("latex", text))
}

/// Whether the answer is right, and has the form that is asked for.
fn mark(text: &str, key: &str, symbols: &str, form: &str) -> Result<Json> {
    let mark = |right: bool, hint: &str| Ok(Json::new().raw("right", right).text("hint", hint));
    let answer = match (read(text, symbols)?, key.split_once('=')) {
        (Typed::Term(e), None) => e,
        (Typed::Equation(a, b), Some((c, d))) => {
            // (what operators do with nonsense is an error, as this runs in
            // `run_within`)
            let (side, key) = (a - b, parse(c)? - parse(d)?);
            return mark(equivalent(&side, &key)? || equivalent(&side, -&key)?, "");
        }
        (Typed::Term(_), _) => return mark(false, "an equation is asked for"),
        (Typed::Equation(..), _) => return mark(false, "no equation is asked for"),
    };
    let key = parse(key)?;
    if !equivalent(&answer, &key)? {
        let sign = equivalent(&answer, -&key)?;
        return mark(false, if sign { "look at the sign" } else { "" });
    }
    // (the reader keeps `x + x`; `doit` makes `2x` of it)
    let answer = doit(answer)?;
    let formed = match form {
        "factored" => factor(&answer)? == answer,
        "expanded" => expand(&answer)? == answer,
        _ => true,
    };
    let hint = format!("right, but not {form}");
    mark(formed, if formed { "" } else { &hint })
}

/// The first line that does not follow from the equation, and how one solves it.
fn steps(problem: &str, lines: &str) -> Result<Json> {
    let x = symbol("x");
    let Typed::Equation(a, b) = read(problem, "x")? else {
        return Ok(Json::new().text("error", "no equation"));
    };
    let solutions = |a: &Expr, b: &Expr| solveset(a - b, &x, reals());
    let right = solutions(&a, &b)?;
    for (n, line) in lines.lines().enumerate() {
        let wrong = match read(line, "x") {
            Ok(Typed::Equation(c, d)) if solutions(&c, &d)? == right => continue,
            Ok(_) => "it has other solutions than the equation".to_string(),
            Err(e) if e.is_unreadable() => e.to_string(),
            Err(e) => return Err(e),
        };
        return Ok(Json::new().raw("line", n + 1).text("wrong", wrong));
    }
    let side = collect(expand(a - b)?, &x)?;
    let mut how = vec![
        format!("{} = 0", latex(&side)?),
        format!("{} = 0", latex(factor(&side)?)?),
    ];
    for root in solve(side, &x)? {
        how.push(format!("x = {}", latex(root)?));
    }
    Ok(Json::new().texts("steps", &how))
}

/// A question with its key, from three numbers.
fn question(kind: &str, a: i64, b: i64, c: i64) -> Result<Json> {
    let x = symbol("x");
    let (question, key, shown) = match kind {
        "derivative" => {
            let f = parse(&format!("sin({a}*x)*(x**2 + {b})"))?;
            let key = diff(&f, &x)?;
            let question = format!(r"\frac{{d}}{{dx}} {}", latex(f)?);
            (question, key.to_string(), latex(key)?)
        }
        "integral" => {
            let f = parse(&format!("{a}*x*exp({b}*x) + {c}*x**2"))?;
            let key = integrate(&f, &x)?;
            let question = format!(r"\int {} \, dx", latex(f)?);
            (question, key.to_string(), latex(key)?)
        }
        "inverse" => {
            let m = Matrix::new([[a, b], [c, a + 1]])?;
            if m.det()? == 0.into() {
                return Ok(Json::new().text("error", "take other numbers"));
            }
            let key = m.inverse()?;
            let question = format!("{}^{{-1}}", latex(&m)?);
            (question, key.to_string(), latex(key)?)
        }
        "system" => {
            let y = symbol("y");
            let found = solve_system([&x * a + &y - b, &x - &y - c], [&x, &y])?;
            let Some(key) = found.first().and_then(|s| s.get(&x)) else {
                return Ok(Json::new().text("error", "take other numbers"));
            };
            let question = format!("{a}x + y = {b}, x - y = {c}");
            (question, key.to_string(), latex(key)?)
        }
        _ => return Ok(Json::new().text("error", "no such kind of question")),
    };
    Ok(Json::new()
        .text("question", question)
        .text("key", key)
        .text("shown", shown))
}

/// Mean and deviation of the values 1, 2, 3, ... that were seen so often, and
/// the points of a curve.
fn figures(seen: &str, curve: &str) -> Result<Json> {
    let seen: Vec<i64> = seen.split_whitespace().flat_map(str::parse).collect();
    let all: i64 = seen.iter().sum();
    let entry = |(n, k): (i64, &i64)| (Expr::from(n), rational(*k, all));
    let table: Vec<_> = (1..).zip(&seen).map(entry).collect();
    let v = stats::finite("V", &table)?;

    let x = symbol("x");
    let reader = Parser::new().only(["x"]).implicit_multiplication();
    let curve = reader.parse(curve)?;
    let places: Vec<f64> = (0..=100).map(|i| f64::from(i) / 10.0 - 5.0).collect();
    let point = |y: Option<f64>| y.map_or("null".into(), |y| format!("{y:.4}"));
    let points: Vec<_> = sample(&curve, &x, &places)?
        .into_iter()
        .map(point)
        .collect();
    Ok(Json::new()
        .text("mean", latex(stats::expectation(&v)?)?)
        .raw("deviation", to_f64(stats::standard_deviation(v)?)?)
        .text("domain", latex(continuous_domain(&curve, &x, reals())?)?)
        .text("poles", latex(singularities(curve, x)?)?)
        .raw("points", format!("[{}]", points.join(","))))
}

/// The status for a browser, and the text.
fn answer(desk: &Desk, path: &str, fields: HashMap<String, String>) -> (u16, String) {
    let path = path.to_string();
    let done = desk.calculate(move || {
        let field = |name: &str| fields.get(name).map_or("", String::as_str);
        let number = |name: &str| field(name).parse().unwrap_or(1);
        let symbols = fields.get("symbols").map_or("x y", String::as_str);
        match path.as_str() {
            "/read" => shown(field("text"), symbols),
            "/mark" => mark(field("text"), field("key"), symbols, field("form")),
            "/steps" => steps(field("problem"), field("lines")),
            "/question" => question(field("kind"), number("a"), number("b"), number("c")),
            "/memory" => Ok(Json::new().raw("in_use", MEMORY.allocated())),
            "/figures" => figures(field("seen"), field("curve")),
            _ => Ok(Json::new().text("error", "no such page")),
        }
    });
    let failed = |e: String| Json::new().text("error", e);
    let (status, json) = match done {
        Ok(json) => (200, json),
        // The student sees what is wrong, and tries again.
        Err(e) if e.is_unreadable() => (
            422,
            match e.position() {
                Some(at) => failed(e.to_string()).raw("at", at),
                None => failed(e.to_string()),
            },
        ),
        // No wrong answer: the attempt does not count.
        Err(e) if e.is_too_much() => (503, failed("too long to check".into())),
        // SymPy knows no way, or rsympy cannot do it yet.
        Err(e @ (Error::Raised { .. } | Error::NotPorted(_))) => (400, failed(e.to_string())),
        Err(e) => {
            eprintln!("{e:?}");
            (500, failed("a mistake of ours".into()))
        }
    };
    (status, format!("{{{}}}", json.0))
}

// ------------------------------------------------------------- JSON and HTTP

/// The inside of an object in JSON.
struct Json(String);

impl Json {
    fn new() -> Json {
        Json(String::new())
    }

    fn raw(mut self, name: &str, value: impl std::fmt::Display) -> Json {
        let comma = if self.0.is_empty() { "" } else { "," };
        let _ = write!(self.0, "{comma}\"{name}\":{value}");
        self
    }

    fn text(self, name: &str, value: impl AsRef<str>) -> Json {
        self.raw(name, quoted(value.as_ref()))
    }

    fn texts(self, name: &str, values: &[String]) -> Json {
        let all: Vec<_> = values.iter().map(|v| quoted(v)).collect();
        self.raw(name, format!("[{}]", all.join(",")))
    }
}

fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            c if c < ' ' => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `a=1&b=x%2By`
fn fields(body: &[u8]) -> HashMap<String, String> {
    let plain = |text: &[u8]| {
        let (mut out, mut i) = (Vec::new(), 0);
        while i < text.len() {
            let hex = text
                .get(i + 1..i + 3)
                .and_then(|h| std::str::from_utf8(h).ok());
            match (text[i], hex.and_then(|h| u8::from_str_radix(h, 16).ok())) {
                (b'%', Some(byte)) => {
                    out.push(byte);
                    i += 2;
                }
                (b'+', _) => out.push(b' '),
                (c, _) => out.push(c),
            }
            i += 1;
        }
        String::from_utf8_lossy(&out).into_owned()
    };
    let pairs = body.split(|c| *c == b'&');
    let pair = |p: &[u8]| {
        let at = p.iter().position(|c| *c == b'=')?;
        Some((plain(&p[..at]), plain(&p[at + 1..])))
    };
    pairs.filter_map(pair).collect()
}

/// The requests of one connection.
fn serve(desk: &Desk, stream: TcpStream) -> io::Result<()> {
    stream.set_read_timeout(Some(Duration::from_secs(60)))?;
    stream.set_nodelay(true)?;
    let mut stream = BufReader::new(stream);
    loop {
        // (a text longer than this is no answer to a question)
        let mut head = (&mut stream).take(100_000);
        let (mut first, mut length) = (String::new(), 0);
        head.read_line(&mut first)?;
        loop {
            let mut line = String::new();
            if head.read_line(&mut line)? == 0 {
                return Ok(());
            }
            let line = line.trim().to_ascii_lowercase();
            if line.is_empty() {
                break;
            }
            if let Some(n) = line.strip_prefix("content-length:") {
                length = n.trim().parse().unwrap_or(0);
            }
        }
        let mut body = vec![];
        head.set_limit(length.min(100_000));
        head.read_to_end(&mut body)?;
        let path = first.split(' ').nth(1).unwrap_or("/");
        let (status, text) = answer(desk, path, fields(&body));
        write!(
            stream.get_mut(),
            "HTTP/1.1 {status} \r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{text}",
            text.len()
        )?;
        if length > 100_000 {
            return Ok(());
        }
    }
}

fn main() -> io::Result<()> {
    let port = std::env::args().nth(1).and_then(|p| p.parse().ok());
    let listener = TcpListener::bind(("127.0.0.1", port.unwrap_or(8080)))?;
    println!("http://{}", listener.local_addr()?);
    rsympy::warm_up();
    let desk = Arc::new(Desk::new());
    for stream in listener.incoming() {
        let (Ok(stream), desk) = (stream, desk.clone()) else {
            continue;
        };
        std::thread::spawn(move || serve(&desk, stream));
    }
    Ok(())
}
