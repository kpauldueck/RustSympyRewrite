//! The functions of this crate for `oracle/homework_api.py`: each line of the
//! input is a list of steps in JSON, each line of the output the list of what
//! they gave.
//!
//! A step is `[name, argument, ...]`. An argument is an earlier result
//! (`{"at": 2}`), a list, a number, a flag or a text; a text where an
//! expression is needed is read by `parse`.
//!
//! The first argument is the time limit in ms. With a second one, so many
//! threads work at once, and what they need goes to stderr; `oracle/threads.py`
//! compares their answers with those of one thread.

use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Barrier, OnceLock};
use std::time::{Duration, Instant};

use rsympy::{
    Error, Expr, LatexBackend, Matrix, Parser, Result, Side, functions, geometry, sets, stats,
    units,
};
use serde_json::{Value as Json, json};

#[derive(Clone)]
enum Got {
    Expr(Expr),
    List(Vec<Expr>),
    Matrix(Matrix),
    Json(Json),
    Nothing,
}

struct Steps(Vec<Got>);

impl Steps {
    fn got(&self, a: &Json) -> Option<&Got> {
        self.0.get(a.get("at")?.as_u64()? as usize)
    }

    fn expr(&self, a: &Json) -> Result<Expr> {
        let missing = || Error::OtherKind(format!("no expression: {a}"));
        match (self.got(a), a) {
            (Some(Got::Expr(e)), _) => Ok(e.clone()),
            (_, Json::Number(n)) => Ok(Expr::integer(n.as_i64().ok_or_else(missing)?)),
            (_, Json::String(s)) => rsympy::parse(s),
            _ => Err(missing()),
        }
    }

    fn exprs(&self, a: &Json) -> Result<Vec<Expr>> {
        match (self.got(a), a) {
            (Some(Got::List(v)), _) => Ok(v.clone()),
            (_, Json::Array(v)) => v.iter().map(|a| self.expr(a)).collect(),
            _ => Err(Error::OtherKind(format!("no list: {a}"))),
        }
    }

    fn matrix(&self, a: &Json) -> Result<Matrix> {
        match (self.got(a), a) {
            (Some(Got::Matrix(m)), _) => Ok(m.clone()),
            (_, Json::Array(v)) => Matrix::new(
                v.iter()
                    .map(|r| self.exprs(r))
                    .collect::<Result<Vec<_>>>()?,
            ),
            _ => Err(Error::OtherKind(format!("no matrix: {a}"))),
        }
    }

    fn call(&self, name: &str, a: &[Json]) -> Result<Got> {
        let e = |i: usize| self.expr(&a[i]);
        let n = |i: usize| a[i].as_u64().unwrap_or(0) as u32;
        let expr = |r: Result<Expr>| r.map(Got::Expr);
        let list = |r: Result<Vec<Expr>>| r.map(Got::List);
        let text = |r: Result<String>| r.map(|s| Got::Json(json!(s)));
        let matrix = |r: Result<Matrix>| r.map(Got::Matrix);
        let yes = |r: Result<bool>| r.map(|b| Got::Json(json!(b)));
        let flat = |r: Result<Vec<(Expr, Expr)>>| {
            r.map(|v| Got::List(v.into_iter().flat_map(|(a, b)| [a, b]).collect()))
        };
        let word = |i: usize| a[i].as_str().unwrap_or("X");
        match name {
            "read" | "read_latex" => {
                let o = &a[1];
                let on = |k: &str| o[k].as_bool() == Some(true);
                let mut reader = Parser::new();
                if on("implicit") {
                    reader = reader.implicit_multiplication();
                }
                if on("exact") {
                    reader = reader.exact_decimals();
                }
                if on("as_written") {
                    reader = reader.as_written();
                }
                if on("lark") {
                    reader = reader.latex_backend(LatexBackend::Lark);
                }
                if on("log10") {
                    reader = reader.log_base(10);
                }
                if on("degrees") {
                    reader = reader.degrees();
                }
                if on("e") {
                    reader = reader.name("e", functions::e());
                }
                if let Some(v) = o["only"].as_array() {
                    reader = reader.only(v.iter().filter_map(Json::as_str));
                }
                let given = a[0].as_str().expect("a text");
                expr(if name == "read" {
                    reader.parse(given)
                } else {
                    reader.parse_latex(given)
                })
            }
            "simplify" => expr(rsympy::simplify(e(0)?)),
            "expand" => expr(rsympy::expand(e(0)?)),
            "factor" => expr(rsympy::factor(e(0)?)),
            "cancel" => expr(rsympy::cancel(e(0)?)),
            "together" => expr(rsympy::together(e(0)?)),
            "apart" => expr(rsympy::apart(e(0)?)),
            "trigsimp" => expr(rsympy::trigsimp(e(0)?)),
            "powsimp" => expr(rsympy::powsimp(e(0)?)),
            "radsimp" => expr(rsympy::radsimp(e(0)?)),
            "nsimplify" => expr(rsympy::nsimplify(e(0)?)),
            "expand_trig" => expr(rsympy::expand_trig(e(0)?)),
            "expand_log" => expr(rsympy::expand_log(e(0)?)),
            "logcombine" => expr(rsympy::logcombine(e(0)?)),
            "numer" => expr(rsympy::numer(e(0)?)),
            "denom" => expr(rsympy::denom(e(0)?)),
            "sin" => expr(functions::sin(e(0)?)),
            "sqrt" => expr(functions::sqrt(e(0)?)),
            "log" => expr(functions::log(e(0)?, e(1)?)),
            "root" => expr(functions::root(e(0)?, e(1)?)),
            "collect" => expr(rsympy::collect(e(0)?, e(1)?)),
            "gcd" => expr(rsympy::gcd(e(0)?, e(1)?)),
            "lcm" => expr(rsympy::lcm(e(0)?, e(1)?)),
            // (what is no number cannot be added: `run` makes that an error)
            "add" | "sub" | "mul" | "div" => {
                let (a, b, name) = (e(0)?, e(1)?, name.to_string());
                expr(rsympy::run(move || {
                    Ok(match &name[..] {
                        "add" => a + b,
                        "sub" => a - b,
                        "mul" => a * b,
                        _ => a / b,
                    })
                }))
            }
            "subs" => expr(rsympy::subs(e(0)?, e(1)?, e(2)?)),
            "subs_all" => {
                let (old, new) = (self.exprs(&a[1])?, self.exprs(&a[2])?);
                let pairs: Vec<(Expr, Expr)> = old.into_iter().zip(new).collect();
                expr(rsympy::subs_all(e(0)?, &pairs))
            }
            "equivalent" => rsympy::equivalent(e(0)?, e(1)?).map(|b| Got::Json(json!(b))),
            "compare" => rsympy::compare(e(0)?, e(1)?).map(|c| {
                Got::Json(json!(match c {
                    rsympy::Comparison::Equal => "equal",
                    rsympy::Comparison::Different(_) => "different",
                    rsympy::Comparison::SameValues(0) => "unknown",
                    _ => "same values",
                }))
            }),
            "equals" => rsympy::equals(e(0)?, e(1)?).map(|b| Got::Json(json!(b))),
            "diff" => expr(rsympy::diff(e(0)?, e(1)?)),
            "diff_n" => expr(rsympy::diff_n(e(0)?, e(1)?, n(2))),
            "integrate" => expr(rsympy::integrate(e(0)?, e(1)?)),
            "integrate_between" => expr(rsympy::integrate_between(e(0)?, e(1)?, e(2)?, e(3)?)),
            "summation" => expr(rsympy::summation(e(0)?, e(1)?, e(2)?, e(3)?)),
            "limit" => expr(rsympy::limit(e(0)?, e(1)?, e(2)?)),
            "limit_from" => {
                let side = match a[3].as_str() {
                    Some("-") => Side::Left,
                    Some("+") => Side::Right,
                    _ => Side::Both,
                };
                expr(rsympy::limit_from(e(0)?, e(1)?, e(2)?, side))
            }
            "series" => expr(rsympy::series(e(0)?, e(1)?, e(2)?, n(3))),
            "doit" => expr(rsympy::doit(e(0)?)),
            "evalf" => expr(rsympy::evalf(e(0)?, n(1))),
            "to_f64" => rsympy::to_f64(e(0)?).map(|x| Got::Json(json!(format!("{x:e}")))),
            "text" => text(rsympy::text(e(0)?)),
            "latex" => text(match self.got(&a[0]) {
                Some(Got::List(v)) => rsympy::latex(v.clone()),
                Some(Got::Matrix(m)) => rsympy::latex(m.clone()),
                _ => rsympy::latex(e(0)?),
            }),
            "pretty" => text(rsympy::pretty(e(0)?)),
            "and" => expr(rsympy::call("And", [e(0)?.into(), e(1)?.into()])?.into_expr()),
            "eq" => expr(rsympy::eq(e(0)?, e(1)?)),
            "ne" => expr(rsympy::ne(e(0)?, e(1)?)),
            "lt" => expr(rsympy::lt(e(0)?, e(1)?)),
            "le" => expr(rsympy::le(e(0)?, e(1)?)),
            "gt" => expr(rsympy::gt(e(0)?, e(1)?)),
            "ge" => expr(rsympy::ge(e(0)?, e(1)?)),
            "solve" => list(rsympy::solve(e(0)?, e(1)?)),
            "solve_system" => {
                let found = rsympy::solve_system(&self.exprs(&a[0])?, &self.exprs(&a[1])?)?;
                let mut out = vec![];
                for s in found {
                    let mut pairs = vec![];
                    for (k, v) in s.pairs() {
                        pairs.push(json!([rsympy::srepr(k)?, rsympy::srepr(v)?]));
                    }
                    out.push(json!(pairs));
                }
                Ok(Got::Json(json!(out)))
            }
            "solveset" => {
                let domain = match a.get(2).and_then(Json::as_str) {
                    Some("reals") => sets::reals(),
                    Some("integers") => sets::integers(),
                    Some(_) => sets::complexes(),
                    None => e(2)?,
                };
                expr(rsympy::solveset(e(0)?, e(1)?, domain))
            }
            "nsolve" => expr(rsympy::nsolve(e(0)?, e(1)?, e(2)?)),
            "real_roots" => list(rsympy::real_roots(e(0)?)),
            "nroots" => list(rsympy::nroots(e(0)?, n(1))),
            "dsolve" => list(rsympy::dsolve(e(0)?, e(1)?)),
            "interval" => expr(sets::interval(e(0)?, e(1)?)),
            "contains" => expr(sets::contains(e(0)?, e(1)?)),
            "continuous_domain" => expr(sets::continuous_domain(e(0)?, e(1)?, sets::reals())),
            "unit" => expr(units::unit(a[0].as_str().expect("a name"))),
            "convert_to" => expr(units::convert_to(e(0)?, &self.exprs(&a[1])?)),
            "matrix" => matrix(self.matrix(&a[0])),
            "det" => expr(self.matrix(&a[0])?.det()),
            "trace" => expr(self.matrix(&a[0])?.trace()),
            "rank" => (self.matrix(&a[0])?.rank()).map(|n| Got::Json(json!(n))),
            "inverse" => matrix(self.matrix(&a[0])?.inverse()),
            "transpose" => matrix(self.matrix(&a[0])?.transpose()),
            "rref" => matrix(self.matrix(&a[0])?.rref().map(|r| r.0)),
            "matmul" => matrix(self.matrix(&a[0])?.mul(&self.matrix(&a[1])?)),
            "matadd" => matrix(self.matrix(&a[0])?.add(&self.matrix(&a[1])?)),
            "matpow" => matrix(self.matrix(&a[0])?.pow(a[1].as_i64().unwrap_or(0))),
            "matsolve" => matrix(self.matrix(&a[0])?.solve(&self.matrix(&a[1])?)),
            "eigenvalues" => {
                let mut out = vec![];
                for (e, n) in self.matrix(&a[0])?.eigenvalues()? {
                    out.push(json!([rsympy::srepr(e)?, n]));
                }
                Ok(Got::Json(json!(out)))
            }
            "point" => expr(geometry::point(e(0)?, e(1)?)),
            "line" => expr(geometry::line(e(0)?, e(1)?)),
            "ray" => expr(geometry::ray(e(0)?, e(1)?)),
            "segment" => expr(geometry::segment(e(0)?, e(1)?)),
            "circle" => expr(geometry::circle(e(0)?, e(1)?)),
            "distance" => expr(geometry::distance(e(0)?, e(1)?)),
            "reflect" => expr(geometry::reflect(e(0)?, e(1)?)),
            "triangle" => expr(geometry::triangle(e(0)?, e(1)?, e(2)?)),
            "polygon" => expr(geometry::polygon(&self.exprs(&a[0])?)),
            "area" => expr(geometry::area(e(0)?)),
            "perimeter" => expr(geometry::perimeter(e(0)?)),
            "length" => expr(geometry::length(e(0)?)),
            "midpoint" => expr(geometry::midpoint(e(0)?)),
            "slope" => expr(geometry::slope(e(0)?)),
            "centroid" => expr(geometry::centroid(e(0)?)),
            "circumcenter" => expr(geometry::circumcenter(e(0)?)),
            "incenter" => expr(geometry::incenter(e(0)?)),
            "orthocenter" => expr(geometry::orthocenter(e(0)?)),
            "equation" => expr(geometry::equation(e(0)?)),
            "angle" => expr(geometry::angle(e(0)?, e(1)?, e(2)?)),
            "rotate" => expr(geometry::rotate(e(0)?, e(1)?, e(2)?)),
            "translate" => expr(geometry::translate(e(0)?, e(1)?, e(2)?)),
            "scale" => expr(geometry::scale(e(0)?, e(1)?, e(2)?, e(3)?)),
            "intersection" => list(geometry::intersection(e(0)?, e(1)?)),
            "tangent_lines" => list(geometry::tangent_lines(e(0)?, e(1)?)),
            "medians" => flat(geometry::medians(e(0)?)),
            "altitudes" => flat(geometry::altitudes(e(0)?)),
            "bisectors" => flat(geometry::bisectors(e(0)?)),
            "is_parallel" => yes(geometry::is_parallel(e(0)?, e(1)?)),
            "is_perpendicular" => yes(geometry::is_perpendicular(e(0)?, e(1)?)),
            "is_similar" => yes(geometry::is_similar(e(0)?, e(1)?)),
            "same" => yes(Ok(e(0)? == e(1)?)),
            "set_union" => expr(sets::union(e(0)?, e(1)?)),
            "set_intersection" => expr(sets::intersection(e(0)?, e(1)?)),
            "complement" => expr(sets::complement(e(0)?, e(1)?)),
            "singularities" => expr(sets::singularities(e(0)?, e(1)?)),
            "finite_set" => expr(sets::finite(&self.exprs(&a[0])?)),
            "binomial" => expr(functions::binomial(e(0)?, e(1)?)),
            "atan2" => expr(functions::atan2(e(0)?, e(1)?)),
            "rsolve" => {
                let init = (self.exprs(&a[2])?.into_iter()).zip(self.exprs(&a[3])?);
                expr(rsympy::rsolve(e(0)?, e(1)?, &init.collect::<Vec<_>>()))
            }
            "amount" => {
                let found = units::amount(e(0)?, e(1)?)?;
                found.map_or(Ok(Got::Json(json!(null))), |e| Ok(Got::Expr(e)))
            }
            "eigenvectors" => {
                let mut out = vec![];
                for (value, n, vectors) in self.matrix(&a[0])?.eigenvectors()? {
                    let mut all = vec![];
                    for v in vectors {
                        all.push(Steps::shown(&Got::Matrix(v))?);
                    }
                    out.push(json!([rsympy::srepr(value)?, n, all]));
                }
                Ok(Got::Json(json!(out)))
            }
            "nullspace" => {
                let all = self.matrix(&a[0])?.nullspace()?;
                let all = all.into_iter().map(|v| Steps::shown(&Got::Matrix(v)));
                Ok(Got::Json(json!(all.collect::<Result<Vec<_>>>()?)))
            }
            "nsimplify_all" => matrix(self.matrix(&a[0])?.map(rsympy::nsimplify)),
            "simplify_all" => matrix(self.matrix(&a[0])?.simplify()),
            "dot" => expr(self.matrix(&a[0])?.dot(&self.matrix(&a[1])?)),
            "norm" => expr(self.matrix(&a[0])?.norm()),
            "die" => expr(stats::die(word(0), e(1)?)),
            "hypergeometric" => expr(stats::hypergeometric(word(0), e(1)?, e(2)?, e(3)?)),
            "geometric" => expr(stats::geometric(word(0), e(1)?)),
            "poisson" => expr(stats::poisson(word(0), e(1)?)),
            "normal" => expr(stats::normal(word(0), e(1)?, e(2)?)),
            "uniform" => expr(stats::uniform(word(0), e(1)?, e(2)?)),
            "exponential" => expr(stats::exponential(word(0), e(1)?)),
            "binomial_variable" => expr(stats::binomial(word(0), e(1)?, e(2)?)),
            "finite_variable" => {
                let pairs = (self.exprs(&a[1])?.into_iter()).zip(self.exprs(&a[2])?);
                expr(stats::finite(word(0), &pairs.collect::<Vec<_>>()))
            }
            "distribution" => {
                let mut pairs = vec![];
                for (value, p) in stats::distribution(e(0)?)? {
                    pairs.push((rsympy::srepr(value)?, rsympy::srepr(p)?));
                }
                pairs.sort();
                Ok(Got::Json(json!(pairs)))
            }
            "probability" => expr(stats::probability(e(0)?)),
            "expectation" => expr(stats::expectation(e(0)?)),
            "variance" => expr(stats::variance(e(0)?)),
            "standard_deviation" => expr(stats::standard_deviation(e(0)?)),
            "probability_given" => expr(stats::probability_given(e(0)?, e(1)?)),
            "expectation_given" => expr(stats::expectation_given(e(0)?, e(1)?)),
            "covariance" => expr(stats::covariance(e(0)?, e(1)?)),
            _ => Err(Error::OtherKind(format!("no function {name}"))),
        }
    }

    fn shown(got: &Got) -> Result<Json> {
        Ok(match got {
            Got::Expr(e) => json!({"e": rsympy::srepr(e)?}),
            Got::List(v) => {
                let v: Result<Vec<String>> = v.iter().map(rsympy::srepr).collect();
                json!({"l": v?})
            }
            Got::Matrix(m) => {
                let mut rows = vec![];
                for i in 0..m.rows() {
                    let row = (0..m.columns()).map(|j| rsympy::srepr(m.get(i, j).expect("there")));
                    rows.push(json!(row.collect::<Result<Vec<_>>>()?));
                }
                json!({"m": rows})
            }
            Got::Json(j) => json!({"j": j}),
            Got::Nothing => json!(null),
        })
    }
}

fn error(e: Error) -> Json {
    match &e {
        Error::Unreadable { sympy, .. } => json!({"unreadable": sympy}),
        Error::NotAllowed(m) => json!({"not_allowed": m}),
        Error::Raised { kind, message } => {
            json!({"raised": kind.python_name(), "message": message})
        }
        Error::TimeLimit => json!({"time": 1}),
        Error::NotPorted(m) => json!({"not_ported": m}),
        Error::OtherKind(m) => json!({"other_kind": m}),
        e => json!({"bug": e.to_string()}),
    }
}

/// The answers to one line.
fn answer(line: &str) -> String {
    rsympy::set_like_sympy(true); // (the answers are compared with SymPy's)
    let steps: Vec<Vec<Json>> = serde_json::from_str(line).expect("steps");
    let (mut got, mut shown) = (Steps(vec![]), vec![]);
    for step in &steps {
        let start = Instant::now();
        let r = got.call(step[0].as_str().expect("a name"), &step[1..]);
        let took = start.elapsed().as_micros() as f64 / 1000.0;
        let (r, j) = match r {
            Ok(r) => match Steps::shown(&r) {
                Ok(j) => (r, j),
                Err(e) => (Got::Nothing, error(e)),
            },
            Err(e) => (Got::Nothing, error(e)),
        };
        got.0.push(r);
        shown.push(json!([j, took]));
    }
    json!(shown).to_string()
}

/// The memory of this process without its file, in MB.
fn memory() -> f64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let line = status.lines().find_map(|l| l.strip_prefix("RssAnon:"));
    let kb = line.and_then(|l| l.split_whitespace().next()?.parse::<f64>().ok());
    kb.unwrap_or(0.0) / 1024.0
}

/// All lines by several threads, each taking the next one that is left.
fn by_threads(threads: usize, limit: Duration) {
    let lines: Vec<String> = std::io::stdin()
        .lock()
        .lines()
        .map_while(|l| l.ok())
        .collect();
    let (next, before) = (AtomicUsize::new(0), memory());
    let answers: Vec<OnceLock<String>> = lines.iter().map(|_| OnceLock::new()).collect();
    let (start, everybody) = (Instant::now(), Barrier::new(threads + 1));
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                rsympy::set_time_limit(Some(limit));
                while let Some(i) = Some(next.fetch_add(1, Relaxed)).filter(|i| *i < lines.len()) {
                    answers[i].set(answer(&lines[i])).expect("each line once");
                }
                everybody.wait();
                everybody.wait();
            });
        }
        everybody.wait();
        let held: usize = answers.iter().map(|a| a.get().map_or(0, String::len)).sum();
        let (took, held) = (start.elapsed(), held as f64 / 1e6);
        let (with, each) = (memory() - before, 1000.0 / lines.len().max(1) as f64);
        eprintln!(
            "{threads} threads: {:.1} s, {:.2} ms for a line; {with:.1} MB more, {held:.1} MB of it answers",
            took.as_secs_f64(),
            took.as_secs_f64() * each,
        );
        everybody.wait();
    });
    eprintln!("after their end: {:.1} MB more", memory() - before);
    for a in answers {
        println!("{}", a.into_inner().expect("an answer"));
    }
}

fn main() {
    let number = |i: usize| std::env::args().nth(i).and_then(|s| s.parse::<u64>().ok());
    let limit = Duration::from_millis(number(1).unwrap_or(2000));
    if let Some(threads) = number(2) {
        return by_threads(threads as usize, limit);
    }
    rsympy::set_time_limit(Some(limit));
    let mut out = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        writeln!(out, "{}", answer(&line.expect("a line"))).expect("the output");
        out.flush().expect("the output");
    }
}
