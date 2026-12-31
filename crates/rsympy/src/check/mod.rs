//! Second opinions: is an answer right?
//!
//! rsympy answers as SymPy does, and SymPy is sometimes wrong. The functions
//! here put numbers into the question and into the answer and compare: the
//! derivative of an antiderivative with what was integrated, each root with
//! its equation, an integral with a numeric one. They use none of the rules
//! that found the answer, only the arithmetic of numbers with many digits, and
//! never change it.
//!
//! ```
//! use rsympy::check::{self, Verdict};
//! use rsympy::{integrate, parse, symbol};
//!
//! let (e, x) = (parse("sqrt(x**2 + 1)/x")?, symbol("x"));
//! let answer = integrate(&e, &x)?; // SymPy's, and wrong
//! let verdict = check::antiderivative(&e, &x, &answer)?;
//! assert!(verdict.is_contradicted());
//!
//! let right = parse("sqrt(x**2 + 1) - asinh(1/Abs(x))")?;
//! assert!(check::antiderivative(&e, &x, &right)?.agrees());
//! # Ok::<(), rsympy::Error>(())
//! ```
//!
//! Whether a rewritten form, as of `simplify`, is still the same is a question
//! for [`compare`](crate::compare), which also looks for a proof.
//!
//! What a [`Verdict`] means:
//!
//! - [`Agrees`](Verdict::Agrees) is no proof. Both sides were alike to 8 digits
//!   or more at some points; an answer that is wrong only somewhere else gets
//!   through.
//! - [`Contradicted`](Verdict::Contradicted) says where they differ, so that
//!   it can be looked at. Something is wrong there; for symbols without
//!   assumptions that may be a case nobody meant, such as a negative `x`.
//!   Integrals, sums and limits are compared with
//!   numeric estimates, which a function that hides a narrow peak can fool.
//! - [`CannotTell`](Verdict::CannotTell) is no reproach: a function is not
//!   known here, there is no value, or numbers settle too slowly.
//!
//! The derivatives, antiderivatives and roots of homework take about a
//! millisecond, integrals, sums and limits up to a tenth of a second. The [time
//! limit](crate::set_time_limit) holds here too.

mod estimate;
mod number;

use std::fmt;

use rsympy_core::{Expr, Fact};
use rsympy_mpf::ctx::{self, Value};
use rsympy_mpf::{Mpf, to_str};

use self::estimate::{added, approach, quadrature};
use self::number::{Got, No, Place, Slope, as_f64, float, int, real_part};
use crate::calc::Side;
use crate::error::Result;
use crate::worker::run;

/// What a check found.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Verdict {
    /// Question and answer were alike at so many points. This is no proof.
    Agrees {
        /// At how many.
        points: usize,
    },
    /// They differ.
    Contradicted(Difference),
    /// Neither, and why.
    CannotTell(String),
}

/// Where question and answer differ.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct Difference {
    /// What the symbols were.
    pub at: Vec<(Expr, f64)>,
    /// What the question asks for there, in decimal digits.
    pub expected: String,
    /// What the answer gives.
    pub found: String,
}

impl Verdict {
    /// Whether it is [`Verdict::Agrees`].
    pub fn agrees(&self) -> bool {
        matches!(self, Verdict::Agrees { .. })
    }

    /// Whether it is [`Verdict::Contradicted`].
    pub fn is_contradicted(&self) -> bool {
        matches!(self, Verdict::Contradicted(_))
    }
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Verdict::Agrees { points: 1 } => write!(f, "agrees at 1 point"),
            Verdict::Agrees { points } => write!(f, "agrees at {points} points"),
            Verdict::Contradicted(d) => {
                write!(f, "contradicted")?;
                for (i, (s, v)) in d.at.iter().enumerate() {
                    write!(f, "{} {s} = {v}", if i == 0 { " at" } else { "," })?;
                }
                write!(f, ": {} expected, {} found", d.expected, d.found)
            }
            Verdict::CannotTell(why) => write!(f, "cannot tell: {why}"),
        }
    }
}

/// Whether `answer` is the derivative of `e` by `x`.
///
/// ```
/// use rsympy::{check, parse, symbol};
///
/// let (e, x) = (parse("x**x")?, symbol("x"));
/// assert!(check::derivative(&e, &x, parse("x**x*(log(x) + 1)")?)?.agrees());
/// assert!(check::derivative(&e, &x, parse("x*x**(x - 1)")?)?.is_contradicted());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn derivative(
    e: impl Into<Expr>,
    x: impl Into<Expr>,
    answer: impl Into<Expr>,
) -> Result<Verdict> {
    let (e, x, answer) = (e.into(), x.into(), answer.into());
    run(move || {
        let mut points = points(&[&e, &answer], Some(&x), Kind::Any);
        // The derivative may be real where `e` itself is not, as of log(x).
        let real = |at: &Point| {
            let v = settled(&|| Ok(place(at).dual(&e)?.v));
            v.is_ok_and(|v| real_part(&v).is_some())
        };
        if points.iter().any(real) {
            points.retain(real);
        }
        Ok(compare(
            &points,
            rough(&[&e, &answer]),
            Mixed::Wrong,
            |at| {
                let expected = slope(&e, &x, at)?;
                Ok((expected, settled(&|| Ok(place(at).dual(&answer)?.v))?))
            },
        ))
    })
}

/// Whether the derivative of `answer` by `x` is `e`, so that `answer` is an
/// antiderivative. It may have any constant.
///
/// ```
/// use rsympy::{check, parse, symbol};
///
/// let (e, x) = (parse("x*exp(x)")?, symbol("x"));
/// assert!(check::antiderivative(&e, &x, parse("(x - 1)*exp(x) + 7")?)?.agrees());
/// assert!(check::antiderivative(&e, &x, parse("(x + 1)*exp(x)")?)?.is_contradicted());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn antiderivative(
    e: impl Into<Expr>,
    x: impl Into<Expr>,
    answer: impl Into<Expr>,
) -> Result<Verdict> {
    let (e, x, answer) = (e.into(), x.into(), answer.into());
    run(move || {
        let points = points(&[&e, &answer], Some(&x), Kind::Any);
        Ok(compare(
            &points,
            rough(&[&e, &answer]),
            Mixed::Wrong,
            |at| {
                let expected = settled(&|| Ok(place(at).dual(&e)?.v))?;
                Ok((expected, slope(&answer, &x, at)?))
            },
        ))
    })
}

/// Whether `answer` is the integral of `e` for `x` from `from` to `to`, which
/// can be infinite. Other symbols are taken as positive.
///
/// ```
/// use rsympy::{check, parse, symbol};
///
/// let (e, x) = (parse("exp(-x**2)")?, symbol("x"));
/// let verdict = check::integral(&e, &x, parse("-oo")?, parse("oo")?, parse("sqrt(pi)")?)?;
/// assert!(verdict.agrees());
/// assert!(check::integral(&e, &x, 0, parse("oo")?, parse("sqrt(pi)")?)?.is_contradicted());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn integral(
    e: impl Into<Expr>,
    x: impl Into<Expr>,
    from: impl Into<Expr>,
    to: impl Into<Expr>,
    answer: impl Into<Expr>,
) -> Result<Verdict> {
    let (e, x, answer) = (e.into(), x.into(), answer.into());
    let (from, to) = (from.into(), to.into());
    run(move || {
        let points = without(&x, points(&[&e, &from, &to, &answer], None, Kind::Positive));
        let points = &points[..points.len().min(3)];
        Ok(compare(
            points,
            rough(&[&e, &answer]),
            Mixed::Unclear,
            |at| {
                let found = settled(&|| Ok(place(at).dual(&answer)?.v))?;
                let expected = quadrature(&e, &x, &from, &to, at)?;
                let both_none = !ctx::truthy(&expected) && magnitude(&found) < 1e-12;
                Ok((if both_none { found.clone() } else { expected }, found))
            },
        ))
    })
}

/// Whether each of `answers` solves `equation` for `x`. The equation can be
/// `Eq(a, b)` or an expression that shall be 0. Whether solutions are missing
/// is not checked.
///
/// ```
/// use rsympy::{check, parse, solve, symbol};
///
/// let (e, x) = (parse("x**3 - 2*x - 5")?, symbol("x"));
/// assert!(check::solutions(&e, &x, &solve(&e, &x)?)?.agrees());
/// assert!(check::solutions(&e, &x, &[2.into()])?.is_contradicted());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn solutions(
    equation: impl Into<Expr>,
    x: impl Into<Expr>,
    answers: &[Expr],
) -> Result<Verdict> {
    let (equation, x, answers) = (equation.into(), x.into(), answers.to_vec());
    run(move || {
        let sides: Vec<Expr> = match (equation.class_name(), equation.args()) {
            ("Equality", [a, b]) => vec![a.clone(), b.clone()],
            _ => vec![equation.clone(), Expr::from(0)],
        };
        let mut least = usize::MAX;
        let mut unclear = None;
        for answer in &answers {
            let points = without(&x, points(&[&equation, answer], None, Kind::PositiveFirst));
            let rough = rough(&[&equation, answer]);
            let verdict = compare(&points, rough, Mixed::Unclear, |at| {
                let side = |e: &Expr| {
                    settled(&|| {
                        let root = place(at).dual(answer)?.v;
                        Ok(place(&with(at, &x, root)).dual(e)?.v)
                    })
                };
                let (left, right) = (side(&sides[0])?, side(&sides[1])?);
                if rough && !close(&left, &right, rough) {
                    // How far the root itself is off is what counts.
                    let root = settled(&|| Ok(place(at).dual(answer)?.v))?;
                    let all = with(at, &x, root.clone());
                    let d = ctx::sub(&slope(&sides[0], &x, &all)?, &slope(&sides[1], &x, &all)?);
                    let off = ctx::div(&ctx::sub(&left, &right), &d)?;
                    if as_f64(&ctx::fabs(&off).real())
                        < 1e-8 * as_f64(&ctx::fabs(&root).real()).max(1.0)
                    {
                        return Ok((left.clone(), left));
                    }
                }
                Ok((left, right))
            });
            match verdict {
                Verdict::Agrees { points } => least = least.min(points),
                Verdict::Contradicted(mut d) => {
                    // (the root belongs to what the symbols are)
                    let root = d.at.clone();
                    let root: Point = root.into_iter().map(|(s, v)| (s, float(v))).collect();
                    if let Ok(v) = place(&root).dual(answer)
                        && let Some(v) = real_part(&v.v)
                    {
                        d.at.push((x.clone(), as_f64(&v)));
                    }
                    return Ok(Verdict::Contradicted(d));
                }
                other => unclear = Some(other),
            }
        }
        Ok(match unclear {
            Some(verdict) => verdict,
            None if answers.is_empty() => Verdict::CannotTell("there is no solution".into()),
            None => Verdict::Agrees { points: least },
        })
    })
}

/// Whether `answer` is the limit of `e` for `x` to `to`, which can be infinite.
/// Other symbols are taken as positive.
///
/// ```
/// use rsympy::{Side, check, parse, symbol};
///
/// let (e, x) = (parse("(1 - cos(x))/x**2")?, symbol("x"));
/// assert!(check::limit(&e, &x, 0, Side::Both, parse("1/2")?)?.agrees());
/// assert!(check::limit(&e, &x, 0, Side::Both, 1)?.is_contradicted());
/// assert!(check::limit(parse("1/x")?, &x, 0, Side::Right, parse("oo")?)?.agrees());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn limit(
    e: impl Into<Expr>,
    x: impl Into<Expr>,
    to: impl Into<Expr>,
    side: Side,
    answer: impl Into<Expr>,
) -> Result<Verdict> {
    let (e, x, to, answer) = (e.into(), x.into(), to.into(), answer.into());
    run(move || {
        let sides: &[i64] = match (to.class_name(), side) {
            ("Infinity", _) => &[-1],
            ("NegativeInfinity", _) => &[1],
            (_, Side::Right) => &[1],
            (_, Side::Left) => &[-1],
            (_, Side::Both) => &[1, -1],
        };
        let points = without(&x, points(&[&e, &to, &answer], None, Kind::Positive));
        let points = &points[..points.len().min(3)];
        let mut count = 0;
        for &side in sides {
            let mut clear = 0;
            let mut bad = None;
            let mut why = No::Here;
            for at in points {
                match approach(&e, &x, &to, side, &answer, at) {
                    Ok(None) => clear += 1,
                    Ok(Some((expected, found))) => {
                        bad.get_or_insert(difference(at, expected, found));
                    }
                    Err(no) => why = no,
                }
            }
            match bad {
                Some(d) if clear == 0 => return Ok(Verdict::Contradicted(d)),
                Some(_) => return Ok(for_some()),
                None if clear == 0 => return Ok(cannot(why)),
                None => {}
            }
            count += clear;
        }
        Ok(Verdict::Agrees { points: count })
    })
}

/// Whether `answer` is the sum of `e` for the integers `n` from `from` to `to`,
/// both included. `to` can be a number, infinite, or contain symbols, which
/// get some small numbers.
///
/// ```
/// use rsympy::{check, parse, symbol};
///
/// let (e, k, n) = (parse("k**2")?, symbol("k"), symbol("n"));
/// let answer = parse("n*(n + 1)*(2*n + 1)/6")?;
/// assert!(check::sum(&e, &k, 1, &n, &answer)?.agrees());
/// assert!(check::sum(&e, &k, 0, &n - 1, &answer)?.is_contradicted());
/// assert!(check::sum(parse("1/k**2")?, &k, 1, parse("oo")?, parse("pi**2/6")?)?.agrees());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn sum(
    e: impl Into<Expr>,
    n: impl Into<Expr>,
    from: impl Into<Expr>,
    to: impl Into<Expr>,
    answer: impl Into<Expr>,
) -> Result<Verdict> {
    let (e, n, answer) = (e.into(), n.into(), answer.into());
    let (from, to) = (from.into(), to.into());
    run(move || {
        let mut whole = from.free_symbols();
        whole.extend(to.free_symbols());
        let mut points = points(&[&e, &from, &to, &answer], Some(&n), Kind::Positive);
        points.truncate(4);
        for (k, at) in points.iter_mut().enumerate() {
            for (s, v) in at.iter_mut() {
                if whole.contains(s) {
                    let nth = whole.iter().position(|w| w == s).unwrap_or(0);
                    // (the lower ones first, so that the range is not empty)
                    *v = int([3, 4, 6, 9][k] + 2 * nth as i64);
                }
            }
        }
        Ok(compare(
            &points,
            rough(&[&e, &answer]),
            Mixed::Unclear,
            |at| {
                let found = settled(&|| Ok(place(at).dual(&answer)?.v))?;
                Ok((added(&e, &n, &from, &to, at)?, found))
            },
        ))
    })
}

type Point = Vec<(Expr, Value)>;

fn place(at: &Point) -> Place<'_> {
    Place { at, by: None }
}

/// The same with another number for `x`.
fn with(at: &Point, x: &Expr, v: Value) -> Point {
    let others = at.iter().filter(|(s, _)| s != x).cloned();
    others.chain([(x.clone(), v)]).collect()
}

/// Which numbers a symbol without assumptions gets.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Any,
    Positive,
    /// Negative ones later.
    PositiveFirst,
}

/// Nothing special about any of them.
const ANY: [f64; 12] = [
    0.317, -0.411, 1.291, 0.733, -1.137, 2.613, 1.877, -2.219, 3.71, -0.871, 5.303, 0.093,
];
const POSITIVE: [f64; 12] = [
    0.317, 1.291, 0.733, 2.613, 1.877, 3.71, 0.093, 5.303, 0.871, 1.137, 2.219, 0.411,
];
const WHOLE: [f64; 12] = [
    2.0, 3.0, 5.0, 1.0, 7.0, 4.0, 11.0, 6.0, 9.0, 8.0, 13.0, 10.0,
];

/// Numbers for all symbols and for `x`, if it is one that has to have a value.
fn points(all: &[&Expr], x: Option<&Expr>, kind: Kind) -> Vec<Point> {
    let mut symbols: Vec<Expr> = Vec::new();
    for s in all.iter().flat_map(|e| e.free_symbols()).chain(x.cloned()) {
        if !symbols.contains(&s) {
            symbols.push(s);
        }
    }
    if symbols.is_empty() {
        return vec![Vec::new()];
    }
    let at = |k: usize, i: usize, s: &Expr| {
        let sign = match (s.is(Fact::Positive), s.is(Fact::Negative)) {
            _ if s.is(Fact::Nonnegative) == Some(true) => 1.0,
            (Some(true), _) => 1.0,
            (_, Some(true)) => -1.0,
            _ if s.is(Fact::Nonpositive) == Some(true) => -1.0,
            _ => 0.0,
        };
        // (every symbol another one)
        let nth = (k + 5 * i) % 12;
        let wanted = [Fact::Even, Fact::Odd, Fact::Prime].map(|f| (f, s.is(f)));
        if s.is(Fact::Integer) == Some(true) {
            let fits = |v: f64| {
                wanted.iter().all(|&(f, w)| {
                    let has = match f {
                        Fact::Even => v % 2.0 == 0.0,
                        Fact::Odd => v % 2.0 == 1.0,
                        _ => [2.0, 3.0, 5.0, 7.0, 11.0, 13.0].contains(&v),
                    };
                    w.is_none_or(|w| w == has)
                })
            };
            let mut all = WHOLE.iter().cycle().skip(nth).take(12).copied();
            let v = all.find(|&v| fits(v)).unwrap_or(2.0);
            let turned = sign == 0.0 && kind == Kind::Any && k % 3 == 1;
            return if sign < 0.0 || turned { -v } else { v };
        }
        let positive = kind == Kind::Positive || kind == Kind::PositiveFirst && k < 3;
        match sign {
            0.0 if positive => POSITIVE[nth],
            0.0 => ANY[nth],
            sign => sign * POSITIVE[nth],
        }
    };
    let one = |k: usize| {
        let numbers = symbols.iter().enumerate().map(|(i, s)| float(at(k, i, s)));
        symbols.iter().cloned().zip(numbers).collect()
    };
    (0..12).map(one).collect()
}

/// For a variable that has no number of its own, as that of an integral.
fn without(x: &Expr, points: Vec<Point>) -> Vec<Point> {
    let mut points: Vec<Point> = points
        .into_iter()
        .map(|at| at.into_iter().filter(|(s, _)| s != x).collect())
        .collect();
    if points.iter().all(Vec::is_empty) {
        points.truncate(1);
    }
    points
}

/// Whether numbers with a point are in it: then 15 digits are all there is.
fn rough(all: &[&Expr]) -> bool {
    fn has(e: &Expr) -> bool {
        e.as_float().is_some() || e.args().iter().any(has)
    }
    all.iter().any(|e| has(e))
}

fn magnitude(v: &Value) -> f64 {
    as_f64(&ctx::fabs(v).real())
}

fn close(a: &Value, b: &Value, rough: bool) -> bool {
    let d = ctx::workprec(200, || ctx::sub(a, b));
    if !ctx::truthy(&d) {
        return true;
    }
    // (as a quotient: doubles end at 1e-308)
    let largest = if magnitude(a) > magnitude(b) { a } else { b };
    let share = ctx::div(&d, largest).map_or(f64::INFINITY, |q| magnitude(&q));
    share < 1e-8 || rough && (share < 1e-6 || magnitude(&d) < 1e-9)
}

/// The value, if it is the same with more digits. What only rounding has left
/// is 0.
fn settled(f: &dyn Fn() -> Got<Value>) -> Got<Value> {
    settled_with(&[(80, 160), (240, 480)], f)
}

fn settled_with(digits: &[(i64, i64)], f: &dyn Fn() -> Got<Value>) -> Got<Value> {
    for &(few, many) in digits {
        let a = ctx::workprec(few, f);
        if let Err(No::Never(_)) = a {
            return a;
        }
        let (Ok(a), Ok(b)) = (a, ctx::workprec(many, f)) else {
            continue;
        };
        // (not in doubles: they end at 1e-308)
        let tiny = |v: &Value, bits: i64| {
            let limit = ctx::workprec(many, || ctx::pow_int(&int(2), &(-bits).into()));
            limit.is_ok_and(|l| magnitude(v) <= magnitude(&l))
        };
        if close(&a, &b, false) {
            return Ok(b);
        }
        if tiny(&a, few * 2 / 3) && tiny(&b, many * 2 / 3) {
            return Ok(int(0));
        }
    }
    Err(No::Here)
}

/// The derivative of `e` by `x`.
fn slope(e: &Expr, x: &Expr, at: &Point) -> Got<Value> {
    let place = Place { at, by: Some(x) };
    let known = settled(&|| match place.dual(e)?.d {
        Slope::Zero => Ok(int(0)),
        Slope::Is(d) => Ok(d),
        Slope::Unknown => Err(No::Never(String::new())),
    });
    match known {
        Err(No::Never(name)) if name.is_empty() => {}
        other => return other,
    }
    // A quotient of differences, so near that 20 digits are right.
    let half = |of: f64| {
        let moved = |sign: f64| {
            let v = at
                .iter()
                .find(|(s, _)| s == x)
                .map_or(int(0), |(_, v)| v.clone());
            let at = with(at, x, ctx::add(&v, &float(sign * of)));
            Ok::<_, No>(self::place(&at).dual(e)?.v)
        };
        let d = ctx::sub(&moved(1.0)?, &moved(-1.0)?);
        Ok(ctx::div(&d, &float(2.0 * of))?)
    };
    settled_with(&[(200, 300)], &|| {
        half(if ctx::prec() == 200 { 1e-12 } else { 1e-13 })
    })
}

/// What to say if an answer is right for some values of the symbols only.
#[derive(Clone, Copy, PartialEq)]
enum Mixed {
    Wrong,
    /// Such answers hold under conditions that SymPy does not tell.
    Unclear,
}

/// Compares the two values of `both`, of the question and of the answer.
fn compare(
    points: &[Point],
    rough: bool,
    mixed: Mixed,
    both: impl Fn(&Point) -> Got<(Value, Value)>,
) -> Verdict {
    const ENOUGH: usize = 6;
    let mut why = No::Here;
    // Of real values of the question, and of others.
    let mut good = [0, 0];
    let mut bad = [None, None];
    for at in points {
        let (expected, found) = match both(at) {
            Ok(both) => both,
            Err(no @ No::Never(_)) => return cannot(no),
            Err(no) => {
                why = no;
                continue;
            }
        };
        let kind = usize::from(ctx::truthy(&Value::Mpf(expected.imag())));
        if close(&expected, &found, rough) {
            good[kind] += 1;
        } else if bad[kind].is_none() {
            bad[kind] = Some(difference(at, expected, found));
        }
        let done = good[0] >= ENOUGH || mixed == Mixed::Wrong && bad[0].is_some();
        if done {
            break;
        }
    }
    let kind = usize::from(good[0] == 0 && bad[0].is_none());
    match (good[kind], bad[kind].take()) {
        (0, None) => cannot(why),
        (points, None) => Verdict::Agrees { points },
        (n, Some(_)) if n > 0 && mixed == Mixed::Unclear => for_some(),
        (_, Some(d)) => Verdict::Contradicted(d),
    }
}

fn for_some() -> Verdict {
    Verdict::CannotTell("it holds for some values of the symbols only".into())
}

fn cannot(why: No) -> Verdict {
    Verdict::CannotTell(match why {
        No::Here => "no value that settles at any point tried".into(),
        No::Never(what) => format!("{what} is not known here"),
    })
}

fn difference(at: &Point, expected: Value, found: Value) -> Difference {
    Difference {
        at: at
            .iter()
            .map(|(s, v)| (s.clone(), as_f64(&v.real())))
            .collect(),
        expected: written(&expected),
        found: written(&found),
    }
}

fn written(v: &Value) -> String {
    // (10 digits, and no point behind a whole number)
    let digits = |x: &Mpf| {
        let text = to_str(x, 10, true, None, None, false);
        text.strip_suffix(".0").map_or(text.clone(), str::to_string)
    };
    let (re, im) = (v.real(), v.imag());
    match ctx::truthy(&Value::Mpf(im.clone())) {
        false => digits(&re),
        true => format!("{} + {}*I", digits(&re), digits(&im)),
    }
}
