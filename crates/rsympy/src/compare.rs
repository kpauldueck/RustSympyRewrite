//! A second opinion on whether two answers are the same.

use std::time::Duration;

use rsympy_core::{Expr, Tag};

use crate::calc::{equivalent, evalf, exact, expand_trig, rational, simplify, subs_all, to_f64};
use crate::error::{Error, Result};
use crate::value::{attribute, call, call_method, call_with};
use crate::worker::{run, run_within};

/// What [`compare`] finds.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Comparison {
    /// The same for certain: their difference simplifies to 0.
    Equal,
    /// Not the same: the values differ where the variables are these numbers.
    Different(Vec<(Expr, Expr)>),
    /// The values are the same at so many places, but there is no proof. Don't
    /// call such an answer wrong. With 0 places nothing is known: the two
    /// have no real value together at any place that was tried.
    SameValues(usize),
}

/// Whether two expressions are the same, in three grades. [`equivalent`] does
/// what SymPy does, and its `false` can be a right answer that `simplify` doesn't
/// see. This looks at the values first, then for a proof.
///
/// Only real values count, and only where both have one, if there is such a
/// place: `2*log(x)` and `log(x**2)` have the same values, and
/// `(x**2 - 1)/(x - 1)` is equal to `x + 1`.
///
/// It takes longer than [`equivalent`], so ask it when that says `false`. The
/// search for a proof ends after 200 ms at most, with `SameValues`.
///
/// ```
/// use rsympy::{Comparison, compare, equivalent, parse};
///
/// let (a, b) = (parse("tan(x + 1)**2")?, parse("sec(x + 1)**2 - 1")?);
/// assert!(!equivalent(&a, &b)?);
/// assert_eq!(compare(&a, &b)?, Comparison::Equal);
///
/// let Comparison::Different(place) = compare(parse("sqrt(x**2)")?, parse("x")?)? else {
///     panic!("they differ where x is negative");
/// };
/// assert_eq!(place[0].0.to_string(), "x");
///
/// let logs = compare(parse("2*log(x)")?, parse("log(x**2)")?)?;
/// assert!(matches!(logs, Comparison::SameValues(places) if places > 0));
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn compare(a: impl Into<Expr>, b: impl Into<Expr>) -> Result<Comparison> {
    let (a, b) = (a.into(), b.into());
    // (one call: the time limit holds for all of it)
    run(move || compared(a, b))
}

fn compared(a: Expr, b: Expr) -> Result<Comparison> {
    // (an equation has no difference: the error of `equivalent`)
    let (x, y) = (a.clone(), b.clone());
    run(move || Ok(x - y))?;
    // (a decimal has an error of its own)
    let (x, y) = (exact(&a)?, exact(&b)?);
    let (mut same, mut apart) = (0, None);
    for place in places(&x, &y)? {
        match (value(&x, &place)?, value(&y, &place)?) {
            (At::Real(u), At::Real(v)) if differ((u.clone(), v.clone()))? => {
                return Ok(Comparison::Different(place));
            }
            (At::Real(_), At::Real(_)) => same += 1,
            (At::Real(_), At::Complex) | (At::Complex, At::Real(_)) => apart = Some(place),
            _ => {}
        }
    }
    // (`log(x)` and `log(-x)` are never real together)
    if same == 0
        && let Some(place) = apart
    {
        return Ok(Comparison::Different(place));
    }
    // (what takes too long is no proof, and the values are known)
    let proved = equivalent(&a, &b).unwrap_or(false)
        || run_within(PROOF, move || proved(&x, &y)).unwrap_or(false);
    Ok(match proved {
        true => Comparison::Equal,
        false => Comparison::SameValues(same),
    })
}

/// How long to look for a proof that `simplify` doesn't find. Few need more than
/// 10 ms.
const PROOF: Duration = Duration::from_millis(200);

/// By ways of writing that `simplify` alone doesn't try.
fn proved(x: &Expr, y: &Expr) -> Result<bool> {
    let (x, y) = (x.clone(), y.clone());
    let difference = run(move || Ok(x - y))?;
    let zero = Expr::integer(0);
    if simplify(&difference)? == zero {
        return Ok(true);
    }
    for way in ["exp", "cos"] {
        let other = call_method(&difference, "rewrite", [way.into()])?.into_expr()?;
        if simplify(other)? == zero {
            return Ok(true);
        }
    }
    // (last: the tangent of 7x grows)
    Ok(simplify(expand_trig(&difference)?)? == zero)
}

/// Numbers that no formula of a course treats in a special way.
const NUMBERS: [(i64, i64); 9] = [
    (7, 5),
    (-13, 11),
    (3, 7),
    (29, 9),
    (-5, 8),
    (1, 9),
    (53, 6),
    (-41, 9),
    (87, 4),
];
const WHOLE: [i64; 9] = [2, -3, 1, 5, -1, 3, 8, -4, 21];

/// The places where values are compared.
fn places(x: &Expr, y: &Expr) -> Result<Vec<Vec<(Expr, Expr)>>> {
    let mut names = x.free_symbols();
    for s in y.free_symbols() {
        if !names.contains(&s) {
            names.push(s);
        }
    }
    let mut facts = Vec::new();
    for s in &names {
        let is = |fact| Ok::<_, Error>(attribute(s, fact)?.into_bool().unwrap_or(false));
        facts.push((
            is("is_integer")?,
            is("is_nonnegative")?,
            is("is_nonpositive")?,
        ));
    }
    let count = if names.is_empty() { 1 } else { NUMBERS.len() };
    let place = |i: usize| {
        let number = |(j, (whole, positive, negative)): (usize, &(bool, bool, bool))| {
            let at = (i + 4 * j) % NUMBERS.len();
            let mut n = match whole {
                true => WHOLE[at].into(),
                // (other numbers for a tenth variable)
                false => rational(NUMBERS[at].0, NUMBERS[at].1) + rational((j / 9) as i64, 7),
            };
            let below = if *whole { WHOLE[at] } else { NUMBERS[at].0 } < 0;
            if *positive && below || *negative && !below {
                n = -n;
            }
            n
        };
        let numbers = facts.iter().enumerate().map(number);
        names.iter().cloned().zip(numbers).collect()
    };
    Ok((0..count).map(place).collect())
}

/// What an expression is at a place.
enum At {
    Real(Expr),
    /// A number, but none of the real ones.
    Complex,
    /// No number, or an infinite one.
    Nothing,
}

fn value(e: &Expr, place: &[(Expr, Expr)]) -> Result<At> {
    match digits(e, place, 30) {
        Err(Error::TimeLimit) => Err(Error::TimeLimit),
        Err(_) => Ok(At::Nothing),
        Ok(At::Real(v)) => {
            let size = to_f64(v.clone()).unwrap_or(1.0).abs();
            // (0 can come out as 1e-40; then more digits give another number)
            if size > 0.0
                && size < 1e-15
                && let At::Real(better) = digits(e, place, 60)?
                && differ((v.clone(), better))?
            {
                return Ok(At::Real(Expr::integer(0)));
            }
            Ok(if size.is_nan() {
                At::Nothing
            } else {
                At::Real(v)
            })
        }
        Ok(other) => Ok(other),
    }
}

fn digits(e: &Expr, place: &[(Expr, Expr)], digits: i64) -> Result<At> {
    let v = evalf(subs_all(e, place)?, digits as u32)?;
    if v.is_a(Tag::Number) {
        return Ok(At::Real(v));
    }
    let is = |v: &Expr, fact| Ok::<_, Error>(attribute(v, fact)?.into_bool().unwrap_or(false));
    if !is(&v, "is_number")? || !is(&v, "is_finite")? {
        return Ok(At::Nothing);
    }
    // (a real number can come out as `2.0 + 1e-30*I`)
    let chopped =
        call_with("N", [v.into(), digits.into()], [("chop", true.into())])?.into_expr()?;
    Ok(match chopped.is_a(Tag::Number) {
        true => At::Real(chopped),
        false => At::Complex,
    })
}

/// Whether two real numbers are more than rounding apart.
fn differ((u, v): (Expr, Expr)) -> Result<bool> {
    let zero = Expr::integer(0);
    if u == v || u == zero && v == zero {
        return Ok(false);
    }
    let apart = run(move || {
        let sizes = call("Abs", [u.clone().into()])?.into_expr()?
            + call("Abs", [v.clone().into()])?.into_expr()?;
        Ok((u - v) / sizes)
    })?;
    Ok(to_f64(apart)?.abs() > 1e-12)
}
