//! Sums of many terms that come one by one.
//!
//! `a + b + c + ...` makes each partial sum on its way, and `Add.flatten`
//! takes a partial sum apart, sorts it and puts it together again: for 5,000
//! terms that is 12 million terms. Most of them are plain, so that nothing can
//! happen to them but that two with the same factors become one:
//!
//! - [`append`] puts one more plain term into its place in a long sum;
//! - [`Terms`] keeps plain terms until all of them are there.
//!
//! Both give what `Add.flatten` gives step by step, or nothing at all.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashSet;

use crate::compare::compare;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};

/// Shorter sums are as fast the usual way.
const LONG: usize = 64;
/// The sums that grow at the same time.
const MOST_OPEN: usize = 4;

/// A long sum that got a term lately, of plain terms in strict order.
struct Open {
    sum: Expr,
    /// The [`key`] of each term but the number in front.
    keys: HashSet<u64>,
}

thread_local! {
    /// The latest one last.
    static OPEN: RefCell<Vec<Open>> = const { RefCell::new(Vec::new()) };
}

/// Forgets the sums that grow.
pub(crate) fn forget() {
    drop(OPEN.take());
}

/// A factor that stays as it is when the number in front of it changes.
fn is_plain_factor(e: &Expr) -> bool {
    !(e.info().area
        || e.is_Number()
        || e.is_Mul()
        || e.is_Order()
        || matches!(e.cls(), C::AccumulationBounds | C::ComplexInfinity)
        || e.is_a(Tag::Relational)
        || !e.is_a(Tag::Expr)
        || e.python().is_some()
        // (`2**3` and `2**(-1/2)` are looked at again)
        || e.is_Pow() && e.arg(0).is_Number())
}

/// `is_Rational or is_Float`.
fn is_usual_number(e: &Expr) -> bool {
    e.is_Rational() || e.is_Float()
}

/// The number in front of a term, if it is written, and the factors.
fn factors(e: &Expr) -> (Option<&Expr>, &[Expr]) {
    if !e.is_Mul() {
        return (None, std::slice::from_ref(e));
    }
    match e.args() {
        [c, rest @ ..] if is_usual_number(c) => (Some(c), rest),
        all => (None, all),
    }
}

/// A hash of the factors of a plain term, without the number in front:
/// `Add.flatten` adds up the numbers of terms that agree in the rest. `None`
/// if the term is not plain.
fn key(e: &Expr) -> Option<u64> {
    if e.info().area || e.is_Add() || e.is_commutative() != Some(true) {
        return None;
    }
    let (c, rest) = factors(e);
    // (`2*(x + y)` stays as it is as well)
    let one_sum = rest.len() == 1 && c.is_some() && rest[0].is_Add() && !rest[0].info().area;
    let plain = one_sum || rest.iter().all(is_plain_factor);
    if !plain
        || rest.is_empty()
        || c.is_some_and(|c| matches!(c.cls(), C::One | C::Zero) || is_float_zero(c))
        || e.is_Mul() && (e.args().len() < 2 || e.python().is_some())
    {
        return None;
    }
    let mix = |h: u64, a: &Expr| {
        (h.rotate_left(5) ^ a.hash_value()).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95)
    };
    Some(rest.iter().fold(rest.len() as u64, mix))
}

fn is_float_zero(e: &Expr) -> bool {
    e.is_Float() && e.is_zero() == Some(true)
}

impl Open {
    /// `sum`, if it is one that `Add.flatten` makes of plain terms.
    fn of(sum: &Expr) -> Option<Open> {
        if sum.info().area || sum.python().is_some() || sum.is_commutative() != Some(true) {
            return None;
        }
        let terms = &sum.args()[usize::from(has_number(sum))..];
        let mut keys = HashSet::with_capacity(2 * terms.len());
        let new = terms.iter().all(|t| key(t).is_some_and(|k| keys.insert(k)));
        let sorted = terms.is_sorted_by(|a, b| compare(a, b) == Ordering::Less);
        (new && sorted).then(|| Open {
            sum: sum.clone(),
            keys,
        })
    }

    /// The sum with one more term.
    fn add(&mut self, t: &Expr) -> Option<Expr> {
        let old = self.sum.args();
        let first = usize::from(has_number(&self.sum));
        let mut args = Vec::with_capacity(old.len() + 1);
        if is_usual_number(t) {
            let mut c = t.clone();
            if first == 1 {
                c = crate::ops::add(&old[0], t);
            }
            if is_float_zero(&c) {
                return None;
            }
            if !c.is_cls(C::Zero) {
                args.push(c);
            }
            args.extend_from_slice(&old[first..]);
            return Some(self.now(args));
        }
        let k = key(t)?;
        args.extend_from_slice(old);
        let mut t = t.clone();
        if !self.keys.insert(k) {
            let place = args[first..]
                .iter()
                .position(|a| factors(a).1 == factors(&t).1)?;
            let other = args.remove(first + place);
            t = crate::add::add(vec![other, t]);
            if t.is_cls(C::Zero) {
                self.keys.remove(&k);
                return Some(self.now(args));
            }
            if key(&t) != Some(k) {
                return None;
            }
        }
        let place = args[first..].binary_search_by(|a| compare(a, &t)).err()?;
        args.insert(first + place, t);
        Some(self.now(args))
    }

    fn now(&mut self, args: Vec<Expr>) -> Expr {
        self.sum = crate::add::from_args(args, Some(Some(true)));
        self.sum.clone()
    }
}

fn has_number(sum: &Expr) -> bool {
    sum.args().first().is_some_and(is_usual_number)
}

/// `Add(a, b)` if one is a long sum of plain terms and the other a plain term.
pub(crate) fn append(a: &Expr, b: &Expr) -> Option<Expr> {
    let long = |e: &Expr| e.is_Add() && e.args().len() >= LONG;
    let (sum, t) = match (long(a), long(b)) {
        (true, false) => (a, b),
        (false, true) => (b, a),
        _ => return None,
    };
    if t.is_cls(C::Zero) || !is_usual_number(t) && key(t).is_none() {
        return None;
    }
    let known = OPEN.with_borrow_mut(|open| {
        let place = open.iter().position(|o| o.sum.ptr_eq(sum))?;
        Some(open.remove(place))
    });
    // (what fails in between is forgotten)
    let mut grown = known.or_else(|| Open::of(sum))?;
    let value = grown.add(t)?;
    let old = OPEN.with_borrow_mut(|open| {
        let old = (open.len() == MOST_OPEN).then(|| open.remove(0));
        open.push(grown);
        old
    });
    drop(old);
    Some(value)
}

/// Plain terms that are to be added one after the other.
#[derive(Default)]
pub(crate) struct Terms(Vec<Expr>);

impl Terms {
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// Takes one more term, if it is plain: adding it can neither fail nor
    /// have any effect but on the sum.
    pub(crate) fn take(&mut self, t: &Expr) -> bool {
        // (`2*(x + y)` is a sum again as soon as its number is 1)
        let has_sum = |t: &Expr| t.args().last().is_some_and(Expr::is_Add);
        let plain = is_usual_number(t) && !is_float_zero(t)
            || key(t).is_some() && !(t.is_Mul() && has_sum(t));
        if plain {
            rsympy_num::limit::tick();
            self.0.push(t.clone());
        }
        plain
    }

    /// Their sum; none are left.
    pub(crate) fn sum(&mut self) -> Expr {
        let terms = std::mem::take(&mut self.0);
        let steps = || {
            let sum = terms.iter().cloned().reduce(|a, b| crate::ops::add(&a, &b));
            sum.unwrap_or_else(crate::numbers::s::zero)
        };
        if terms.len() < 8 {
            return steps();
        }
        let sum = crate::add::add(terms.clone());
        // (`0.5*x - 0.5*x + x` is `x`, all at once it is `1.0*x`)
        let has_float = |t: &Expr| t.is_Float() || t.is_Mul() && t.arg(0).is_Float();
        if terms.iter().any(has_float) && (!sum.is_Add() || sum.args().len() < terms.len()) {
            return steps();
        }
        // (equal ones keep the order in which they came, which differs)
        let args = &sum.args()[usize::from(has_number(&sum))..];
        if sum.is_Add() && !args.is_sorted_by(|a, b| compare(a, b) == Ordering::Less) {
            return steps();
        }
        sum
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::functions::call;
    use crate::numbers::s;
    use crate::ops;

    /// Term by term, all at once and with `Add.flatten` for each step.
    pub(crate) fn sums_as_step_by_step() {
        let mut seed = 11u64;
        let mut random = move |below: u64| {
            seed = (seed.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        let names = ["x", "y", "z", "a_1", "B"].map(crate::symbol::symbol);
        let dummy = crate::symbol::dummy(Some("x"), &[]);
        let mut appended = 0;
        for round in 0..60 {
            // (few kinds of terms, so that they meet, or many)
            let powers = [3, 9, 30][round % 3];
            let mut term = || {
                let x = names[random(5) as usize].clone();
                let y = names[random(5) as usize].clone();
                let n = Expr::integer(random(powers) as i64);
                let mut c = Expr::rational(random(9) as i64 - 4, 1 + random(3) as i64);
                if round % 5 == 4 && random(4) == 0 {
                    c = crate::evalf::evalf(&c, 15);
                }
                let power = ops::pow(&x, &n);
                match random(18) {
                    0 => c,
                    1 => ops::mul(&c, &call(C::Sin, vec![ops::mul(&n, &x)])),
                    2 => ops::mul(&c, &call(C::Exp, vec![ops::add(&n, &x)])),
                    3 => ops::mul(
                        &c,
                        &ops::pow(&Expr::integer(2), &ops::div(&n, &Expr::integer(3))),
                    ),
                    4 => ops::mul(&c, &s::imaginary_unit()),
                    5 => ops::mul(&c, &ops::add(&power, &y)),
                    6 => crate::mul::mul_with(vec![c, ops::add(&x, &y)], false),
                    7 => crate::mul::mul_with(
                        vec![c, crate::mul::mul_with(vec![n, x], false)],
                        false,
                    ),
                    8 => ops::mul(&c, &dummy),
                    9 => ops::mul(&c, &ops::pow(&x, &y)),
                    10 => ops::mul(&s::pi(), &power),
                    _ => ops::mul(
                        &ops::mul(&c, &power),
                        &ops::pow(&y, &Expr::integer(random(4) as i64)),
                    ),
                }
            };
            let mut all: Vec<Expr> = (0..260).map(|_| term()).collect();
            if round % 2 == 0 {
                all.retain(|t| Terms::default().take(t));
            }
            let mut sum = all[0].clone();
            for t in &all[1..] {
                let usual = crate::add::new_add(vec![sum.clone(), t.clone()], true);
                if let Some(new) = append(&sum, t) {
                    appended += 1;
                    assert_eq!(format!("{new:?}"), format!("{usual:?}"), "{sum:?} + {t:?}");
                    assert_eq!(new.hash_value(), usual.hash_value());
                    sum = if new.hash_value() % 5 != 0 {
                        new
                    } else {
                        usual
                    };
                } else {
                    sum = usual;
                }
            }
            // all of the plain ones
            let mut terms = Terms::default();
            let plain: Vec<_> = all.iter().filter(|t| terms.take(t)).collect();
            let steps = plain.into_iter().fold(s::zero(), |a, b| {
                crate::add::new_add(vec![a, b.clone()], true)
            });
            assert_eq!(format!("{:?}", terms.sum()), format!("{steps:?}"));
        }
        assert!(appended > 2000, "{appended}");
    }
}
