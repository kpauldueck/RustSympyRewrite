//! `expand` of polynomials in symbols, by monomials.
//!
//! `Expr.expand` multiplies sums out term by term, each an expression, and
//! goes over the whole result for every hint. For sums, products and integer
//! powers of symbols and rational numbers the outcome is known beforehand:
//! the sum of its monomials in canonical order. [`expand`] adds these up as
//! packed exponents and makes each term once. It answers only for objects
//! as the constructors make them; for the others (`evaluate=False`) what the
//! hints leave alone matters.

use std::cmp::Ordering;

use rsympy_num::{HashMap, Rational};

use crate::compare::{compare, sort_args};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;

/// The highest power of a sum that is multiplied out here.
const MOST: i64 = 256;

/// Which powers the hints multiply out.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Powers {
    /// (`multinomial` is on.)
    Expand,
    /// With `mul` alone a power of a sum stays: no answer from here.
    Refuse,
}

/// The polynomial `e` multiplied out, or `None` if `e` is anything else.
pub(crate) fn expand(e: &Expr, powers: Powers) -> Option<Expr> {
    if !(e.is_Add() || e.is_Mul() || e.is_Pow()) {
        return None;
    }
    if !crate::ctx::evaluate() || !crate::ctx::distribute() {
        return None;
    }
    let mut scan = Scan {
        symbols: Vec::new(),
        powers,
    };
    let of = scan.degree(e)?;
    let bits = i64::BITS - of.degree.leading_zeros();
    if bits as usize * scan.symbols.len() > 128 {
        return None;
    }
    let packing = Packing {
        symbols: scan.symbols,
        bits,
    };
    let terms = packing.terms(e)?;
    if of.expanded {
        return Some(e.clone());
    }
    Some(packing.sum(terms))
}

struct Degree {
    /// At least the degree of the polynomial, and of all it is made of.
    degree: i64,
    /// Nothing is left to multiply out.
    expanded: bool,
}

struct Scan {
    symbols: Vec<Expr>,
    powers: Powers,
}

fn is_symbol(e: &Expr) -> bool {
    (e.is_cls(C::Symbol) || e.is_cls(C::Dummy))
        && e.python().is_none()
        && e.is_commutative() == Some(true)
}

/// Whether the args are in canonical order, behind at most one number.
fn in_order(args: &[Expr]) -> bool {
    let rest = &args[usize::from(args[0].is_Rational())..];
    !rest.is_empty()
        && !rest.iter().any(Expr::is_Rational)
        && rest
            .windows(2)
            .all(|w| compare(&w[0], &w[1]) == Ordering::Less)
}

/// The exponent of a power with one that is an integer above 1.
fn exponent(e: &Expr) -> Option<i64> {
    let n = e.arg(1);
    let n = if n.is_Integer() { n.p().as_i64()? } else { 0 };
    (n > 1).then_some(n)
}

impl Scan {
    fn degree(&mut self, e: &Expr) -> Option<Degree> {
        if e.as_rational().is_some() {
            return Some(Degree {
                degree: 0,
                expanded: true,
            });
        }
        if is_symbol(e) {
            if !self.symbols.contains(e) {
                if self.symbols.len() == 64 {
                    return None;
                }
                self.symbols.push(e.clone());
            }
            return Some(Degree {
                degree: 1,
                expanded: true,
            });
        }
        if e.is_Pow() {
            let (b, n) = (e.arg(0), exponent(e)?);
            let sum = b.is_Add();
            if !(sum && n <= MOST && self.powers == Powers::Expand || is_symbol(b)) {
                return None;
            }
            return Some(Degree {
                degree: self.degree(b)?.degree.checked_mul(n)?,
                expanded: !sum,
            });
        }
        if e.args().len() < 2 || !(e.is_Add() || e.is_Mul()) || !in_order(e.args()) {
            return None;
        }
        let mut of = Degree {
            degree: 0,
            expanded: true,
        };
        for a in e.args() {
            if a.is_cls(C::Zero) || e.is_Mul() && a.is_cls(C::One) {
                return None;
            }
            if a.cls() == e.cls() {
                return None;
            }
            let d = self.degree(a)?;
            of.expanded &= d.expanded && !(e.is_Mul() && a.is_Add());
            of.degree = if e.is_Mul() {
                of.degree.checked_add(d.degree)?
            } else {
                of.degree.max(d.degree)
            };
        }
        if e.is_Mul() {
            let bases = || {
                let base = |a: &'_ Expr| {
                    if a.is_Pow() {
                        a.arg(0).clone()
                    } else {
                        a.clone()
                    }
                };
                e.args().iter().map(base)
            };
            // (as many comparisons as pairs, and there are few args)
            if e.args().len() > 32
                || bases()
                    .enumerate()
                    .any(|(i, b)| bases().skip(i + 1).any(|c| b == c))
            {
                return None;
            }
        }
        Some(of)
    }
}

type Terms = Vec<(u128, Rational)>;

/// Monomials as numbers, with `bits` bits for the exponent of each symbol.
struct Packing {
    symbols: Vec<Expr>,
    bits: u32,
}

impl Packing {
    /// The terms of what [`Scan::degree`] went over; `None` if a sum holds
    /// the same monomial twice.
    fn terms(&self, e: &Expr) -> Option<Terms> {
        if let Some(q) = e.as_rational() {
            return Some(vec![(0, q)]);
        }
        let one = || Rational::from(1);
        if let Some(i) = self.symbols.iter().position(|v| v == e) {
            return Some(vec![(1 << (i as u32 * self.bits), one())]);
        }
        if e.is_Pow() {
            let n = exponent(e)?;
            let base = self.terms(e.arg(0))?;
            if let [(m, c)] = &base[..] {
                // (the power of a symbol)
                return Some(vec![(m * n as u128, c.clone())]);
            }
            let mut power = base.clone();
            for _ in 1..n {
                power = product(&power, &base);
            }
            return Some(power);
        }
        if e.is_Mul() {
            let mut factors = Vec::with_capacity(e.args().len());
            let mut single = (0, one());
            for a in e.args() {
                let mut t = self.terms(a)?;
                if t.len() == 1 {
                    let (m, c) = t.pop().expect("one term");
                    single.0 += m;
                    if !a.is_Symbol() {
                        single.1 = &single.1 * &c;
                    }
                } else {
                    factors.push(t);
                }
            }
            let mut all = vec![single];
            for f in factors {
                all = product(&f, &all);
            }
            return Some(all);
        }
        let mut sum = Sum::with_capacity(e.args().len());
        let mut own = 0;
        let mut others = Vec::new();
        for a in e.args() {
            let t = self.terms(a)?;
            if let [(m, c)] = &t[..] {
                sum.add(*m, c.clone());
                own += 1;
            } else {
                others.push(t);
            }
        }
        if sum.terms.len() != own {
            return None;
        }
        for (m, c) in others.into_iter().flatten() {
            sum.add(m, c);
        }
        Some(sum.done())
    }

    /// The expression with these terms.
    fn sum(&self, terms: Terms) -> Expr {
        let mut powers: Vec<Vec<Expr>> = vec![Vec::new(); self.symbols.len()];
        let mut args: Vec<Expr> = Vec::with_capacity(terms.len());
        let mut constant = None;
        for (m, c) in terms {
            if m == 0 {
                constant = Some(c);
            } else {
                args.push(self.term(m, c, &mut powers));
            }
        }
        sort_args(&mut args);
        if let Some(c) = constant {
            args.insert(0, Expr::from_rational(&c));
        }
        match args.len() {
            0 => s::zero(),
            1 => args.swap_remove(0),
            _ => crate::add::from_args(args, Some(Some(true))),
        }
    }

    fn term(&self, m: u128, c: Rational, powers: &mut [Vec<Expr>]) -> Expr {
        let mask = (1u128 << self.bits) - 1;
        let mut args = Vec::with_capacity(self.symbols.len() + 1);
        for (i, v) in self.symbols.iter().enumerate() {
            let n = (m >> (i as u32 * self.bits) & mask) as usize;
            if n == 0 {
                continue;
            }
            // each power is made once
            let known = &mut powers[i];
            while known.len() < n {
                let k = known.len() as i64 + 1;
                known.push(match k {
                    1 => v.clone(),
                    k => crate::power::pow(v, &Expr::integer(k)),
                });
            }
            args.push(known[n - 1].clone());
        }
        sort_args(&mut args);
        if c != Rational::from(1) {
            args.insert(0, Expr::from_rational(&c));
        }
        match args.len() {
            1 => args.swap_remove(0),
            _ => crate::mul::from_args(args, Some(Some(true))),
        }
    }
}

/// A sum of terms, by monomial.
struct Sum {
    terms: Terms,
    at: HashMap<u128, usize>,
}

impl Sum {
    fn with_capacity(n: usize) -> Sum {
        Sum {
            terms: Vec::with_capacity(n),
            at: HashMap::with_capacity_and_hasher(n, Default::default()),
        }
    }

    fn add(&mut self, m: u128, c: Rational) {
        match self.at.entry(m) {
            std::collections::hash_map::Entry::Occupied(at) => {
                let old = &mut self.terms[*at.get()].1;
                *old = &*old + &c;
            }
            std::collections::hash_map::Entry::Vacant(at) => {
                at.insert(self.terms.len());
                self.terms.push((m, c));
            }
        }
    }

    /// The terms that are not zero.
    fn done(mut self) -> Terms {
        self.terms.retain(|(_, c)| !c.is_zero());
        self.terms
    }
}

fn product(a: &Terms, b: &Terms) -> Terms {
    if let [(m, c)] = &b[..] {
        return a.iter().map(|(n, d)| (m + n, c * d)).collect();
    }
    let mut sum = Sum::with_capacity(a.len() + b.len());
    for (m, c) in a {
        rsympy_num::limit::steps(b.len());
        for (n, d) in b {
            sum.add(m + n, c * d);
        }
    }
    sum.done()
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::functions::Hints;

    fn parse(s: &str) -> Expr {
        crate::sympify::sympify_str(s, true)
    }

    /// `expand` the long way: the hint `force` keeps this module out.
    fn slowly(e: &Expr) -> Expr {
        e.expand(true, &Hints::flags(&[("force", false)]))
    }

    pub(crate) fn same_as_by_hints() {
        let mut state = 17u64;
        let mut random = |n: u64| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) % n
        };
        let mut done = 0;
        for _ in 0..600 {
            let mut parts: Vec<String> = ["x", "y", "z", "3", "-2", "1/2", "x**2", "n", "-1"]
                .map(String::from)
                .to_vec();
            for _ in 0..2 + random(6) {
                let mut pick = || parts[random(parts.len() as u64) as usize].clone();
                let (a, b, c) = (pick(), pick(), pick());
                parts.push(match random(5) {
                    0 | 1 => format!("({a} + {b})"),
                    2 => format!("({a} + {b} - {c})"),
                    3 => format!("({a})*({b})"),
                    _ => format!("({a})**{}", 2 + random(3)),
                });
            }
            let e = parse(parts.last().expect("a part"));
            let slow = slowly(&e);
            assert_eq!(e.expand(true, &Hints::default()), slow, "{e}");
            if let Some(fast) = expand(&e, Powers::Expand) {
                assert!(crate::memo::same(&fast, &slow), "{e}: {fast}, {slow}");
                let sorted = |e: &Expr| format!("{:?}", e.args());
                assert_eq!(sorted(&fast), sorted(&slow), "{e}");
                done += 1;
            }
            if let Some(fast) = expand(&e, Powers::Refuse) {
                let slow = e.expand(
                    true,
                    &Hints::flags(&[("force", false), ("multinomial", false)]),
                );
                assert!(crate::memo::same(&fast, &slow), "{e}: {fast}, {slow}");
            }
        }
        assert!(done > 300, "{done}");
    }

    pub(crate) fn leaves_what_is_not_evaluated() {
        for s in [
            "Add(x, x, evaluate=False)",
            "Mul(y, x, evaluate=False)",
            "Mul(x, x**2, evaluate=False)",
            "Add(Mul(2, x), Mul(3, x), evaluate=False)",
            "Mul(1, x, evaluate=False)",
            "Pow(x, 1, evaluate=False)",
            "Add(x, 2, 3, evaluate=False)",
        ] {
            assert!(expand(&parse(s), Powers::Expand).is_none(), "{s}");
        }
    }
}
