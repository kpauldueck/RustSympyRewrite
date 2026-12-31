//! `sympy.polys.orderings`: monomial orders.

use std::cmp::Ordering;

use crate::error::{Kind, raise};

/// A `MonomialOrder`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Order {
    Lex,
    Grlex,
    Grevlex,
    /// `InverseOrder(O)`.
    Inverse(Box<Order>),
    /// `ProductOrder((O, _ItemGetter(indices)), ...)`.
    Product(Vec<(Order, Vec<usize>)>),
}

/// As the only index: all entries but the first (`m[1:]`).
pub const REST: usize = usize::MAX;

/// The entries of `m` at the indices.
fn pick(ix: &[usize], m: &[i64]) -> Vec<i64> {
    match ix {
        [REST] => m[1..].to_vec(),
        ix => ix.iter().map(|i| m[*i]).collect(),
    }
}

impl Order {
    /// `monomial_key(name)`.
    pub fn from_name(name: &str) -> Order {
        match name {
            "lex" => Order::Lex,
            "grlex" => Order::Grlex,
            "grevlex" => Order::Grevlex,
            "ilex" | "igrlex" | "igrevlex" => {
                Order::Inverse(Box::new(Order::from_name(&name[1..])))
            }
            _ => raise(
                Kind::ValueError,
                format!(
                    "supported monomial orderings are 'lex', 'grlex' and 'grevlex', got {name:?}"
                ),
            ),
        }
    }

    /// `str(order)`.
    pub fn name(&self) -> String {
        match self {
            Order::Lex => "lex".into(),
            Order::Grlex => "grlex".into(),
            Order::Grevlex => "grevlex".into(),
            Order::Inverse(o) => format!("i{}", o.name()),
            Order::Product(v) => {
                let parts: Vec<String> = v.iter().map(|(o, _)| o.name()).collect();
                format!("ProductOrder({})", parts.join(", "))
            }
        }
    }

    /// Compares `self(a)` with `self(b)`.
    pub fn cmp(&self, a: &[i64], b: &[i64]) -> Ordering {
        match self {
            Order::Lex => a.cmp(b),
            Order::Grlex => {
                let (s, t): (i64, i64) = (a.iter().sum(), b.iter().sum());
                s.cmp(&t).then_with(|| a.cmp(b))
            }
            Order::Grevlex => {
                let (s, t): (i64, i64) = (a.iter().sum(), b.iter().sum());
                s.cmp(&t).then_with(|| b.iter().rev().cmp(a.iter().rev()))
            }
            Order::Inverse(o) => o.cmp(b, a),
            Order::Product(v) => v
                .iter()
                .map(|(o, ix)| o.cmp(&pick(ix, a), &pick(ix, b)))
                .find(|c| c.is_ne())
                .unwrap_or(Ordering::Equal),
        }
    }

    /// `self(m)`: the `IndexError` for a monomial that is too short for a
    /// product order. ([`Order::cmp`] takes only what passes here.)
    pub fn check(&self, m: &[i64]) {
        match self {
            Order::Inverse(o) => o.check(m),
            Order::Product(v) => {
                for (o, ix) in v {
                    if ix.iter().any(|i| *i != REST && *i >= m.len()) {
                        raise(Kind::IndexError, "tuple index out of range");
                    }
                    o.check(&pick(ix, m));
                }
            }
            Order::Lex | Order::Grlex | Order::Grevlex => {}
        }
    }

    /// `is_global`: whether 1 is the smallest monomial (`None`: a mixed
    /// product order).
    pub fn is_global(&self) -> Option<bool> {
        match self {
            Order::Lex | Order::Grlex | Order::Grevlex => Some(true),
            Order::Inverse(o) => o.is_global().map(|g| !g),
            Order::Product(v) => {
                let first = v.first().map_or(Some(true), |(o, _)| o.is_global());
                v.iter()
                    .all(|(o, _)| o.is_global() == first)
                    .then_some(first)
                    .flatten()
            }
        }
    }
}
