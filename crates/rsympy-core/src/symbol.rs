//! `sympy.core.symbol`: `Symbol`, `Dummy` and `Wild`.

use std::sync::Arc;

use crate::basic::Pattern;
use crate::ctx;
use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr, OtherAssumption, SymbolData, WildData, WildProperty};
use crate::facts::{Fact, Kb};
use crate::generated::{ClassId as C, Tag};

/// SymPy draws `Dummy._base_dummy_index` from an unseeded RNG, so it
/// differs between processes; rsympy fixes it.
const BASE_DUMMY_INDEX: u64 = 1_000_000;

/// `Symbol._canonical_assumptions(**assumptions)`: the deduced KB and the
/// assumptions as given.
fn canonical(assumptions: &[(Fact, bool)]) -> (Kb, Vec<(Fact, bool)>) {
    let orig = assumptions.to_vec();
    let mut facts: Vec<(Fact, Option<bool>)> =
        assumptions.iter().map(|&(f, v)| (f, Some(v))).collect();
    if !assumptions.iter().any(|(f, _)| *f == Fact::Commutative) {
        facts.push((Fact::Commutative, Some(true)));
    }
    (Kb::deduced(&facts), orig)
}

fn make(cls: C, name: &str, assumptions: &[(Fact, bool)], dummy_index: Option<u64>) -> Expr {
    make_symbol(cls, name, assumptions, dummy_index, None)
}

fn make_symbol(
    cls: C,
    name: &str,
    assumptions: &[(Fact, bool)],
    dummy_index: Option<u64>,
    wild: Option<Arc<WildData>>,
) -> Expr {
    let (kb, orig) = canonical(assumptions);
    let data = SymbolData {
        name: Arc::from(name),
        known_assumptions0: kb,
        assumptions_orig: orig,
        other_assumptions: vec![],
        dummy_index,
        wild,
    };
    Expr::make_with_kb(cls, Data::Sym(Arc::new(data)), vec![], kb)
}

/// `Symbol(name)`.
pub fn symbol(name: &str) -> Expr {
    make(C::Symbol, name, &[], None)
}

/// `Symbol(name, **assumptions)`. Raises `InconsistentAssumptions` for
/// contradictory assumptions, as SymPy does.
pub fn symbol_with(name: &str, assumptions: &[(Fact, bool)]) -> Expr {
    make(C::Symbol, name, assumptions, None)
}

/// `Symbol(name, **assumptions)`, or `Dummy(name, dummy_index=index,
/// **assumptions)`, where the names need not be facts.
pub fn symbol_named(name: &str, index: Option<u64>, assumptions: &[(&str, bool)]) -> Expr {
    let mut known = Vec::new();
    let mut other = Vec::new();
    for (at, &(k, value)) in assumptions.iter().enumerate() {
        match Fact::from_name(k) {
            Some(f) => known.push((f, value)),
            None => other.push(OtherAssumption {
                name: Arc::from(k),
                value,
                at,
            }),
        }
    }
    let cls = if index.is_some() { C::Dummy } else { C::Symbol };
    let (kb, assumptions_orig) = canonical(&known);
    let data = SymbolData {
        name: Arc::from(name),
        known_assumptions0: kb,
        assumptions_orig,
        other_assumptions: other,
        dummy_index: index,
        wild: None,
    };
    Expr::make_with_kb(cls, Data::Sym(Arc::new(data)), vec![], kb)
}

/// `Str(name)`.
pub fn str(name: &str) -> Expr {
    Expr::make(C::Str, Data::Str(Arc::from(name)), vec![])
}

/// `Dummy(name, **assumptions)`.
pub fn dummy(name: Option<&str>, assumptions: &[(Fact, bool)]) -> Expr {
    let count = ctx::next_dummy_index();
    let name = match name {
        Some(n) => n.to_string(),
        None => format!("Dummy_{count}"),
    };
    make(C::Dummy, &name, assumptions, Some(BASE_DUMMY_INDEX + count))
}

/// `Dummy(name, dummy_index=index, **assumptions)`.
pub fn dummy_with_index(name: &str, index: u64, assumptions: &[(Fact, bool)]) -> Expr {
    make(C::Dummy, name, assumptions, Some(index))
}

/// `Symbol.as_dummy()`: a Dummy of the same name, with none of the
/// assumptions but non-commutativity.
pub fn as_dummy(e: &Expr) -> Expr {
    let name = e.name().expect("a Symbol has a name");
    if e.is_commutative() == Some(false) {
        dummy(Some(name), &[(Fact::Commutative, false)])
    } else {
        dummy(Some(name), &[])
    }
}

/// `Wild(name, **assumptions)` with no `exclude` or `properties`.
pub fn wild(name: &str, assumptions: &[(Fact, bool)]) -> Expr {
    make(C::Wild, name, assumptions, None)
}

/// `Wild(name, exclude=exclude, properties=properties, **assumptions)`.
pub fn wild_with(
    name: &str,
    exclude: Vec<Pattern>,
    properties: Vec<WildProperty>,
    assumptions: &[(Fact, bool)],
) -> Expr {
    let data = (!exclude.is_empty() || !properties.is_empty()).then(|| {
        Arc::new(WildData {
            exclude,
            properties,
        })
    });
    make_symbol(C::Wild, name, assumptions, None, data)
}

/// `Symbol._eval_subs(old, new)`: a symbol is a power with exponent 1 when
/// `old` is a power, so `x.subs(x**2, y)` can give `sqrt(y)` for a
/// positive `x`.
pub(crate) fn eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    if old.is_Pow() {
        let p = crate::power::pow_with(e, &crate::numbers::s::one(), false);
        return crate::power::eval_subs(&p, old, new);
    }
    None
}

/// `Symbol._sanitize`: converts `(name, value)` keyword assumptions,
/// rejecting unknown names the way `_filter_assumptions` would ignore them.
pub fn parse_assumptions(kwargs: &[(&str, Option<bool>)]) -> Vec<(Fact, bool)> {
    let mut out = Vec::new();
    for &(k, v) in kwargs {
        let Some(f) = Fact::from_name(k) else {
            raise(
                ErrorKind::TypeError,
                format!("unexpected keyword argument '{k}'"),
            );
        };
        match v {
            None if f == Fact::Commutative => raise(
                ErrorKind::ValueError,
                "commutativity must be True or False.",
            ),
            None => {}
            Some(b) => out.push((f, b)),
        }
    }
    out
}

/// `uniquely_named_symbol(name, expr)`: `Symbol(name)`, with a number added
/// or increased while `expr` has a symbol or function of that name.
pub fn uniquely_named_symbol(name: &str, expr: &Expr) -> Expr {
    let taken: Vec<String> = expr
        .preorder()
        .iter()
        .filter(|e| e.is_a(Tag::Symbol) || e.is_a(Tag::AppliedUndef))
        .filter_map(|e| e.name().map(str::to_string))
        .collect();
    let mut name = name.to_string();
    while taken.contains(&name) {
        // numbered_string_incr
        let stem = name.trim_end_matches(|c: char| c.is_ascii_digit()).len();
        let number = match &name[stem..] {
            "" => 0,
            digits => digits.parse::<u64>().map_or_else(
                |_| crate::error::not_ported("a symbol name with a huge number"),
                |n| n + 1,
            ),
        };
        name.truncate(stem);
        name.push_str(&number.to_string());
    }
    symbol(&name)
}
