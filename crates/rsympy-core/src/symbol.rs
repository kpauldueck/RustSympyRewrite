//! `sympy.core.symbol`: `Symbol`, `Dummy` and `Wild`.

use rsympy_num::InOrder;
use std::sync::Arc;

use crate::basic::Pattern;
use crate::ctx;
use crate::error::{ErrorKind, raise};
use crate::expr::{AssumptionKey, Data, Expr, SymbolData, SymbolExtra, WildData, WildProperty};
use crate::facts::{Fact, Kb};
use crate::generated::{ClassId as C, Tag};

/// SymPy draws `Dummy._base_dummy_index` from an unseeded RNG, so it
/// differs between processes; rsympy fixes it.
const BASE_DUMMY_INDEX: u64 = 1_000_000;

/// Known facts as the items of an assumptions dict.
fn keys(assumptions: &[(Fact, bool)]) -> Vec<(AssumptionKey, bool)> {
    let key = |&(f, v): &(Fact, bool)| (AssumptionKey::Fact(f), v);
    assumptions.iter().map(key).collect()
}

fn make(cls: C, name: &str, assumptions: &[(Fact, bool)], dummy_index: Option<u64>) -> Expr {
    make_symbol(cls, name, keys(assumptions), dummy_index, None, None)
}

/// `Symbol.__xnew__(cls, name, **assumptions)` with
/// `Symbol._canonical_assumptions(**assumptions)`. A keyword that is no fact
/// is stored like the others; no rule has anything to say about it.
fn make_symbol(
    cls: C,
    name: &str,
    assumptions_orig: Vec<(AssumptionKey, bool)>,
    dummy_index: Option<u64>,
    wild: Option<Arc<WildData>>,
    extra: Option<Arc<SymbolExtra>>,
) -> Expr {
    let mut facts = vec![];
    let mut other_assumptions = vec![];
    for (k, v) in &assumptions_orig {
        match k {
            AssumptionKey::Fact(f) => facts.push((*f, Some(*v))),
            AssumptionKey::Other(name) => other_assumptions.push((name.clone(), *v)),
        }
    }
    other_assumptions.in_order();
    if !facts.iter().any(|(f, _)| *f == Fact::Commutative) {
        facts.push((Fact::Commutative, Some(true)));
    }
    let kb = Kb::deduced(&facts);
    let data = SymbolData {
        name: Arc::from(name),
        assumptions0: kb,
        assumptions_orig,
        other_assumptions,
        dummy_index,
        wild,
        extra,
    };
    Expr::make_with_kb(cls, Data::Sym(Arc::new(data)), vec![], kb)
}

/// `cls(name, **assumptions)` for a class that Python code derives from
/// `Symbol`; `defaults` are the facts of the class.
pub(crate) fn python_symbol(
    name: &str,
    assumptions: &[(String, bool)],
    extra: SymbolExtra,
    defaults: Kb,
) -> Expr {
    let given = assumptions
        .iter()
        .map(|(k, v)| (AssumptionKey::new(k), *v))
        .collect();
    let extra = Some(Arc::new(extra));
    let e = make_symbol(C::Symbol, name, given, None, None, extra);
    e.merge_kb(defaults);
    e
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

/// `DeferredVector(name, **assumptions)`.
pub fn deferred_vector(name: &str, assumptions: &[(AssumptionKey, bool)]) -> Expr {
    make_symbol(
        C::DeferredVector,
        name,
        assumptions.to_vec(),
        None,
        None,
        None,
    )
}

/// `Symbol(name, **assumptions)` with any keywords.
pub fn symbol_keys(name: &str, assumptions: &[(AssumptionKey, bool)]) -> Expr {
    make_symbol(C::Symbol, name, assumptions.to_vec(), None, None, None)
}

/// `Dummy(name, dummy_index=index, **assumptions)` with any keywords.
pub fn dummy_keys(
    name: Option<&str>,
    index: Option<u64>,
    assumptions: &[(AssumptionKey, bool)],
) -> Expr {
    let new = || {
        let count = ctx::next_dummy_index();
        (BASE_DUMMY_INDEX + count, format!("Dummy_{count}"))
    };
    let (index, default) = index.map_or_else(new, |i| (i, String::new()));
    let name = name.map_or(default, str::to_string);
    let assumptions = assumptions.to_vec();
    make_symbol(C::Dummy, &name, assumptions, Some(index), None, None)
}

/// `Str(name)`.
pub fn str(name: &str) -> Expr {
    Expr::make(C::Str, Data::Str(Arc::from(name)), vec![])
}

/// An object of a subclass of Symbol that adds nothing to it.
pub(crate) fn of_class(cls: C, name: &str, assumptions: &[(Fact, bool)]) -> Expr {
    make(cls, name, assumptions, None)
}

/// `Dummy(name, **assumptions)`.
pub fn dummy(name: Option<&str>, assumptions: &[(Fact, bool)]) -> Expr {
    dummy_keys(name, None, &keys(assumptions))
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
    wild_keys(name, exclude, properties, &keys(assumptions))
}

/// [`wild_with`] with any keywords.
pub fn wild_keys(
    name: &str,
    exclude: Vec<Pattern>,
    properties: Vec<WildProperty>,
    assumptions: &[(AssumptionKey, bool)],
) -> Expr {
    let data = (!exclude.is_empty() || !properties.is_empty()).then(|| {
        Arc::new(WildData {
            exclude,
            properties,
        })
    });
    make_symbol(C::Wild, name, assumptions.to_vec(), None, data, None)
}

/// The node of a `CoordinateSymbol` (see
/// [`crate::diffgeom::coordinate_symbol`]) for a system and an index in it.
pub(crate) fn coordinate_symbol(
    name: &str,
    assumptions: &[(AssumptionKey, bool)],
    (system, index): (Expr, i64),
) -> Expr {
    let extra = SymbolExtra::System { system, index };
    let assumptions = assumptions.to_vec();
    let extra = Some(Arc::new(extra));
    make_symbol(C::CoordinateSymbol, name, assumptions, None, None, extra)
}

/// An object of a class that derives from `Symbol`.
pub fn symbol_subclass(
    cls: C,
    name: &str,
    assumptions: &[(Fact, bool)],
    extra: SymbolExtra,
) -> Expr {
    let extra = Some(Arc::new(extra));
    make_symbol(cls, name, keys(assumptions), None, None, extra)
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
