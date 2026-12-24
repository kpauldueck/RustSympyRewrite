//! `sympy.tensor.indexed`: `Idx`, `IndexedBase` and `Indexed`.
//!
//! All three are ordinary [`Expr`] nodes:
//!
//! - `Idx(label)` or `Idx(label, Tuple(lower, upper))`: make one with
//!   [`idx`] (or [`idx_named`]), read it with [`lower`] and [`upper`];
//! - `IndexedBase(label)` or `IndexedBase(label, Tuple(*shape))`: make one
//!   with [`indexed_base`] or [`indexed_base_with`];
//! - `Indexed(base, i, j, ...)`: `A[i, j]` is [`getitem`]`(&a, &[i, j])`,
//!   and [`indexed`] is the class called directly. [`base`], [`indices`],
//!   [`rank`], [`shape`] and [`ranges`] are its properties.
//!
//! ```
//! use rsympy_core::tensor::indexed::{getitem, idx_named, indexed_base};
//! let (i, j) = (idx_named("i", None), idx_named("j", None));
//! let a = indexed_base("A", &[]);
//! assert_eq!(getitem(&a, &[i, j]).to_string(), "A[i, j]");
//! ```
//!
//! What an `IndexedBase` keeps outside its args (its own assumptions where
//! they are not its label's, `offset` and `strides`) is in
//! [`IndexedBaseData`]; `func(*args)` loses it, as in SymPy.

use std::sync::Arc;

use rsympy_num::Int;

use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::facts::{Fact, Kb};
use crate::functions::call;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::relational;
use crate::symbol;

/// The attributes of an `IndexedBase` that are not in its args.
#[derive(Clone, Debug)]
pub struct IndexedBaseData {
    /// `_assumptions`, part of `_hashable_content`. `None` when they are
    /// the ones the label has.
    pub assumptions0: Option<Kb>,
    /// `_offset`.
    pub offset: Expr,
    /// `_strides`.
    pub strides: Strides,
}

/// `IndexedBase.strides`.
#[derive(Clone, Debug, Default, PartialEq)]
pub enum Strides {
    #[default]
    None,
    /// `'C'` or `'F'`.
    Str(String),
    Tuple(Vec<Expr>),
}

impl PartialEq for IndexedBaseData {
    /// `offset` and `strides` are no part of `_hashable_content`.
    fn eq(&self, other: &IndexedBaseData) -> bool {
        self.assumptions0 == other.assumptions0
    }
}

impl Eq for IndexedBaseData {}

impl std::hash::Hash for IndexedBaseData {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.assumptions0.hash(state);
    }
}

fn index_exception(msg: impl Into<String>) -> ! {
    raise(ErrorKind::IndexException, msg)
}

// ---------------------------------------------------------------------------
// Idx

/// `Idx('name', range)`: the name becomes an integer Symbol.
pub fn idx_named(name: &str, range: Option<&Expr>) -> Expr {
    idx(&symbol::symbol_with(name, &[(Fact::Integer, true)]), range)
}

/// `Idx(label, range)`. The range is a dimension or a `Tuple(lower, upper)`.
pub fn idx(label: &Expr, range: Option<&Expr>) -> Expr {
    if label.is_Number() {
        if label.is_integer() != Some(true) {
            raise(ErrorKind::TypeError, "Index is not an integer number.");
        }
        return label.clone();
    }
    if label.is_integer() != Some(true) {
        raise(
            ErrorKind::TypeError,
            "Idx object requires an integer label.",
        );
    }
    let Some(range) = range else {
        return raw(C::Idx, vec![label.clone()]);
    };
    if range.is_cls(C::Tuple) {
        if range.args().len() != 2 {
            raise(
                ErrorKind::ValueError,
                format!(
                    "Idx range tuple must have length 2, but got {}",
                    range.args().len()
                ),
            );
        }
        for bound in range.args() {
            if bound.is_integer() == Some(false)
                && !bound.is_cls(C::Infinity)
                && !bound.is_cls(C::NegativeInfinity)
            {
                raise(ErrorKind::TypeError, "Idx object requires integer bounds.");
            }
        }
        return raw(C::Idx, vec![label.clone(), range.clone()]);
    }
    if range.is_a(Tag::Expr) {
        if !range.is_cls(C::Infinity) && range.is_integer() == Some(false) {
            raise(
                ErrorKind::TypeError,
                "Idx object requires an integer dimension.",
            );
        }
        let upper = ops::sub(range, &s::one());
        return raw(
            C::Idx,
            vec![label.clone(), raw(C::Tuple, vec![s::zero(), upper])],
        );
    }
    if crate::parsing::has_attribute(range, "__getitem__") {
        not_ported(format!("Idx with a {} as range", range.class_name()));
    }
    if range.truthy() {
        raise(
            ErrorKind::TypeError,
            "The range must be an ordered iterable or integer SymPy expression.",
        );
    }
    raw(C::Idx, vec![label.clone()])
}

/// `Idx.lower`.
pub fn lower(i: &Expr) -> Option<&Expr> {
    i.args().get(1).map(|r| r.arg(0))
}

/// `Idx.upper`.
pub fn upper(i: &Expr) -> Option<&Expr> {
    i.args().get(1).map(|r| r.arg(1))
}

/// `Idx.name`.
pub fn idx_name(i: &Expr) -> String {
    match i.arg(0) {
        label if label.is_Symbol() => label.name().expect("a Symbol").to_string(),
        label => label.to_string(),
    }
}

// ---------------------------------------------------------------------------
// IndexedBase

/// The keyword arguments of `IndexedBase`.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// `Some`, even if empty, for any `shape` but `None`.
    pub shape: Option<Vec<Expr>>,
    /// The assumptions, as given (`None` too).
    pub assumptions: Vec<(Fact, Option<bool>)>,
    /// `S.Zero` when not given.
    pub offset: Option<Expr>,
    pub strides: Strides,
}

/// `IndexedBase('name', **assumptions)`.
pub fn indexed_base(name: &str, assumptions: &[(Fact, bool)]) -> Expr {
    indexed_base_named(
        name,
        Options {
            assumptions: assumptions.iter().map(|&(f, v)| (f, Some(v))).collect(),
            ..Options::default()
        },
    )
}

/// `IndexedBase('name', shape, offset=..., strides=..., **assumptions)`.
pub fn indexed_base_named(name: &str, options: Options) -> Expr {
    let kw: Vec<(&str, Option<bool>)> = options
        .assumptions
        .iter()
        .map(|&(f, v)| (f.name(), v))
        .collect();
    let label = symbol::symbol_with(name, &symbol::parse_assumptions(&kw));
    new(label, options)
}

/// `IndexedBase(label, shape, offset=..., strides=..., **assumptions)`.
pub fn indexed_base_with(label: &Expr, mut options: Options) -> Expr {
    if label.is_a(Tag::Symbol) {
        // assumptions = label._merge(assumptions)
        let mut base = label.assumptions_kb().items(false);
        for &(f, v) in &options.assumptions {
            match base.iter_mut().find(|(g, _)| *g == f) {
                Some((_, old)) if *old != v => raise(
                    ErrorKind::InconsistentAssumptions,
                    format!("non-matching assumptions for {}", f.name()),
                ),
                Some(_) => {}
                None => base.push((f, v)),
            }
        }
        options.assumptions = base;
    } else if super::is_array_or_matrix(label) {
        // the label itself: it has its own __getitem__
        return label.clone();
    } else if super::is_iterable(label) {
        // return _sympify(label)
        return label.clone();
    }
    new(label.clone(), options)
}

fn new(label: Expr, options: Options) -> Expr {
    let mut args = vec![label.clone()];
    args.extend(options.shape.map(|shape| raw(C::Tuple, shape)));
    // IndexedBase._set_assumptions(obj, assumptions)
    let mut facts = options.assumptions;
    if !facts.iter().any(|(f, _)| *f == Fact::Commutative) {
        facts.push((Fact::Commutative, Some(true)));
    }
    let kb = Kb::deduced(&facts);
    let plain = raw(C::IndexedBase, args.clone());
    let own = (plain.assumptions_kb().items(false) != kb.items(false)).then_some(kb);
    let offset = options.offset.unwrap_or_else(s::zero);
    if own.is_none() && offset.is_cls(C::Zero) && options.strides == Strides::None {
        return plain;
    }
    let data = IndexedBaseData {
        assumptions0: own,
        offset,
        strides: options.strides,
    };
    Expr::make_with_kb(C::IndexedBase, Data::IndexedBase(Arc::new(data)), args, kb)
}

/// The attributes of an `IndexedBase` whose assumptions are not its label's.
pub(crate) fn state(b: &Expr) -> Option<Vec<(&'static str, Obj)>> {
    let Data::IndexedBase(d) = b.data() else {
        return None;
    };
    let facts = d.assumptions0.as_ref()?.items(false);
    let known = facts
        .iter()
        .filter_map(|(f, v)| Some((Obj::str(f.name()), Obj::Bool((*v)?))));
    let name = b
        .arg(0)
        .name()
        .map_or_else(|| b.arg(0).to_string(), String::from);
    Some(vec![
        (
            "_shape",
            base_shape(b).map_or(Obj::None, |s| Obj::Expr(s.clone())),
        ),
        ("_offset", Obj::Expr(d.offset.clone())),
        (
            "_strides",
            match &d.strides {
                Strides::None => Obj::None,
                Strides::Str(s) => Obj::str(s),
                Strides::Tuple(v) => Obj::tuple(v.iter().cloned().map(Obj::Expr).collect()),
            },
        ),
        ("_name", Obj::str(&name)),
        ("_generator", Obj::dict(known.collect())),
    ])
}

/// An `IndexedBase` from its args and its attributes: the assumptions it
/// was given need not be its label's.
pub(crate) fn with_state(args: Vec<Expr>, attrs: &[(String, Obj)]) -> Option<Expr> {
    let get = |name: &str| attrs.iter().find(|(k, _)| k == name).map(|(_, v)| v);
    let given = match get("_generator") {
        Some(Obj::Dict(d)) => Some(d.borrow()),
        Some(_) => return None,
        // (they are its label's)
        None => None,
    };
    let assumptions = given
        .iter()
        .flat_map(|d| d.iter())
        .map(|(k, v)| match (k, v) {
            (Obj::Str(k), Obj::Bool(v)) => Some((Fact::from_name(k)?, Some(*v))),
            _ => None,
        });
    let strides = match get("_strides")? {
        Obj::None => Strides::None,
        Obj::Str(s) => Strides::Str(s.to_string()),
        Obj::Tuple(t) => {
            let items = t.iter().map(|o| match o {
                Obj::Int(_) => Some(crate::parsing::eval::sympify_expr(o)),
                o => o.as_expr().cloned(),
            });
            Strides::Tuple(items.collect::<Option<_>>()?)
        }
        _ => return None,
    };
    let options = Options {
        shape: args.get(1).map(|shape| shape.args().to_vec()),
        assumptions: assumptions.collect::<Option<_>>()?,
        offset: Some(get("_offset")?.as_expr()?.clone()),
        strides,
    };
    let label = args.first()?;
    Some(match given {
        Some(_) => new(label.clone(), options),
        None => indexed_base_with(label, options),
    })
}

/// `IndexedBase.shape`.
pub fn base_shape(b: &Expr) -> Option<&Expr> {
    b.args().get(1)
}

/// `IndexedBase.offset`.
pub fn offset(b: &Expr) -> Expr {
    match b.data() {
        Data::IndexedBase(d) => d.offset.clone(),
        _ => s::zero(),
    }
}

/// `IndexedBase.strides`.
pub fn strides(b: &Expr) -> Strides {
    match b.data() {
        Data::IndexedBase(d) => d.strides.clone(),
        _ => Strides::None,
    }
}

/// `IndexedBase.__getitem__(indices)`: `base[i]` or `base[i, j, ...]`.
pub fn getitem(b: &Expr, indices: &[Expr]) -> Expr {
    if let Some(shape) = base_shape(b)
        && !shape.args().is_empty()
        && shape.args().len() != indices.len()
    {
        index_exception("Rank mismatch.");
    }
    indexed(b, indices)
}

// ---------------------------------------------------------------------------
// Indexed

/// `Indexed(base, *args)`.
pub fn indexed(base: &Expr, args: &[Expr]) -> Expr {
    if args.is_empty() {
        index_exception("Indexed needs at least one index.");
    }
    let base = if base.is_a(Tag::Symbol) {
        indexed_base_with(base, Options::default())
    } else if !crate::parsing::has_attribute(base, "__getitem__") {
        raise(
            ErrorKind::TypeError,
            "The base can only be replaced with a string, Symbol, IndexedBase or an object with \
             a method for getting items (i.e. an object with a `__getitem__` method).",
        );
    } else {
        base.clone()
    };
    if (super::is_array_or_matrix(&base) || super::is_iterable(&base))
        && args.iter().all(|i| i.is_a(Tag::Expr) && i.is_number())
    {
        return super::getitem(&base, args);
    }
    let mut all = vec![base];
    all.extend_from_slice(args);
    raw(C::Indexed, all)
}

/// `Indexed.base`.
pub fn base(e: &Expr) -> &Expr {
    e.arg(0)
}

/// `Indexed.indices`.
pub fn indices(e: &Expr) -> &[Expr] {
    &e.args()[1..]
}

/// `Indexed.rank`.
pub fn rank(e: &Expr) -> usize {
    e.args().len() - 1
}

/// `getattr(i, 'lower', None)` and `getattr(i, 'upper', None)`.
fn bounds(i: &Expr) -> (Option<&Expr>, Option<&Expr>) {
    if i.is_cls(C::Idx) {
        (lower(i), upper(i))
    } else {
        (None, None)
    }
}

/// `Indexed.shape`: the base's, else the ranges of the indices.
pub fn shape(e: &Expr) -> Expr {
    let b = base(e);
    let own = if b.is_cls(C::IndexedBase) {
        base_shape(b).cloned()
    } else {
        Some(super::shape_of(b))
    };
    if let Some(own) = own
        && !own.args().is_empty()
    {
        return own;
    }
    let sizes = indices(e)
        .iter()
        .map(|i| match bounds(i) {
            (Some(lo), Some(hi)) => ops::add(&ops::sub(hi, lo), &Expr::integer(Int::ONE)),
            _ => index_exception(format!("Range is not defined for all indices in: {e}")),
        })
        .collect();
    raw(C::Tuple, sizes)
}

/// A slot of `Indexed.ranges`: `None` for an index with no such
/// attributes, else `(lower, upper)`, which an `Idx` may have as `None`.
pub type Range = Option<(Option<Expr>, Option<Expr>)>;

/// `Indexed.ranges`.
pub fn ranges(e: &Expr) -> Vec<Range> {
    indices(e)
        .iter()
        .map(|i| {
            i.is_cls(C::Idx)
                .then(|| (lower(i).cloned(), upper(i).cloned()))
        })
        .collect()
}

/// `Indexed._eval_derivative(wrt)`.
pub(crate) fn eval_derivative(e: &Expr, wrt: &Expr) -> Expr {
    if wrt.is_cls(C::Indexed) && base(wrt) == base(e) {
        if rank(e) != rank(wrt) {
            index_exception(format!("Different # of indices: d({e})/d({wrt})"));
        }
        return indices(e)
            .iter()
            .zip(indices(wrt))
            .fold(s::one(), |acc, (i, j)| {
                ops::mul(&acc, &call(C::KroneckerDelta, vec![i.clone(), j.clone()]))
            });
    }
    if super::is_array(base(e)) {
        return indexed(&super::array::derive_by_array(base(e), wrt), indices(e));
    }
    // Tuple(self.indices).has(wrt)
    let all = raw(C::Tuple, vec![raw(C::Tuple, indices(e).to_vec())]);
    if crate::basic::has(&all, &[crate::basic::Pattern::Expr(wrt.clone())]) {
        s::nan()
    } else {
        s::zero()
    }
}

/// `_eval_is_ge(lhs, rhs)`: whether `lhs >= rhs` when one is an Idx and the
/// other an Idx or a Number.
pub(crate) fn eval_is_ge(lhs: &Expr, rhs: &Expr) -> Option<bool> {
    let holds = |r: Expr| r.is_cls(C::BooleanTrue);
    if !lhs.is_cls(C::Idx) {
        if upper(rhs).is_some_and(|u| holds(relational::le(u, lhs))) {
            return Some(true);
        }
        if lower(rhs).is_some_and(|l| holds(relational::gt(l, lhs))) {
            return Some(false);
        }
        return None;
    }
    let (other_lower, other_upper) = if rhs.is_cls(C::Idx) {
        (lower(rhs).unwrap_or(rhs), upper(rhs).unwrap_or(rhs))
    } else {
        (rhs, rhs)
    };
    if lower(lhs).is_some_and(|l| holds(relational::ge(l, other_upper))) {
        return Some(true);
    }
    if upper(lhs).is_some_and(|u| holds(relational::lt(u, other_lower))) {
        return Some(false);
    }
    None
}
