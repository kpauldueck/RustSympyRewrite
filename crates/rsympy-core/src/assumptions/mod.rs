//! The new assumptions system, `sympy.assumptions`: `Q`, `ask` and `refine`
//! (the old one, `x.is_real`, is [`crate::assume`]).
//!
//! # Representation
//!
//! Everything is an ordinary [`Expr`], as in SymPy, where predicates are
//! `Boolean`s:
//!
//! - a predicate `Q.real` is a node of its class (`ClassId::RealPredicate`)
//!   without args. [`P`] names them: `P::Real.expr()` is the node and
//!   [`P::of`] goes back. `P` is `Copy` and dense (`P as usize <
//!   NUM_PREDICATES`), in the order of `AssumptionKeys`;
//! - `Predicate('name')` is a node of `ClassId::UndefinedPredicate` whose one
//!   arg is the `Str` ([`undefined_predicate`]); `P::of` is `None` for it.
//!   [`is_predicate`] is `isinstance(e, Predicate)` for both kinds;
//! - `Q.real(x)` is a node of `ClassId::AppliedPredicate` with args
//!   `[predicate, *arguments]`. Those of `Q.eq`, `Q.ne`, `Q.gt`, `Q.ge`,
//!   `Q.lt` and `Q.le` have the class `AppliedBinaryRelation` instead, a
//!   subclass of it. [`is_applied`] is `isinstance(e, AppliedPredicate)`,
//!   [`function`] and [`arguments`] are the attributes. Build them with
//!   [`q`] (`Q.<p>(x)`), [`q2`] (`Q.<p>(a, b)`) or [`apply`].
//!
//! `~`, `&` and `|` of them are `logic::boolalg::{not, and, or}`.
//!
//! The known facts between predicates are constants,
//! [`ALL_KNOWN_FACTS`] (CNF clauses) and [`KNOWN_FACTS_DICT`].
//!
//! # Files
//!
//! | file | SymPy source |
//! |---|---|
//! | [`mod@ask`] | `ask.py` |
//! | [`assume`] | `assume.py`: `Predicate.eval`, `global_assumptions` |
//! | [`cnf`] | `cnf.py` |
//! | [`satask`], [`sathandlers`] | `satask.py`, `sathandlers.py` |
//! | [`lra_satask`] | `lra_satask.py` |
//! | [`refine`] | `refine.py` |
//! | [`facts`] | `facts.py` |
//! | [`wrapper`] | `wrapper.py` |
//! | `handlers` | `handlers/`, one file each |
//! | [`relation`] | `relation/binrel.py` and `relation/equality.py` |

pub mod ask;
pub mod assume;
pub mod cnf;
pub mod facts;
pub(crate) mod handlers;
pub mod lra_satask;
pub mod refine;
pub mod relation;
pub(crate) mod routes;
pub mod satask;
pub mod sathandlers;
pub mod wrapper;

use std::sync::{Arc, LazyLock};

use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr};
use crate::generated::{ClassId as C, NUM_CLASSES, Tag};

pub use crate::generated_assumptions::{
    ALL_KNOWN_FACTS, KNOWN_FACTS_DICT, NUM_PREDICATES, P, PREDICATES,
};
pub use ask::ask;

static NODES: LazyLock<[Expr; NUM_PREDICATES]> =
    LazyLock::new(|| PREDICATES.map(|(_, _, c)| Expr::make(c, Data::None, vec![])));

static BY_CLASS: LazyLock<[Option<P>; NUM_CLASSES]> = LazyLock::new(|| {
    let mut out = [None; NUM_CLASSES];
    for (p, _, c) in PREDICATES {
        out[c as usize] = Some(p);
    }
    out
});

impl P {
    /// `Q.<name>`.
    pub fn expr(self) -> Expr {
        NODES[self as usize].clone()
    }

    /// `Q.<name>.name`.
    pub fn name(self) -> &'static str {
        PREDICATES[self as usize].1
    }

    /// The predicate that is an attribute of `Q`; `None` for anything else.
    pub fn of(e: &Expr) -> Option<P> {
        BY_CLASS[e.cls() as usize]
    }

    /// `getattr(Q, name)`; `None`: `AttributeError`.
    pub fn by_name(name: &str) -> Option<P> {
        PREDICATES
            .iter()
            .find(|(_, n, _)| *n == name)
            .map(|(p, _, _)| *p)
    }

    /// `isinstance(self, BinaryRelation)`.
    pub fn is_binary_relation(self) -> bool {
        matches!(self, P::Eq | P::Ne | P::Gt | P::Ge | P::Lt | P::Le)
    }
}

/// `Q.<p>(x)`.
pub fn q(p: P, x: &Expr) -> Expr {
    apply(&p.expr(), vec![x.clone()])
}

/// `Q.<p>(a, b)`.
pub fn q2(p: P, a: &Expr, b: &Expr) -> Expr {
    apply(&p.expr(), vec![a.clone(), b.clone()])
}

/// `predicate(*args)`.
pub fn apply(predicate: &Expr, args: Vec<Expr>) -> Expr {
    let wrong = |what: &str, kind| -> ! {
        raise(
            kind,
            format!(
                "{what} takes another number of arguments than {}",
                args.len()
            ),
        )
    };
    let cls = match P::of(predicate) {
        Some(p) if p.is_binary_relation() => {
            if args.len() != 2 {
                wrong("Binary relation", ErrorKind::ValueError);
            }
            C::AppliedBinaryRelation
        }
        Some(_) => C::AppliedPredicate,
        // UndefinedPredicate.__call__(self, expr)
        None if predicate.is_cls(C::UndefinedPredicate) => {
            if args.len() != 1 {
                wrong("UndefinedPredicate", ErrorKind::TypeError);
            }
            C::AppliedPredicate
        }
        None => raise(
            ErrorKind::TypeError,
            format!("{} is not a Predicate.", predicate.class_name()),
        ),
    };
    applied_new(
        cls,
        std::iter::once(predicate.clone()).chain(args).collect(),
    )
}

/// `AppliedPredicate(*args)` (or a subclass), as `func` rebuilds one.
pub(crate) fn applied_new(cls: C, args: Vec<Expr>) -> Expr {
    match args.first() {
        Some(p) if is_predicate(p) => Expr::make(cls, Data::None, args),
        _ => raise(ErrorKind::TypeError, "not a Predicate"),
    }
}

/// `Predicate(name)`.
pub fn undefined_predicate(name: &str) -> Expr {
    let name = Expr::make(C::Str, Data::Str(Arc::from(name)), vec![]);
    Expr::make(C::UndefinedPredicate, Data::None, vec![name])
}

/// `e.name` of a Predicate.
pub fn predicate_name(e: &Expr) -> &str {
    match P::of(e) {
        Some(p) => p.name(),
        None => e.arg(0).name().expect("a Str"),
    }
}

/// `isinstance(e, Predicate)`.
pub fn is_predicate(e: &Expr) -> bool {
    P::of(e).is_some() || e.is_cls(C::UndefinedPredicate)
}

/// `isinstance(e, AppliedPredicate)`.
pub fn is_applied(e: &Expr) -> bool {
    matches!(e.cls(), C::AppliedPredicate | C::AppliedBinaryRelation)
}

/// `e.function` of an AppliedPredicate.
pub fn function(e: &Expr) -> &Expr {
    debug_assert!(is_applied(e));
    e.arg(0)
}

/// `e.arguments` of an AppliedPredicate.
pub fn arguments(e: &Expr) -> &[Expr] {
    debug_assert!(is_applied(e));
    &e.args()[1..]
}

/// `e.arg` of an AppliedPredicate.
pub fn arg(e: &Expr) -> &Expr {
    match arguments(e) {
        [x] => x,
        _ => raise(
            ErrorKind::TypeError,
            "'arg' property is allowed only for unary predicates.",
        ),
    }
}

/// `e.kind is BooleanKind`: every Boolean but the symbols, which are also
/// numbers.
pub(crate) fn has_boolean_kind(e: &Expr) -> bool {
    e.is_a(Tag::Boolean) && !e.is_a(Tag::Symbol)
}
