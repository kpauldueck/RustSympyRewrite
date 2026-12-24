//! `expr.kind`: `sympy/core/kind.py`, `sympy/matrices/kind.py`, and the
//! `kind` property of each class.

use std::fmt;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};

/// A `Kind`. Equality is Python's: a kind is a singleton for its arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Undefined,
    Number,
    Boolean,
    Matrix(Box<Kind>),
    /// `VectorKind(element_kind)` of `sympy.vector`.
    Vector(Box<Kind>),
    /// `TupleKind(*args)`.
    Tuple(Vec<Kind>),
    /// `SetKind(element_kind)`; `None` is the empty set's.
    Set(Option<Box<Kind>>),
}

/// `repr(kind)`.
impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Kind::Undefined => f.write_str("UndefinedKind"),
            Kind::Number => f.write_str("NumberKind"),
            Kind::Boolean => f.write_str("BooleanKind"),
            Kind::Matrix(k) => write!(f, "MatrixKind({k})"),
            Kind::Vector(k) => write!(f, "VectorKind({k})"),
            Kind::Tuple(v) => {
                let v: Vec<String> = v.iter().map(Kind::to_string).collect();
                write!(f, "TupleKind({})", v.join(", "))
            }
            Kind::Set(None) => f.write_str("SetKind()"),
            Kind::Set(Some(k)) => write!(f, "SetKind({k})"),
        }
    }
}

fn matrix(k: Kind) -> Kind {
    Kind::Matrix(Box::new(k))
}

fn set(k: Kind) -> Kind {
    Kind::Set(Some(Box::new(k)))
}

/// `k` if all of the kinds are it.
fn common(kinds: impl IntoIterator<Item = Kind>) -> Option<Kind> {
    let mut kinds = kinds.into_iter();
    let first = kinds.next()?;
    kinds.all(|k| k == first).then_some(first)
}

/// `Mul._kind_dispatcher(k1, k2)`.
fn mul_two(a: &Kind, b: &Kind) -> Kind {
    match (a, b) {
        (a, b) if a == b => a.clone(),
        (Kind::Matrix(a), Kind::Matrix(b)) => matrix(mul_two(a, b)),
        (Kind::Number, Kind::Matrix(k)) | (Kind::Matrix(k), Kind::Number) => {
            matrix(mul_two(&Kind::Number, k))
        }
        // num_vec_mul of sympy/vector/kind.py
        (Kind::Number, Kind::Vector(k)) | (Kind::Vector(k), Kind::Number) => {
            Kind::Vector(Box::new(mul_two(&Kind::Number, k)))
        }
        _ => Kind::Undefined,
    }
}

/// `MatrixKind.element_kind` of a matrix with these entries.
fn elements(entries: &[Expr]) -> Kind {
    common(entries.iter().map(kind)).unwrap_or(Kind::Undefined)
}

/// `e.kind`.
pub fn kind(e: &Expr) -> Kind {
    if e.info().area && crate::stats::matrix::shape(e).is_some() {
        return Kind::Matrix(Box::new(Kind::Number));
    }
    if e.is_cls(C::BaseScalar) {
        return Kind::Number;
    }
    // (the class attribute of `Vector`)
    if crate::vector::vector::is_vector(e) {
        return Kind::Vector(Box::new(Kind::Number));
    }
    e.check_own("kind");
    let of = |i: usize| kind(e.arg(i));
    let args = || e.args().iter().map(kind);
    if e.is_a(Tag::Number) || e.is_a(Tag::NumberSymbol) {
        return Kind::Number;
    }
    if e.is_a(Tag::Boolean) && !e.is_Symbol() {
        return Kind::Boolean;
    }
    if e.is_a(Tag::ExprWithLimits) || e.is_a(Tag::ExpBase) {
        return of(0);
    }
    if e.is_a(Tag::Set) {
        return set_kind(e);
    }
    if let Some(m) = e.as_mat() {
        return matrix_kind(m);
    }
    match e.cls() {
        C::ComplexInfinity | C::ImaginaryUnit | C::Mod | C::Rem => Kind::Number,
        _ if e.is_a(Tag::Symbol) => {
            if e.is_commutative() == Some(true) {
                Kind::Number
            } else {
                Kind::Undefined
            }
        }
        _ if e.is_a(Tag::MatrixExpr) => matrix(Kind::Number),
        C::Add => common(args()).unwrap_or(Kind::Undefined),
        C::Mul => args().reduce(|a, b| mul_two(&a, &b)).expect("factors"),
        C::Pow => {
            if of(1) == Kind::Number {
                of(0)
            } else {
                Kind::Undefined
            }
        }
        C::Derivative => of(0),
        C::Tuple => Kind::Tuple(args().collect()),
        C::MatDeterminant => match of(0) {
            Kind::Matrix(k) => *k,
            k => not_ported(format!("{k}.element_kind")),
        },
        _ => Kind::Undefined,
    }
}

/// `m.kind` of an explicit matrix.
pub fn matrix_kind(m: &crate::matrices::Mat) -> Kind {
    if m.is_number_domain() {
        return matrix(Kind::Number);
    }
    // (the entries it stores)
    let v: Vec<Expr> = m
        .flat()
        .into_iter()
        .filter(|e| !e.is_cls(C::Zero))
        .collect();
    matrix(elements(&v))
}

fn set_kind(e: &Expr) -> Kind {
    // the kinds of the args but `skip`
    let parts = |skip: C| -> Vec<Kind> {
        e.args()
            .iter()
            .filter(|a| !a.is_cls(skip))
            .map(kind)
            .collect()
    };
    let same = |v: Vec<Kind>, empty: Kind, mixed: Kind| {
        if v.is_empty() {
            empty
        } else {
            common(v).unwrap_or(mixed)
        }
    };
    match e.cls() {
        C::Interval
        | C::Range
        | C::Rationals
        | C::Naturals
        | C::Naturals0
        | C::Integers
        | C::Reals => set(Kind::Number),
        C::Union => same(parts(C::EmptySet), Kind::Set(None), set(Kind::Undefined)),
        C::Intersection => same(
            parts(C::UniversalSet),
            set(Kind::Undefined),
            Kind::Set(None),
        ),
        C::Complement | C::CartesianComplexRegion => kind(e.arg(0)),
        C::EmptySet => Kind::Set(None),
        C::DisjointUnion => same(parts(C::SetBase), Kind::Set(None), set(Kind::Undefined)),
        C::FiniteSet => set(elements(e.args())),
        C::ProductSet => {
            let v = e.args().iter().map(|a| match kind(a) {
                Kind::Set(Some(k)) => *k,
                k => not_ported(format!("the element_kind of {k}")),
            });
            set(Kind::Tuple(v.collect()))
        }
        C::ImageSet => set(kind(e.arg(0).arg(1))),
        C::PowerSet => set(kind(e.arg(0))),
        C::ConditionSet => set(kind(e.arg(0))),
        C::UniversalSet | C::SymmetricDifference => set(Kind::Undefined),
        C::MatrixSet => set(matrix(Kind::Number)),
        _ => not_ported(format!("{}.kind", e.class_name())),
    }
}
