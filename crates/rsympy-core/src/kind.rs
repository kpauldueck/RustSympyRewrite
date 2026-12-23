//! `sympy.core.kind`: what sort of object an expression stands for (a
//! number, a Boolean, a ket, ...), and how a product's kind follows from its
//! factors'.
//!
//! In SymPy a kind is an object of its class; packages add their own and
//! register products of them with `Mul._kind_dispatcher`. Here they are the
//! variants of one enum. Kinds of packages that are not ported say so.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::{Obj, areas, dispatch, instance};

/// An object of a subclass of `Kind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Undefined,
    Number,
    Boolean,
    /// `sympy.physics.quantum.kind.KetKind`
    Ket,
    /// `sympy.physics.quantum.kind.BraKind`
    Bra,
    /// `sympy.physics.quantum.kind.OperatorKind`
    Operator,
}

const QUANTUM: [(Kind, &str); 3] = [
    (Kind::Ket, "sympy.physics.quantum.kind._KetKind"),
    (Kind::Bra, "sympy.physics.quantum.kind._BraKind"),
    (Kind::Operator, "sympy.physics.quantum.kind._OperatorKind"),
];

impl Kind {
    /// The Python object. (Those of the quantum package are written with
    /// their class, the core's by name.)
    pub fn to_obj(self) -> Obj {
        let name = match self {
            Kind::Undefined => "UndefinedKind",
            Kind::Number => "NumberKind",
            Kind::Boolean => "BooleanKind",
            _ => {
                let (_, path) = QUANTUM.iter().find(|(k, _)| *k == self).expect("listed");
                return Obj::Inst(instance::Inst::new(path));
            }
        };
        dispatch::object(&format!("sympy.core.{name}"), false)
    }

    /// The inverse of [`Kind::to_obj`].
    pub fn from_obj(o: &Obj) -> Option<Kind> {
        match o {
            Obj::Inst(i) => QUANTUM
                .iter()
                .find(|(_, p)| *p == i.path())
                .map(|(k, _)| *k),
            Obj::Entry(e) => Some(match e.target.strip_prefix("sympy.core.")? {
                "UndefinedKind" => Kind::Undefined,
                "NumberKind" => Kind::Number,
                "BooleanKind" => Kind::Boolean,
                _ => return None,
            }),
            _ => None,
        }
    }
}

/// `Mul._kind_dispatcher(k1, k2)` for two kinds that differ.
fn mul_pair(a: Kind, b: Kind) -> Kind {
    match (a, b) {
        (Kind::Number, k @ (Kind::Ket | Kind::Bra | Kind::Operator))
        | (k @ (Kind::Ket | Kind::Bra | Kind::Operator), Kind::Number) => k,
        _ => Kind::Undefined,
    }
}

/// `KindDispatcher.__call__(*kinds)`, commutative: the kinds as a set,
/// combined two by two with `pair`. (Which goes first does not matter for
/// the kinds here.)
pub fn combine(kinds: impl IntoIterator<Item = Kind>, pair: fn(Kind, Kind) -> Kind) -> Kind {
    let mut set: Vec<Kind> = Vec::new();
    for k in kinds {
        if !set.contains(&k) {
            set.push(k);
        }
    }
    set.into_iter()
        .reduce(pair)
        .unwrap_or_else(|| not_ported("the kind of no kinds"))
}

/// `e.kind`.
pub fn kind(e: &Expr) -> Kind {
    if let Some(k) = areas::overridden(e, "kind", vec![], &Hints::default()) {
        return Kind::from_obj(&k)
            .unwrap_or_else(|| not_ported(format!("this kind of a {}", e.class_name())));
    }
    let args = e.args();
    match e.cls() {
        C::Mul => combine(args.iter().map(kind), mul_pair),
        // Since addition is group operator, kind must be same.
        C::Add => combine(args.iter().map(kind), |_, _| Kind::Undefined),
        C::Pow if kind(&args[1]) == Kind::Number => kind(&args[0]),
        C::Pow => Kind::Undefined,
        C::ComplexInfinity | C::ImaginaryUnit | C::Mod | C::Rem | C::HBar => Kind::Number,
        // self.exp.kind
        C::Exp | C::ExpPolar | C::Derivative | C::Integral | C::Sum | C::Product => kind(&args[0]),
        _ if e.is_a(Tag::Number) || e.is_a(Tag::NumberSymbol) => Kind::Number,
        _ if e.is_a(Tag::Symbol) => {
            if e.is_commutative() == Some(true) {
                Kind::Number
            } else {
                Kind::Undefined
            }
        }
        C::Tuple | C::ExprCondPair => not_ported("TupleKind"),
        _ if e.is_a(Tag::Set) => not_ported("SetKind"),
        _ if e.is_a(Tag::Boolean) => Kind::Boolean,
        _ if e
            .info()
            .mro
            .iter()
            .any(|p| p.starts_with("sympy.matrices.")) =>
        {
            not_ported("MatrixKind")
        }
        _ => Kind::Undefined,
    }
}
