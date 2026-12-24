//! `sympy.unify.usympy`: unification of SymPy objects.

use std::fmt;
use std::rc::Rc;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::{CLASSES, ClassId as C, Tag};
use crate::py::PyDict;
use crate::strategies::tools::Type;
use crate::strategies::util::basic_new;

use super::core::{self, Compound, Rules, Seq, Subst};

/// A leaf of a SymPy object's tree, or the class of a node.
#[derive(Clone)]
pub enum Leaf {
    Expr(Expr),
    /// `type(e)`, kept as the object `e` it comes from.
    Type(Expr),
}

impl PartialEq for Leaf {
    fn eq(&self, other: &Leaf) -> bool {
        match (self, other) {
            (Leaf::Expr(a), Leaf::Expr(b)) => a == b,
            (Leaf::Type(a), Leaf::Type(b)) => Type::of(a) == Type::of(b),
            _ => false,
        }
    }
}

impl fmt::Debug for Leaf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Leaf::Expr(e) => write!(f, "{e:?}"),
            Leaf::Type(e) => write!(f, "<class {}>", e.class_name()),
        }
    }
}

pub type Term = core::Term<Leaf>;

/// The class of a [`Compound`]'s `op`, as an object of it.
fn op_of(c: &Compound<Leaf>) -> &Expr {
    match &c.op {
        core::Term::Leaf(Leaf::Type(e)) => e,
        _ => not_ported("a Compound whose op is not a SymPy class"),
    }
}

fn is_a(e: &Expr, tags: &[Tag]) -> bool {
    tags.iter().any(|t| e.is_a(*t))
}

/// `sympy_associative(type(e))`.
pub fn sympy_associative(e: &Expr) -> bool {
    is_a(e, &[Tag::AssocOp])
        || matches!(e.cls(), C::Union | C::Intersection | C::FiniteSet)
        || is_mat_op(e, &["MatAdd", "MatMul"])
}

/// `sympy_commutative(type(e))`.
pub fn sympy_commutative(e: &Expr) -> bool {
    matches!(e.cls(), C::Add | C::Union | C::Intersection | C::FiniteSet)
        || is_mat_op(e, &["MatAdd"])
}

/// The matrix expression classes, by name.
fn is_mat_op(e: &Expr, names: &[&str]) -> bool {
    names.contains(&CLASSES[e.cls() as usize].name)
}

/// `is_associative(x)`.
pub fn is_associative(x: &Term) -> bool {
    matches!(x, core::Term::Compound(c) if sympy_associative(op_of(c)))
}

/// `is_commutative(x)`.
pub fn is_commutative(x: &Term) -> bool {
    let core::Term::Compound(c) = x else {
        return false;
    };
    let op = op_of(c);
    sympy_commutative(op)
        || matches!(op.cls(), C::Mul | C::MatMul)
            && c.args
                .iter()
                .all(|arg| construct(arg).is_commutative() == Some(true))
}

/// `mk_matchtype(typ)`: whether a term is an object of the class whose
/// `module.qualname` is `typ`, or stands for one.
pub fn mk_matchtype(typ: &'static str) -> impl Fn(&Term) -> bool {
    move |x| match x {
        core::Term::Leaf(Leaf::Expr(e)) => e.is_instance(typ),
        core::Term::Compound(c) => op_of(c).is_instance(typ),
        _ => false,
    }
}

/// The properties of SymPy's classes.
pub struct SympyRules;

impl Rules<Leaf> for SympyRules {
    fn is_associative(&self, x: &Term) -> bool {
        is_associative(x)
    }

    fn is_commutative(&self, x: &Term) -> bool {
        is_commutative(x)
    }
}

/// `deconstruct(s, variables)`: a SymPy object as a [`Term`].
pub fn deconstruct(s: &Expr, variables: &[Expr]) -> Term {
    if variables.contains(s) {
        core::Term::Variable(Leaf::Expr(s.clone()))
    } else if s.is_Atom() {
        core::Term::Leaf(Leaf::Expr(s.clone()))
    } else {
        core::Term::new_compound(
            core::Term::Leaf(Leaf::Type(s.clone())),
            Seq::Tuple,
            s.args().iter().map(|a| deconstruct(a, variables)).collect(),
        )
    }
}

/// `construct(t)`: the SymPy object of a [`Term`].
pub fn construct(t: &Term) -> Expr {
    let c = match t {
        core::Term::Leaf(Leaf::Expr(e))
        | core::Term::Variable(Leaf::Expr(e))
        | core::Term::CondVariable(Leaf::Expr(e), _) => return e.clone(),
        core::Term::Compound(c) => c,
        _ => not_ported("construct of what is no SymPy object"),
    };
    let op = op_of(c);
    let args: Vec<Expr> = c.args.iter().map(construct).collect();
    // eval_false_legal = [AssocOp, Pow, FiniteSet]: t.op(*args, evaluate=False)
    match op.cls() {
        C::Add => crate::add::add_with(args, false),
        C::Mul => crate::mul::mul_with(args, false),
        C::Pow => match <[Expr; 2]>::try_from(args) {
            Ok([b, e]) => crate::power::pow_with(&b, &e, false),
            Err(_) => not_ported("Pow without two args"),
        },
        C::FiniteSet => crate::sets::finite_set_with(args, false),
        // LatticeOp.__new__ does not look at its options
        C::And | C::Or => op.func(args),
        C::Union => crate::sets::union_with(args, false),
        C::Intersection => crate::sets::intersection_with(args, false),
        C::Max | C::Min => crate::functions::minmax::unevaluated(op.cls(), args),
        // (evaluate=False is their default)
        C::MatAdd | C::MatMul => op.func(args),
        _ if op.is_a(Tag::AssocOp) => {
            not_ported(format!("{}(*args, evaluate=False)", op.class_name()))
        }
        // basic_new_legal = [MatrixExpr]
        _ if op.is_Matrix() => basic_new(op, args),
        _ => op.func(args),
    }
}

/// `rebuild(s)`: calls the constructors in the tree again, those of
/// `Add`, `Mul` and `Pow` without evaluation.
pub fn rebuild(s: &Expr) -> Expr {
    construct(&deconstruct(s, &[]))
}

/// `unify(x, y, s, variables)`: the ways to give the variables values that
/// make the two objects equal, each when it is asked for.
pub fn unify(
    x: &Expr,
    y: &Expr,
    s: &PyDict<Expr, Expr>,
    variables: &[Expr],
) -> Box<dyn Iterator<Item = PyDict<Expr, Expr>>> {
    let decons = |x: &Expr| deconstruct(x, variables);
    let s: Subst<Leaf> = s.iter().map(|(k, v)| (decons(k), decons(v))).collect();
    let ds = core::unify(decons(x), decons(y), s, Rc::new(SympyRules));
    Box::new(ds.map(|d| {
        d.iter()
            .map(|(k, v)| (construct(k), construct(v)))
            .collect()
    }))
}
