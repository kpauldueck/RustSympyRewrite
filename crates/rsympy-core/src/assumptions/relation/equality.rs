//! `sympy.assumptions.relation.equality`: `Q.eq`, `Q.ne`, `Q.gt`, `Q.ge`,
//! `Q.lt` and `Q.le`.

use crate::assumptions::P;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::relational::{Fuzzy, is_eq_assuming, is_ge_assuming};

/// `Q.<p>.reversed`.
pub fn reversed(p: P) -> P {
    match p {
        // (is_symmetric)
        P::Eq | P::Ne => p,
        P::Gt => P::Lt,
        P::Ge => P::Le,
        P::Lt => P::Gt,
        P::Le => P::Ge,
        _ => unreachable!("{p:?} is no BinaryRelation"),
    }
}

/// `Q.<p>.negated`.
pub fn negated(p: P) -> P {
    match p {
        P::Eq => P::Ne,
        P::Ne => P::Eq,
        P::Gt => P::Le,
        P::Ge => P::Lt,
        P::Lt => P::Ge,
        P::Le => P::Gt,
        _ => unreachable!("{p:?} is no BinaryRelation"),
    }
}

/// The predicate for a relation of the class, `binrelpreds` in `ask` and in
/// `AppliedBinaryRelation._eval_ask`.
pub fn binrelpred(cls: C) -> Option<P> {
    Some(match cls {
        C::Equality => P::Eq,
        C::Unequality => P::Ne,
        C::StrictGreaterThan => P::Gt,
        C::StrictLessThan => P::Lt,
        C::GreaterThan => P::Ge,
        C::LessThan => P::Le,
        _ => return None,
    })
}

/// `Q.<p>.eval(args, assumptions)`.
pub fn eval(p: P, args: &[Expr], assumptions: &Expr) -> Fuzzy {
    // default assumptions for is_eq is None
    let a = (!assumptions.is_cls(C::BooleanTrue)).then_some(assumptions);
    let (x, y) = (&args[0], &args[1]);
    let not = |v: Fuzzy| Fuzzy::Py(v.fuzzy_not());
    match p {
        P::Eq => is_eq_assuming(x, y, a),
        P::Ne => not(is_eq_assuming(x, y, a)),
        // is_gt is not is_le, which is is_ge the other way round
        P::Gt => not(is_ge_assuming(y, x, a)),
        P::Ge => is_ge_assuming(x, y, a),
        P::Lt => not(is_ge_assuming(x, y, a)),
        P::Le => is_ge_assuming(y, x, a),
        _ => unreachable!("{p:?} is no BinaryRelation"),
    }
}
