//! `sympy.physics.control`: linear time invariant systems.

mod control_plots;
mod lti;
mod printing;

use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call: |target, args| match target.strip_prefix(lti::PATH) {
        Some(name) => lti::new(name, args).or_else(|args| lti::function(name, args)),
        None => match target.strip_prefix(control_plots::PATH) {
            Some(name) => control_plots::function(name, args),
            None => Err(args),
        },
    },
    method: |obj, name, args| match obj {
        Obj::Expr(e) => lti::method(e, name, args),
        Obj::Entry(c) => match c.target.strip_prefix(lti::PATH) {
            Some(class) => lti::class_method(class, name, args),
            None => Err(args),
        },
        _ => Err(args),
    },
    attribute: |obj, name| lti::attribute(obj.as_expr()?, name),
    binop: lti::binop,
    unary: |op, obj| match (op, obj) {
        (Kind::USub, Obj::Expr(e)) => lti::neg(e),
        _ => None,
    },
    subscript: |obj, key| match obj {
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::TransferFunctionMatrix) => {
            Some(lti::subscript(e, key))
        }
        _ => None,
    },
    text: lti::text,
    latex: |p, e, _| printing::latex(p, e),
    pretty: printing::pretty,
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.control.",
    ..ObjectArea::NONE
};

/// `self._eval_simplify(**kwargs)`.
pub(crate) fn simplify(e: &crate::expr::Expr) -> crate::expr::Expr {
    lti::simplify(&crate::physics::pyval::v(e)).expr()
}
