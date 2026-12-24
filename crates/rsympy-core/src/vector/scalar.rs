//! `sympy.vector.scalar`.

use crate::error::{ErrorKind, raise};
use crate::expr::{AttrValue, Expr};
use crate::generated::ClassId as C;

use super::coordsys;
use super::vector::component_index;

/// `isinstance(e, BaseScalar)`.
pub fn is_base_scalar(e: &Expr) -> bool {
    e.is_cls(C::BaseScalar)
}

/// `BaseScalar(index, system, pretty_str, latex_str)`.
pub fn base_scalar(
    index: &Expr,
    system: &Expr,
    pretty_str: Option<&str>,
    latex_str: Option<&str>,
) -> Expr {
    let pretty = pretty_str.map_or_else(|| format!("x{index}"), str::to_string);
    let latex = latex_str.map_or_else(|| format!("x_{index}"), str::to_string);
    if !coordsys::is_system(system) {
        raise(ErrorKind::TypeError, "system should be a CoordSys3D");
    }
    if component_index(index).is_none() {
        raise(ErrorKind::ValueError, "Invalid index specified.");
    }
    super::raw_with_attrs(
        C::BaseScalar,
        vec![index.clone(), system.clone()],
        vec![
            ("_pretty_form", AttrValue::Str(pretty.into())),
            ("_latex_form", AttrValue::Str(latex.into())),
        ],
    )
}

/// `e.system`, of a `BaseScalar` or a `BaseVector`.
pub fn system(e: &Expr) -> &Expr {
    e.arg(1)
}
