//! Contours, and the methods of `Axes3D`.

use super::things::In;
use crate::error::not_ported;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;

pub(super) fn contour(_i: &In, _args: &mut Args, _filled: bool) -> Obj {
    not_ported("contour")
}

pub(super) fn method(_i: &In, name: &str, _args: &mut Args) -> Option<Obj> {
    match name {
        "plot" | "plot_surface" | "contour" | "contourf" => not_ported(name),
        _ => None,
    }
}
