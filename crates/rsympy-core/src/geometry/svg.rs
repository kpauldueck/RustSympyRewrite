//! The SVG pictures of `GeometryEntity._repr_svg_` and `_svg`.

use super::entity::{self, no_attribute, not_implemented};
use super::{ellipse, line, point, polygon};
use crate::error::{ErrorKind, catch_kind};
use crate::evalf::N;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::float_from_f64;
use crate::ops;

/// `self._svg(scale_factor, fill_color)`, given `str(2. * scale_factor)`.
pub(crate) fn svg(e: &Expr, width: &str, color: &str) -> String {
    if ellipse::is_ellipse(e) {
        return ellipse::svg(e, width, color);
    }
    if e.is_a(Tag::Polygon) {
        return polygon::svg(e, width, color);
    }
    let markers = match e.cls() {
        C::Line2D => "marker-start=\"url(#markerReverseArrow)\" marker-end=\"url(#markerArrow)\"/>",
        C::Ray | C::Ray2D | C::Ray3D => {
            "marker-start=\"url(#markerCircle)\" marker-end=\"url(#markerArrow)\"/>"
        }
        C::Segment2D => "/>",
        _ => not_implemented("_svg"),
    };
    let verts = [line::p1(e), line::p2(e)].map(|p| {
        let p = N(p, 15);
        if p.is_cls(C::Point) {
            no_attribute(&p, "x");
        }
        format!("{},{}", point::x(&p), point::y(&p))
    });
    format!(
        "<path fill-rule=\"evenodd\" fill=\"{color}\" stroke=\"#555555\" \
         stroke-width=\"{width}\" opacity=\"0.6\" d=\"M {} L {}\" {markers}",
        verts[0], verts[1]
    )
}

static TOP: &str = r##"<svg xmlns="http://www.w3.org/2000/svg"
            xmlns:xlink="http://www.w3.org/1999/xlink"
            width="{1}" height="{2}" viewBox="{0}"
            preserveAspectRatio="xMinYMin meet">
            <defs>
                <marker id="markerCircle" markerWidth="8" markerHeight="8"
                    refx="5" refy="5" markerUnits="strokeWidth">
                    <circle cx="5" cy="5" r="1.5" style="stroke: none; fill:#000000;"/>
                </marker>
                <marker id="markerArrow" markerWidth="13" markerHeight="13" refx="2" refy="4"
                       orient="auto" markerUnits="strokeWidth">
                    <path d="M2,2 L2,6 L6,4" style="fill: #000000;" />
                </marker>
                <marker id="markerReverseArrow" markerWidth="13" markerHeight="13" refx="6" refy="4"
                       orient="auto" markerUnits="strokeWidth">
                    <path d="M6,2 L6,6 L2,4" style="fill: #000000;" />
                </marker>
            </defs>"##;

/// `f()`, or `None` for a `NotImplementedError` or a `TypeError`.
fn attempt<T>(f: impl FnOnce() -> T) -> Option<T> {
    catch_kind(ErrorKind::NotImplementedError, || {
        catch_kind(ErrorKind::TypeError, f)
    })
    .flatten()
}

/// `self._repr_svg_()`.
pub(crate) fn repr_svg(e: &Expr) -> Option<String> {
    let bounds = attempt(|| entity::bounds(e))?;
    if !bounds
        .iter()
        .all(|x| x.is_number() && x.is_finite() == Some(true))
    {
        return None;
    }
    let [mut xmin, mut ymin, mut xmax, mut ymax] = bounds.map(|x| N(&x, 15));
    let gt = |a: &Expr, b: &Expr| ops::gt(a, b).truthy();
    // Establish SVG canvas that will fit all the data + small space
    let by = if xmin == xmax && ymin == ymax {
        // This is a point; buffer using an arbitrary size
        float_from_f64(0.5)
    } else {
        // Expand bounds by a fraction of the data ranges
        let (w, h) = (ops::sub(&xmax, &xmin), ops::sub(&ymax, &ymin));
        let widest = if gt(&h, &w) { h } else { w };
        ops::mul(&widest, &float_from_f64(0.1))
    };
    xmin = ops::sub(&xmin, &by);
    ymin = ops::sub(&ymin, &by);
    xmax = ops::add(&xmax, &by);
    ymax = ops::add(&ymax, &by);
    let (dx, dy) = (ops::sub(&xmax, &xmin), ops::sub(&ymax, &ymin));
    // min([max([100., d]), 300]), as it prints and as a number
    let size = |d: &Expr| {
        if gt(d, &Expr::integer(300)) {
            ("300".to_string(), Expr::integer(300))
        } else if gt(d, &Expr::integer(100)) {
            (d.to_string(), d.clone())
        } else {
            ("100.0".to_string(), float_from_f64(100.0))
        }
    };
    let ((width, w), (height, h)) = (size(&dx), size(&dy));
    let d = if gt(&dy, &dx) { &dy } else { &dx };
    let scale = ops::div(d, if gt(&h, &w) { &h } else { &w });
    let stroke = ops::mul(&float_from_f64(2.0), &scale).to_string();
    let svg = attempt(|| svg(e, &stroke, "#66cc99"))?;
    let top = TOP
        .replace("{0}", &format!("{xmin} {ymin} {dx} {dy}"))
        .replace("{1}", &width)
        .replace("{2}", &height);
    let y = ops::add(&ymax, &ymin);
    Some(format!(
        "{top}<g transform=\"matrix(1,0,0,-1,0,{y})\">{svg}</g></svg>"
    ))
}
