//! The markers of points (`matplotlib.markers`).

use std::f64::consts::PI;

use crate::draw::Join;
use crate::geom::{Affine, Code, Path};

#[derive(Clone, Debug)]
pub(crate) struct Marker {
    /// For the size 1.
    pub path: Path,
    /// From which size in pixels on the points go to the middle of pixels;
    /// `None`: undecided.
    pub snap: Option<f64>,
    pub join: Join,
}

pub(crate) const TICK_LEFT: &str = "tickleft";
pub(crate) const TICK_DOWN: &str = "tickdown";

/// `unit_regular_polygon(n)`; with `inner`, a star.
fn polygon(n: usize, inner: Option<f64>) -> Path {
    let n = if inner.is_some() { 2 * n } else { n };
    let points = (0..n)
        .map(|i| {
            let r = if i % 2 == 1 {
                inner.unwrap_or(1.0)
            } else {
                1.0
            };
            let t = 2.0 * PI / n as f64 * i as f64 + PI / 2.0;
            [r * t.cos(), r * t.sin()]
        })
        .collect();
    Path::closed(points)
}

fn strokes(points: &[[f64; 2]]) -> Path {
    let mut p = Path::default();
    for pair in points.chunks(2) {
        p.push(Code::Move, pair[0]);
        p.push(Code::Line, pair[1]);
    }
    p
}

/// The marker of a name; `None` for an unknown one.
pub(crate) fn marker(name: &str) -> Option<Marker> {
    let half = Affine::scale(0.5, 0.5);
    let turned = |a: f64| half.then(Affine::rotate_deg(a));
    let middle = Affine::translate(-0.5, -0.5);
    let square = Path::unit_rectangle();
    let triangle = || Path::closed(vec![[0.0, 1.0], [-1.0, -1.0], [1.0, -1.0]]);
    let tri = || {
        strokes(&[
            [0.0, 0.0],
            [0.0, -1.0],
            [0.0, 0.0],
            [0.8, 0.5],
            [0.0, 0.0],
            [-0.8, 0.5],
        ])
    };
    let line = || Path::line(vec![[0.0, -1.0], [0.0, 1.0]]);
    let (path, map, snap, join) = match name {
        "o" => (Path::unit_circle(), half, Some(f64::INFINITY), Join::Round),
        "." => (
            Path::unit_circle(),
            Affine::scale(0.25, 0.25),
            Some(f64::INFINITY),
            Join::Round,
        ),
        "^" => (triangle(), half, Some(5.0), Join::Miter),
        "v" => (triangle(), turned(180.0), Some(5.0), Join::Miter),
        "<" => (triangle(), turned(90.0), Some(5.0), Join::Miter),
        ">" => (triangle(), turned(270.0), Some(5.0), Join::Miter),
        "s" => (square, middle, Some(2.0), Join::Miter),
        "D" => (
            square,
            middle.then(Affine::rotate_deg(45.0)),
            Some(5.0),
            Join::Miter,
        ),
        "d" => (
            square,
            middle
                .then(Affine::rotate_deg(45.0))
                .then(Affine::scale(0.6, 1.0)),
            Some(5.0),
            Join::Miter,
        ),
        "p" => (polygon(5, None), half, Some(5.0), Join::Miter),
        "*" => (polygon(5, Some(0.381_966)), half, Some(5.0), Join::Bevel),
        "h" => (polygon(6, None), half, None, Join::Miter),
        "H" => (polygon(6, None), turned(30.0), None, Join::Miter),
        "8" => (polygon(8, None), turned(22.5), Some(5.0), Join::Miter),
        "|" => (line(), half, Some(1.0), Join::Round),
        "_" => (line(), turned(90.0), Some(1.0), Join::Round),
        "1" => (tri(), half, Some(5.0), Join::Round),
        "2" => (tri(), turned(180.0), Some(5.0), Join::Round),
        "3" => (tri(), turned(270.0), Some(5.0), Join::Round),
        "4" => (tri(), turned(90.0), Some(5.0), Join::Round),
        "+" => (
            strokes(&[[-1.0, 0.0], [1.0, 0.0], [0.0, -1.0], [0.0, 1.0]]),
            half,
            Some(1.0),
            Join::Round,
        ),
        "x" => (
            strokes(&[[-1.0, -1.0], [1.0, 1.0], [-1.0, 1.0], [1.0, -1.0]]),
            half,
            Some(3.0),
            Join::Round,
        ),
        TICK_LEFT => (
            Path::line(vec![[0.0, 0.0], [-1.0, 0.0]]),
            Affine::IDENTITY,
            Some(1.0),
            Join::Round,
        ),
        TICK_DOWN => (
            Path::line(vec![[0.0, 0.0], [0.0, -1.0]]),
            Affine::IDENTITY,
            Some(1.0),
            Join::Round,
        ),
        _ => return None,
    };
    Some(Marker {
        path: path.transformed(map),
        snap,
        join,
    })
}

/// Whether `plot(marker=name)` knows the marker.
pub fn known(name: &str) -> bool {
    marker(name).is_some()
}
