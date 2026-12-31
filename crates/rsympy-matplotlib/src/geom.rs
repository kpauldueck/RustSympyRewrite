//! Points, boxes, affine maps and paths (`matplotlib.transforms`,
//! `matplotlib.path`).

pub type Point = [f64; 2];

/// `x' = a*x + c*y + e`, `y' = b*x + d*y + f`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Affine {
    pub a: f64,
    pub b: f64,
    pub c: f64,
    pub d: f64,
    pub e: f64,
    pub f: f64,
}

impl Affine {
    pub const IDENTITY: Affine = Affine::scale(1.0, 1.0);

    pub const fn scale(x: f64, y: f64) -> Affine {
        Affine {
            a: x,
            b: 0.0,
            c: 0.0,
            d: y,
            e: 0.0,
            f: 0.0,
        }
    }

    pub const fn translate(x: f64, y: f64) -> Affine {
        Affine {
            a: 1.0,
            b: 0.0,
            c: 0.0,
            d: 1.0,
            e: x,
            f: y,
        }
    }

    pub fn rotate_deg(angle: f64) -> Affine {
        let (sin, cos) = angle.to_radians().sin_cos();
        Affine {
            a: cos,
            b: sin,
            c: -sin,
            d: cos,
            e: 0.0,
            f: 0.0,
        }
    }

    /// The map that first does `self` and then `next`.
    pub fn then(self, next: Affine) -> Affine {
        let (s, n) = (self, next);
        Affine {
            a: n.a * s.a + n.c * s.b,
            b: n.b * s.a + n.d * s.b,
            c: n.a * s.c + n.c * s.d,
            d: n.b * s.c + n.d * s.d,
            e: n.a * s.e + n.c * s.f + n.e,
            f: n.b * s.e + n.d * s.f + n.f,
        }
    }

    pub fn apply(self, [x, y]: Point) -> Point {
        [
            self.a * x + self.c * y + self.e,
            self.b * x + self.d * y + self.f,
        ]
    }
}

/// `Bbox`: two corners, which need not be in order.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Bbox {
    pub x0: f64,
    pub y0: f64,
    pub x1: f64,
    pub y1: f64,
}

impl Bbox {
    pub const UNIT: Bbox = Bbox::new(0.0, 0.0, 1.0, 1.0);

    pub const fn new(x0: f64, y0: f64, x1: f64, y1: f64) -> Bbox {
        Bbox { x0, y0, x1, y1 }
    }

    pub fn from_bounds(x: f64, y: f64, w: f64, h: f64) -> Bbox {
        Bbox::new(x, y, x + w, y + h)
    }

    pub fn width(&self) -> f64 {
        self.x1 - self.x0
    }

    pub fn height(&self) -> f64 {
        self.y1 - self.y0
    }

    pub fn translated(&self, x: f64, y: f64) -> Bbox {
        Bbox::new(self.x0 + x, self.y0 + y, self.x1 + x, self.y1 + y)
    }

    pub fn union(boxes: &[Bbox]) -> Option<Bbox> {
        boxes.iter().copied().reduce(|a, b| {
            Bbox::new(
                a.x0.min(b.x0),
                a.y0.min(b.y0),
                a.x1.max(b.x1),
                a.y1.max(b.y1),
            )
        })
    }

    pub fn intersects(&self, o: &Bbox) -> bool {
        self.x0.max(o.x0) <= self.x1.min(o.x1) && self.y0.max(o.y0) <= self.y1.min(o.y1)
    }

    /// `BboxTransformTo(self)`: the unit square to this box.
    pub fn transform_to(&self) -> Affine {
        Affine {
            a: self.x1 - self.x0,
            b: 0.0,
            c: 0.0,
            d: self.y1 - self.y0,
            e: self.x0,
            f: self.y0,
        }
    }

    /// `BboxTransformFrom(self)`: this box to the unit square.
    pub fn transform_from(&self) -> Affine {
        let (x, y) = (1.0 / (self.x1 - self.x0), 1.0 / (self.y1 - self.y0));
        Affine {
            a: x,
            b: 0.0,
            c: 0.0,
            d: y,
            e: -self.x0 * x,
            f: -self.y0 * y,
        }
    }

    /// `shrunk_to_aspect(box_aspect, container, fig_aspect)` with the box
    /// itself as the container.
    pub fn shrunk_to_aspect(&self, box_aspect: f64, fig_aspect: f64) -> Bbox {
        let (w, h) = (self.width(), self.height());
        let height = w * box_aspect / fig_aspect;
        let (w, h) = if height <= h {
            (w, height)
        } else {
            (h * fig_aspect / box_aspect, h)
        };
        Bbox::from_bounds(self.x0, self.y0, w, h)
    }

    /// `anchored("C", container)`.
    pub fn centred_in(&self, c: &Bbox) -> Bbox {
        self.translated(
            (c.x0 + 0.5 * (c.width() - self.width())) - self.x0,
            (c.y0 + 0.5 * (c.height() - self.height())) - self.y0,
        )
    }
}

/// `transforms._nonsingular`.
pub fn nonsingular(v0: f64, v1: f64, expander: f64, tiny: f64) -> (f64, f64) {
    if !v0.is_finite() || !v1.is_finite() {
        return (-expander, expander);
    }
    let (mut v0, mut v1) = if v1 < v0 { (v1, v0) } else { (v0, v1) };
    let largest = v0.abs().max(v1.abs());
    if largest < (1e6 / tiny) * f64::MIN_POSITIVE {
        return (-expander, expander);
    }
    if v1 - v0 <= largest * tiny {
        v0 -= expander * v0.abs();
        v1 += expander * v1.abs();
    }
    (v0, v1)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    Move,
    Line,
    /// A control point and the end.
    Curve3,
    /// Two control points and the end.
    Curve4,
    /// (the point means nothing)
    Close,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Path {
    pub points: Vec<Point>,
    pub codes: Vec<Code>,
}

/// One piece of a path.
#[derive(Clone, Copy, Debug)]
pub enum Piece {
    Move(Point),
    Line(Point),
    Curve3(Point, Point),
    Curve4(Point, Point, Point),
    Close,
}

impl Path {
    /// A line through the points.
    pub fn line(points: Vec<Point>) -> Path {
        let codes = (0..points.len())
            .map(|i| if i == 0 { Code::Move } else { Code::Line })
            .collect();
        Path { points, codes }
    }

    /// `Path._create_closed(points)`.
    pub fn closed(mut points: Vec<Point>) -> Path {
        let first = points[0];
        points.push(first);
        let mut p = Path::line(points);
        *p.codes.last_mut().expect("a point") = Code::Close;
        p
    }

    /// `Path.unit_rectangle()`.
    pub fn unit_rectangle() -> Path {
        Path::closed(vec![[0.0, 0.0], [1.0, 0.0], [1.0, 1.0], [0.0, 1.0]])
    }

    /// `Path.unit_circle()`: eight curves.
    pub fn unit_circle() -> Path {
        let magic = 0.265_203_1;
        let sq = std::f64::consts::FRAC_1_SQRT_2;
        let m45 = sq * magic;
        let points = vec![
            [0.0, -1.0],
            [magic, -1.0],
            [sq - m45, -sq - m45],
            [sq, -sq],
            [sq + m45, -sq + m45],
            [1.0, -magic],
            [1.0, 0.0],
            [1.0, magic],
            [sq + m45, sq - m45],
            [sq, sq],
            [sq - m45, sq + m45],
            [magic, 1.0],
            [0.0, 1.0],
            [-magic, 1.0],
            [-sq + m45, sq + m45],
            [-sq, sq],
            [-sq - m45, sq - m45],
            [-1.0, magic],
            [-1.0, 0.0],
            [-1.0, -magic],
            [-sq - m45, -sq + m45],
            [-sq, -sq],
            [-sq + m45, -sq - m45],
            [-magic, -1.0],
            [0.0, -1.0],
            [0.0, -1.0],
        ];
        let mut codes = vec![Code::Curve4; points.len()];
        codes[0] = Code::Move;
        codes[points.len() - 1] = Code::Close;
        Path { points, codes }
    }

    pub fn push(&mut self, code: Code, p: Point) {
        self.codes.push(code);
        self.points.push(p);
    }

    pub fn extend(&mut self, other: &Path) {
        self.points.extend_from_slice(&other.points);
        self.codes.extend_from_slice(&other.codes);
    }

    pub fn transformed(&self, t: Affine) -> Path {
        Path {
            points: self.points.iter().map(|p| t.apply(*p)).collect(),
            codes: self.codes.clone(),
        }
    }

    /// The pieces; a point that is not finite ends the line, which goes on at
    /// the next one that is.
    pub fn pieces(&self) -> Vec<Piece> {
        let mut out = Vec::with_capacity(self.points.len());
        let finite = |p: &Point| p[0].is_finite() && p[1].is_finite();
        let mut broken = false;
        // where the last part began, and whether a point was left out since
        let (mut start, mut split) = ([f64::NAN; 2], false);
        let mut i = 0;
        while i < self.points.len() {
            let n = match self.codes[i] {
                Code::Curve3 => 2,
                Code::Curve4 => 3,
                _ => 1,
            };
            let Some(points) = self.points.get(i..i + n) else {
                break;
            };
            if self.codes[i] == Code::Move {
                (start, split) = (points[0], false);
            }
            if self.codes[i] == Code::Close {
                if !broken {
                    // (as `PathNanRemover` does it)
                    out.push(if split && finite(&start) {
                        Piece::Line(start)
                    } else {
                        Piece::Close
                    });
                }
            } else if !points.iter().all(finite) {
                broken = true;
                split = true;
            } else if broken || self.codes[i] == Code::Move {
                out.push(Piece::Move(points[n - 1]));
                broken = false;
            } else {
                out.push(match *points {
                    [p] => Piece::Line(p),
                    [a, p] => Piece::Curve3(a, p),
                    [a, b, p] => Piece::Curve4(a, b, p),
                    _ => unreachable!(),
                });
            }
            i += n;
        }
        out
    }

    /// The corners and the extreme points of the curves, as
    /// `_update_patch_limits` and `get_extents` collect them.
    pub fn extreme_points(&self) -> Vec<Point> {
        let mut out = Vec::new();
        let mut at = [0.0, 0.0];
        let mut start = at;
        for piece in self.pieces() {
            match piece {
                Piece::Move(p) => {
                    at = p;
                    start = p;
                    out.push(p);
                }
                Piece::Line(p) => {
                    out.push(p);
                    at = p;
                }
                Piece::Curve3(a, p) => {
                    let c1 = [0, 1].map(|k| at[k] + 2.0 / 3.0 * (a[k] - at[k]));
                    let c2 = [0, 1].map(|k| p[k] + 2.0 / 3.0 * (a[k] - p[k]));
                    cubic_extremes(at, c1, c2, p, &mut out);
                    at = p;
                }
                Piece::Curve4(a, b, p) => {
                    cubic_extremes(at, a, b, p, &mut out);
                    at = p;
                }
                Piece::Close => {
                    at = start;
                    out.push(start);
                }
            }
        }
        out
    }

    pub fn extents(&self) -> Option<Bbox> {
        let mut out: Option<Bbox> = None;
        for [x, y] in self.extreme_points() {
            let b = out.get_or_insert(Bbox::new(x, y, x, y));
            *b = Bbox::new(b.x0.min(x), b.y0.min(y), b.x1.max(x), b.y1.max(y));
        }
        out
    }
}

fn cubic_at(p: [Point; 4], t: f64) -> Point {
    let u = 1.0 - t;
    let w = [u * u * u, 3.0 * u * u * t, 3.0 * u * t * t, t * t * t];
    [0, 1].map(|k| (0..4).map(|i| w[i] * p[i][k]).sum())
}

fn cubic_extremes(p0: Point, p1: Point, p2: Point, p3: Point, out: &mut Vec<Point>) {
    let p = [p0, p1, p2, p3];
    out.push(p0);
    for k in 0..2 {
        // the derivative a*t**2 + b*t + c
        let c = p1[k] - p0[k];
        let b = 2.0 * (p2[k] - 2.0 * p1[k] + p0[k]);
        let a = p3[k] - 3.0 * p2[k] + 3.0 * p1[k] - p0[k];
        let mut roots = vec![];
        if a.abs() < 1e-300 {
            if b != 0.0 {
                roots.push(-c / b);
            }
        } else {
            let d = b * b - 4.0 * a * c;
            if d >= 0.0 {
                let d = d.sqrt();
                roots.extend([(-b - d) / (2.0 * a), (-b + d) / (2.0 * a)]);
            }
        }
        for t in roots {
            if t > 0.0 && t < 1.0 {
                out.push(cubic_at(p, t));
            }
        }
    }
    out.push(p3);
}
