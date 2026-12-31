//! What a figure draws: paths and texts, in pixels, y upwards.

use std::fmt::Write as _;

use crate::color::Rgba;
use crate::geom::{Bbox, Code, Path, Point};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cap {
    Butt,
    Round,
    Projecting,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Join {
    Miter,
    Round,
    Bevel,
}

/// How the outline of a path is drawn.
#[derive(Clone, Debug)]
pub struct Stroke {
    pub color: Rgba,
    /// In pixels, as the dashes.
    pub width: f64,
    pub cap: Cap,
    pub join: Join,
    pub dash: Option<(f64, Vec<f64>)>,
}

#[derive(Clone, Debug)]
pub enum Op {
    Path {
        path: Path,
        fill: Option<Rgba>,
        stroke: Option<Stroke>,
        clip: Option<Bbox>,
        /// Whether the points go to the middle of pixels; `None`: if all lines
        /// are horizontal or vertical.
        snap: Option<bool>,
        /// Pixels at its edge are partly covered (`antialiased`).
        smooth: bool,
    },
    Text {
        at: Point,
        text: String,
        size: f64,
        /// In degrees.
        angle: f64,
        color: Rgba,
        bold: bool,
        clip: Option<Bbox>,
    },
}

/// The picture of a figure.
#[derive(Clone, Debug)]
pub struct Drawing {
    pub width: f64,
    pub height: f64,
    pub ops: Vec<Op>,
}

fn number(x: f64) -> String {
    if !x.is_finite() {
        return "nan".into();
    }
    format!("{}", (x * 1000.0).round() / 1000.0 + 0.0)
}

fn color(c: Option<Rgba>) -> String {
    match c {
        Some(c) if c[3] != 0.0 => {
            let mut out = String::from("#");
            for v in c {
                let _ = write!(out, "{:02x}", (v * 255.0 + 0.5) as u8);
            }
            out
        }
        _ => "none".into(),
    }
}

impl Drawing {
    /// A line for each path and text, as `oracle/matplotlib_log.py` writes
    /// what the original draws.
    pub fn log(&self) -> Vec<String> {
        self.ops.iter().map(Op::log).collect()
    }
}

impl Op {
    fn log(&self) -> String {
        let clip = |b: &Option<Bbox>| {
            b.map_or(String::new(), |b| {
                format!(" clip={}", [b.x0, b.y0, b.x1, b.y1].map(number).join(","))
            })
        };
        match self {
            Op::Text {
                at,
                text,
                size,
                angle,
                color: c,
                clip: b,
                bold: _,
            } => format!(
                "text {},{} size={} angle={} colour={}{} {text}",
                number(at[0]),
                number(at[1]),
                number(*size),
                number(*angle),
                color(Some(*c)),
                clip(b),
            ),
            Op::Path {
                path,
                fill,
                stroke,
                clip: b,
                snap,
                smooth,
            } => {
                let mut out = format!("path face={}", color(*fill));
                if let Some(s) = stroke.as_ref().filter(|s| s.color[3] != 0.0) {
                    let cap = match s.cap {
                        Cap::Butt => "butt",
                        Cap::Round => "round",
                        Cap::Projecting => "projecting",
                    };
                    let join = match s.join {
                        Join::Miter => "miter",
                        Join::Round => "round",
                        Join::Bevel => "bevel",
                    };
                    let _ = write!(
                        out,
                        " edge={} width={} cap={cap} join={join}",
                        color(Some(s.color)),
                        number(s.width)
                    );
                    if let Some((offset, dashes)) = &s.dash {
                        let all: Vec<String> = [offset]
                            .into_iter()
                            .chain(dashes)
                            .map(|x| number(*x))
                            .collect();
                        let _ = write!(out, " dash={}", all.join(","));
                    }
                }
                let snap = match snap {
                    None => "None",
                    Some(true) => "True",
                    Some(false) => "False",
                };
                let hard = if *smooth { "" } else { " hard" };
                let _ = write!(out, "{}{hard} snap={snap}", clip(b));
                for ([x, y], c) in path.points.iter().zip(&path.codes) {
                    let letter = match c {
                        Code::Move => 'M',
                        Code::Line => 'L',
                        Code::Curve3 => 'Q',
                        Code::Curve4 => 'C',
                        Code::Close => {
                            out += " Z";
                            continue;
                        }
                    };
                    let _ = write!(out, " {letter}{},{}", number(*x), number(*y));
                }
                out
            }
        }
    }
}
