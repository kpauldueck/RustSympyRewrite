//! SVG files: the same shapes, letters as paths.

use std::fmt::Write as _;

use crate::color::Rgba;
use crate::draw::{Cap, Drawing, Join, Op, Stroke};
use crate::geom::{Bbox, Path, Piece, Point};

fn number(x: f64) -> String {
    format!("{}", (x * 1000.0).round() / 1000.0 + 0.0)
}

fn color(c: Rgba, name: &str, out: &mut String) {
    let [r, g, b] = [c[0], c[1], c[2]].map(|x| (x * 255.0 + 0.5) as u8);
    let _ = write!(out, " {name}=\"#{r:02x}{g:02x}{b:02x}\"");
    if c[3] < 1.0 {
        let _ = write!(out, " {name}-opacity=\"{}\"", number(c[3]));
    }
}

fn shape(path: &Path, height: f64) -> String {
    let mut out = String::new();
    let mut add = |letter: char, points: &[Point]| {
        out.push(letter);
        for (i, [x, y]) in points.iter().enumerate() {
            let gap = if i == 0 { "" } else { " " };
            let _ = write!(out, "{gap}{} {}", number(*x), number(height - y));
        }
    };
    for piece in path.pieces() {
        match piece {
            Piece::Move(p) => add('M', &[p]),
            Piece::Line(p) => add('L', &[p]),
            Piece::Curve3(a, p) => add('Q', &[a, p]),
            Piece::Curve4(a, b, p) => add('C', &[a, b, p]),
            Piece::Close => add('Z', &[]),
        }
    }
    out
}

fn stroke(s: &Stroke, out: &mut String) {
    color(s.color, "stroke", out);
    let _ = write!(out, " stroke-width=\"{}\"", number(s.width));
    match s.cap {
        Cap::Butt => {}
        Cap::Round => *out += " stroke-linecap=\"round\"",
        Cap::Projecting => *out += " stroke-linecap=\"square\"",
    }
    match s.join {
        Join::Miter => {}
        Join::Round => *out += " stroke-linejoin=\"round\"",
        Join::Bevel => *out += " stroke-linejoin=\"bevel\"",
    }
    if let Some((offset, dashes)) = &s.dash {
        let all: Vec<String> = dashes.iter().map(|d| number(*d)).collect();
        let _ = write!(
            out,
            " stroke-dasharray=\"{}\" stroke-dashoffset=\"{}\"",
            all.join(" "),
            number(*offset)
        );
    }
}

impl Drawing {
    /// Best drawn with 72 pixels an inch, which are points.
    pub fn svg(&self) -> String {
        let (w, h) = (number(self.width), number(self.height));
        let mut clips: Vec<Bbox> = vec![];
        let mut body = String::new();
        for op in &self.ops {
            let (path, clip) = match op {
                Op::Text { clip, .. } => (op.text_outline().expect("a text"), clip),
                Op::Path { path, clip, .. } => (path.clone(), clip),
            };
            let d = shape(&path, self.height);
            if d.is_empty() {
                continue;
            }
            let _ = write!(body, "<path d=\"{d}\"");
            if let Some(b) = clip {
                let i = clips.iter().position(|c| c == b).unwrap_or_else(|| {
                    clips.push(*b);
                    clips.len() - 1
                });
                let _ = write!(body, " clip-path=\"url(#clip{i})\"");
            }
            match op {
                Op::Text { color: c, .. } => color(*c, "fill", &mut body),
                Op::Path {
                    fill,
                    stroke: s,
                    smooth,
                    ..
                } => {
                    match fill {
                        Some(c) => color(*c, "fill", &mut body),
                        None => body += " fill=\"none\"",
                    }
                    if let Some(s) = s {
                        stroke(s, &mut body);
                    }
                    if !smooth {
                        body += " shape-rendering=\"crispEdges\"";
                    }
                }
            }
            body += "/>\n";
        }
        let mut out = format!(
            "<?xml version=\"1.0\" encoding=\"utf-8\"?>\n<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{w}pt\" height=\"{h}pt\" viewBox=\"0 0 {w} {h}\">\n"
        );
        if !clips.is_empty() {
            out += "<defs>\n";
            for (i, b) in clips.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "<clipPath id=\"clip{i}\"><rect x=\"{}\" y=\"{}\" width=\"{}\" height=\"{}\"/></clipPath>",
                    number(b.x0),
                    number(self.height - b.y1),
                    number(b.width()),
                    number(b.height())
                );
            }
            out += "</defs>\n";
        }
        out += &body;
        out += "</svg>\n";
        out
    }
}
