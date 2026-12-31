//! The parts against `oracle/diff/matplotlib_parts.json`.

use serde_json::{Value, json};

use crate::color::{self, Colormap};
use crate::draw::{Drawing, Op};
use crate::geom::{Code, Path, nonsingular};
use crate::raster::Image;
use crate::ticker::{self, AUTO_STEPS, MAXN_STEPS, MaxN};
use crate::{font, mathtext};

fn path(p: &Path) -> Value {
    let rows = p.points.iter().zip(&p.codes).map(|(p, c)| {
        let c = match c {
            Code::Move => 1,
            Code::Line => 2,
            Code::Curve3 => 3,
            Code::Curve4 => 4,
            Code::Close => 79,
        };
        json!([p[0], p[1], c])
    });
    Value::Array(rows.collect())
}

fn postscript(name: &str) -> &str {
    match name {
        "rm" => "DejaVuSans",
        "it" => "DejaVuSans-Oblique",
        "bf" => "DejaVuSans-Bold",
        "bfit" => "DejaVuSans-BoldOblique",
        "tt" => "DejaVuSansMono",
        "ex" => "DejaVuSansDisplay",
        "cmsy" => "Cmsy10",
        "stix" => "STIXGeneral-Regular",
        "stixit" => "STIXGeneral-Italic",
        "stixbf" => "STIXGeneral-Bold",
        "stixbfit" => "STIXGeneral-BoldItalic",
        "nonuni" => "STIXNonUnicode-Regular",
        "nonuniit" => "STIXNonUnicode-Italic",
        "nonunibf" => "STIXNonUnicode-Bold",
        "1" => "STIXSizeOneSym-Regular",
        "2" => "STIXSizeTwoSym-Regular",
        "3" => "STIXSizeThreeSym-Regular",
        "4" => "STIXSizeFourSym-Regular",
        "5" => "STIXSizeFiveSym-Regular",
        n => n,
    }
}

fn answer(kind: &str, a: &[Value]) -> Value {
    let f = |i: usize| a[i].as_f64().expect("a number");
    let s = |i: usize| a[i].as_str().expect("a text");
    match kind {
        "text" => {
            let (w, h, d) = font::measure(font::font("rm"), s(0), f(1));
            let placed = font::layout(font::font("rm"), s(0), f(1));
            let xs: Vec<f64> = placed.iter().map(|p| p.x).collect();
            json!([w, h, d, xs])
        }
        "outline" => {
            let c = s(0).chars().next().expect("a character");
            path(&font::font("rm").outline(c as u32, f(1)))
        }
        "formula" => match mathtext::parse(s(0), f(1), 72.0) {
            Err(_) => Value::Null,
            Ok(m) => {
                let glyphs: Vec<Value> = (m.glyphs().iter())
                    .map(|(n, size, c, x, y)| json!([postscript(n), size, c, x, y]))
                    .collect();
                json!([m.width, m.height, m.descent, glyphs, m.rects])
            }
        },
        "ticks" => {
            let t = MaxN {
                nbins: f(2) as usize,
                steps: AUTO_STEPS,
                min_n_ticks: 2,
                three_d: false,
            };
            let ticks = t.tick_values(f(0), f(1));
            let (labels, offset) = ticker::scalar_labels(&ticks, (f(0), f(1)));
            json!([ticks, labels, offset])
        }
        "levels" => {
            let t = MaxN {
                nbins: f(2) as usize + 1,
                steps: MAXN_STEPS,
                min_n_ticks: 1,
                three_d: false,
            };
            json!(t.tick_values(f(0), f(1)))
        }
        "nonsingular" => {
            let (x, y) = nonsingular(f(0), f(1), 0.05, 1e-15);
            json!([x, y])
        }
        "log" => {
            let view = (f(0), f(1));
            let minor = a[3].as_bool().expect("a bool");
            let ticks = ticker::log_ticks(view, 1e-300, f(2) as usize, minor);
            json!([ticks, ticker::log_labels(&ticks, view)])
        }
        "colour" => json!(color::parse(s(0))),
        "map" => {
            let m = if s(0) == "jet" {
                Colormap::Jet
            } else {
                Colormap::Viridis
            };
            json!(m.at(f(1)))
        }
        _ => panic!("{kind}"),
    }
}

fn alike(a: &Value, b: &Value, least: f64) -> bool {
    match (a, b) {
        (Value::Number(a), Value::Number(b)) => {
            let (a, b) = (a.as_f64().unwrap(), b.as_f64().unwrap());
            (a - b).abs() <= 1e-9 * a.abs().max(b.abs()).max(1e-6) + least
        }
        (Value::Array(a), Value::Array(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| alike(a, b, least))
        }
        _ => a == b,
    }
}

#[test]
fn parts_as_in_matplotlib() {
    let file = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../oracle/diff/matplotlib_parts.json"
    );
    let text = std::fs::read_to_string(file).expect("the vectors");
    let rows: Vec<Value> = serde_json::from_str(&text).expect("JSON");
    let mut wrong = vec![];
    for row in &rows {
        let kind = row["kind"].as_str().expect("a kind");
        let got = answer(kind, row["args"].as_array().expect("arguments"));
        // (the parts of a composite glyph are rounded one by one there, 1/64
        // pixel)
        let least = if matches!(kind, "formula" | "outline") {
            0.016
        } else {
            0.0
        };
        if !alike(&got, &row["answer"], least) {
            wrong.push(format!(
                "{kind} {}\n  {got}\n  {}",
                row["args"], row["answer"]
            ));
        }
    }
    let shown: Vec<&String> = wrong.iter().take(40).collect();
    assert!(
        wrong.is_empty(),
        "{} of {}: {shown:#?}",
        wrong.len(),
        rows.len()
    );
}

/// A square of `size` pixels with one corner at `at`, in half red.
fn square(at: f64, size: f64) -> Image {
    let far = at + size;
    let op = Op::Path {
        path: Path::closed(vec![[at, at], [far, at], [far, far], [at, far]]),
        fill: Some([1.0, 0.0, 0.0, 0.5]),
        stroke: None,
        clip: None,
        snap: Some(false),
        smooth: true,
    };
    let drawing = Drawing {
        width: 4.0,
        height: 4.0,
        ops: vec![op],
    };
    drawing.image()
}

#[test]
fn edges_cover_a_part_of_the_pixels() {
    let i = square(1.0, 2.0);
    let red = [255, 0, 0, 128];
    assert_eq!(i.pixels[5], red);
    assert_eq!(i.pixels.iter().filter(|p| **p == red).count(), 4);
    // (half of a pixel in both directions)
    let i = square(0.5, 2.0);
    let opacity = |x: usize, y: usize| i.pixels[(3 - y) * 4 + x][3];
    assert_eq!(opacity(1, 1), 128);
    assert!((63..=65).contains(&opacity(0, 1)));
    assert!((31..=33).contains(&opacity(0, 0)));
    assert_eq!(opacity(3, 3), 0);
}

#[test]
fn png_files_can_be_read_again() {
    let i = square(0.5, 2.0);
    let file = i.png(100.0);
    let back = Image::read(&file).expect("a picture");
    assert!(back == i);
    assert!(i.difference(&back).0 == 0.0);
    assert!(i.difference(&square(1.0, 2.0)).0 > 0.0);
    // (what is not whole is no picture, and nothing worse)
    for end in 0..file.len() - 12 {
        assert!(Image::read(&file[..end]).is_none(), "{end}");
    }
    for at in 0..file.len() {
        let mut broken = file.clone();
        broken[at] ^= 0x55;
        let _ = Image::read(&broken);
    }
}
