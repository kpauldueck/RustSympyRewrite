//! Contours, and the methods of `Axes3D`.

use rsympy_matplotlib::artist::{Collection, LineStyle, Sort};
use rsympy_matplotlib::axes::Artist;
use rsympy_matplotlib::color::Colormap;
use rsympy_matplotlib::contour::{Grid, auto_levels};
use rsympy_matplotlib::geom::Path;

use super::things::{In, Thing, cmap_of, first, float, numbers, shared, type_error, value_error};
use crate::error::not_ported;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun;

fn shown(shape: &[usize]) -> String {
    let shape = shape.iter().map(|n| Obj::Int((*n as i64).into())).collect();
    pyrun::text(&Obj::tuple(shape), "str")
}

/// The points of the grid, as `_check_xyz` makes them, and its shape.
fn grid_of(x: &Obj, y: &Obj, z: &Obj) -> ([Vec<f64>; 3], [usize; 2]) {
    let ((sx, x), (sy, y), (sz, z)) = (numbers(x), numbers(y), numbers(z));
    let [rows, cols] = sz[..] else {
        type_error(format!("Input z must be 2D, not {}D", sz.len()));
    };
    if rows < 2 || cols < 2 {
        type_error(format!(
            "Input z must be at least a (2, 2) shaped array, but has shape {}",
            shown(&sz)
        ));
    }
    if sx.len() != sy.len() {
        type_error(format!(
            "Number of dimensions of x ({}) and y ({}) do not match",
            sx.len(),
            sy.len()
        ));
    }
    let (x, y) = match (&sx[..], &sy[..]) {
        ([nx], [ny]) => {
            for (name, n, of, m) in [("x", *nx, "columns", cols), ("y", *ny, "rows", rows)] {
                if n != m {
                    type_error(format!(
                        "Length of {name} ({n}) must match number of {of} in z ({m})"
                    ));
                }
            }
            let line = (0..rows).flat_map(|_| x.iter().copied()).collect();
            let up = y.iter().flat_map(|y| vec![*y; cols]).collect();
            (line, up)
        }
        ([_, _], _) => {
            for (name, s) in [("x", &sx), ("y", &sy)] {
                if *s != sz {
                    type_error(format!(
                        "Shapes of {name} {} and z {} do not match",
                        shown(s),
                        shown(&sz)
                    ));
                }
            }
            (x, y)
        }
        _ => type_error(format!(
            "Inputs x and y must be 1D or 2D, not {}D",
            sx.len()
        )),
    };
    ([x, y, z], [rows, cols])
}

/// `contour(x, y, z, levels)`, `contourf(...)`.
pub(super) fn contour(i: &In, args: &mut Args, filled: bool) -> Obj {
    let given = args.take("levels");
    let cmap = args.take("cmap").filter(|o| !matches!(o, Obj::None));
    let pos = std::mem::take(&mut args.pos);
    let (points, rest) = match &pos[..] {
        [_] | [_, _] => {
            let (shape, _) = numbers(&pos[0]);
            let count =
                |n: usize| super::things::np_array(vec![n], (0..n).map(|i| i as f64).collect());
            let [rows, cols] = shape[..] else {
                type_error(format!("Input z must be 2D, not {}D", shape.len()));
            };
            (grid_of(&count(cols), &count(rows), &pos[0]), &pos[1..])
        }
        [x, y, z, rest @ ..] if rest.len() < 2 => (grid_of(x, y, z), rest),
        _ => type_error(format!(
            "{}() takes from 1 to 4 positional arguments but {} were given",
            args.name,
            pos.len()
        )),
    };
    let ([x, y, z], [_, cols]) = points;
    let ends = |v: &[f64]| {
        let finite = v.iter().copied().filter(|x| x.is_finite());
        finite.fold((f64::INFINITY, f64::NEG_INFINITY), |(a, b), x| {
            (a.min(x), b.max(x))
        })
    };
    let (low, high) = ends(&z);
    if low > high {
        not_ported("contours of no numbers");
    }
    let wanted = given
        .filter(|o| !matches!(o, Obj::None))
        .or(rest.first().cloned());
    let levels = match &wanted {
        None => auto_levels(low, high, 7),
        Some(Obj::Int(n)) => auto_levels(low, high, n.as_usize().unwrap_or(1)),
        Some(o) => numbers(o).1,
    };
    if filled && levels.len() < 2 {
        value_error("Filled contours require at least 2 levels.");
    }
    if levels.windows(2).any(|w| w[1] - w[0] <= 0.0) {
        value_error("Contour levels must be increasing");
    }
    let ((x0, x1), (y0, y1)) = (ends(&x), ends(&y));
    let mut grid = Grid::new(x, y, z, cols);
    let (paths, layers): (Vec<Path>, Vec<f64>) = if filled {
        let between = |(k, w): (usize, &[f64])| {
            let lower = if k == 0 && w[0] == low {
                w[0] - 1.0
            } else {
                w[0]
            };
            (grid.filled(lower, w[1]), 0.5 * (w[0] + w[1]))
        };
        levels.windows(2).enumerate().map(between).unzip()
    } else {
        levels.iter().map(|l| (grid.lines(*l), *l)).unzip()
    };
    let mut c = Collection::new(Sort::Contour, paths);
    c.limits = ends_of(&levels);
    c.set_array(Some(layers));
    c.filled = filled;
    c.cmap = cmap.map_or(Colormap::Viridis, |o| cmap_of(&o));
    c.edges = vec![];
    if filled {
        c.smooth = false;
        c.zorder = 1.0;
    } else {
        c.faces = vec![];
        c.widths = vec![1.5];
        c.zorder = 2.0;
        c.label = "_nolegend_".into();
        // (of one colour: what is below 0 is dashed)
        if c.cmap.is_plain() {
            let eps = -(high - low) * 1e-15;
            let dashed = LineStyle::parse("dashed").expect("a style");
            let style = |l: &f64| {
                if *l < eps {
                    dashed.clone()
                } else {
                    LineStyle::Solid
                }
            };
            c.styles = levels.iter().map(style).collect();
        }
    }
    let c = shared(c);
    Thing::Collection(c.clone()).update(&args.kw);
    let mut a = i.axes.borrow_mut();
    if c.borrow().label.is_empty() {
        c.borrow_mut().label = format!("_child{}", a.children.len());
    }
    a.add_contours(c.clone(), [[x0, y0], [x1, y1]]);
    Thing::Collection(c).obj()
}

fn ends_of(levels: &[f64]) -> Option<(f64, f64)> {
    Some((*levels.first()?, *levels.last()?))
}

/// `plot(x, y, z, ...)`.
fn plot(i: &In, args: &mut Args) -> Obj {
    let z = match args.pos.get(2) {
        Some(Obj::Str(_)) | None => args.take("zs"),
        Some(_) => Some(args.pos.remove(2)),
    };
    if args.pos.len() > 3 {
        not_ported("plot of several lines in 3D");
    }
    let first = !i.axes.borrow().has_data();
    let lines = super::axes::plot(i, args);
    let z = z.map_or(vec![0.0], |z| numbers(&z).1);
    let mut a = i.axes.borrow_mut();
    let Some(Artist::Line(line)) = a.children.last().cloned() else {
        not_ported("plot of no line in 3D");
    };
    let l = &mut *line.borrow_mut();
    let z = if z.len() == 1 {
        vec![z[0]; l.x.len()]
    } else {
        z
    };
    if z.len() != l.x.len() {
        value_error("shape mismatch: objects cannot be broadcast to a single shape");
    }
    a.add_points(&l.x, &l.y, &z, first);
    l.z = Some(z);
    lines
}

/// `plot_surface(x, y, z, cmap=...)`.
fn surface(i: &In, args: &mut Args) -> Obj {
    let (rs, cs) = (args.take("rstride"), args.take("cstride"));
    let cmap = args.take("cmap").filter(|o| !matches!(o, Obj::None));
    let Some(cmap) = cmap else {
        not_ported("plot_surface without a map of colours");
    };
    let [x, y, z] = first(args, ["X", "Y", "Z"], 3).map(Option::unwrap);
    let shape = numbers(&z).0;
    let [rows, cols] = shape[..] else {
        value_error("Argument Z must be 2-dimensional.");
    };
    let ((sx, x), (sy, y), (_, z)) = (numbers(&x), numbers(&y), numbers(&z));
    // (each has one number for a point, or a row or a column of them)
    let spread = |s: &[usize], v: Vec<f64>| -> Vec<f64> {
        let (r, c) = match *s {
            [c] => (1, c),
            [r, c] => (r, c),
            _ => not_ported("plot_surface of these arrays"),
        };
        if (r != 1 && r != rows) || (c != 1 && c != cols) {
            value_error("shape mismatch: objects cannot be broadcast to a single shape");
        }
        (0..rows * cols)
            .map(|k| v[(k / cols).min(r - 1) * c + (k % cols).min(c - 1)])
            .collect()
    };
    let (x, y) = (spread(&sx, x), spread(&sy, y));
    let default = if rs.is_none() && cs.is_none() {
        None
    } else {
        Some(10)
    };
    let stride = |o: Option<Obj>, n: usize| {
        let given = o.map(|o| float(&o) as usize).or(default);
        given.unwrap_or(n.div_ceil(50)).max(1)
    };
    let (rs, cs) = (stride(rs, rows), stride(cs, cols));
    let steps =
        |n: usize, by: usize| -> Vec<usize> { (0..n - 1).step_by(by).chain([n - 1]).collect() };
    let (mut polygons, mut heights) = (vec![], vec![]);
    for r in steps(rows, rs).windows(2) {
        for c in steps(cols, cs).windows(2) {
            // around the patch, from its first corner along the row
            let around = (c[0]..c[1])
                .map(|j| (r[0], j))
                .chain((r[0]..r[1]).map(|i| (i, c[1])))
                .chain((c[0] + 1..=c[1]).rev().map(|j| (r[1], j)))
                .chain((r[0] + 1..=r[1]).rev().map(|i| (i, c[0])));
            let points: Vec<[f64; 3]> = around
                .map(|(i, j)| [x[i * cols + j], y[i * cols + j], z[i * cols + j]])
                .filter(|p| p.iter().all(|x| x.is_finite()))
                .collect();
            if !points.is_empty() {
                let sum: f64 = points.iter().map(|p| p[2]).sum();
                heights.push(sum / points.len() as f64);
                polygons.push(points);
            }
        }
    }
    let mut c = Collection::new(Sort::Polygons, vec![]);
    c.points = Some(polygons);
    c.set_array(Some(heights));
    c.cmap = cmap_of(&cmap);
    let c = shared(c);
    Thing::Collection(c.clone()).update(&args.kw);
    let mut a = i.axes.borrow_mut();
    let first = !a.has_data();
    if c.borrow().label.is_empty() {
        c.borrow_mut().label = format!("_child{}", a.children.len());
    }
    a.add(Artist::Collection(c.clone()));
    a.add_points(&x, &y, &z, first);
    Thing::Collection(c).obj()
}

pub(super) fn method(i: &In, name: &str, args: &mut Args) -> Option<Obj> {
    args.name = name.to_string();
    match name {
        "plot" => Some(plot(i, args)),
        "plot_surface" => Some(surface(i, args)),
        "view_init" => {
            let angles = first(args, ["elev", "azim"], 0);
            let mut a = i.axes.borrow_mut();
            let view = a.three.as_mut()?;
            let [elev, azim] = angles.map(|o| o.filter(|o| !matches!(o, Obj::None)));
            view.elev = elev.map_or(30.0, |o| float(&o));
            view.azim = azim.map_or(-60.0, |o| float(&o));
            Some(Obj::None)
        }
        "grid" => {
            super::axes::grid(&mut i.axes.borrow_mut(), &[0, 1, 2], args);
            Some(Obj::None)
        }
        "set_aspect" if !matches!(&args.pos[..], [Obj::Str(s)] if &**s == "auto") => {
            not_ported("set_aspect in 3D")
        }
        "contour" | "contourf" | "text" | "annotate" | "fill" | "fill_between" | "axhline"
        | "axvline" | "add_patch" | "add_line" => not_ported(format!("{name} in 3D")),
        _ => None,
    }
}
