//! The methods and attributes of `Axes` and `Axes3D`.

use rsympy_matplotlib::artist::{Collection, Line, Patch, Shape, Sort};
use rsympy_matplotlib::axes::{Artist, Axes, Grid, SIDES, Scale, Side};
use rsympy_matplotlib::color::{self, Rgba};
use rsympy_matplotlib::geom::Path;
use rsympy_matplotlib::legend::Legend;
use rsympy_matplotlib::text::{Place, Text};

use super::things::{
    In, Thing, artist_obj, first, float, legend_place, np_float, numbers, pair, shared, string,
    type_error, unknown, value_error,
};
use crate::error::{ErrorKind, not_ported};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::parsing::{dispatch, pyrun};
use crate::warnings;

/// 0, 1 or 2 for a name such as `xlim`, and what follows the letter.
fn axis_of(name: &str) -> Option<(usize, &str)> {
    let k = "xyz".find(name.chars().next()?)?;
    Some((k, &name[1..]))
}

fn is_none(o: &Obj) -> bool {
    matches!(o, Obj::None)
}

/// `set_name(value)` with one value.
pub(super) fn set(i: &In, name: &str, o: &Obj) -> bool {
    let a = &mut *i.axes.borrow_mut();
    match name {
        "aspect" => {
            a.aspect = match o {
                Obj::Str(s) if &**s == "auto" => None,
                Obj::Str(s) if &**s == "equal" => Some(1.0),
                o => {
                    let x = float(o);
                    if x <= 0.0 || !x.is_finite() {
                        value_error("aspect must be finite and positive ");
                    }
                    Some(x)
                }
            }
        }
        "autoscale_on" => {
            for axis in &mut a.axis {
                axis.autoscale = o.truthy();
            }
        }
        "visible" => a.visible = o.truthy(),
        "frame_on" => a.frame = o.truthy(),
        "clip_on" | "label" => {}
        _ => match axis_of(name) {
            Some((k, rest)) if k < a.axis.len() => match rest {
                "lim" => limits(a, k, std::slice::from_ref(o), None),
                "scale" => {
                    let scale = match &*string(o) {
                        "linear" => Scale::Linear,
                        "log" => Scale::Log,
                        s => not_ported(format!("the scale {s}")),
                    };
                    a.set_scale(k, scale);
                }
                "margin" => {
                    let m = float(o);
                    if m <= -0.5 {
                        value_error("margin must be greater than -0.5");
                    }
                    a.set_margin(k, m);
                }
                "label" => a.axis[k].label.text = string(o),
                "ticks" => a.axis[k].fixed = Some((numbers(o).1, None)),
                "ticklabels" => {
                    let labels: Vec<String> = dispatch::iterate(o).iter().map(string).collect();
                    match &mut a.axis[k].fixed {
                        Some((at, l)) if at.len() == labels.len() => *l = Some(labels),
                        None if labels.is_empty() => a.axis[k].tick_labels = false,
                        _ => not_ported("labels for ticks without places"),
                    }
                }
                _ => return false,
            },
            _ if name == "title" => a.title.text = string(o),
            _ => return false,
        },
    }
    true
}

/// `get_name()`.
pub(super) fn get(i: &In, name: &str) -> Option<Obj> {
    let a = &mut *i.axes.borrow_mut();
    Some(match name {
        "aspect" => a.aspect.map_or_else(|| Obj::str("auto"), Obj::Float),
        "title" => Obj::str(&a.title.text),
        "legend" => legend(i, a),
        "autoscale_on" => Obj::Bool(a.axis.iter().all(|x| x.autoscale)),
        "figure" => Thing::Figure(i.figure.clone()).obj(),
        "visible" => Obj::Bool(a.visible),
        _ => {
            let (k, rest) = axis_of(name)?;
            if k >= a.axis.len() {
                return None;
            }
            match rest {
                "lim" | "bound" => {
                    let (mut x, mut y) = a.view(k);
                    if rest == "bound" && x > y {
                        (x, y) = (y, x);
                    }
                    Obj::tuple(vec![np_float(x), np_float(y)])
                }
                "label" => Obj::str(&a.axis[k].label.text),
                "scale" => Obj::str(match a.axis[k].scale {
                    Scale::Linear => "linear",
                    Scale::Log => "log",
                }),
                "axis" => Thing::Axis(i.clone(), k).obj(),
                _ => return None,
            }
        }
    })
}

fn legend(i: &In, a: &Axes) -> Obj {
    match a.legend {
        Some(_) => Thing::Legend(i.clone()).obj(),
        None => Obj::None,
    }
}

pub(super) fn attribute(i: &In, name: &str) -> Option<Obj> {
    let a = i.axes.borrow();
    let some = |f: fn(&Artist) -> bool| {
        let children = a.children.iter().filter(|c| f(c)).map(artist_obj);
        Thing::List(children.collect()).obj()
    };
    Some(match name {
        "lines" => some(|c| matches!(c, Artist::Line(_))),
        "patches" => some(|c| matches!(c, Artist::Patch(_))),
        "collections" => some(|c| matches!(c, Artist::Collection(_))),
        "texts" => some(|c| matches!(c, Artist::Text(_))),
        "spines" => {
            let name = |s: Side| match s {
                Side::Left => "left",
                Side::Right => "right",
                Side::Bottom => "bottom",
                Side::Top => "top",
            };
            let all = SIDES.map(|s| (Obj::str(name(s)), Thing::Spine(i.clone(), s).obj()));
            Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(
                all.to_vec().into(),
            )))
        }
        "xaxis" => Thing::Axis(i.clone(), 0).obj(),
        "yaxis" => Thing::Axis(i.clone(), 1).obj(),
        "zaxis" if a.three.is_some() => Thing::Axis(i.clone(), 2).obj(),
        "title" => Thing::Label(i.clone(), 3).obj(),
        "legend_" => legend(i, &a),
        "figure" => Thing::Figure(i.figure.clone()).obj(),
        "axison" => Obj::Bool(a.axison),
        "name" => Obj::str(if a.three.is_some() {
            "3d"
        } else {
            "rectilinear"
        }),
        _ => return None,
    })
}

/// `set_xlim(left, right, auto=False)`.
fn limits(a: &mut Axes, k: usize, args: &[Obj], auto: Option<bool>) {
    let (low, high) = match args {
        [o] if !matches!(o, Obj::Int(_) | Obj::Float(_) | Obj::Expr(_) | Obj::None) => {
            let v = dispatch::iterate(o);
            let [x, y] = &v[..] else {
                value_error("two limits are needed");
            };
            (x.clone(), y.clone())
        }
        [x] => (x.clone(), Obj::None),
        [x, y] => (x.clone(), y.clone()),
        _ => type_error("one or two limits are needed"),
    };
    let old = a.view(k);
    let value = |o: &Obj, old: f64| {
        if is_none(o) {
            return old;
        }
        let x = float(o);
        if !x.is_finite() {
            value_error("Axis limits cannot be NaN or Inf");
        }
        x
    };
    let (mut x, mut y) = (value(&low, old.0), value(&high, old.1));
    let letter = ["x", "y", "z"][k];
    let shown = |x: f64| pyrun::text(&np_float(x), "str");
    if a.axis[k].scale == Scale::Log {
        for (which, x, old) in [
            (["left", "bottom", "bottom"][k], &mut x, old.0),
            (["right", "top", "top"][k], &mut y, old.1),
        ] {
            if *x <= 0.0 {
                warnings::warn(
                    ErrorKind::UserWarning,
                    format!(
                        "Attempt to set non-positive {letter}lim on a log-scaled axis will be ignored."
                    ),
                );
                let _ = which;
                *x = old;
            }
        }
    }
    if x == y {
        warnings::warn(
            ErrorKind::UserWarning,
            format!(
                "Attempting to set identical low and high {letter}lims makes transformation singular; automatically expanding.",
            ),
        );
        let _ = shown;
    }
    a.set_view(k, x, y, Some(auto.unwrap_or(false)));
}

/// `grid(visible, which, **kw)` of some axes.
pub(super) fn grid(a: &mut Axes, which: &[usize], args: &mut Args) {
    args.name = "grid".into();
    let [visible, minor] = first(args, ["visible", "which"], 0);
    let visible = visible.filter(|v| !is_none(v)).map(|v| v.truthy());
    let which_ticks = minor.map_or("major".to_string(), |o| string(&o));
    let some = !args.kw.is_empty();
    for k in which {
        let axis = &mut a.axis[*k];
        for (name, grid) in [("major", &mut axis.grid), ("minor", &mut axis.minor_grid)] {
            if which_ticks != name && which_ticks != "both" {
                continue;
            }
            let on = visible.unwrap_or(some || grid.is_none()) || some;
            let mut g = Grid::default();
            for (k, v) in &args.kw {
                super::things::set_grid(&mut g, k, v);
            }
            *grid = on.then_some(g);
        }
    }
}

/// `_process_plot_format`: the style of the line, the marker, the colour.
fn plot_format(fmt: &str) -> [Option<String>; 3] {
    if !matches!(fmt, "0" | "1") && color::parse(fmt).is_some() {
        return [None, None, Some(fmt.to_string())];
    }
    let wrong = |m: &str| -> ! {
        let shown = pyrun::text(&Obj::str(fmt), "repr");
        value_error(format!("{shown} is not a valid format string ({m})"))
    };
    let (mut line, mut marker, mut paint) = (None, None, None);
    let chars: Vec<char> = fmt.chars().collect();
    let mut i = 0;
    let put = |slot: &mut Option<String>, s: String, what: &str| {
        if slot.replace(s).is_some() {
            wrong(&format!("two {what} symbols"));
        }
    };
    while i < chars.len() {
        let two: String = chars[i..].iter().take(2).collect();
        let c = chars[i];
        if matches!(&*two, "--" | "-.") {
            put(&mut line, two, "linestyle");
            i += 2;
            continue;
        }
        i += 1;
        match c {
            '-' | ':' | ' ' => put(&mut line, c.into(), "linestyle"),
            c if ".,ov^<>1234sp*hH+xDd|_8PX".contains(c) => put(&mut marker, c.into(), "marker"),
            c if "bgrcmykw".contains(c) => put(&mut paint, c.into(), "color"),
            'C' => {
                let digits: String = chars[i..]
                    .iter()
                    .take_while(|c| c.is_ascii_digit())
                    .collect();
                if digits.is_empty() {
                    wrong("'C' must be followed by a number");
                }
                i += digits.len();
                paint = Some(format!("C{digits}"));
            }
            c => wrong(&format!("unrecognized character '{c}'")),
        }
    }
    if line.is_none() {
        line = Some(if marker.is_none() { "-" } else { "None" }.to_string());
    }
    [line, marker.or(Some("None".into())), paint]
}

/// Columns of numbers.
fn columns(o: &Obj) -> Vec<Vec<f64>> {
    let (shape, v) = numbers(o);
    match shape[..] {
        [] | [_] => vec![v],
        [_, n] => (0..n)
            .map(|j| v.iter().skip(j).step_by(n).copied().collect())
            .collect(),
        _ => value_error("x and y can be no greater than 2D"),
    }
}

type Group = (Vec<Vec<f64>>, Vec<Vec<f64>>, Option<[Option<String>; 3]>);

/// `x, y, fmt, x, y, fmt, ...`
fn groups(pos: &[Obj]) -> Vec<Group> {
    let mut out = vec![];
    let mut rest = pos;
    let text = |o: &Obj| match o {
        Obj::Str(s) => Some(s.to_string()),
        _ => None,
    };
    while !rest.is_empty() {
        let mut n = rest.len().min(2);
        if n == 2 && rest.get(2).is_some_and(|o| text(o).is_some()) {
            n = 3;
        }
        let (mut xy, after) = rest.split_at(n);
        rest = after;
        let mut fmt = None;
        if xy.len() > 1
            && let Some(f) = xy.last().and_then(text)
        {
            fmt = Some(plot_format(&f));
            xy = &xy[..xy.len() - 1];
        }
        if xy.iter().any(is_none) {
            value_error("x, y, and format string must not be None");
        }
        let (x, y) = match xy {
            [x, y] => (columns(x), columns(y)),
            [y] => {
                let y = columns(y);
                (vec![(0..y[0].len()).map(|i| i as f64).collect()], y)
            }
            _ => unreachable!("one or two"),
        };
        if x[0].len() != y[0].len() {
            let shape = |c: &Vec<Vec<f64>>| match c.len() {
                1 => format!("({},)", c[0].len()),
                n => format!("({}, {n})", c[0].len()),
            };
            value_error(format!(
                "x and y must have same first dimension, but have shapes {} and {}",
                shape(&x),
                shape(&y)
            ));
        }
        out.push((x, y, fmt));
    }
    out
}

/// Whether one of these keywords is there.
fn given(kw: &[(String, Obj)], names: &[&str]) -> bool {
    // (matplotlib takes None for a colour that is not given)
    kw.iter()
        .any(|(k, v)| names.contains(&&**k) && !matches!(v, Obj::None))
}

fn take_bool(args: &mut Args, name: &str) -> bool {
    args.take(name).is_none_or(|o| o.truthy())
}

/// The label that a thing without one gets.
fn label(own: &mut String, n: usize) {
    if own.is_empty() {
        *own = format!("_child{n}");
    }
}

pub(super) fn plot(i: &In, args: &mut Args) -> Obj {
    let (sx, sy) = (take_bool(args, "scalex"), take_bool(args, "scaley"));
    let a = &mut *i.axes.borrow_mut();
    let mut out = vec![];
    for (x, y, fmt) in groups(&args.pos) {
        for j in 0..x.len().max(y.len()) {
            let mut line = Line::new(x[j % x.len()].clone(), y[j % y.len()].clone());
            let [style, marker, paint] = fmt.clone().unwrap_or_default();
            for (name, v) in [
                ("linestyle", style),
                ("marker", marker),
                ("color", paint.clone()),
            ] {
                if let Some(v) = v {
                    super::things::set_line(&mut line, name, &Obj::str(&v));
                }
            }
            if paint.is_none() && !given(&args.kw, &["color", "c"]) {
                line.color = a.next_color(0);
            }
            let line = shared(line);
            Thing::Line(line.clone()).update(&args.kw);
            label(&mut line.borrow_mut().label, a.children.len());
            a.add(Artist::Line(line.clone()));
            out.push(Thing::Line(line).obj());
        }
    }
    a.request_view(sx, sy);
    Obj::list(out)
}

fn fill(i: &In, args: &mut Args) -> Obj {
    let a = &mut *i.axes.borrow_mut();
    let mut out = vec![];
    for (x, y, fmt) in groups(&args.pos) {
        for j in 0..x.len().max(y.len()) {
            let (x, y) = (&x[j % x.len()], &y[j % y.len()]);
            let points = x.iter().zip(y).map(|(x, y)| [*x, *y]).collect();
            let mut p = Patch::new(Shape::Polygon, Path::closed(points));
            let paint = fmt.clone().and_then(|f| f[2].clone());
            match paint {
                Some(c) => p.face = color::parse(&c).expect("a colour"),
                None if !given(&args.kw, &["color", "c"]) => p.face = a.next_color(1),
                None => {}
            }
            let p = shared(p);
            Thing::Patch(p.clone()).update(&args.kw);
            a.add(Artist::Patch(p.clone()));
            out.push(Thing::Patch(p).obj());
        }
    }
    a.request_view(true, true);
    Obj::list(out)
}

/// `fill_between(x, y1, y2=0, where=None)`.
fn fill_between(i: &In, args: &mut Args) -> Obj {
    let [x, y1, y2, cond, interpolate, step] =
        first(args, ["x", "y1", "y2", "where", "interpolate", "step"], 2);
    if interpolate.is_some_and(|o| o.truthy()) || step.is_some_and(|o| !is_none(&o)) {
        not_ported("fill_between with interpolate or step");
    }
    let x = numbers(&x.expect("required")).1;
    let n = x.len();
    let long = |o: Option<Obj>, name: &str| {
        let v = o.map_or(vec![0.0], |o| numbers(&o).1);
        match v.len() {
            1 => vec![v[0]; n],
            m if m == n => v,
            m => value_error(format!(
                "'x' has size {n}, but '{name}' has an unequal size of {m}"
            )),
        }
    };
    let (y1, y2) = (long(y1, "y1"), long(y2, "y2"));
    let cond: Vec<bool> = match cond.filter(|o| !is_none(o)) {
        None => vec![true; n],
        Some(o) => numbers(&o).1.iter().map(|x| *x != 0.0).collect(),
    };
    if cond.len() != n {
        value_error(format!(
            "where size ({}) does not match 'x' size ({n})",
            cond.len()
        ));
    }
    let there = |i: &usize| {
        let i = *i;
        // (what is no number is left out)
        cond[i] && x[i].is_finite() && y1[i].is_finite() && y2[i].is_finite()
    };
    let mut paths = vec![];
    let mut at = 0;
    while at < n {
        if !there(&at) {
            at += 1;
            continue;
        }
        let end = (at..n).find(|i| !there(i)).unwrap_or(n);
        let mut points = vec![[x[at], y2[at]]];
        points.extend((at..end).map(|i| [x[i], y1[i]]));
        points.push([x[end - 1], y2[end - 1]]);
        points.extend((at..end).rev().map(|i| [x[i], y2[i]]));
        paths.push(Path::closed(points));
        at = end;
    }
    let mut c = Collection::new(Sort::Polygons, paths);
    let a = &mut *i.axes.borrow_mut();
    if !given(&args.kw, &["color", "facecolor", "facecolors", "fc"]) {
        c.faces = vec![a.next_color(1)];
    }
    let c = shared(c);
    Thing::Collection(c.clone()).update(&args.kw);
    label(&mut c.borrow_mut().label, a.children.len());
    a.add(Artist::Collection(c.clone()));
    a.request_view(true, true);
    Thing::Collection(c).obj()
}

/// `axhline(y, xmin, xmax)` or `axvline(x, ymin, ymax)`.
fn across(i: &In, args: &mut Args, k: usize) -> Obj {
    let names = if k == 1 {
        ["y", "xmin", "xmax"]
    } else {
        ["x", "ymin", "ymax"]
    };
    let [at, from, to] = first(args, names, 0);
    let value = |o: Option<Obj>, x: f64| o.map_or(x, |o| float(&o));
    let (at, from, to) = (value(at, 0.0), value(from, 0.0), value(to, 1.0));
    let a = &mut *i.axes.borrow_mut();
    let (low, high) = a.view(k);
    let wider = at < low.min(high) || at > low.max(high);
    let (along, fixed) = (vec![from, to], vec![at, at]);
    let mut line = if k == 1 {
        Line::new(along, fixed)
    } else {
        Line::new(fixed, along)
    };
    line.place = if k == 1 { Place::YData } else { Place::XData };
    let line = shared(line);
    Thing::Line(line.clone()).update(&args.kw);
    label(&mut line.borrow_mut().label, a.children.len());
    a.add(Artist::Line(line.clone()));
    if wider {
        a.request_view(k == 0, k == 1);
    }
    Thing::Line(line).obj()
}

fn text(i: &In, args: &mut Args) -> Obj {
    let [x, y, s, font] = first(args, ["x", "y", "s", "fontdict"], 3);
    let t = Text {
        at: [float(&x.expect("required")), float(&y.expect("required"))],
        text: string(&s.expect("required")),
        ..Text::default()
    };
    let t = Thing::Text(shared(t));
    update_font(&t, font);
    t.update(&args.kw);
    add(i, &t.clone().obj(), false);
    t.obj()
}

fn update_font(t: &Thing, font: Option<Obj>) {
    if let Some(Obj::Dict(d)) = font {
        let kw: Vec<_> = d
            .borrow()
            .iter()
            .map(|(k, v)| (string(k), v.clone()))
            .collect();
        t.update(&kw);
    }
}

/// `annotate(text, xy, xytext)` without an arrow.
fn annotate(i: &In, args: &mut Args) -> Obj {
    let [s, xy, xytext, coords, textcoords, arrow, clip] = first(
        args,
        [
            "text",
            "xy",
            "xytext",
            "xycoords",
            "textcoords",
            "arrowprops",
            "annotation_clip",
        ],
        2,
    );
    if arrow.is_some_and(|o| !is_none(&o)) {
        not_ported("annotate with an arrow");
    }
    let plain = |o: &Option<Obj>| match o {
        None | Some(Obj::None) => true,
        Some(Obj::Str(s)) => &**s == "data",
        _ => false,
    };
    if !plain(&coords) || !plain(&textcoords) {
        not_ported("annotate in other coordinates than those of the data");
    }
    let xy = pair(&xy.expect("required"));
    let clip = clip.filter(|o| !is_none(o)).is_none_or(|o| o.truthy());
    let t = Text {
        at: xytext.filter(|o| !is_none(o)).map_or(xy, |o| pair(&o)),
        text: string(&s.expect("required")),
        only_with: clip.then_some(xy),
        ..Text::default()
    };
    let t = Thing::Text(shared(t));
    t.update(&args.kw);
    add(i, &t.clone().obj(), false);
    t.obj()
}

/// `add_line` and the others.
fn add(i: &In, o: &Obj, view: bool) {
    let a = &mut *i.axes.borrow_mut();
    let n = a.children.len();
    let artist = match Thing::of(o) {
        Some(Thing::Line(l)) => {
            label(&mut l.borrow_mut().label, n);
            Artist::Line(l.clone())
        }
        Some(Thing::Patch(p)) => Artist::Patch(p.clone()),
        Some(Thing::Collection(c)) => {
            label(&mut c.borrow_mut().label, n);
            Artist::Collection(c.clone())
        }
        Some(Thing::Text(t)) => Artist::Text(t.clone()),
        _ => type_error("an artist is needed"),
    };
    a.add(artist);
    if view {
        a.request_view(true, true);
    }
}

fn make_legend(i: &In, args: &mut Args) -> Obj {
    let a = &mut *i.axes.borrow_mut();
    if !args.pos.is_empty() || given(&args.kw, &["handles", "labels"]) {
        not_ported("a legend with labels of its own");
    }
    let mut l = Legend::of(a);
    if l.entries.is_empty() {
        warnings::warn(
            ErrorKind::UserWarning,
            "No artists with labels found to put in legend.  Note that artists whose label start with an underscore are ignored when legend() is called with no argument.",
        );
    }
    for (k, v) in &args.kw {
        match &**k {
            "loc" => l.loc = legend_place(v),
            "fontsize" => l.size = float(v),
            _ => not_ported(format!("legend({k}=...)")),
        }
    }
    a.legend = Some(l);
    Thing::Legend(i.clone()).obj()
}

/// `set_xlabel(...)` and `set_title(...)`: `k` is 3 for the title.
fn set_label(i: &In, k: usize, args: &mut Args) -> Obj {
    let label = Thing::Label(i.clone(), k);
    let names = [
        ["xlabel", "ylabel", "zlabel", "label"][k],
        "fontdict",
        "labelpad",
    ];
    if k == 3 {
        let pad = args.take("pad").filter(|o| !is_none(o));
        if given(&args.kw, &["loc", "y"]) {
            not_ported("a title at another place");
        }
        i.axes.borrow_mut().title.offset[1] = pad.map_or(6.0, |o| float(&o));
    }
    let [text, font, pad] = first(args, names, 1);
    if let Some(p) = pad.filter(|o| !is_none(o)) {
        i.axes.borrow_mut().axis[k].pad = float(&p);
    }
    label.set("text", &text.expect("required"));
    if k < 2 {
        let own = if k == 0 {
            ["x", "horizontalalignment", "ha"]
        } else {
            ["y", "horizontalalignment", "ha"]
        };
        if !given(&args.kw, &own) {
            let loc = args.take("loc").filter(|o| !is_none(o));
            let loc = loc.map_or("center".to_string(), |o| string(&o));
            let at = match &*loc {
                "left" | "bottom" => 0.0,
                "center" => 0.5,
                "right" | "top" => 1.0,
                s => value_error(format!("'{s}' is not a valid value for loc")),
            };
            // (a label of the y axis is turned: up is to the right)
            let side = match &*loc {
                "bottom" => "left",
                "top" => "right",
                s => s,
            };
            args.kw.push((own[0].into(), Obj::Float(at)));
            args.kw.push(("horizontalalignment".into(), Obj::str(side)));
        }
    }
    update_font(&label, font);
    label.update(&args.kw);
    label.obj()
}

pub(super) fn method(i: &In, name: &str, args: &mut Args) -> Option<Obj> {
    if i.axes.borrow().three.is_some()
        && let Some(r) = super::three::method(i, name, args)
    {
        return Some(r);
    }
    args.name = name.to_string();
    let no = Some(Obj::None);
    match name {
        "plot" => return Some(plot(i, args)),
        "fill" => return Some(fill(i, args)),
        "fill_between" => return Some(fill_between(i, args)),
        "axhline" => return Some(across(i, args, 1)),
        "axvline" => return Some(across(i, args, 0)),
        "text" => return Some(text(i, args)),
        "annotate" => return Some(annotate(i, args)),
        "legend" => return Some(make_legend(i, args)),
        "contour" | "contourf" => return Some(super::three::contour(i, args, name == "contourf")),
        "add_line" | "add_patch" | "add_collection" | "add_artist" => {
            let [o] = first(args, ["artist"], 1);
            let o = o.expect("required");
            if name == "add_artist" {
                not_ported("add_artist");
            }
            add(i, &o, name == "add_collection");
            return Some(o);
        }
        "set_title" => return Some(set_label(i, 3, args)),
        "set_xlabel" => return Some(set_label(i, 0, args)),
        "set_ylabel" => return Some(set_label(i, 1, args)),
        "set_zlabel" => return Some(set_label(i, 2, args)),
        "grid" => {
            let which = args.take("axis").map_or("both".to_string(), |o| string(&o));
            let which: &[usize] = match &*which {
                "both" => &[0, 1],
                "x" => &[0],
                "y" => &[1],
                s => value_error(format!("'{s}' is not a valid value for axis")),
            };
            grid(&mut i.axes.borrow_mut(), which, args);
            return no;
        }
        "set_aspect" => {
            if !args.kw.is_empty() || args.pos.len() != 1 {
                not_ported("set_aspect with more than the aspect");
            }
            return None;
        }
        _ => {}
    }
    let a = &mut *i.axes.borrow_mut();
    match name {
        "set_axis_off" => a.axison = false,
        "set_axis_on" => a.axison = true,
        "autoscale_view" => {
            let tight = args.take("tight").is_some_and(|o| o.truthy());
            let (x, y) = (take_bool(args, "scalex"), take_bool(args, "scaley"));
            if tight {
                a.tight = true;
            }
            a.autoscale_view(x, y);
        }
        "autoscale" => {
            let [enable, axis, tight] = first(args, ["enable", "axis", "tight"], 0);
            if tight.is_some_and(|o| !is_none(&o)) {
                not_ported("autoscale with tight");
            }
            let axis = axis.map_or("both".to_string(), |o| string(&o));
            let on = enable.filter(|o| !is_none(o)).map(|o| o.truthy());
            for k in [0, 1] {
                if axis == "both" || axis == ["x", "y"][k] {
                    if let Some(on) = on {
                        a.axis[k].autoscale = on;
                    }
                    if on.is_none() || a.axis[k].autoscale {
                        a.request_view(k == 0, k == 1);
                    }
                }
            }
        }
        "get_autoscalex_on" => return Some(Obj::Bool(a.axis[0].autoscale)),
        "get_autoscaley_on" => return Some(Obj::Bool(a.axis[1].autoscale)),
        "set_autoscalex_on" => a.axis[0].autoscale = args.pos[0].truthy(),
        "set_autoscaley_on" => a.axis[1].autoscale = args.pos[0].truthy(),
        "relim" => not_ported("relim"),
        "invert_xaxis" | "invert_yaxis" => {
            let k = usize::from(name == "invert_yaxis");
            let (x, y) = a.view(k);
            a.set_view(k, y, x, None);
        }
        _ => {
            let (k, rest) = axis_of(name.strip_prefix("set_")?)?;
            if rest != "lim" || k >= a.axis.len() {
                return None;
            }
            let auto = args
                .take("auto")
                .filter(|o| !is_none(o))
                .map(|o| o.truthy());
            let names = [["left", "right"], ["bottom", "top"], ["bottom", "top"]][k];
            for (j, n) in names.into_iter().enumerate() {
                if let Some(v) = args.take(n) {
                    args.pos.resize(j + 1, Obj::None);
                    args.pos[j] = v;
                }
            }
            if let Some((k, _)) = args.kw.first() {
                unknown("Axes", k);
            }
            limits(a, k, &args.pos, auto);
            let (x, y) = a.view(k);
            return Some(Obj::tuple(vec![np_float(x), np_float(y)]));
        }
    }
    no
}

/// The colour of a line in 3D, in turn.
pub(super) fn next_color(a: &mut Axes) -> Rgba {
    a.next_color(0)
}
