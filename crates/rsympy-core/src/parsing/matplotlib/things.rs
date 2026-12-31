//! The objects of matplotlib: figures, axes and what is in them.

use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_matplotlib::artist::{Collection, Line, LineStyle, Patch, Shape, Sort};
use rsympy_matplotlib::axes::{Artist, Axes, Grid, Position, Shared, Side, Spec};
use rsympy_matplotlib::color::{self, Colormap, Rgba};
use rsympy_matplotlib::figure::Figure;
use rsympy_matplotlib::geom::Path;
use rsympy_matplotlib::legend;
use rsympy_matplotlib::marker;
use rsympy_matplotlib::raster::Image;
use rsympy_matplotlib::text::{Frame, HAlign, Text, VAlign};

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::eval::Args;
use crate::parsing::ext::PyObject;
use crate::parsing::pyobj::Obj;
use crate::parsing::{dispatch, numpy, pyrun};

/// Axes, with the figure that they are in.
#[derive(Clone)]
pub(super) struct In {
    pub axes: Shared<Axes>,
    pub figure: Shared<Figure>,
}

#[derive(Clone)]
pub(super) enum Thing {
    Line(Shared<Line>),
    Patch(Shared<Patch>),
    Collection(Shared<Collection>),
    Text(Shared<Text>),
    Axes(In),
    /// x, y or z.
    Axis(In, usize),
    Spine(In, Side),
    /// The label of an axis (0, 1, 2), or the title (3).
    Label(In, usize),
    Legend(In),
    Figure(Shared<Figure>),
    Cmap(Colormap),
    /// `ax.lines` and so on.
    List(Vec<Obj>),
}

pub(super) fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

pub(super) fn type_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::TypeError, m)
}

impl Thing {
    pub(super) fn obj(self) -> Obj {
        Obj::Py(Rc::new(self))
    }

    pub(super) fn of(o: &Obj) -> Option<&Thing> {
        match o {
            Obj::Py(p) => p.as_any().downcast_ref(),
            _ => None,
        }
    }
}

pub(super) fn shared<T>(x: T) -> Shared<T> {
    Rc::new(RefCell::new(x))
}

// ---------------------------------------------------------------------------
// values

/// `float(o)`, with NaN for None.
pub(super) fn float(o: &Obj) -> f64 {
    match o {
        Obj::Float(x) => *x,
        Obj::None => f64::NAN,
        _ => {
            let class = dispatch::object("builtins.float", true);
            match dispatch::call(&class, vec![o.clone()], vec![]) {
                Obj::Float(x) => x,
                _ => not_ported("a number for matplotlib that is no float"),
            }
        }
    }
}

/// The shape and the numbers of an array, a list or a number.
pub(super) fn numbers(o: &Obj) -> (Vec<usize>, Vec<f64>) {
    // (an array of `numpy.ma` holds one without)
    let o = &match o {
        Obj::Run(_) => dispatch::attribute(o, "data"),
        Obj::Inst(_) if &*crate::parsing::eval::type_name(o) == "MaskedArray" => {
            dispatch::attribute(o, "data")
        }
        o => o.clone(),
    };
    if let Obj::List(v) = o
        && v.borrow()
            .iter()
            .all(|x| matches!(x, Obj::Float(_) | Obj::None))
    {
        let v: Vec<f64> = v.borrow().iter().map(float).collect();
        return (vec![v.len()], v);
    }
    let nd = numpy::asarray(o, None);
    let shape = nd.shape().to_vec();
    if nd.dtype() == rsympy_numpy::DType::Object {
        return (shape, numpy::flat(&nd, true).iter().map(float).collect());
    }
    (shape, numpy::got(nd.to_floats()))
}

pub(super) fn np_float(x: f64) -> Obj {
    let nd = numpy::asarray(&Obj::Float(x), None);
    numpy::flat(&nd, false).remove(0)
}

pub(super) fn np_array(shape: Vec<usize>, v: Vec<f64>) -> Obj {
    numpy::object(rsympy_numpy::NdArray::floats(shape, v))
}

pub(super) fn pair(o: &Obj) -> [f64; 2] {
    match numbers(o).1[..] {
        [a, b] => [a, b],
        _ => value_error("two numbers are needed"),
    }
}

pub(super) fn string(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        Obj::None => String::new(),
        o => pyrun::text(o, "str"),
    }
}

pub(super) fn color_of(o: &Obj) -> Rgba {
    let found = match o {
        Obj::Str(s) => color::parse(s),
        Obj::Tuple(_) | Obj::List(_) | Obj::Py(_) => {
            let v = numbers(o).1;
            let fits = v.iter().all(|x| (0.0..=1.0).contains(x));
            match v[..] {
                [r, g, b] if fits => Some([r, g, b, 1.0]),
                [r, g, b, a] if fits => Some([r, g, b, a]),
                _ => None,
            }
        }
        _ => None,
    };
    found.unwrap_or_else(|| {
        value_error(format!("Invalid RGBA argument: {}", pyrun::text(o, "repr")))
    })
}

fn color_tuple(c: Rgba) -> Obj {
    Obj::tuple(c.iter().map(|x| Obj::Float(*x)).collect())
}

/// One colour or a list of them.
fn colors(o: &Obj) -> Vec<Rgba> {
    if let Obj::Str(_) = o {
        let c = color_of(o);
        return if c == color::NONE { vec![] } else { vec![c] };
    }
    if let Obj::Tuple(_) | Obj::List(_) = o {
        let items = dispatch::iterate(o);
        if !items
            .iter()
            .all(|x| matches!(x, Obj::Float(_) | Obj::Int(_)))
        {
            return items.iter().map(color_of).collect();
        }
    }
    vec![color_of(o)]
}

fn style(o: &Obj) -> LineStyle {
    if let Obj::Str(s) = o {
        return LineStyle::parse(s).unwrap_or_else(|| {
            let known =
                "'-', '--', '-.', ':', 'None', ' ', '', 'solid', 'dashed', 'dashdot', 'dotted'";
            value_error(format!(
                "'{s}' is not a valid value for ls; supported values are {known}"
            ))
        });
    }
    let [offset, dashes] = &dispatch::iterate(o)[..] else {
        value_error(format!(
            "Unrecognized linestyle: {}",
            pyrun::text(o, "repr")
        ));
    };
    if let Obj::None = dashes {
        return LineStyle::Solid;
    }
    LineStyle::Dashed(float(offset), numbers(dashes).1)
}

pub(super) fn colormap(name: &str) -> Option<Colormap> {
    match name {
        "viridis" => Some(Colormap::Viridis),
        "jet" => Some(Colormap::Jet),
        _ => not_ported(format!("the colormap {name}")),
    }
}

pub(super) fn cmap_obj(c: Colormap) -> Obj {
    Thing::Cmap(c).obj()
}

pub(super) fn cmap_of(o: &Obj) -> Colormap {
    match (Thing::of(o), o) {
        (Some(Thing::Cmap(c)), _) => c.clone(),
        (_, Obj::Str(s)) => colormap(s).expect("a map"),
        (_, Obj::None) => Colormap::Viridis,
        _ => type_error("Invalid value for cmap"),
    }
}

/// `ListedColormap(colors)`.
pub(super) fn listed(mut args: Args) -> Obj {
    let [list] = args.bind(["colors"], 1);
    let list = dispatch::iterate(&list.expect("required"));
    cmap_obj(Colormap::Listed(list.iter().map(color_of).collect()))
}

// ---------------------------------------------------------------------------
// properties

fn is_none(o: &Obj) -> bool {
    matches!(o, Obj::None)
}

/// The names that mean the same.
fn long_name(name: &str) -> &str {
    match name {
        "c" => "color",
        "lw" | "linewidths" => "linewidth",
        "ls" | "dashes" | "linestyles" => "linestyle",
        "ms" => "markersize",
        "mfc" => "markerfacecolor",
        "mec" => "markeredgecolor",
        "mew" => "markeredgewidth",
        "fc" | "facecolors" => "facecolor",
        "ec" | "edgecolors" => "edgecolor",
        "size" => "fontsize",
        "weight" => "fontweight",
        "ha" => "horizontalalignment",
        "va" => "verticalalignment",
        n => n,
    }
}

/// Sets what all things in axes have.
macro_rules! common {
    ($a:expr, $name:expr, $o:expr) => {
        match $name {
            "label" => $a.label = string($o),
            "alpha" => $a.alpha = Some($o).filter(|o| !is_none(o)).map(float),
            "visible" => $a.visible = $o.truthy(),
            "zorder" => $a.zorder = float($o),
            "clip_on" => $a.clip = $o.truthy(),
            _ => return false,
        }
    };
}

pub(super) fn set_line(l: &mut Line, name: &str, o: &Obj) -> bool {
    let given = |o: &Obj| (!is_none(o)).then(|| o.clone());
    // (`auto`: as the line)
    let mark = |o: &Obj| match o {
        Obj::Str(s) if &**s == "auto" => None,
        Obj::None => None,
        o => Some(color_of(o)),
    };
    match long_name(name) {
        "color" => l.color = given(o).map_or(l.color, |o| color_of(&o)),
        "linewidth" => l.width = given(o).map_or(1.5, |o| float(&o)),
        "linestyle" => l.style = given(o).map_or(LineStyle::Solid, |o| style(&o)),
        "marker" => {
            l.marker = match o {
                Obj::None => None,
                Obj::Str(s) if matches!(&**s, "" | " " | "None" | "none") => None,
                Obj::Str(s) if marker::known(s) => Some(s.to_string()),
                Obj::Str(s) if s.starts_with('$') || matches!(&**s, "," | "P" | "X") => {
                    not_ported(format!("the marker {s}"))
                }
                o => value_error(format!(
                    "Unrecognized marker style {}",
                    pyrun::text(o, "repr")
                )),
            }
        }
        "markersize" => l.marker_size = given(o).map_or(6.0, |o| float(&o)),
        "markeredgewidth" => l.marker_edge_width = given(o).map_or(1.0, |o| float(&o)),
        "markerfacecolor" => l.marker_face = mark(o),
        "markeredgecolor" => l.marker_edge = mark(o),
        "xdata" => l.x = numbers(o).1,
        "ydata" => l.y = numbers(o).1,
        _ => common!(l, name, o),
    }
    true
}

pub(super) fn set_patch(p: &mut Patch, name: &str, o: &Obj) -> bool {
    match long_name(name) {
        "facecolor" => {
            p.face = if is_none(o) {
                color::parse("C0").expect("a colour")
            } else {
                color_of(o)
            }
        }
        "edgecolor" => p.edge = (!is_none(o)).then(|| color_of(o)),
        "color" => {
            p.face = color_of(o);
            p.edge = Some(p.face);
        }
        "fill" => p.fill = o.truthy(),
        "linewidth" => p.width = if is_none(o) { 1.0 } else { float(o) },
        "linestyle" => {
            p.style = if is_none(o) {
                LineStyle::Solid
            } else {
                style(o)
            }
        }
        "closed" if o.truthy() => {}
        _ => common!(p, name, o),
    }
    true
}

pub(super) fn set_collection(c: &mut Collection, name: &str, o: &Obj) -> bool {
    let lines = c.sort == Sort::Lines;
    let c0 = || vec![color::parse("C0").expect("a colour")];
    match name {
        "colors" => c.edges = colors(o),
        "color" if lines => c.edges = colors(o),
        "color" if is_none(o) => {
            c.faces = c0();
            c.edges = vec![];
        }
        "color" => {
            c.faces = colors(o);
            c.edges = c.faces.clone();
        }
        "array" => c.set_array((!is_none(o)).then(|| numbers(o).1)),
        "cmap" => c.cmap = cmap_of(o),
        "clim" => c.limits = Some(pair(o).into()),
        _ => match long_name(name) {
            "facecolor" => c.faces = if is_none(o) { c0() } else { colors(o) },
            "edgecolor" if !matches!(o, Obj::Str(s) if &**s == "face") => {
                c.edges = if is_none(o) { vec![] } else { colors(o) };
            }
            "linewidth" => c.widths = numbers(o).1,
            "linestyle" => c.styles = vec![style(o)],
            _ => common!(c, name, o),
        },
    }
    true
}

pub(super) fn set_text(t: &mut Text, name: &str, o: &Obj) -> bool {
    match long_name(name) {
        "text" => t.text = string(o),
        "x" => t.at[0] = float(o),
        "y" => t.at[1] = float(o),
        "position" => t.at = pair(o),
        "fontsize" => {
            t.size = match o {
                Obj::Str(s) => {
                    10.0 * match &**s {
                        "xx-small" => 0.579,
                        "x-small" => 0.694,
                        "small" => 0.833,
                        "medium" => 1.0,
                        "large" => 1.2,
                        "x-large" => 1.44,
                        "xx-large" => 1.728,
                        s => value_error(format!("{s} is no size of a font")),
                    }
                }
                o => float(o),
            }
        }
        "fontweight" => match o {
            Obj::Str(s) if matches!(&**s, "normal" | "regular" | "book" | "medium") => {
                t.bold = false;
            }
            Obj::Str(s) if matches!(&**s, "bold" | "heavy" | "extra bold" | "black") => {
                t.bold = true;
            }
            _ => not_ported("this weight of a font"),
        },
        "rotation" => {
            t.angle = match o {
                Obj::Str(s) if &**s == "vertical" => 90.0,
                Obj::Str(s) if &**s == "horizontal" => 0.0,
                o => float(o).rem_euclid(360.0),
            }
        }
        "rotation_mode" => t.anchor = matches!(o, Obj::Str(s) if &**s == "anchor"),
        "horizontalalignment" => {
            t.ha = match &*string(o) {
                "left" => HAlign::Left,
                "center" => HAlign::Center,
                "right" => HAlign::Right,
                s => value_error(format!("'{s}' is not a valid value for align")),
            }
        }
        "verticalalignment" => {
            t.va = match &*string(o) {
                "top" => VAlign::Top,
                "center" => VAlign::Center,
                "bottom" => VAlign::Bottom,
                "baseline" => VAlign::Baseline,
                "center_baseline" => VAlign::CenterBaseline,
                s => value_error(format!("'{s}' is not a valid value for align")),
            }
        }
        "color" => t.color = color_of(o),
        "bbox" => t.frame = (!is_none(o)).then(|| frame(o, t.size)),
        "alpha" if is_none(o) => {}
        "visible" => t.visible = o.truthy(),
        "zorder" => t.zorder = float(o),
        "clip_on" => t.clip = o.truthy(),
        // (it is shown nowhere)
        "label" => {}
        _ => return false,
    }
    true
}

/// `Text.set_bbox`.
fn frame(o: &Obj, size: f64) -> Frame {
    let Obj::Dict(d) = o else {
        type_error("bbox should be a dict");
    };
    let mut patch = Patch::new(Shape::Rectangle, Path::default());
    let mut pad = 4.0 / size;
    for (k, v) in d.borrow().iter() {
        match &*string(k) {
            "pad" => pad = float(v) / size,
            "boxstyle" => not_ported("a bbox with a boxstyle"),
            name => {
                if !set_patch(&mut patch, name, v) {
                    unknown("FancyBboxPatch", name);
                }
            }
        }
    }
    let (face, edge) = patch.colors();
    Frame {
        fill: Some(face).filter(|c| c[3] > 0.0),
        // (`_edge_default`: black unless something else is asked for)
        edge: Some(if patch.edge.is_none() {
            color::BLACK
        } else {
            edge
        })
        .filter(|c| c[3] > 0.0),
        width: patch.width,
        pad: (pad * 100.0).round() / 100.0,
    }
}

pub(super) fn unknown(class: &str, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("{class}.set() got an unexpected keyword argument '{name}'"),
    )
}

pub(super) fn set_grid(g: &mut Grid, name: &str, o: &Obj) {
    match long_name(name) {
        "color" => g.color = color_of(o),
        "linewidth" => g.width = float(o),
        "linestyle" => g.style = style(o),
        "alpha" => g.alpha = Some(float(o)),
        _ => not_ported(format!("grid({name}=...)")),
    }
}

impl Thing {
    /// `set_name(value)`; `false` for an unknown one.
    pub(super) fn set(&self, name: &str, o: &Obj) -> bool {
        match self {
            Thing::Line(l) => set_line(&mut l.borrow_mut(), name, o),
            Thing::Patch(p) => set_patch(&mut p.borrow_mut(), name, o),
            Thing::Collection(c) => set_collection(&mut c.borrow_mut(), name, o),
            Thing::Text(t) => set_text(&mut t.borrow_mut(), name, o),
            Thing::Label(i, 3) => set_text(&mut i.axes.borrow_mut().title, name, o),
            Thing::Label(i, k) => set_text(&mut i.axes.borrow_mut().axis[*k].label, name, o),
            Thing::Axes(i) => super::axes::set(i, name, o),
            Thing::Axis(i, k) => {
                let axis = &mut i.axes.borrow_mut().axis[*k];
                match name {
                    "visible" => axis.visible = o.truthy(),
                    "clip_on" => {}
                    _ => return false,
                }
                true
            }
            Thing::Spine(i, side) => {
                let spine = &mut i.axes.borrow_mut().spines[*side as usize];
                match long_name(name) {
                    "visible" => spine.visible = o.truthy(),
                    "color" | "edgecolor" => {
                        spine.color = Some(color_of(o)).filter(|c| c[3] > 0.0);
                    }
                    "position" => spine.position = position(o),
                    "clip_on" => {}
                    _ => return false,
                }
                true
            }
            Thing::Legend(i) => {
                let mut a = i.axes.borrow_mut();
                let Some(l) = &mut a.legend else { return true };
                match name {
                    "visible" => l.visible = o.truthy(),
                    "clip_on" => {}
                    _ => return false,
                }
                true
            }
            Thing::Figure(f) => match name {
                "size_inches" => {
                    f.borrow_mut().size = figure_size(o);
                    true
                }
                "dpi" => {
                    f.borrow_mut().dpi = float(o);
                    true
                }
                "clip_on" => true,
                _ => false,
            },
            Thing::Cmap(_) | Thing::List(_) => false,
        }
    }

    /// `artist.set(**kw)`.
    pub(super) fn update(&self, kw: &[(String, Obj)]) {
        // (the size of a frame depends on that of the text)
        let last = |k: &str| k == "bbox";
        let first = kw.iter().filter(|(k, _)| !last(k));
        for (k, v) in first.chain(kw.iter().filter(|(k, _)| last(k))) {
            if !self.set(k, v) {
                let class = self.class().rsplit('.').next().unwrap_or_default();
                unknown(class, k);
            }
        }
    }

    fn get(&self, name: &str) -> Option<Obj> {
        let arrays = |x: &[f64]| np_array(vec![x.len()], x.to_vec());
        Some(match (self, name) {
            (Thing::Line(l), "xdata") => arrays(&l.borrow().x),
            (Thing::Line(l), "ydata") => arrays(&l.borrow().y),
            (Thing::Line(l), "data") => {
                Obj::tuple(vec![arrays(&l.borrow().x), arrays(&l.borrow().y)])
            }
            (Thing::Line(l), "linewidth") => Obj::Float(l.borrow().width),
            (Thing::Line(l), "label") => Obj::str(&l.borrow().label),
            (Thing::Patch(p), "label") => Obj::str(&p.borrow().label),
            (Thing::Patch(p), "facecolor") => color_tuple(p.borrow().colors().0),
            (Thing::Patch(p), "edgecolor") => color_tuple(p.borrow().colors().1),
            (Thing::Collection(c), "label") => Obj::str(&c.borrow().label),
            (Thing::Collection(c), "array") => c.borrow().array().map_or(Obj::None, arrays),
            (Thing::Line(l), "visible") => Obj::Bool(l.borrow().visible),
            (Thing::Patch(p), "visible") => Obj::Bool(p.borrow().visible),
            (Thing::Collection(c), "visible") => Obj::Bool(c.borrow().visible),
            (Thing::Legend(i), "visible") => {
                Obj::Bool(i.axes.borrow().legend.as_ref().is_some_and(|l| l.visible))
            }
            (Thing::Text(_) | Thing::Label(..), _) => {
                let t = match self {
                    Thing::Text(t) => t.borrow().clone(),
                    Thing::Label(i, 3) => i.axes.borrow().title.clone(),
                    Thing::Label(i, k) => i.axes.borrow().axis[*k].label.clone(),
                    _ => unreachable!(),
                };
                match name {
                    "text" => Obj::str(&t.text),
                    "visible" => Obj::Bool(t.visible),
                    "fontsize" | "size" => Obj::Float(t.size),
                    "rotation" => Obj::Float(t.angle),
                    _ => return None,
                }
            }
            (Thing::Figure(f), "size_inches") => arrays(&f.borrow().size),
            (Thing::Figure(f), "axes") => {
                Obj::list(f.borrow().axes.iter().map(|a| axes_obj(a, f)).collect())
            }
            (Thing::Figure(f), "dpi") => Obj::Float(f.borrow().dpi),
            (Thing::Axes(i), _) => return super::axes::get(i, name),
            _ => return None,
        })
    }

    /// `findobj()`: itself and what is in it.
    fn all(&self) -> Vec<Obj> {
        let mut out = vec![];
        match self {
            Thing::Figure(f) => {
                for a in &f.borrow().axes {
                    let a = Thing::Axes(In {
                        axes: a.clone(),
                        figure: f.clone(),
                    });
                    out.extend(a.all());
                }
            }
            Thing::Axes(i) => {
                let children = i.axes.borrow().children.clone();
                out.extend(children.iter().map(artist_obj));
            }
            _ => {}
        }
        out.push(self.clone().obj());
        out
    }
}

pub(super) fn artist_obj(a: &Artist) -> Obj {
    match a {
        Artist::Line(l) => Thing::Line(l.clone()),
        Artist::Patch(p) => Thing::Patch(p.clone()),
        Artist::Collection(c) => Thing::Collection(c.clone()),
        Artist::Text(t) => Thing::Text(t.clone()),
    }
    .obj()
}

pub(super) fn axes_obj(axes: &Shared<Axes>, figure: &Shared<Figure>) -> Obj {
    Thing::Axes(In {
        axes: axes.clone(),
        figure: figure.clone(),
    })
    .obj()
}

/// `Spine.set_position`.
fn position(o: &Obj) -> Position {
    match o {
        Obj::Str(s) if &**s == "center" => return Position::Axes(0.5),
        Obj::Str(s) if &**s == "zero" => return Position::Data(0.0),
        _ => {}
    }
    let parts = match o {
        Obj::Tuple(_) | Obj::List(_) => dispatch::iterate(o),
        _ => vec![],
    };
    let [kind, x] = &parts[..] else {
        value_error("position should be 'center' or 2-tuple");
    };
    let x = float(x);
    match &*string(kind) {
        "outward" => Position::Outward(x),
        "axes" => Position::Axes(x),
        "data" => Position::Data(x),
        _ => value_error("position[0] should be one of 'outward', 'axes', or 'data' "),
    }
}

fn figure_size(o: &Obj) -> [f64; 2] {
    let size = pair(o);
    if size.iter().any(|x| !x.is_finite() || *x < 0.0) {
        let shown = pyrun::text(&np_array(vec![2], size.to_vec()), "str");
        value_error(format!("figure size must be positive finite not {shown}"));
    }
    size
}

// ---------------------------------------------------------------------------
// making them

/// Sets the keywords of a new thing.
fn with(t: Thing, kw: &[(String, Obj)]) -> Obj {
    t.update(kw);
    t.obj()
}

/// The first `N` arguments, by place or by name.
pub(super) fn first<const N: usize>(
    args: &mut Args,
    names: [&str; N],
    needed: usize,
) -> [Option<Obj>; N] {
    if args.pos.len() > N {
        type_error(format!(
            "{}() takes {N} positional arguments but {} were given",
            args.name,
            args.pos.len()
        ));
    }
    let mut pos = std::mem::take(&mut args.pos).into_iter();
    let got = names.map(|n| pos.next().or_else(|| args.take(n)));
    if let Some(i) = got[..needed].iter().position(Option::is_none) {
        type_error(format!(
            "{}() missing 1 required positional argument: '{}'",
            args.name, names[i]
        ));
    }
    got
}

type Paths3 = Vec<Vec<[f64; 3]>>;

/// The points of `LineCollection(segments)`: the paths, or the points in 3D.
fn segments(o: &Obj) -> (Vec<Path>, Option<Paths3>) {
    let (shape, v) = match o {
        Obj::List(_) | Obj::Tuple(_) => {
            // (each has a number of points of its own)
            let parts = dispatch::iterate(o);
            let lines: Vec<_> = parts.iter().map(numbers).collect();
            if lines.iter().any(|(s, _)| s.len() != 2 || s[1] != 2) {
                not_ported("a LineCollection of these lines");
            }
            let path = |v: &[f64]| Path::line(v.chunks(2).map(|p| [p[0], p[1]]).collect());
            return (lines.iter().map(|(_, v)| path(v)).collect(), None);
        }
        o => numbers(o),
    };
    match shape[..] {
        [_, n, 2] => {
            let paths = v.chunks(2 * n);
            let path = |v: &[f64]| Path::line(v.chunks(2).map(|p| [p[0], p[1]]).collect());
            (paths.map(path).collect(), None)
        }
        [_, n, 3] => {
            let lines = v.chunks(3 * n);
            let line = |v: &[f64]| v.chunks(3).map(|p| [p[0], p[1], p[2]]).collect();
            (vec![], Some(lines.map(line).collect()))
        }
        _ => value_error("segments must be an array of points"),
    }
}

/// `Class(...)`.
pub(super) fn construct(target: &str, mut args: Args) -> Obj {
    let args = &mut args;
    match target {
        "matplotlib.lines.Line2D" => {
            let [x, y] = first(args, ["xdata", "ydata"], 2).map(Option::unwrap);
            let line = Line::new(numbers(&x).1, numbers(&y).1);
            with(Thing::Line(shared(line)), &args.kw)
        }
        "matplotlib.patches.Rectangle" => {
            let angle = args.take("angle").map_or(0.0, |a| float(&a));
            let [xy, w, h] = first(args, ["xy", "width", "height"], 3).map(Option::unwrap);
            let [x, y] = pair(&xy);
            let p = Patch::rectangle(x, y, float(&w), float(&h), angle);
            with(Thing::Patch(shared(p)), &args.kw)
        }
        "matplotlib.patches.Circle" => {
            let [xy, r] = first(args, ["xy", "radius"], 1);
            let [x, y] = pair(&xy.expect("required"));
            let p = Patch::circle(x, y, r.map_or(5.0, |r| float(&r)));
            with(Thing::Patch(shared(p)), &args.kw)
        }
        "matplotlib.patches.Polygon" => {
            let [xy] = first(args, ["xy"], 1).map(Option::unwrap);
            let v = numbers(&xy).1;
            let points = v.chunks(2).map(|p| [p[0], p[1]]).collect();
            let p = Patch::new(Shape::Polygon, Path::closed(points));
            with(Thing::Patch(shared(p)), &args.kw)
        }
        "matplotlib.collections.LineCollection" | "mpl_toolkits.mplot3d.art3d.Line3DCollection" => {
            let [lines] = first(args, ["segments"], 1).map(Option::unwrap);
            let (paths, points) = segments(&lines);
            if points.is_some() != target.ends_with("Line3DCollection") {
                value_error("the lines have the wrong number of dimensions");
            }
            let mut c = Collection::new(Sort::Lines, paths);
            c.points = points;
            with(Thing::Collection(shared(c)), &args.kw)
        }
        "matplotlib.text.Text" => {
            let [x, y, text] = first(args, ["x", "y", "text"], 0);
            let mut t = Text::default();
            t.at = [x, y].map(|x| x.map_or(0.0, |x| float(&x)));
            t.text = text.map_or(String::new(), |t| string(&t));
            with(Thing::Text(shared(t)), &args.kw)
        }
        "matplotlib.figure.Figure" => {
            let size = args.take("figsize").filter(|o| !is_none(o));
            let dpi = args.take("dpi").filter(|o| !is_none(o));
            for (k, v) in &args.kw {
                let white = matches!(v, Obj::Str(s) if &**s == "w" || &**s == "white");
                if !(matches!(&**k, "facecolor" | "edgecolor") && (white || is_none(v))) {
                    not_ported(format!("a figure with {k}"));
                }
            }
            let mut f = match size {
                Some(s) => Figure::new(figure_size(&s)),
                None => Figure::default(),
            };
            f.dpi = dpi.map_or(100.0, |d| float(&d));
            Thing::Figure(shared(f)).obj()
        }
        _ => not_ported(target),
    }
}

/// The place that `add_subplot(*args)` means.
fn spec(args: &[Obj]) -> Spec {
    let ints = |o: &Obj| match o {
        Obj::Int(n) => n.as_usize(),
        _ => None,
    };
    let (rows, cols, place) = match args {
        [] => (1, 1, 1),
        [o] => match ints(o) {
            Some(n) if (100..=999).contains(&n) => (n / 100, n / 10 % 10, n % 10),
            Some(n) => value_error(format!(
                "Single argument to subplot must be a three-digit integer, not {n}"
            )),
            None => {
                // (a `SubplotSpec`)
                let part = |name: &str| ints(&dispatch::attribute(o, name)).expect("a number");
                return Spec {
                    grid: [part("_rows"), part("_cols")],
                    rows: [part("_r0"), part("_r1")],
                    cols: [part("_c0"), part("_c1")],
                };
            }
        },
        [r, c, n] => match (ints(r), ints(c), ints(n)) {
            (Some(r), Some(c), Some(n)) => (r, c, n),
            _ => not_ported("add_subplot with these numbers"),
        },
        _ => type_error(format!(
            "add_subplot() takes 1 or 3 positional arguments but {} were given",
            args.len()
        )),
    };
    if place < 1 || place > rows * cols {
        value_error(format!(
            "num must be an integer with 1 <= num <= {}, not {place}",
            rows * cols
        ));
    }
    let (r, c) = ((place - 1) / cols, (place - 1) % cols);
    Spec {
        grid: [rows, cols],
        rows: [r, r],
        cols: [c, c],
    }
}

/// What `pyplot.py` cannot do by itself.
pub(super) fn tool(args: Args) -> Obj {
    let name = string(&args.pos[0]);
    let figure = |i: usize| match args.pos.get(i).and_then(Thing::of) {
        Some(Thing::Figure(f)) => f.clone(),
        _ => type_error("a figure is needed"),
    };
    match &*name {
        // the lines that say what is drawn
        "log" => {
            let f = figure(1);
            let dpi = args.pos.get(2).map_or(f.borrow().dpi, float);
            let lines = f.borrow().draw(dpi).log();
            Obj::list(lines.iter().map(|l| Obj::str(l)).collect())
        }
        // the axes that are there already, for `subplot`
        "find" => {
            let f = figure(1);
            let spec = spec(&args.pos[2..]);
            let found = f.borrow().axes.iter().position(|a| a.borrow().spec == spec);
            match found {
                Some(i) => {
                    f.borrow_mut().current = i;
                    axes_obj(&f.borrow().axes[i], &f)
                }
                None => Obj::None,
            }
        }
        "compare" => {
            let path = |i: usize| string(&args.pos[i]);
            compare([path(1), path(2), path(4)], float(&args.pos[3]))
        }
        _ => not_ported(name),
    }
}

impl PyObject for Thing {
    fn class(&self) -> &'static str {
        match self {
            Thing::Line(l) if l.borrow().z.is_some() => "mpl_toolkits.mplot3d.art3d.Line3D",
            Thing::Line(_) => "matplotlib.lines.Line2D",
            Thing::Patch(p) => match p.borrow().shape {
                Shape::Polygon => "matplotlib.patches.Polygon",
                Shape::Rectangle => "matplotlib.patches.Rectangle",
                Shape::Circle => "matplotlib.patches.Circle",
            },
            Thing::Collection(c) => {
                let c = c.borrow();
                match (c.sort, c.points.is_some()) {
                    (Sort::Lines, false) => "matplotlib.collections.LineCollection",
                    (Sort::Lines, true) => "mpl_toolkits.mplot3d.art3d.Line3DCollection",
                    (Sort::Polygons, false) => "matplotlib.collections.FillBetweenPolyCollection",
                    (Sort::Polygons, true) => "mpl_toolkits.mplot3d.art3d.Poly3DCollection",
                    (Sort::Contour, _) => "matplotlib.contour.QuadContourSet",
                }
            }
            Thing::Text(t) if t.borrow().only_with.is_some() => "matplotlib.text.Annotation",
            Thing::Text(_) | Thing::Label(..) => "matplotlib.text.Text",
            Thing::Axes(i) if i.axes.borrow().three.is_some() => {
                "mpl_toolkits.mplot3d.axes3d.Axes3D"
            }
            Thing::Axes(_) => "matplotlib.axes._axes.Axes",
            Thing::Axis(_, 0) => "matplotlib.axis.XAxis",
            Thing::Axis(_, 1) => "matplotlib.axis.YAxis",
            Thing::Axis(..) => "mpl_toolkits.mplot3d.axis3d.ZAxis",
            Thing::Spine(..) => "matplotlib.spines.Spine",
            Thing::Legend(_) => "matplotlib.legend.Legend",
            Thing::Figure(_) => "matplotlib.figure.Figure",
            Thing::Cmap(_) => "matplotlib.colors.Colormap",
            Thing::List(_) => "matplotlib.axes._base.ArtistList",
        }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        not_ported(format!("the text of a {}", self.class()))
    }

    fn eq(&self, other: &Obj) -> bool {
        fn same<T>(a: &Rc<T>, b: &Rc<T>) -> bool {
            Rc::ptr_eq(a, b)
        }
        match (self, Thing::of(other)) {
            (Thing::Line(a), Some(Thing::Line(b))) => same(a, b),
            (Thing::Patch(a), Some(Thing::Patch(b))) => same(a, b),
            (Thing::Collection(a), Some(Thing::Collection(b))) => same(a, b),
            (Thing::Text(a), Some(Thing::Text(b))) => same(a, b),
            (Thing::Figure(a), Some(Thing::Figure(b))) => same(a, b),
            (Thing::Axes(a), Some(Thing::Axes(b))) => same(&a.axes, &b.axes),
            (Thing::Legend(a), Some(Thing::Legend(b))) => same(&a.axes, &b.axes),
            (Thing::Axis(a, i), Some(Thing::Axis(b, j)))
            | (Thing::Label(a, i), Some(Thing::Label(b, j))) => i == j && same(&a.axes, &b.axes),
            (Thing::Spine(a, i), Some(Thing::Spine(b, j))) => i == j && same(&a.axes, &b.axes),
            (Thing::Cmap(a), Some(Thing::Cmap(b))) => a == b,
            _ => false,
        }
    }

    fn same(&self, other: &Obj) -> Option<bool> {
        Some(self.eq(other))
    }

    fn truthy(&self) -> bool {
        match self {
            Thing::List(v) => !v.is_empty(),
            _ => true,
        }
    }

    fn length(&self) -> usize {
        match self {
            Thing::List(v) => v.len(),
            _ => type_error(format!("object of type '{}' has no len()", self.class())),
        }
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        match self {
            Thing::List(v) => dispatch::subscript(&Obj::list(v.clone()), idx),
            _ => type_error(format!("'{}' object is not subscriptable", self.class())),
        }
    }

    fn iterate(&self) -> Vec<Obj> {
        match self {
            Thing::List(v) => v.clone(),
            _ => type_error(format!("'{}' object is not iterable", self.class())),
        }
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        match (self, name) {
            (Thing::Figure(_), "axes") => self.get("axes"),
            (Thing::Figure(f), "dpi") => Some(Obj::Float(f.borrow().dpi)),
            (Thing::Axes(i), _) => super::axes::attribute(i, name),
            (Thing::Axis(i, k), "label") => Some(Thing::Label(i.clone(), *k).obj()),
            _ => None,
        }
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        if name == "set" {
            self.update(&args.kw);
            return Obj::None;
        }
        if let Thing::Axes(i) = self
            && let Some(r) = super::axes::method(i, name, &mut args)
        {
            return r;
        }
        if let Some(what) = name.strip_prefix("set_") {
            // (both `set_size_inches(w, h)` and `set_size_inches((w, h))`)
            let two = matches!(what, "size_inches" | "position" | "clim" | "data");
            let value = match (&args.pos[..], &args.kw[..]) {
                ([x], []) => x.clone(),
                ([x, y], []) if two => Obj::tuple(vec![x.clone(), y.clone()]),
                ([], [(_, x)]) => x.clone(),
                _ => type_error(format!("{name}() takes 1 value")),
            };
            if let (Thing::Line(l), "data") = (self, what) {
                let parts = dispatch::iterate(&value);
                l.borrow_mut().x = numbers(&parts[0]).1;
                l.borrow_mut().y = numbers(&parts[1]).1;
                return Obj::None;
            }
            if self.set(what, &value) {
                return Obj::None;
            }
        }
        if let Some(what) = name.strip_prefix("get_")
            && let Some(v) = self.get(what)
        {
            return v;
        }
        match (self, name) {
            (_, "findobj") => {
                let all = self.all();
                match args.pos.first() {
                    None | Some(Obj::None) => Obj::list(all),
                    Some(class @ Obj::Entry(_)) => {
                        let f = dispatch::object("builtins.isinstance", false);
                        let mut all = all;
                        all.retain(|o| {
                            dispatch::call(&f, vec![o.clone(), class.clone()], vec![]).truthy()
                        });
                        Obj::list(all)
                    }
                    _ => not_ported("findobj with a function"),
                }
            }
            (Thing::Axis(i, k), "set_ticks_position") => {
                let at = string(args.pos.first().unwrap_or(&Obj::None));
                let axis = &mut i.axes.borrow_mut().axis[*k];
                axis.ticks = match (&*at, *k) {
                    ("bottom", 0) | ("left", 1) => (true, false),
                    ("both", _) => (true, true),
                    ("none", _) => (false, false),
                    _ => not_ported(format!("set_ticks_position({at})")),
                };
                axis.tick_labels |= matches!(&*at, "bottom" | "left");
                Obj::None
            }
            (Thing::Axis(i, k), "grid") => {
                super::axes::grid(&mut i.axes.borrow_mut(), &[*k], &mut args);
                Obj::None
            }
            (Thing::Figure(f), _) => figure_method(f, name, args),
            _ => not_ported(format!("{}.{name}", self.class())),
        }
    }
}

fn figure_method(f: &Shared<Figure>, name: &str, mut args: Args) -> Obj {
    match name {
        "add_subplot" => {
            let projection = args.take("projection").filter(|o| !is_none(o));
            let three = match projection.as_ref().map(string).as_deref() {
                None | Some("rectilinear") => false,
                Some("3d") => true,
                Some(p) => value_error(format!("Unknown projection '{p}'")),
            };
            let place = spec(&args.pos);
            let axes = f.borrow_mut().add(Axes::new(place, three));
            let o = axes_obj(&axes, f);
            args.kw.retain(|(k, v)| !(k == "frameon" && v.truthy()));
            Thing::of(&o).expect("axes").update(&args.kw);
            o
        }
        "gca" => {
            if f.borrow().axes.is_empty() {
                return figure_method(f, "add_subplot", Args::new(vec![], vec![]));
            }
            let f2 = f.borrow();
            axes_obj(&f2.axes[f2.current], f)
        }
        "sca" => {
            let a = args.pos.first().cloned().unwrap_or(Obj::None);
            if let Some(Thing::Axes(i)) = Thing::of(&a) {
                let at = f.borrow().axes.iter().position(|x| Rc::ptr_eq(x, &i.axes));
                f.borrow_mut().current =
                    at.unwrap_or_else(|| value_error("axes of another figure"));
            }
            a
        }
        "clear" | "clf" => {
            f.borrow_mut().axes.clear();
            Obj::None
        }
        "tight_layout" => {
            if !args.pos.is_empty() || !args.kw.is_empty() {
                not_ported("tight_layout with arguments");
            }
            f.borrow_mut().tight_layout();
            Obj::None
        }
        "savefig" => save(f, args),
        "show" => raise(
            ErrorKind::AttributeError,
            "Figure.show works only for figures managed by pyplot, normally created by pyplot.figure()",
        ),
        _ => not_ported(format!("matplotlib.figure.Figure.{name}")),
    }
}

/// Reads or writes a file.
fn file<T>(path: &str, result: std::io::Result<T>) -> T {
    result.unwrap_or_else(|e| match e.kind() {
        std::io::ErrorKind::NotFound => raise(
            ErrorKind::FileNotFoundError,
            format!(
                "[Errno 2] No such file or directory: {}",
                pyrun::text(&Obj::str(path), "repr")
            ),
        ),
        _ => not_ported(format!("OSError: {e}")),
    })
}

/// `savefig(path, format=, dpi=)`.
fn save(f: &Shared<Figure>, mut args: Args) -> Obj {
    args.name = "savefig".into();
    let format = args.take("format").filter(|o| !is_none(o));
    let dpi = args.take("dpi").filter(|o| !is_none(o));
    let dpi = dpi.filter(|o| !matches!(o, Obj::Str(s) if &**s == "figure"));
    if let Some((k, _)) = args.kw.iter().find(|(k, _)| k != "fname") {
        not_ported(format!("savefig({k}=...)"));
    }
    let [to] = first(&mut args, ["fname"], 1).map(Option::unwrap);
    let mut path = string(&to);
    if path.starts_with('<') {
        not_ported("savefig into an open file");
    }
    let name = std::path::Path::new(&path);
    let ending = name.extension().map(|e| e.to_string_lossy().to_string());
    let kind = format
        .map(|o| string(&o))
        .or_else(|| ending.clone().filter(|e| !e.is_empty()));
    if ending.is_none_or(|e| e.is_empty()) {
        let kind = kind.as_deref().unwrap_or("png");
        path = format!("{}.{kind}", path.trim_end_matches('.'));
    }
    let kind = kind.unwrap_or("png".into()).to_lowercase();
    let f = f.borrow();
    let data = match &*kind {
        "png" => {
            let dpi = dpi.map_or(f.dpi, |o| float(&o));
            f.draw(dpi).png(dpi)
        }
        "svg" => f.draw(72.0).svg().into_bytes(),
        "eps" | "jpeg" | "jpg" | "pdf" | "pgf" | "ps" | "raw" | "rgba" | "svgz" | "tif"
        | "tiff" | "webp" | "gif" | "avif" => not_ported(format!("savefig as {kind}")),
        _ => value_error(format!(
            "Format {} is not supported (supported formats: avif, eps, gif, jpeg, jpg, pdf, pgf, png, ps, raw, rgba, svg, svgz, tif, tiff, webp)",
            pyrun::text(&Obj::str(&kind), "repr")
        )),
    };
    crate::ctx::need_files();
    file(&path, std::fs::write(&path, data));
    Obj::None
}

/// `compare_images`: the shapes of two pictures, how far they are apart, and
/// the difference in a file of its own.
fn compare(paths: [String; 3], tol: f64) -> Obj {
    crate::ctx::need_files();
    let read = |path: &str| {
        Image::read(&file(path, std::fs::read(path)))
            .unwrap_or_else(|| not_ported(format!("the picture {path}")))
    };
    let (a, b) = (read(&paths[0]), read(&paths[1]));
    let shape = |i: &Image| {
        let n = if i.is_opaque() { 3 } else { 4 };
        let shape = [i.height, i.width, n].map(|n| Obj::Int((n as i64).into()));
        Obj::tuple(shape.to_vec())
    };
    let shapes = [shape(&a), shape(&b)];
    let mut rms = f64::NAN;
    if (a.height, a.width, a.is_opaque()) == (b.height, b.width, b.is_opaque()) {
        let (far, difference) = a.difference(&b);
        rms = far;
        if rms > tol {
            file(&paths[2], std::fs::write(&paths[2], difference.png(72.0)));
        }
    }
    let [a, b] = shapes;
    Obj::tuple(vec![a, b, np_float(rms)])
}

/// `Legend.codes`, or a number.
pub(super) fn legend_place(o: &Obj) -> usize {
    match o {
        Obj::Int(n) if n.as_usize().is_some_and(|n| n <= 10) => n.as_usize().expect("a number"),
        Obj::Str(s) => legend::location(s)
            .unwrap_or_else(|| value_error(format!("'{s}' is not a valid value for loc"))),
        _ => not_ported("this place of a legend"),
    }
}
