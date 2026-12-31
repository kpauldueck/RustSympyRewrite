//! `sympy.plotting.plot`, the text backend and `PlotGrid`: what SymPy does
//! where matplotlib is not installed.

use std::cell::Cell;
use std::rc::Rc;

use super::textplot;
use super::utils::{check_arguments, is_dict, is_tuple, plot_sympify};
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::ClassId as C;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::matplotlib;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::system::issubclass;
use crate::physics::pyval::{V, args, call, class, f, sym, tup, v};

const PATH: &str = "sympy.plotting.plot.";
const TEXT: &str = "sympy.plotting.backends.textbackend.text.TextBackend";
const MATPLOTLIB: &str = "sympy.plotting.backends.matplotlibbackend.matplotlib.MatplotlibBackend";
const PLOT: &str = "sympy.plotting.backends.base_backend.Plot";
const GRID: &str = "sympy.plotting.plotgrid.PlotGrid";
const SERIES: &str = "sympy.plotting.series.";
const EXPR: &str = "sympy.core.expr.Expr";

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: PATH,
    function: |path, args| function(path.strip_prefix(PATH)?, args),
    ..ObjectArea::NONE
};

pub(crate) static BACKENDS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.backends.",
    method: |owner, name, obj, args| method(owner, name, &this(obj), args),
    property: |_, name, obj| property(name, &this(obj)),
    set_property: |_, name, obj, value| set_property(name, &this(obj), &v(value)),
    class_method: |owner, name, _, args| {
        let path = format!("{owner}__static__{name}");
        let f = crate::parsing::pyrun::library::python_object(&path)?;
        let (pos, kw) = (std::mem::take(&mut args.pos), std::mem::take(&mut args.kw));
        Some(crate::parsing::dispatch::call(&f, pos, kw))
    },
    function: |path, args| {
        if path != "sympy.plotting.backends.base_backend.unset_show" {
            return None;
        }
        args.bind([], 0);
        SHOW.set(false);
        Some(Obj::None)
    },
    ..ObjectArea::NONE
};

pub(crate) static GRIDS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.plotgrid.",
    method: |_, name, obj, args| grid_method(name, &this(obj), args),
    property: |_, name, obj| match name {
        "_backend" => Some(Obj::Inst(obj.clone())),
        "fig" => {
            let this = this(obj);
            if !this.attr("_fig").truthy() {
                this.m("_create_figure", vec![]);
            }
            Some(this.attr("_fig").0)
        }
        _ => None,
    },
    ..ObjectArea::NONE
};

/// The plots in 3D that pyglet draws.
pub(crate) static PYGLET: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.pygletplot.",
    function: |path, _| match path {
        "sympy.plotting.pygletplot.PygletPlot" => raise(
            ErrorKind::ImportError,
            "pyglet is required for plotting.\n visit https://pyglet.org/",
        ),
        _ => None,
    },
    ..ObjectArea::NONE
};

thread_local! {
    /// `base_backend._show`
    static SHOW: Cell<bool> = const { Cell::new(true) };
}

fn this(obj: &Rc<Inst>) -> V {
    V(Obj::Inst(obj.clone()))
}

fn value_error(message: &str) -> ! {
    raise(ErrorKind::ValueError, message)
}

/// `None.name`, where `import_module("matplotlib")` gave `None`.
fn no_matplotlib(name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'NoneType' object has no attribute '{name}'"),
    )
}

/// `base_backend._show`.
pub(crate) fn shows() -> bool {
    SHOW.get()
}

type Keywords = Vec<(String, Obj)>;

fn borrowed(kw: &Keywords) -> Vec<(&str, Obj)> {
    kw.iter().map(|(k, x)| (&**k, x.clone())).collect()
}

fn list(items: Vec<V>) -> V {
    v(items)
}

// ---------------------------------------------------------------------------
// the plot functions

fn function(name: &str, args: &mut Args) -> Option<Obj> {
    let (exprs, params, series) = match name {
        "plot" => return Some(plot_line(args).0),
        "plot3d" | "plot_contour" => {
            let series = if name == "plot3d" {
                "SurfaceOver2DRangeSeries"
            } else {
                "ContourSeries"
            };
            return Some(plot_surface(series, args).0);
        }
        "plot_parametric" => (2, 1, "Parametric2DLineSeries"),
        "plot3d_parametric_line" => (3, 1, "Parametric3DLineSeries"),
        "plot3d_parametric_surface" => (3, 2, "ParametricSurfaceSeries"),
        "plot_factory" => {
            let (series, kw) = (std::mem::take(&mut args.pos), std::mem::take(&mut args.kw));
            return Some(plot_factory(series, kw).0);
        }
        "check_arguments" => {
            let [a, expr_len, nb] = args.bind(["args", "expr_len", "nb_of_free_symbols"], 3);
            let size = |x: Option<Obj>| match x {
                Some(Obj::Int(n)) => n.as_usize(),
                _ => None,
            };
            let (Some(expr_len), Some(nb)) = (size(expr_len), size(nb)) else {
                not_ported("check_arguments with these numbers");
            };
            return Some(check_arguments_old(&v(a?), expr_len, nb).0);
        }
        _ => return None,
    };
    let (show, mut kw) = keywords(args);
    let plot_expr = arguments(args, exprs, params, &kw);
    if exprs == 3 {
        for (name, axis) in [("xlabel", "x"), ("ylabel", "y"), ("zlabel", "z")] {
            set_default(&mut kw, name, v(axis));
        }
    }
    Some(finish(&plot_expr, kw, series, show).0)
}

/// `plot(*args, **kwargs)`.
pub(crate) fn plot(args: Vec<Obj>, kwargs: Vec<(&str, Obj)>) -> V {
    call("sympy.plotting.plot.plot", args, kwargs)
}

/// `PlotGrid(len(plots), 1, *plots)`.
pub(crate) fn column(plots: Vec<V>) -> V {
    let mut args = args![plots.len() as i64, 1];
    args.extend(plots.into_iter().map(|p| p.0));
    call(GRID, args, vec![])
}

/// Takes `show=True` and the other keyword arguments.
fn keywords(args: &mut Args) -> (bool, Keywords) {
    let show = args.take("show").is_none_or(|x| x.truthy());
    (show, std::mem::take(&mut args.kw))
}

fn get(kw: &Keywords, name: &str) -> V {
    let found = kw.iter().find(|(k, _)| k == name);
    V(found.map_or(Obj::None, |(_, x)| x.clone()))
}

/// `kwargs.pop(name, default)`.
fn pop(kw: &mut Keywords, name: &str, default: impl FnOnce() -> V) -> V {
    match kw.iter().position(|(k, _)| k == name) {
        Some(i) => V(kw.remove(i).1),
        None => default(),
    }
}

/// `kwargs.setdefault(name, x)`.
fn set_default(kw: &mut Keywords, name: &str, x: V) {
    if !kw.iter().any(|(k, _)| k == name) {
        kw.push((name.to_string(), x.0));
    }
}

/// `_check_arguments(_plot_sympify(args), nexpr, npar, **kwargs)`.
fn arguments(args: &mut Args, nexpr: usize, npar: usize, kw: &Keywords) -> Vec<V> {
    let args = plot_sympify(&tup(std::mem::take(&mut args.pos)));
    for name in ["args", "nexpr", "npar"] {
        if kw.iter().any(|(k, _)| k == name) {
            type_error(format!(
                "_check_arguments() got multiple values for argument '{name}'"
            ));
        }
    }
    v(check_arguments(&args, nexpr, npar, &get(kw, "params"))).items()
}

/// What an axis shows: the variable of the ranges at `place`. `Err` if
/// there are several, of which Python takes one in the order of a set.
fn axis(plot_expr: &[V], place: usize, params: &V, default: &str) -> Result<V, V> {
    let mut free: Vec<V> = Vec::new();
    for p in plot_expr {
        let x = p.at(place as i64).at(0);
        let x = match &x.0 {
            Obj::Str(name) => sym(name),
            // Symbol(x), of what is none of `_types`
            Obj::Expr(e)
                if !(e.is_Symbol()
                    || matches!(e.cls(), C::BaseScalar | C::Indexed | C::AppliedUndef)) =>
            {
                raise(
                    ErrorKind::TypeError,
                    format!("name should be a string, not {}", e.class_name()),
                )
            }
            _ => x,
        };
        if !free.contains(&x) && !(params.truthy() && params.has(&x)) {
            free.push(x);
        }
    }
    let several = free.len() > 1;
    match free.into_iter().next() {
        Some(x) if several => Err(x),
        Some(x) => Ok(x),
        None => Ok(sym(default)),
    }
}

/// `Function('f')(*args)`.
fn unknown_function(args: Vec<Obj>) -> V {
    let f = f("Function", args!["f"]);
    V(crate::parsing::dispatch::call(&f.0, args, vec![]))
}

fn plot_line(args: &mut Args) -> V {
    let (show, mut kw) = keywords(args);
    let plot_expr = arguments(args, 1, 1, &kw);
    let x = axis(&plot_expr, 1, &get(&kw, "params"), "x");
    let several = x.is_err() && !(["xlabel", "ylabel"].iter()).all(|n| !get(&kw, n).is_none());
    let (Ok(x) | Err(x)) = x;
    set_default(&mut kw, "xlabel", x.clone());
    set_default(&mut kw, "ylabel", unknown_function(args![x]));
    let p = finish(&plot_expr, kw, "LineOver1DRangeSeries", show);
    if several {
        not_ported("the labels of a plot over several variables: Python's set order");
    }
    p
}

fn plot_surface(series: &str, args: &mut Args) -> V {
    let (show, mut kw) = keywords(args);
    let plot_expr = arguments(args, 1, 2, &kw);
    let (x, y) = (
        axis(&plot_expr, 1, &v(Obj::None), "x"),
        axis(&plot_expr, 2, &v(Obj::None), "y"),
    );
    let given = |n: &&str| !get(&kw, n).is_none();
    let several = (x.is_err() || y.is_err()) && !["xlabel", "ylabel", "zlabel"].iter().all(given);
    let (Ok(x) | Err(x), Ok(y) | Err(y)) = (x, y);
    set_default(&mut kw, "xlabel", x.clone());
    set_default(&mut kw, "ylabel", y.clone());
    set_default(&mut kw, "zlabel", unknown_function(args![x, y]));
    if get(&kw, "is_polar").truthy() {
        for (name, x) in &mut kw {
            if matches!(&**name, "xlabel" | "ylabel") && x.callable() {
                *x = Obj::str("");
            }
        }
    }
    kw.push(("show".to_string(), Obj::Bool(show)));
    let p = finish(&plot_expr, kw, series, show);
    if several {
        not_ported("the labels of a plot over several variables: Python's set order");
    }
    p
}

/// The series, their labels and the plot.
fn finish(plot_expr: &[V], mut kw: Keywords, class: &str, show: bool) -> V {
    let labels = pop(&mut kw, "label", || list(vec![]));
    let rendering_kw = pop(&mut kw, "rendering_kw", || v(Obj::None));
    let line = class == "LineOver1DRangeSeries";
    let sum_bound = line.then(|| match kw.iter().any(|(k, _)| k == "sum_bound") {
        true => f_int(&get(&kw, "sum_bound")),
        false => v(1000),
    });
    let mut series = Vec::new();
    for arg in plot_expr {
        let mut arg = arg.items();
        let own = arg.pop().expect("a rendering_kw");
        let mut kw = kw.clone();
        if !own.is_none() {
            kw.push(("rendering_kw".to_string(), own.0));
        }
        if let Some(bound) = &sum_bound
            && !arg[0].0.callable()
        {
            arg[0] = process_summations(bound, &arg[0]);
        }
        let arg = arg.into_iter().map(|x| x.0).collect();
        series.push(call(&format!("{SERIES}{class}"), arg, borrowed(&kw)));
    }
    set_labels(&series, &labels, &rendering_kw);
    let p = plot_factory(series.into_iter().map(|x| x.0).collect(), kw);
    if show {
        p.m("show", vec![]);
    }
    p
}

/// `int(x)`.
fn f_int(x: &V) -> V {
    let int = crate::parsing::dispatch::object("builtins.int", true);
    V(crate::parsing::dispatch::call(
        &int,
        vec![x.0.clone()],
        vec![],
    ))
}

/// `_process_summations(sum_bound, expr)`: sums up to infinity end at the
/// bound.
fn process_summations(bound: &V, expr: &V) -> V {
    const SUM: &str = "sympy.concrete.summations.Sum";
    let new_bound = |t: V| {
        if !t.attr("is_number").truthy() || t.attr("is_finite").truthy() {
            t
        } else if f("sign", args![t]).cmp(">=", 0) {
            bound.clone()
        } else {
            -bound
        }
    };
    let infinite = |t: &V| {
        (t.attr("args").items()[1..].iter())
            .any(|a| (1..3).any(|i| !a.at(i).attr("is_finite").truthy()))
    };
    let sums: Vec<V> = (expr.m("find", vec![class(SUM).0]).members().into_iter())
        .filter(infinite)
        .collect();
    if sums.len() > 1 {
        let inside = |a: &V, b: &V| a != b && a.m("has", args![b]).truthy();
        if (sums.iter()).any(|a| sums.iter().any(|b| inside(a, b))) {
            not_ported("a plot of sums in sums: Python's set order");
        }
    }
    let mut expr = expr.clone();
    for t in sums {
        let mut args = t.attr("args").items();
        for a in &mut args[1..] {
            *a = tup(args![a.at(0), new_bound(a.at(1)), new_bound(a.at(2))]);
        }
        let s = f("Sum", args.into_iter().map(|x| x.0).collect());
        expr = expr.m("subs", args![t, s]);
    }
    expr
}

/// `_set_labels(series, labels, rendering_kw)`.
fn set_labels(series: &[V], labels: &V, rendering_kw: &V) {
    let mut labels = match &labels.0 {
        Obj::List(_) | Obj::Tuple(_) => labels.items(),
        _ => vec![labels.clone()],
    };
    if !labels.is_empty() {
        if labels.len() == 1 && series.len() > 1 {
            labels = vec![labels[0].clone(); series.len()];
        }
        if labels.len() != series.len() {
            value_error(&format!(
                "The number of labels must be equal to the number of expressions being \
                 plotted.\nReceived {} expressions and {} labels",
                series.len(),
                labels.len()
            ));
        }
        for (s, l) in series.iter().zip(&labels) {
            s.set("label", l);
        }
    }
    if rendering_kw.truthy() {
        let mut all = if is_dict(rendering_kw) {
            vec![rendering_kw.clone()]
        } else {
            rendering_kw.items()
        };
        if all.len() == 1 {
            all = vec![all[0].clone(); series.len()];
        } else if all.len() != series.len() {
            value_error(&format!(
                "The number of rendering dictionaries must be equal to the number of \
                 expressions being plotted.\nReceived {} expressions and {} labels",
                series.len(),
                labels.len()
            ));
        }
        for (s, r) in series.iter().zip(&all) {
            s.set("rendering_kw", r);
        }
    }
}

/// `plot_factory(*series, **kwargs)`.
pub(super) fn plot_factory(series: Vec<Obj>, mut kw: Keywords) -> V {
    let backend = pop(&mut kw, "backend", || v("default"));
    let name = match &backend.0 {
        Obj::Str(name) => match &**name {
            "default" if matplotlib::on() => MATPLOTLIB,
            "default" | "text" => TEXT,
            "matplotlib" => MATPLOTLIB,
            name => raise(ErrorKind::KeyError, format!("'{name}'")),
        },
        Obj::Entry(e) if e.target.starts_with("sympy.plotting.backends.") => e.target,
        o if issubclass(o, PLOT) => {
            return V(crate::parsing::dispatch::call(o, series, kw));
        }
        _ => type_error("backend must be either a string or a subclass of ``Plot``."),
    };
    call(name, series, borrowed(&kw))
}

// ---------------------------------------------------------------------------
// Plot and TextBackend

/// `_create_generic_data_series(...)` for the markers and so on in `parts`.
fn generic_series(parts: &[(&str, V)]) -> Vec<V> {
    let mut series = Vec::new();
    for (kind, dictionaries) in parts {
        let dictionaries = if dictionaries.is_none() {
            vec![]
        } else if is_dict(dictionaries) {
            vec![dictionaries.clone()]
        } else {
            dictionaries.items()
        };
        for d in dictionaries {
            let mut args = args![*kind];
            if d.has("args") {
                args.extend(d.pop("args").items().into_iter().map(|x| x.0));
            }
            let mut keywords = Vec::new();
            for (k, x) in d.pairs() {
                let Obj::Str(k) = k.0 else {
                    type_error("keywords must be strings");
                };
                keywords.push((k.to_string(), x.0));
            }
            let class = format!("{SERIES}GenericDataSeries");
            series.push(call(&class, args, borrowed(&keywords)));
        }
    }
    series
}

/// `getattr(x, name, True)`.
fn holds(x: &V, name: &str) -> bool {
    match &x.0 {
        Obj::Expr(_) => x.attr(name).truthy(),
        _ => true,
    }
}

/// `Plot.__init__(self, *args, **kwargs)`.
fn init(s: &V, args: &mut Args) {
    let mut kw = std::mem::take(&mut args.kw);
    let none = || v(Obj::None);
    for (name, default) in [
        ("title", none()),
        ("xlabel", none()),
        ("ylabel", none()),
        ("zlabel", none()),
        ("aspect_ratio", v("auto")),
        ("axis_center", v("auto")),
        ("axis", v(true)),
        ("xscale", v("linear")),
        ("yscale", v("linear")),
        ("legend", v(false)),
        ("autoscale", v(true)),
        ("margin", v(0)),
    ] {
        s.set(name, pop(&mut kw, name, || default));
    }
    let parts = ["annotations", "markers", "rectangles", "fill"].map(|n| {
        let x = pop(&mut kw, n, none);
        s.set(&format!("_{n}"), &x);
        (n, x)
    });
    let mut series: Vec<V> = std::mem::take(&mut args.pos).into_iter().map(V).collect();
    let [annotations, markers, rectangles, fill] = parts;
    series.extend(generic_series(&[annotations, markers, fill, rectangles]));
    s.set("_series", list(series));
    for name in ["xlim", "ylim", "size"] {
        s.set(name, Obj::None);
        let t = pop(&mut kw, name, none);
        if t.truthy() {
            let items = t.items();
            for (property, what) in [("is_real", "real"), ("is_finite", "finite")] {
                if !items.iter().all(|x| holds(x, property)) {
                    value_error(&format!(
                        "All numbers from {name}={} must be {what}",
                        t.str()
                    ));
                }
            }
            let end = |i: i64| Obj::Float(super::series::to_float(&t.at(i)));
            s.set(name, tup(vec![end(0), end(1)]));
        }
    }
}

fn method(owner: &str, name: &str, s: &V, args: &mut Args) -> Option<Obj> {
    const NONE: Obj = Obj::None;
    if owner == MATPLOTLIB && name != "__init__" && matplotlib::on() {
        let own = matplotlib::sympy_method(&format!("MatplotlibBackend.{name}"), &s.0, args);
        if own.is_some() {
            return own;
        }
    }
    let series = || s.attr("_series");
    Some(match (owner, name) {
        (_, "__init__") => {
            let mut all = args.clone();
            init(s, args);
            if owner == MATPLOTLIB
                && matplotlib::sympy_method("MatplotlibBackend.__init__", &s.0, &mut all).is_none()
            {
                no_matplotlib("pyplot");
            }
            NONE
        }
        (TEXT, "show") => {
            args.bind([], 0);
            show(s);
            NONE
        }
        (TEXT, "close") => {
            args.bind([], 0);
            NONE
        }
        (PLOT, "show" | "close") => raise(ErrorKind::NotImplementedError, ""),
        (PLOT, "save") => {
            args.bind(["path"], 1);
            raise(ErrorKind::NotImplementedError, "")
        }
        (PLOT, "__str__") => {
            let texts: Vec<String> = (series().items().iter().enumerate())
                .map(|(i, s)| format!("[{i}]: {}", s.str()))
                .collect();
            Obj::str(&format!("Plot object containing:\n{}", texts.join("\n")))
        }
        (PLOT, "__getitem__") => {
            let [i] = args.bind(["index"], 1);
            series().at(i?).0
        }
        (PLOT, "__setitem__") => {
            // (SymPy stores the tuple of the value)
            let [i, x] = args.bind(["index", "args"], 2);
            let x = v(x?);
            if x.is_a("sympy.plotting.series.BaseSeries") {
                series().put(i?, tup(args![x]));
            }
            NONE
        }
        (PLOT, "__delitem__") => {
            let [i] = args.bind(["index"], 1);
            let series = series();
            let mut items = series.0.as_list().borrow_mut();
            let Some(Obj::Int(i)) = i else {
                not_ported("deleting several series");
            };
            let n = items.len() as i64;
            match i.as_i64().map(|i| if i < 0 { i + n } else { i }) {
                Some(i) if (0..n).contains(&i) => drop(items.remove(i as usize)),
                _ => raise(ErrorKind::IndexError, "list assignment index out of range"),
            }
            NONE
        }
        (PLOT, "append") => {
            let [x] = args.bind(["arg"], 1);
            let x = v(x?);
            if !x.is_a("sympy.plotting.series.BaseSeries") {
                type_error("Must specify element of plot to append.");
            }
            series().push(x);
            NONE
        }
        (PLOT, "extend") => {
            let [x] = args.bind(["arg"], 1);
            let x = v(x?);
            let more = if x.is_a(PLOT) {
                x.attr("_series").items()
            } else if matches!(x.0, Obj::List(_) | Obj::Tuple(_)) || is_tuple(&x) {
                x.items()
            } else {
                type_error("Expecting Plot or sequence of BaseSeries")
            };
            let series = series();
            more.into_iter().for_each(|x| series.push(x));
            NONE
        }
        _ => return None,
    })
}

/// `TextBackend.show()`.
fn show(s: &V) {
    if !SHOW.get() {
        return;
    }
    let series = s.attr("_series").items();
    let [line] = &series[..] else {
        value_error("The TextBackend supports only one graph per Plot.");
    };
    if !line.is_a("sympy.plotting.series.LineOver1DRangeSeries") {
        value_error("The TextBackend supports only expressions over a 1D range");
    }
    textplot::textplot(
        &line.attr("expr"),
        &line.attr("start"),
        &line.attr("end"),
        55,
        21,
    );
}

fn property(name: &str, s: &V) -> Option<Obj> {
    Some(match name {
        "_backend" => s.0.clone(),
        "backend" => match &s.0 {
            Obj::Inst(i) if i.path().starts_with("sympy.") => class(i.path()).0,
            o @ Obj::Inst(_) => crate::parsing::dispatch::call(
                &crate::parsing::dispatch::object("builtins.type", true),
                vec![o.clone()],
                vec![],
            ),
            _ => return None,
        },
        "markers" | "annotations" | "rectangles" | "fill" => {
            crate::ctx::warn_deprecated();
            s.attr(&format!("_{name}")).0
        }
        _ => return None,
    })
}

fn set_property(name: &str, s: &V, value: &V) -> Option<()> {
    if !matches!(name, "markers" | "annotations" | "rectangles" | "fill") {
        return None;
    }
    crate::ctx::warn_deprecated();
    let series = s.attr("_series");
    for x in generic_series(&[(name, value.clone())]) {
        series.push(x);
    }
    s.set(&format!("_{name}"), value);
    Some(())
}

// ---------------------------------------------------------------------------
// PlotGrid

fn grid_method(name: &str, s: &V, args: &mut Args) -> Option<Obj> {
    if name != "__init__"
        && let Some(o) = matplotlib::sympy_method(&format!("PlotGrid.{name}"), &s.0, args)
    {
        return Some(o);
    }
    match name {
        "__init__" => {
            let size = args.take("size").unwrap_or(Obj::None);
            let show = args.take("show").is_none_or(|x| x.truthy());
            let mut kw = std::mem::take(&mut args.kw);
            let mut pos = std::mem::take(&mut args.pos).into_iter();
            for name in ["nrows", "ncolumns"] {
                let named = kw.iter().position(|(k, _)| k == name);
                let value = match (pos.next(), named) {
                    (Some(x), None) => x,
                    (None, Some(i)) => kw.remove(i).1,
                    (Some(_), Some(_)) => {
                        type_error(format!("multiple values for argument '{name}'"))
                    }
                    (None, None) => type_error(format!("missing a required argument: '{name}'")),
                };
                s.set(name, value);
            }
            let plots = tup(pos.collect());
            let there = matplotlib::on();
            let package = there.then(|| crate::parsing::objects::module("matplotlib"));
            s.set("matplotlib", package.unwrap_or(Obj::None));
            s.set("_fig", Obj::None);
            s.set("args", &plots);
            let series = plots.items().iter().map(|p| p.attr("_series")).collect();
            s.set("_series", list(series));
            s.set("size", size);
            if show && there {
                s.m("show", vec![]);
            }
            Some(Obj::None)
        }
        "__str__" => {
            let texts: Vec<String> = (s.attr("args").items().iter().enumerate())
                .map(|(i, p)| format!("Plot[{i}]:{}", p.str()))
                .collect();
            let text = texts.join("\n");
            Some(Obj::str(&format!("PlotGrid object containing:\n{text}")))
        }
        "_create_figure" | "show" => no_matplotlib("gridspec"),
        "close" => no_matplotlib("pyplot"),
        "save" => {
            args.bind(["path"], 1);
            no_matplotlib("gridspec")
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// the older way to read the arguments

/// `check_arguments(args, expr_len, nb_of_free_symbols)`.
fn check_arguments_old(all: &V, expr_len: usize, nb: usize) -> V {
    let mut args = all.items();
    let Some(head) = args.first().cloned() else {
        return list(vec![]);
    };
    let tuple = |items: &[V]| f("Tuple", items.iter().map(|x| x.0.clone()).collect());
    let default_range = |x: V| f("Tuple", args![x, -10, 10]);
    let free_symbols = |exprs: &[V]| {
        let mut free: Vec<V> = Vec::new();
        for x in exprs.iter().flat_map(|e| e.attr("free_symbols").members()) {
            if !free.contains(&x) {
                free.push(x);
            }
        }
        free
    };
    let ranges = |free: Vec<V>| {
        if free.len() > 1 {
            not_ported("the ranges of several variables: Python's set order");
        }
        let missing = nb.saturating_sub(free.len());
        let mut ranges: Vec<V> = free.into_iter().map(default_range).collect();
        ranges.extend((0..missing).map(|_| default_range(f("Dummy", vec![]))));
        ranges
    };
    if expr_len > 1 && head.is_a(EXPR) {
        // several expressions over the same ranges
        if args.len() < expr_len {
            value_error("len(args) should not be less than expr_len");
        }
        let i = args.iter().position(is_tuple).unwrap_or(args.len());
        let exprs = tuple(&args[..i]);
        let free = free_symbols(&args[..i]);
        let ranges = if args.len() == expr_len + nb {
            args[expr_len..].to_vec()
        } else {
            // (SymPy counts the missing ranges the wrong way round)
            let more = free.len().saturating_sub(nb);
            if more > 0 {
                not_ported("the ranges of several variables: Python's set order");
            }
            free.into_iter().map(default_range).collect()
        };
        return list(vec![exprs + tuple(&ranges)]);
    }
    let sized = |x: &V, n: usize| is_tuple(x) && x.len() == n;
    if head.is_a(EXPR) || (sized(&head, expr_len) && expr_len != 3) {
        let mut i = args.len();
        for (k, x) in args.iter_mut().enumerate() {
            if is_tuple(x) && x.len() != expr_len {
                i = k;
                break;
            }
            if !is_tuple(x) {
                *x = tuple(std::slice::from_ref(x));
                // (in the list of the caller too)
                all.put(k as i64, &*x);
            }
        }
        let inner: Vec<V> = args[..i].iter().flat_map(V::items).collect();
        if !inner.iter().all(|e| e.is_a(EXPR)) {
            raise(ErrorKind::AssertionError, "");
        }
        let free = free_symbols(&inner);
        if free.len() > nb {
            value_error(&format!(
                "The number of free_symbols in the expression is greater than {nb}"
            ));
        }
        let given = i < args.len() && args.len() == i + nb;
        let ranges = match given {
            true => args[i..].to_vec(),
            false => ranges(free),
        };
        let ranges = tuple(&ranges);
        return list(args[..i].iter().map(|e| e + &ranges).collect());
    }
    if sized(&head, expr_len + nb) {
        // several plots with their own ranges
        for arg in &args {
            for i in 0..expr_len {
                if !arg.at(i as i64).is_a(EXPR) {
                    let x = arg.at(i as i64).str();
                    value_error(&format!("Expected an expression, given {x}"));
                }
            }
            for i in expr_len..expr_len + nb {
                if arg.at(i as i64).len() != 3 {
                    let x = arg.at(i as i64).str();
                    value_error(&format!(
                        "The ranges should be a tuple of length 3, got {x}"
                    ));
                }
            }
        }
        return all.clone();
    }
    v(Obj::None)
}
