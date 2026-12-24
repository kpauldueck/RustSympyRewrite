//! `sympy.plotting.plot`, `plot_implicit`, `plotgrid` and `pygletplot`, with
//! the objects they give (`sympy.plotting.backends`).
//!
//! As in a Python without matplotlib and pyglet: the plots are made, the text
//! backend draws the one kind it can, and what needs one of the two fails as
//! it does there.

use std::rc::Rc;

use super::series::Kwargs;
use super::utils::{callable, check_arguments, is_tuple, plot_sympify};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::instance::Inst;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, sym, tup, v};

const PLOT: &str = "sympy.plotting.backends.base_backend.Plot";
const TEXT: &str = "sympy.plotting.backends.textbackend.text.TextBackend";
const MATPLOTLIB: &str = "sympy.plotting.backends.matplotlibbackend.matplotlib.MatplotlibBackend";
const GRID: &str = "sympy.plotting.plotgrid.PlotGrid";
const BASE_SERIES: &str = "sympy.plotting.series.BaseSeries";
const LINE: &str = "sympy.plotting.series.LineOver1DRangeSeries";
const SURFACE: &str = "sympy.plotting.series.SurfaceOver2DRangeSeries";
const CONTOUR: &str = "sympy.plotting.series.ContourSeries";

pub(crate) static BACKENDS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.backends.",
    method: |owner, name, obj, args| method(owner, name, &this(obj), args),
    property: |owner, name, obj| property(owner, name, &this(obj)),
    set_property: |owner, name, obj, value| {
        (owner == PLOT).then_some(())?;
        set_generic(&this(obj), name, &v(value))
    },
    ..ObjectArea::NONE
};

pub(crate) static PLOTS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.plot.",
    function: |path, args| function(path.strip_prefix("sympy.plotting.plot.")?, args),
    ..ObjectArea::NONE
};

pub(crate) static IMPLICIT: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.plot_implicit.",
    function: |path, args| {
        path.ends_with(".plot_implicit")
            .then(|| plot_implicit(args).0)
    },
    ..ObjectArea::NONE
};

pub(crate) static GRIDS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.plotgrid.",
    method: |_, name, obj, args| grid_method(name, &this(obj), args),
    property: |_, name, obj| {
        Some(match name {
            "_backend" => Obj::Inst(obj.clone()),
            "fig" => no_matplotlib("gridspec"),
            _ => return None,
        })
    },
    ..ObjectArea::NONE
};

pub(crate) static PYGLET: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.pygletplot.",
    function: |path, _| {
        path.ends_with(".PygletPlot").then(|| {
            raise(
                ErrorKind::ImportError,
                "pyglet is required for plotting.\n visit https://pyglet.org/",
            )
        })
    },
    ..ObjectArea::NONE
};

fn this(obj: &Rc<Inst>) -> V {
    V(Obj::Inst(obj.clone()))
}

fn none() -> V {
    V(Obj::None)
}

fn value_error(msg: &str) -> ! {
    raise(ErrorKind::ValueError, msg)
}

/// An attribute of `import_module('matplotlib')`, which is None.
fn no_matplotlib(name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'NoneType' object has no attribute '{name}'"),
    )
}

// ---------------------------------------------------------------------------
// the objects

/// The figure's options, with their defaults, by the attribute's name.
fn options() -> [(&'static str, &'static str, V); 16] {
    [
        ("title", "title", none()),
        ("xlabel", "xlabel", none()),
        ("ylabel", "ylabel", none()),
        ("zlabel", "zlabel", none()),
        ("aspect_ratio", "aspect_ratio", v("auto")),
        ("axis_center", "axis_center", v("auto")),
        ("axis", "axis", v(true)),
        ("xscale", "xscale", v("linear")),
        ("yscale", "yscale", v("linear")),
        ("legend", "legend", v(false)),
        ("autoscale", "autoscale", v(true)),
        ("margin", "margin", v(0)),
        ("annotations", "_annotations", none()),
        ("markers", "_markers", none()),
        ("rectangles", "_rectangles", none()),
        ("fill", "_fill", none()),
    ]
}

/// `Plot.__init__(self, *args, title=None, ...)`.
fn init(s: &V, args: &mut Args) {
    let series = std::mem::take(&mut args.pos);
    let kw = Kwargs::of(args);
    for (key, attribute, default) in options() {
        s.set(attribute, kw.get(key, default));
    }
    let all = v(series);
    for key in ["annotations", "markers", "rectangles", "fill"] {
        generic_series(&all, key, &kw.get(key, none()));
    }
    s.set("_series", all);
    for name in ["xlim", "ylim", "size"] {
        s.set(name, none());
        let t = kw.get(name, none());
        if !t.truthy() {
            continue;
        }
        let all = |fact: &str| {
            let has = |x: &V| match &x.0 {
                Obj::Expr(_) => x.attr(fact).truthy(),
                _ => true,
            };
            t.items().iter().all(has)
        };
        for (fact, word) in [("is_real", "real"), ("is_finite", "finite")] {
            if !all(fact) {
                value_error(&format!(
                    "All numbers from {name}={} must be {word}",
                    t.str()
                ));
            }
        }
        let end = |i: i64| super::series::to_float(&t.at(i));
        s.set(name, tup(args![end(0), end(1)]));
    }
}

/// `_create_generic_data_series(key=value)`, put at the end of `series`.
fn generic_series(series: &V, key: &str, value: &V) {
    let dictionaries = match &value.0 {
        Obj::None => return,
        Obj::Dict(_) => vec![value.clone()],
        _ => value.items(),
    };
    for d in dictionaries {
        let mut all = args![key];
        if d.has("args") {
            all.extend(d.pop("args").items().into_iter().map(|x| x.0));
        }
        let kw = d.pairs().into_iter().map(|(k, x)| (k.str(), x.0));
        let class = dispatch::object("sympy.plotting.series.GenericDataSeries", true);
        series.push(dispatch::call(&class, all, kw.collect()));
    }
}

/// The setters of `markers`, `annotations`, `rectangles` and `fill`.
fn set_generic(s: &V, name: &str, value: &V) -> Option<()> {
    if !matches!(name, "markers" | "annotations" | "rectangles" | "fill") {
        return None;
    }
    crate::ctx::warn_deprecated();
    generic_series(&s.attr("_series"), name, value);
    s.set(&format!("_{name}"), value);
    Some(())
}

fn property(owner: &str, name: &str, s: &V) -> Option<Obj> {
    (owner == PLOT).then_some(())?;
    Some(match name {
        "_backend" => s.0.clone(),
        "backend" => match &s.0 {
            Obj::Inst(i) if i.path() == TEXT || i.path() == PLOT => {
                dispatch::object(i.path(), true)
            }
            _ => not_ported("the backend of a plot of Python code's class"),
        },
        "markers" | "annotations" | "rectangles" | "fill" => {
            crate::ctx::warn_deprecated();
            s.attr(&format!("_{name}")).0
        }
        _ => return None,
    })
}

fn method(owner: &str, name: &str, s: &V, args: &mut Args) -> Option<Obj> {
    let index = |args: &mut Args| args.pos.first().cloned();
    let series = || s.attr("_series");
    match (owner, name) {
        (PLOT | TEXT, "__init__") => init(s, args),
        (MATPLOTLIB, "__init__") => {
            init(s, args);
            no_matplotlib("pyplot");
        }
        (PLOT, "__str__") => {
            let line = |(i, x): (usize, V)| format!("[{i}]: {}", x.str());
            let lines: Vec<String> = series().items().into_iter().enumerate().map(line).collect();
            return Some(Obj::str(&format!(
                "Plot object containing:\n{}",
                lines.join("\n")
            )));
        }
        (PLOT, "__getitem__") => return Some(series().at(index(args)?).0),
        (PLOT, "__setitem__") => {
            // `self._series[index] = args`: a tuple of the one series
            let [i, x] = &args.pos[..] else { return None };
            if v(x).is_a(BASE_SERIES) {
                series().put(i, tup(args![x]));
            }
        }
        (PLOT, "append") => {
            let [x] = args.bind(["arg"], 1);
            let x = V(x?);
            if !x.is_a(BASE_SERIES) {
                raise(
                    ErrorKind::TypeError,
                    "Must specify element of plot to append.",
                );
            }
            series().push(x);
        }
        (PLOT, "extend") => {
            let [x] = args.bind(["arg"], 1);
            let x = V(x?);
            let more = match &x.0 {
                Obj::List(_) | Obj::Tuple(_) => x.items(),
                _ if x.is_a(PLOT) => x.attr("_series").items(),
                _ if is_tuple(&x) => x.items(),
                _ => raise(
                    ErrorKind::TypeError,
                    "Expecting Plot or sequence of BaseSeries",
                ),
            };
            let series = series();
            more.iter().for_each(|x| series.push(x));
        }
        (PLOT, "show" | "save" | "close") => raise(ErrorKind::NotImplementedError, ""),
        (TEXT, "show") => {
            let series = series().items();
            let [x] = &series[..] else {
                value_error("The TextBackend supports only one graph per Plot.");
            };
            if !x.is_a(LINE) {
                value_error("The TextBackend supports only expressions over a 1D range");
            }
            let ends = args![x.attr("expr"), x.attr("start"), x.attr("end")];
            call("sympy.plotting.textplot.textplot", ends, vec![]);
        }
        (TEXT, "close") => {}
        _ => return None,
    }
    Some(Obj::None)
}

fn grid_method(name: &str, s: &V, args: &mut Args) -> Option<Obj> {
    match name {
        "__init__" => {
            let mut show_and_size = ["show", "size"].map(|k| args.take(k));
            args.no_more_keywords();
            if args.pos.len() < 2 {
                raise(
                    ErrorKind::TypeError,
                    "PlotGrid.__init__() missing required positional arguments",
                );
            }
            let plots = args.pos.split_off(2);
            s.set("matplotlib", none());
            s.set("nrows", args.pos[0].clone());
            s.set("ncolumns", args.pos[1].clone());
            let series: Vec<V> = plots.iter().map(|p| v(p).attr("_series")).collect();
            s.set("_series", series);
            s.set("_fig", none());
            s.set("args", tup(plots));
            s.set("size", show_and_size[1].take().unwrap_or(Obj::None));
        }
        "__str__" => {
            let line = |(i, x): (usize, V)| format!("Plot[{i}]:{}", x.str());
            let plots = s.attr("args").items().into_iter().enumerate();
            let lines: Vec<String> = plots.map(line).collect();
            return Some(Obj::str(&format!(
                "PlotGrid object containing:\n{}",
                lines.join("\n")
            )));
        }
        "close" => no_matplotlib("pyplot"),
        "show" | "save" | "_create_figure" => no_matplotlib("gridspec"),
        _ => return None,
    }
    Some(Obj::None)
}

// ---------------------------------------------------------------------------
// the functions

fn function(name: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "plot" => plot(args).0,
        "plot_parametric" => {
            let class = "sympy.plotting.series.Parametric2DLineSeries";
            curves(args, class, (2, 1), &[]).0
        }
        "plot3d_parametric_line" => {
            let class = "sympy.plotting.series.Parametric3DLineSeries";
            curves(args, class, (3, 1), &["x", "y", "z"]).0
        }
        "plot3d_parametric_surface" => {
            let class = "sympy.plotting.series.ParametricSurfaceSeries";
            curves(args, class, (3, 2), &["x", "y", "z"]).0
        }
        "plot3d" => surfaces(args, SURFACE).0,
        "plot_contour" => surfaces(args, CONTOUR).0,
        "plot_factory" => {
            let series = std::mem::take(&mut args.pos);
            factory(series, &Kwargs::of(args)).0
        }
        "_process_summations" => {
            let mut rest = std::mem::take(&mut args.pos).into_iter();
            let bound = V(rest.next()?);
            let mut rest: Vec<V> = rest.map(V).collect();
            rest[0] = process_summations(&bound, &rest[0]);
            v(rest).0
        }
        "check_arguments" => {
            let [a, expr_len, symbols] = args.bind(["args", "expr_len", "nb_of_free_symbols"], 3);
            let count = |n: Option<Obj>| match n {
                Some(Obj::Int(n)) => n.as_usize(),
                _ => None,
            };
            old_check_arguments(&V(a?), count(expr_len)?, count(symbols)?)
        }
        _ => return None,
    })
}

/// The arguments of a plot function: `show`, the other keywords and the
/// expressions with their ranges.
fn read(args: &mut Args, (exprs, ranges): (usize, usize)) -> (bool, Kwargs, Vec<V>) {
    let show = args.take("show").is_none_or(|s| V(s).truthy());
    let pos = plot_sympify(&tup(std::mem::take(&mut args.pos)));
    let kw = Kwargs::of(args);
    let found = check_arguments(&pos, exprs, ranges, &kw.get("params", none()));
    (show, kw, V(found).items())
}

/// The end of a plot function: the series get their labels, and the plot is
/// made and shown.
fn finish(class: &str, plots: &[V], show: bool, kw: Kwargs) -> V {
    let label = kw.pop("label", v(Vec::<Obj>::new()));
    let rendering_kw = kw.pop("rendering_kw", none());
    let series: Vec<V> = plots.iter().map(|p| one_series(class, p, &kw)).collect();
    set_labels(&series, &label, &rendering_kw);
    let plot = factory(series.into_iter().map(|s| s.0).collect(), &kw);
    if show {
        plot.m("show", vec![]);
    }
    plot
}

/// One turn of `_build_line_series` or `_create_series`.
fn one_series(class: &str, plot: &V, kw: &Kwargs) -> V {
    let mut parts = plot.items();
    let rendering_kw = parts.pop().expect("four parts or more");
    let kw = kw.copy();
    if !rendering_kw.is_none() {
        kw.put("rendering_kw", rendering_kw);
    }
    if class == LINE && !callable(&parts[0]) {
        let bound = kw.get("sum_bound", 1000);
        parts[0] = process_summations(&bound, &parts[0]);
    }
    let parts = parts.into_iter().map(|x| x.0).collect();
    V(dispatch::call(
        &dispatch::object(class, true),
        parts,
        kw.list(),
    ))
}

/// The expression of `_process_summations(sum_bound, expr, ...)`: an infinite
/// bound of a sum becomes `sum_bound`.
fn process_summations(bound: &V, expr: &V) -> V {
    const SUM: &str = "sympy.concrete.summations.Sum";
    let finite = |t: &V| !t.attr("is_number").truthy() || t.attr("is_finite").truthy();
    let new_bound = |t: &V| match (finite(t), f("sign", args![t]).cmp(">=", 0)) {
        (true, _) => t.clone(),
        (false, true) => bound.clone(),
        (false, false) => bound.neg(),
    };
    let mut expr = expr.clone();
    if !matches!(expr.0, Obj::Expr(_)) {
        return expr;
    }
    let sums = expr.m("find", args![dispatch::object(SUM, true)]).items();
    for t in sums {
        let parts = t.attr("args").items();
        let infinite =
            |a: &V| !a.at(1).attr("is_finite").truthy() || !a.at(2).attr("is_finite").truthy();
        if !parts[1..].iter().any(infinite) {
            continue;
        }
        let mut sum = args![parts[0]];
        for a in &parts[1..] {
            let ends = [a.at(1), a.at(2)].map(|t| if finite(&t) { t } else { new_bound(&t) });
            sum.push(tup(args![a.at(0), ends[0], ends[1]]).0);
        }
        expr = expr.m("subs", args![t, call(SUM, sum, vec![])]);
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
        if series.len() != labels.len() {
            value_error(&format!(
                "The number of labels must be equal to the number of expressions being plotted.\n\
                 Received {} expressions and {} labels",
                series.len(),
                labels.len()
            ));
        }
        for (s, l) in series.iter().zip(&labels) {
            s.set("label", l);
        }
    }
    if rendering_kw.truthy() {
        let mut all = match &rendering_kw.0 {
            Obj::Dict(_) => vec![rendering_kw.clone()],
            _ => rendering_kw.items(),
        };
        if all.len() == 1 {
            all = vec![all[0].clone(); series.len()];
        } else if all.len() != series.len() {
            value_error(&format!(
                "The number of rendering dictionaries must be equal to the number of expressions \
                 being plotted.\nReceived {} expressions and {} labels",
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
fn factory(series: Vec<Obj>, kw: &Kwargs) -> V {
    let kw = kw.copy();
    let backend = kw.pop("backend", v("default"));
    let class = match &backend.0 {
        Obj::Str(name) => match &**name {
            "default" | "text" => dispatch::object(TEXT, true),
            "matplotlib" => dispatch::object(MATPLOTLIB, true),
            _ => raise(ErrorKind::KeyError, backend.repr()),
        },
        class
            if call(
                "builtins.issubclass",
                args![class, dispatch::object(PLOT, true)],
                vec![],
            )
            .truthy() =>
        {
            class.clone()
        }
        _ => raise(
            ErrorKind::TypeError,
            "backend must be either a string or a subclass of ``Plot``.",
        ),
    };
    V(dispatch::call(&class, series, kw.list()))
}

/// `plot(*args, show=True, **kwargs)`.
fn plot(args: &mut Args) -> V {
    let (show, kw, plots) = read(args, (1, 1));
    let params = kw.get("params", none());
    let free = plots.iter().map(|p| symbol(&p.at(1).at(0)));
    let mut free = free.filter(|x| !params.truthy() || !params.has(x));
    let x = free.next().unwrap_or_else(|| sym("x"));
    kw.set_default("xlabel", &x);
    kw.set_default("ylabel", of_x_y(&[x]));
    finish(LINE, &plots, show, kw)
}

/// `Function('f')(*symbols)`.
fn of_x_y(symbols: &[V]) -> V {
    let f = f("Function", args!["f"]);
    let symbols = symbols.iter().map(|x| x.0.clone()).collect();
    V(dispatch::call(&f.0, symbols, vec![]))
}

/// The variable of a range, which may be text.
fn symbol(x: &V) -> V {
    match &x.0 {
        Obj::Str(_) => f("Symbol", args![x]),
        _ => x.clone(),
    }
}

/// The plots of curves and surfaces given by parameters.
fn curves(args: &mut Args, class: &str, sizes: (usize, usize), labels: &[&str]) -> V {
    let (show, kw, plots) = read(args, sizes);
    for (key, label) in ["xlabel", "ylabel", "zlabel"].iter().zip(labels) {
        kw.set_default(key, *label);
    }
    finish(class, &plots, show, kw)
}

/// `_plot3d_plot_contour_helper(Series, *args, **kwargs)`.
fn surfaces(args: &mut Args, class: &str) -> V {
    let (show, kw, plots) = read(args, (1, 2));
    // (the series get it too)
    kw.set_default("show", show);
    let variable = |i: i64, name: &str| match plots.first() {
        Some(p) => symbol(&p.at(i).at(0)),
        None => sym(name),
    };
    let (x, y) = (variable(1, "x"), variable(2, "y"));
    kw.set_default("xlabel", &x);
    kw.set_default("ylabel", &y);
    kw.set_default("zlabel", of_x_y(&[x, y]));
    if kw.get("is_polar", false).truthy() {
        for key in ["xlabel", "ylabel"] {
            // (a Symbol is callable)
            let label = kw.get(key, none());
            if callable(&label) || label.is_a("sympy.core.symbol.Symbol") {
                kw.put(key, "");
            }
        }
    }
    finish(class, &plots, show, kw)
}

/// `plot_implicit(expr, x_var=None, y_var=None, ...)`.
fn plot_implicit(args: &mut Args) -> V {
    let names = [
        "expr",
        "x_var",
        "y_var",
        "adaptive",
        "depth",
        "n",
        "line_color",
        "show",
    ];
    let mut given: Vec<Option<Obj>> = names.iter().map(|n| args.take(n)).collect();
    for (i, x) in std::mem::take(&mut args.pos).into_iter().enumerate() {
        match given.get_mut(i) {
            Some(slot @ None) => *slot = Some(x),
            _ => raise(
                ErrorKind::TypeError,
                "plot_implicit() got too many arguments",
            ),
        }
    }
    let mut given = given.into_iter().map(|x| x.map(V));
    let mut next = |default: V| given.next().flatten().unwrap_or(default);
    let expr = next(none());
    let variables = [next(none()), next(none())];
    let [adaptive, depth] = [next(v(true)), next(v(0))];
    let [n, line_color, show] = [next(v(300)), next(v("blue")), next(v(true))];

    let mut xyvar: Vec<V> = variables.into_iter().filter(|x| !x.is_none()).collect();
    let symbols = |x: &V| x.attr("free_symbols").members();
    let free = symbols(&expr);
    let flat = call(
        "sympy.utilities.iterables.flatten",
        args![xyvar.clone()],
        vec![],
    );
    let flat = f("Tuple", flat.items().into_iter().map(|x| x.0).collect());
    let ranged = symbols(&flat);
    let (declared, undeclared): (Vec<V>, Vec<V>) =
        free.iter().cloned().partition(|x| ranged.contains(x));
    if declared.len() > 2 {
        raise(
            ErrorKind::NotImplementedError,
            "Implicit plotting is not implemented for more than 2 variables",
        );
    }
    let range = |s: &V| {
        if s.is_a("sympy.core.symbol.Symbol") {
            return f("Tuple", args![s, -5, 5]);
        }
        if s.len() == 3 {
            return f("Tuple", s.items().into_iter().map(|x| x.0).collect());
        }
        value_error(&format!(
            "symbol or `(symbol, min, max)` expected but got {}",
            s.str()
        ))
    };
    if xyvar.is_empty() {
        let free = Obj::list(free.into_iter().map(|x| x.0).collect());
        xyvar = call("sympy.polys.polyutils._sort_gens", vec![free], vec![]).items();
    }
    if xyvar.is_empty() {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    let x = range(&xyvar[0]);
    if xyvar.len() != 2 {
        let first = x.at(0);
        if undeclared.contains(&first) || undeclared.is_empty() {
            let name = format!("f({})", first.attr("name").str());
            xyvar.push(f("Dummy", args![name]));
        } else {
            if undeclared.len() > 1 {
                not_ported("plot_implicit: a symbol by Python's set order");
            }
            xyvar.push(undeclared[0].clone());
        }
    }
    let y = range(&xyvar[1]);
    let kw = Kwargs::of(args);
    kw.discretization_points("sympy.plotting.series.ImplicitSeries");
    let series = call(
        "sympy.plotting.series.ImplicitSeries",
        args![expr, x, y],
        vec![
            ("adaptive", adaptive.0),
            ("depth", depth.0),
            ("n", n.0),
            ("line_color", line_color.0),
        ],
    );
    let end = |r: &V, i: i64| super::series::to_float(&r.at(i));
    kw.put("xlim", tup(args![end(&x, 1), end(&x, 2)]));
    kw.put("ylim", tup(args![end(&y, 1), end(&y, 2)]));
    kw.set_default("xlabel", x.at(0));
    kw.set_default("ylabel", y.at(0));
    let plot = factory(vec![series.0], &kw);
    if show.truthy() {
        plot.m("show", vec![]);
    }
    plot
}

/// `check_arguments(args, expr_len, nb_of_free_symbols)`, which the plot
/// functions used before.
fn old_check_arguments(all: &V, expr_len: usize, symbols: usize) -> Obj {
    let is_expr = |x: &V| x.is_a("sympy.core.expr.Expr");
    let mut items = all.items();
    let Some(first) = items.first().cloned() else {
        return Obj::list(vec![]);
    };
    let tuple = |parts: &[V]| f("Tuple", parts.iter().map(|x| x.0.clone()).collect());
    let free = |exprs: &[V]| {
        let mut out: Vec<V> = vec![];
        for x in exprs.iter().flat_map(|e| e.attr("free_symbols").members()) {
            if !out.contains(&x) {
                out.push(x);
            }
        }
        if out.len() > 1 {
            not_ported("check_arguments: Python's set order");
        }
        out
    };
    let default_ranges = |free: &[V], more: usize| -> Vec<V> {
        let dummies = (0..more).map(|_| f("Dummy", vec![]));
        let symbols = free.iter().cloned().chain(dummies);
        symbols.map(|x| f("Tuple", args![x, -10, 10])).collect()
    };
    let plus = |a: &[V], b: &[V]| tuple(&[a, b].concat()).0;
    let len = items.len();
    if expr_len > 1 && is_expr(&first) {
        if len < expr_len {
            value_error("len(args) should not be less than expr_len");
        }
        let i = items.iter().position(is_tuple).unwrap_or(len);
        let exprs = items[..i].to_vec();
        let free = free(&exprs);
        if len == expr_len + symbols {
            return Obj::list(vec![plus(&exprs, &items[expr_len..])]);
        }
        let ranges = default_ranges(&free, free.len().saturating_sub(symbols));
        return Obj::list(vec![plus(&exprs, &ranges)]);
    }
    if is_expr(&first) || (is_tuple(&first) && first.len() == expr_len && expr_len != 3) {
        let mut i = len + 1;
        for (k, x) in items.iter_mut().enumerate() {
            if is_tuple(x) && x.len() != expr_len {
                i = k;
                break;
            }
            if !is_tuple(x) {
                *x = tuple(&[x.clone()]);
            }
        }
        let exprs: Vec<Vec<V>> = items[..i.min(len)].iter().map(V::items).collect();
        let free = free(&exprs.concat());
        if free.len() > symbols {
            value_error(&format!(
                "The number of free_symbols in the expression is greater than {symbols}"
            ));
        }
        let ranges = if len == i + symbols && items.get(i).is_some_and(is_tuple) {
            items[i..].to_vec()
        } else {
            default_ranges(&free, symbols - free.len())
        };
        return Obj::list(exprs.iter().map(|e| plus(e, &ranges)).collect());
    }
    if is_tuple(&first) && first.len() == expr_len + symbols {
        for arg in &items {
            for i in 0..expr_len {
                let x = arg.at(i as i64);
                if !is_expr(&x) {
                    value_error(&format!("Expected an expression, given {}", x.str()));
                }
            }
            for i in 0..symbols {
                let r = arg.at((i + expr_len) as i64);
                if r.len() != 3 {
                    value_error(&format!(
                        "The ranges should be a tuple of length 3, got {}",
                        r.str()
                    ));
                }
            }
        }
        return all.0.clone();
    }
    Obj::None
}
