//! `sympy.plotting.plot`, `plot_implicit` and `plotgrid`: the functions that
//! make a plot, and the plot itself. A plot shows itself as text, as SymPy's
//! does where matplotlib is not installed.

use std::rc::Rc;

use super::series::{callable, to_float};
use super::textplot;
use crate::compare::sorted_default;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::instance::Inst;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, class, f, tup, v};

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.",
    method: |owner, name, obj, args| {
        let s = V(Obj::Inst(obj.clone()));
        match owner {
            "sympy.plotting.plotgrid.PlotGrid" => grid_method(name, &s, args),
            _ => method(owner, name, &s, args),
        }
    },
    property,
    function: |path, args| function(path.strip_prefix("sympy.plotting.")?, args),
    ..ObjectArea::NONE
};

const TEXT: &str = "sympy.plotting.backends.textbackend.text.TextBackend";
const PLOT: &str = "sympy.plotting.backends.base_backend.Plot";
const SERIES: &str = "sympy.plotting.series.BaseSeries";
const LINE: &str = "sympy.plotting.series.LineOver1DRangeSeries";
const EXPR: &str = "sympy.core.expr.Expr";
const TUPLE: &str = "sympy.core.containers.Tuple";

/// `**kwargs`, in order.
type Keywords = Vec<(String, Obj)>;

fn function(name: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "plot.plot" => plot(args),
        "plot.plot_parametric" => curves(args, "Parametric2DLineSeries", 2, 1),
        "plot.plot3d_parametric_line" => {
            axes(args, ["x", "y", "z"].map(Obj::str));
            curves(args, "Parametric3DLineSeries", 3, 1)
        }
        "plot.plot3d_parametric_surface" => {
            axes(args, ["x", "y", "z"].map(Obj::str));
            curves(args, "ParametricSurfaceSeries", 3, 2)
        }
        "plot.plot3d" => surface(args, "SurfaceOver2DRangeSeries"),
        "plot.plot_contour" => surface(args, "ContourSeries"),
        "plot.plot_factory" => {
            let (pos, kw) = (std::mem::take(&mut args.pos), std::mem::take(&mut args.kw));
            plot_factory(pos, kw)
        }
        "plot.check_arguments" => {
            let [a, n, m] = args.bind(["args", "expr_len", "nb_of_free_symbols"], 3);
            let count = |n: Option<Obj>| match n {
                Some(Obj::Int(n)) if n.as_usize().is_some() => n.as_usize().expect("just tested"),
                _ => not_ported("check_arguments with this number"),
            };
            check_arguments(&V(a?), count(n), count(m))
        }
        "plot_implicit.plot_implicit" => plot_implicit(args),
        "pygletplot.PygletPlot" => raise(
            ErrorKind::ImportError,
            "pyglet is required for plotting.\n visit https://pyglet.org/",
        ),
        _ => return None,
    })
}

fn is_tuple(x: &V) -> bool {
    match &x.0 {
        Obj::Inst(i) => i.is(TUPLE),
        _ => x.is_a(TUPLE),
    }
}

/// `kwargs.setdefault(name, value)`
fn default(args: &mut Args, name: &str, value: impl FnOnce() -> Obj) {
    if !args.kw.iter().any(|(k, _)| k == name) {
        args.kw.push((name.to_string(), value()));
    }
}

fn axes(args: &mut Args, labels: [Obj; 3]) {
    for (name, label) in ["xlabel", "ylabel", "zlabel"].into_iter().zip(labels) {
        default(args, name, || label);
    }
}

/// `_check_arguments(_plot_sympify(args), nexpr, npar, **kwargs)`: rows of
/// the expressions, the ranges, a label and the rendering keywords.
fn plotted(args: &mut Args, nexpr: usize, npar: usize) -> Vec<Vec<V>> {
    let all = Obj::tuple(std::mem::take(&mut args.pos));
    let all = call("sympy.plotting.utils._plot_sympify", vec![all], vec![]);
    let params = args.kw.iter().find(|(k, _)| k == "params");
    let params = params.map_or(Obj::None, |(_, x)| x.clone());
    let rows = call(
        "sympy.plotting.utils._check_arguments",
        args![all, nexpr as i64, npar as i64],
        vec![("params", params)],
    );
    rows.items().iter().map(V::items).collect()
}

/// `show`, which is true if it is not given.
fn shown(args: &mut Args) -> bool {
    args.take("show").is_none_or(|x| x.truthy())
}

/// `_create_series(series_type, plot_expr, **kwargs)`
fn series(kind: &str, row: &[V], kw: &Keywords) -> V {
    let (rendering_kw, row) = row.split_last().expect("four items");
    let mut kw = kw.clone();
    if !rendering_kw.is_none() {
        kw.retain(|(k, _)| k != "rendering_kw");
        kw.push(("rendering_kw".to_string(), rendering_kw.0.clone()));
    }
    let class = dispatch::object(&format!("sympy.plotting.series.{kind}"), true);
    V(dispatch::call(
        &class,
        row.iter().map(|x| x.0.clone()).collect(),
        kw,
    ))
}

/// `_set_labels(series, labels, rendering_kw)`
fn set_labels(series: &[V], labels: &V, rendering_kw: &V) {
    let one_each = |given: &V, what: &str| {
        let mut given = match given.0 {
            Obj::List(_) | Obj::Tuple(_) => given.items(),
            _ => vec![given.clone()],
        };
        if given.len() == 1 && series.len() > 1 {
            given = vec![given.remove(0); series.len()];
        }
        if !given.is_empty() && given.len() != series.len() {
            raise(
                ErrorKind::ValueError,
                format!(
                    "The number of {what} must be equal to the number of expressions being \
                     plotted.\nReceived {} expressions and {} labels",
                    series.len(),
                    given.len()
                ),
            );
        }
        given
    };
    for (s, label) in series.iter().zip(one_each(labels, "labels")) {
        s.set("label", label);
    }
    if rendering_kw.truthy() {
        let all = one_each(rendering_kw, "rendering dictionaries");
        for (s, r) in series.iter().zip(all) {
            s.set("rendering_kw", r);
        }
    }
}

/// The end of every plot function: the series with their labels, in a plot.
fn finish(args: &mut Args, show: bool, make: impl FnOnce(&Keywords) -> Vec<V>) -> Obj {
    let labels = args.take("label").map_or_else(|| v(Vec::<V>::new()), V);
    let rendering_kw = V(args.take("rendering_kw").unwrap_or(Obj::None));
    let kw = std::mem::take(&mut args.kw);
    let series = make(&kw);
    set_labels(&series, &labels, &rendering_kw);
    let plots = plot_factory(series.into_iter().map(|s| s.0).collect(), kw);
    if show {
        v(&plots).m("show", vec![]);
    }
    plots
}

/// `plot_factory(*args, **kwargs)`
fn plot_factory(series: Vec<Obj>, mut kw: Keywords) -> Obj {
    let at = kw.iter().position(|(k, _)| k == "backend");
    let backend = at.map_or(Obj::str("default"), |i| kw.remove(i).1);
    match &backend {
        Obj::Str(s) if matches!(&**s, "default" | "text") => {
            dispatch::call(&dispatch::object(TEXT, true), series, kw)
        }
        Obj::Str(s) if &**s != "matplotlib" => raise(ErrorKind::KeyError, format!("'{s}'")),
        Obj::Entry(e) if e.target == TEXT || e.target == PLOT => {
            dispatch::call(&backend, series, kw)
        }
        _ => not_ported("plots with matplotlib"),
    }
}

/// `_plot_sympify` leaves a `str` as it is, so the variable of a range can be
/// one.
fn variable(x: &V) -> V {
    match &x.0 {
        Obj::Str(_) => f("Symbol", args![x]),
        _ => x.clone(),
    }
}

/// `Function('f')(*variables)`
fn applied(variables: Vec<Obj>) -> Obj {
    let f = f("Function", args!["f"]);
    dispatch::call(&f.0, variables, vec![])
}

/// `plot(*args, show=True, **kwargs)`
fn plot(args: &mut Args) -> Obj {
    let show = shown(args);
    let rows = plotted(args, 1, 1);
    let params = args.kw.iter().find(|(k, _)| k == "params");
    let params: Vec<V> = match params {
        Some((_, x)) if x.truthy() => v(x).items(),
        _ => vec![],
    };
    // (any of them in SymPy)
    let mut free = rows.iter().map(|r| variable(&r[1].at(0)));
    let x = free.find(|x| !params.contains(x));
    let x = x.unwrap_or_else(|| f("Symbol", args!["x"])).0;
    default(args, "xlabel", || x.clone());
    default(args, "ylabel", || applied(vec![x.clone()]));
    finish(args, show, |kw| {
        let bound = kw.iter().find(|(k, _)| k == "sum_bound");
        let bound = bound.map_or(v(1000), |(_, x)| call("builtins.int", args![x], vec![]));
        let line = |mut row: Vec<V>| {
            if !callable(&row[0]) {
                row[0] = bounded(&bound, &row[0]);
            }
            series("LineOver1DRangeSeries", &row, kw)
        };
        rows.into_iter().map(line).collect()
    })
}

/// `_process_summations(sum_bound, expr)`: sums up to infinity end at
/// `sum_bound`.
fn bounded(bound: &V, expr: &V) -> V {
    let new_bound = |t: V| {
        if !t.attr("is_number").truthy() || t.attr("is_finite").truthy() {
            t
        } else if f("sign", args![t]).cmp(">=", 0) {
            bound.clone()
        } else {
            bound.neg()
        }
    };
    let sums = expr.m("find", args![class("sympy.concrete.summations.Sum")]);
    let mut expr = expr.clone();
    for t in sums.members() {
        let mut parts = t.attr("args").items();
        let finite =
            |a: &V| a.at(1).attr("is_finite").truthy() && a.at(2).attr("is_finite").truthy();
        if parts[1..].iter().all(finite) {
            continue;
        }
        for a in &mut parts[1..] {
            *a = tup(args![a.at(0), new_bound(a.at(1)), new_bound(a.at(2))]);
        }
        let s = f("Sum", parts.into_iter().map(|x| x.0).collect());
        expr = expr.m("subs", args![t, s]);
    }
    expr
}

/// `plot_parametric`, `plot3d_parametric_line` and `plot3d_parametric_surface`
fn curves(args: &mut Args, kind: &str, nexpr: usize, npar: usize) -> Obj {
    let show = shown(args);
    let rows = plotted(args, nexpr, npar);
    finish(args, show, |kw| {
        rows.iter().map(|row| series(kind, row, kw)).collect()
    })
}

/// `_plot3d_plot_contour_helper(Series, *args, **kwargs)`
fn surface(args: &mut Args, kind: &str) -> Obj {
    let show = args.take("show").unwrap_or(Obj::Bool(true));
    args.kw.push(("show".to_string(), show.clone()));
    let rows = plotted(args, 1, 2);
    let name = |i: usize, name: &str| {
        let first = rows.first().map(|r| variable(&r[i].at(0)));
        first.unwrap_or_else(|| f("Symbol", args![name])).0
    };
    let (x, y) = (name(1, "x"), name(2, "y"));
    axes(args, [x.clone(), y.clone(), applied(vec![x, y])]);
    if args.kw.iter().any(|(k, x)| k == "is_polar" && x.truthy()) {
        for (k, label) in &mut args.kw {
            // (a Symbol is callable)
            if matches!(&**k, "xlabel" | "ylabel") && callable(&v(&*label)) {
                *label = Obj::str("");
            }
        }
    }
    finish(args, show.truthy(), |kw| {
        rows.iter().map(|row| series(kind, row, kw)).collect()
    })
}

/// `plot_implicit(expr, x_var, y_var, adaptive, depth, n, line_color, show,
/// **kwargs)`
fn plot_implicit(args: &mut Args) -> Obj {
    const NAMES: [&str; 8] = [
        "expr",
        "x_var",
        "y_var",
        "adaptive",
        "depth",
        "n",
        "line_color",
        "show",
    ];
    let mut kw = std::mem::take(&mut args.kw);
    args.kw = kw.extract_if(.., |(k, _)| NAMES.contains(&&**k)).collect();
    let [expr, x_var, y_var, adaptive, depth, n, line_color, show] = args.bind(NAMES, 1);
    let expr = V(expr.expect("required"));
    let given = |x: Option<Obj>| x.filter(|x| !matches!(x, Obj::None)).map(V);
    let mut variables: Vec<V> = [given(x_var), given(y_var)].into_iter().flatten().collect();

    let free = expr.attr("free_symbols").members();
    let flat = call(
        "sympy.utilities.iterables.flatten",
        args![v(variables.clone())],
        vec![],
    );
    let flat = f("Tuple", flat.items().into_iter().map(|x| x.0).collect());
    let ranges = flat.attr("free_symbols").members();
    let undeclared: Vec<&V> = free.iter().filter(|x| !ranges.contains(x)).collect();
    if free.len() - undeclared.len() > 2 {
        raise(
            ErrorKind::NotImplementedError,
            "Implicit plotting is not implemented for more than 2 variables",
        );
    }
    let range = |s: &V| {
        if s.is_a("sympy.core.symbol.Symbol") {
            f("Tuple", args![s, -5, 5])
        } else if s.len() == 3 {
            f("Tuple", s.items().into_iter().map(|x| x.0).collect())
        } else {
            raise(
                ErrorKind::ValueError,
                format!(
                    "symbol or `(symbol, min, max)` expected but got {}",
                    s.str()
                ),
            )
        }
    };
    if variables.is_empty() {
        let sorted = call(
            "sympy.polys.polyutils._sort_gens",
            args![v(free.clone())],
            vec![],
        );
        variables = sorted.items();
    }
    let x_range = match variables.first() {
        Some(x) => range(x),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    };
    let x = x_range.at(0);
    if variables.len() != 2 {
        let other = match undeclared.first() {
            Some(y) if !undeclared.contains(&&x) => (*y).clone(),
            _ => f("Dummy", args![format!("f({})", x.attr("name").str())]),
        };
        variables.push(other);
    }
    let y_range = range(&variables[1]);

    let keywords = vec![
        ("adaptive", adaptive.unwrap_or(Obj::Bool(true))),
        ("depth", depth.unwrap_or(v(0).0)),
        ("n", n.unwrap_or(v(300).0)),
        ("line_color", line_color.unwrap_or(Obj::str("blue"))),
    ];
    let s = call(
        "sympy.plotting.series.ImplicitSeries",
        args![expr, x_range, y_range],
        keywords,
    );
    let limits = |r: &V| tup(args![to_float(&r.at(1)), to_float(&r.at(2))]).0;
    kw.retain(|(k, _)| k != "xlim" && k != "ylim");
    kw.push(("xlim".to_string(), limits(&x_range)));
    kw.push(("ylim".to_string(), limits(&y_range)));
    for (name, r) in [("xlabel", &x_range), ("ylabel", &y_range)] {
        if !kw.iter().any(|(k, _)| k == name) {
            kw.push((name.to_string(), r.at(0).0));
        }
    }
    let p = plot_factory(vec![s.0], kw);
    if show.is_none_or(|x| x.truthy()) {
        v(&p).m("show", vec![]);
    }
    p
}

/// `check_arguments(args, expr_len, nb_of_free_symbols)`, which the plot
/// functions used before `_check_arguments`.
fn check_arguments(all: &V, expr_len: usize, nb_of_free_symbols: usize) -> Obj {
    let mut args = all.items();
    let Some(first) = args.first().cloned() else {
        return Obj::list(vec![]);
    };
    let is_expr = |x: &V| x.is_a(EXPR);
    let tuple = |items: &[V]| f("Tuple", items.iter().map(|x| x.0.clone()).collect());
    // (a set in SymPy, so the order of several is any)
    let free_symbols = |exprs: &[V]| -> Vec<V> {
        let mut out: Vec<Expr> = vec![];
        for s in exprs.iter().flat_map(|e| e.attr("free_symbols").members()) {
            let s = s.expr();
            if !out.contains(&s) {
                out.push(s);
            }
        }
        sorted_default(&mut out);
        out.iter().map(v).collect()
    };
    let default_range = |s: &V| f("Tuple", args![s, -10, 10]);
    let ranges = |free: &[V]| {
        let mut out: Vec<V> = free.iter().map(default_range).collect();
        for _ in free.len()..nb_of_free_symbols {
            out.push(default_range(&f("Dummy", vec![])));
        }
        out
    };
    if expr_len > 1 && is_expr(&first) {
        // multiple expressions, a common range for all of them
        if args.len() < expr_len {
            raise(
                ErrorKind::ValueError,
                "len(args) should not be less than expr_len",
            );
        }
        let i = args.iter().position(is_tuple).unwrap_or(args.len());
        let exprs = tuple(&args[..i]);
        let ranges = if args.len() == expr_len + nb_of_free_symbols {
            args[expr_len..].to_vec()
        } else {
            let free = free_symbols(&exprs.items());
            let mut out: Vec<V> = free.iter().map(default_range).collect();
            for _ in nb_of_free_symbols..free.len() {
                out.push(default_range(&f("Dummy", vec![])));
            }
            out
        };
        return Obj::list(vec![exprs.op("+", tuple(&ranges)).0]);
    }
    if is_expr(&first) || is_tuple(&first) && first.len() == expr_len && expr_len != 3 {
        // [(expr1, expr2), ..., range] or [expr1, ..., range]
        let mut i = args.len();
        for (k, a) in args.iter_mut().enumerate() {
            if !is_tuple(a) {
                *a = f("Tuple", args![&*a]);
            } else if a.len() != expr_len {
                i = k;
                break;
            }
        }
        let exprs = &args[..i];
        let parts: Vec<V> = exprs.iter().flat_map(V::items).collect();
        if !parts.iter().all(is_expr) {
            raise(ErrorKind::AssertionError, "");
        }
        let free = free_symbols(&parts);
        if free.len() > nb_of_free_symbols {
            raise(
                ErrorKind::ValueError,
                format!(
                    "The number of free_symbols in the expression is greater than \
                     {nb_of_free_symbols}"
                ),
            );
        }
        let given = i < args.len() && args.len() == i + nb_of_free_symbols;
        let ranges = tuple(&if given {
            args[i..].to_vec()
        } else {
            ranges(&free)
        });
        let plots = exprs.iter().map(|e| e.op("+", &ranges).0);
        return Obj::list(plots.collect());
    }
    if is_tuple(&first) && first.len() == expr_len + nb_of_free_symbols {
        // [(expr, range), ...]
        for arg in &args {
            let parts = arg.items();
            if let Some(x) = parts[..expr_len].iter().find(|x| !is_expr(x)) {
                raise(
                    ErrorKind::ValueError,
                    format!("Expected an expression, given {}", x.str()),
                );
            }
            if let Some(x) = parts[expr_len..].iter().find(|x| x.len() != 3) {
                raise(
                    ErrorKind::ValueError,
                    format!("The ranges should be a tuple of length 3, got {}", x.str()),
                );
            }
        }
        return all.0.clone();
    }
    Obj::None
}

// ---------------------------------------------------------------------------
// the plot

fn method(owner: &str, name: &str, s: &V, args: &mut Args) -> Option<Obj> {
    let short = owner.rsplit('.').next()?;
    match (short, name) {
        ("TextBackend" | "Plot", "__init__") => init(s, args),
        ("Plot", "__str__") => {
            let line = |(i, s): (usize, &V)| format!("[{i}]: {}", s.str());
            let lines: Vec<String> = s
                .attr("_series")
                .items()
                .iter()
                .enumerate()
                .map(line)
                .collect();
            return Some(Obj::str(&format!(
                "Plot object containing:\n{}",
                lines.join("\n")
            )));
        }
        ("Plot", "__getitem__") => {
            let [index] = args.bind(["index"], 1);
            return Some(s.attr("_series").at(V(index?)).0);
        }
        ("Plot", "append") => {
            let [arg] = args.bind(["arg"], 1);
            let arg = V(arg?);
            if !arg.is_a(SERIES) {
                raise(
                    ErrorKind::TypeError,
                    "Must specify element of plot to append.",
                );
            }
            s.attr("_series").push(arg);
        }
        ("Plot", "extend") => {
            let [arg] = args.bind(["arg"], 1);
            let arg = V(arg?);
            let more = match &arg.0 {
                Obj::Inst(i) if i.is(PLOT) => arg.attr("_series").items(),
                Obj::List(_) | Obj::Tuple(_) => arg.items(),
                _ => raise(
                    ErrorKind::TypeError,
                    "Expecting Plot or sequence of BaseSeries",
                ),
            };
            for x in more {
                s.attr("_series").push(x);
            }
        }
        ("TextBackend", "show") => show(s),
        ("TextBackend", "close") => {}
        ("Plot", "show" | "save" | "close") => raise(ErrorKind::NotImplementedError, ""),
        _ => return None,
    }
    Some(Obj::None)
}

/// `TextBackend.show`
fn show(s: &V) {
    let series = s.attr("_series").items();
    let [line] = &series[..] else {
        raise(
            ErrorKind::ValueError,
            "The TextBackend supports only one graph per Plot.",
        );
    };
    if !line.is_a(LINE) {
        raise(
            ErrorKind::ValueError,
            "The TextBackend supports only expressions over a 1D range",
        );
    }
    let [expr, start, end] = ["expr", "start", "end"].map(|name| line.attr(name));
    textplot::print(&expr, &start, &end, 55, 21);
}

/// `Plot.__init__`
fn init(s: &V, args: &mut Args) {
    let series = std::mem::take(&mut args.pos);
    let mut get = |name: &str, default: Obj| args.take(name).unwrap_or(default);
    for name in ["title", "xlabel", "ylabel", "zlabel"] {
        s.set(name, get(name, Obj::None));
    }
    s.set("aspect_ratio", get("aspect_ratio", Obj::str("auto")));
    s.set("axis_center", get("axis_center", Obj::str("auto")));
    s.set("axis", get("axis", Obj::Bool(true)));
    s.set("xscale", get("xscale", Obj::str("linear")));
    s.set("yscale", get("yscale", Obj::str("linear")));
    s.set("legend", get("legend", Obj::Bool(false)));
    s.set("autoscale", get("autoscale", Obj::Bool(true)));
    s.set("margin", get("margin", v(0).0));
    let generic = ["annotations", "markers", "rectangles", "fill"].map(|name| {
        let x = get(name, Obj::None);
        s.set(&format!("_{name}"), &x);
        (name, x)
    });
    s.set("_series", Obj::list(series));
    for name in ["annotations", "markers", "fill", "rectangles"] {
        let (_, x) = generic
            .iter()
            .find(|(n, _)| *n == name)
            .expect("one of them");
        let dicts = match x {
            Obj::None => vec![],
            Obj::Dict(_) => vec![v(x)],
            _ => v(x).items(),
        };
        for d in dicts {
            // (d.pop, so SymPy's dict loses its args)
            let mut pos = args![name];
            if d.has("args") {
                pos.extend(d.pop("args").items().into_iter().map(|x| x.0));
            }
            let kw = d.pairs().into_iter().map(|(k, x)| (k.str(), x.0)).collect();
            let class = dispatch::object("sympy.plotting.series.GenericDataSeries", true);
            s.attr("_series").push(dispatch::call(&class, pos, kw));
        }
    }
    for name in ["xlim", "ylim", "size"] {
        let t = v(get(name, Obj::None));
        s.set(name, Obj::None);
        if !t.truthy() {
            continue;
        }
        for (property, what) in [("is_real", "real"), ("is_finite", "finite")] {
            // (Python's numbers have neither)
            let holds = |x: &V| !matches!(x.0, Obj::Expr(_)) || x.attr(property).truthy();
            if !t.items().iter().all(holds) {
                raise(
                    ErrorKind::ValueError,
                    format!("All numbers from {name}={} must be {what}", t.str()),
                );
            }
        }
        s.set(name, tup(args![to_float(&t.at(0)), to_float(&t.at(1))]));
    }
    // (any other keyword is taken: **kwargs)
    args.kw.clear();
}

fn property(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let s = V(Obj::Inst(obj.clone()));
    let short = owner.rsplit('.').next()?;
    Some(match (short, name) {
        ("Plot" | "PlotGrid", "_backend") => s.0,
        ("Plot", "backend") => dispatch::object(obj.path(), true),
        ("Plot", "annotations" | "markers" | "rectangles" | "fill") => {
            s.attr(&format!("_{name}")).0
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// several plots

/// The members of `PlotGrid`. Without matplotlib it has only its text.
fn grid_method(name: &str, s: &V, args: &mut Args) -> Option<Obj> {
    match name {
        "__init__" => {
            let mut pos = std::mem::take(&mut args.pos).into_iter();
            s.set("matplotlib", Obj::None);
            for name in ["nrows", "ncolumns"] {
                let Some(x) = pos.next().or_else(|| args.take(name)) else {
                    raise(
                        ErrorKind::TypeError,
                        format!("missing a required argument: '{name}'"),
                    );
                };
                s.set(name, x);
            }
            let plots: Vec<Obj> = pos.collect();
            let series = plots.iter().map(|p| v(p).attr("_series").0).collect();
            s.set("_series", Obj::list(series));
            s.set("_fig", Obj::None);
            s.set("args", Obj::tuple(plots));
            s.set("size", args.take("size").unwrap_or(Obj::None));
            args.kw.clear();
            Some(Obj::None)
        }
        "__str__" => {
            let line = |(i, p): (usize, &V)| format!("Plot[{i}]:{}", p.str());
            let lines: Vec<String> = s
                .attr("args")
                .items()
                .iter()
                .enumerate()
                .map(line)
                .collect();
            let text = format!("PlotGrid object containing:\n{}", lines.join("\n"));
            Some(Obj::str(&text))
        }
        _ => None,
    }
}
