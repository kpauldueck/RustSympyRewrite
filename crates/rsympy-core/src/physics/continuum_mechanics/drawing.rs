//! What the classes of this package draw: `sympy.plotting` plots with
//! markers, rectangles and arrows.

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, dict, f, max, min, or, sorted_by, sum, sym, tup, v};
use crate::plotting::array::NdArray;
use crate::plotting::numeric;
use crate::plotting::plot::{column, plot};
use crate::plotting::series::to_float;

fn value_error(message: &str) -> ! {
    raise(ErrorKind::ValueError, message)
}

/// The plots and drawings of `class`.
pub(super) fn method(class: &str, me: &V, name: &str, args: &mut Args) -> Option<V> {
    if !(name.starts_with("plot_") || name.starts_with("_plot_") || name == "draw") {
        return None;
    }
    if name == "draw" {
        let given = match class {
            "beam.Beam" => args.bind(["pictorial"], 0),
            "truss.Truss" => args.bind(["subs_dict"], 0),
            _ => {
                args.bind([], 0);
                [None]
            }
        };
        let [given] = given;
        return Some(match class {
            "arch.Arch" => draw_arch(me),
            "beam.Beam" => draw_beam(me, v(or(given, true)).truthy()),
            "cable.Cable" => draw_cable(me),
            "truss.Truss" => draw_truss(me, &v(or(given, Obj::None))),
            _ => return None,
        });
    }
    match class {
        "beam.Beam" => {
            let [subs] = args.bind(["subs"], 0);
            plot_beam(me, name, &v(or(subs, Obj::None)))
        }
        "beam.Beam3D" => {
            let private = name.starts_with('_');
            let [dir, subs] = args.bind(["dir", "subs"], usize::from(private));
            let default = if name == "plot_loading_results" {
                "x"
            } else {
                "all"
            };
            plot_beam3d(me, name, &v(or(dir, default)), &v(or(subs, Obj::None)))
        }
        "cable.Cable" if name == "plot_tension" => {
            args.bind([], 0);
            let ends = [me.attr("_left_support"), me.attr("_right_support")];
            let (tension, x) = if me.attr("_loads_position").len() != 0 {
                (me.attr("_tension_func"), "x")
            } else {
                (me.attr("_tension").at("distributed"), "X")
            };
            let range = tup(args![sym(x), ends[0].at(0), ends[1].at(0)]);
            Some(plot(args![tension, range], vec![("show", hidden())]))
        }
        _ => None,
    }
}

fn hidden() -> Obj {
    Obj::Bool(false)
}

/// `{"name": value, ...}`
fn record<const N: usize>(entries: [(&str, Obj); N]) -> V {
    dict(entries.map(|(k, x)| (v(k), V(x))))
}

fn text(x: &str) -> Obj {
    Obj::str(x)
}

// ---------------------------------------------------------------------------
// Beam

/// `subs`, or an empty dict.
fn substitutions(subs: &V) -> V {
    if subs.is_none() {
        v(Obj::dict(vec![]))
    } else {
        subs.clone()
    }
}

/// A `ValueError` if a symbol of `e` other than `x` has no value.
fn check_values(e: &V, x: &V, subs: &V) {
    let symbol = crate::physics::pyval::class("sympy.core.symbol.Symbol");
    let mut free = e.m("atoms", vec![symbol.0]).members();
    free.retain(|s| s != x && !subs.has(s));
    if let Some(s) = free.first() {
        value_error(&format!("Value of {} was not passed.", s.str()));
    }
}

/// How the plots of a beam look: the function, title, label and color.
fn curve_of(name: &str) -> Option<(&'static str, &'static str, &'static str, &'static str)> {
    Some(match name {
        "plot_shear_stress" => ("shear_stress", "Shear Stress", "$\\tau$", "r"),
        "plot_shear_force" => ("shear_force", "Shear Force", "$\\mathrm{V}$", "g"),
        "plot_bending_moment" => ("bending_moment", "Bending Moment", "$\\mathrm{M}$", "b"),
        "plot_slope" => ("slope", "Slope", "$\\theta$", "m"),
        "plot_deflection" => ("deflection", "Deflection", "$\\delta$", "r"),
        _ => return None,
    })
}

fn plot_beam(me: &V, name: &str, subs: &V) -> Option<V> {
    let subs = substitutions(subs);
    let x = me.attr("variable");
    let length = me.attr("length");
    let end = || {
        if subs.has(&length) {
            subs.at(&length)
        } else {
            length.clone()
        }
    };
    let beam_plot = |name: &str, show: bool| {
        let (curve, title, label, color) = curve_of(name).expect("a plot");
        let curve = me.m(curve, vec![]);
        if show {
            check_values(&curve, &x, &subs);
        }
        let options = vec![
            ("title", text(title)),
            ("xlabel", text("$\\mathrm{x}$")),
            ("ylabel", text(label)),
            ("line_color", text(color)),
            ("show", Obj::Bool(show)),
        ];
        let range = tup(args![x, 0, end()]);
        plot(args![curve.m("subs", args![subs]), range], options)
    };
    if curve_of(name).is_some() {
        return Some(beam_plot(name, true));
    }
    if name == "plot_loading_results" {
        check_values(&me.m("deflection", vec![]), &x, &subs);
        let names = [
            "plot_shear_force",
            "plot_bending_moment",
            "plot_slope",
            "plot_deflection",
        ];
        return Some(column(names.map(|n| beam_plot(n, false)).into()));
    }
    // the influence line diagrams
    let (what, solve, equation) = match name {
        "plot_ild_reactions" => ("_ild_reactions", "reactions", "reaction equations"),
        "plot_ild_shear" => ("_ild_shear", "shear", "shear equation"),
        "plot_ild_moment" => ("_ild_moment", "moment", "moment equation"),
        _ => return None,
    };
    let ild = me.attr(what);
    if !ild.truthy() {
        value_error(&format!(
            "I.L.D. {equation} not found. Please use solve_for_ild_{solve}() to generate the \
             I.L.D. {solve} equations."
        ));
    }
    let a = me.attr("ild_variable");
    let length = me.attr("_length");
    let options = |title: &str, xlabel: Obj, ylabel: Obj, show: bool| {
        vec![
            ("title", text(title)),
            ("xlabel", xlabel),
            ("ylabel", ylabel),
            ("line_color", text("blue")),
            ("show", Obj::Bool(show)),
        ]
    };
    if name == "plot_ild_reactions" {
        let reactions = ild.pairs();
        for (_, e) in &reactions {
            check_values(e, &a, &subs);
        }
        check_values(&length, &a, &subs);
        let plots = reactions.into_iter().map(|(reaction, e)| {
            let range = tup(args![a, 0, length.m("subs", args![subs])]);
            let options = options(
                "I.L.D. for Reactions",
                a.0.clone(),
                reaction.0.clone(),
                false,
            );
            plot(args![e.m("subs", args![subs]), range], options)
        });
        return Some(column(plots.collect()));
    }
    check_values(&ild, &a, &subs);
    check_values(&length, &a, &subs);
    let (title, label) = if name == "plot_ild_shear" {
        ("I.L.D. for Shear", "$\\mathrm{V}$")
    } else {
        ("I.L.D. for Moment", "$\\mathrm{M}$")
    };
    let options = options(title, text("$\\mathrm{a}$"), text(label), true);
    let range = tup(args![a, 0, length]);
    Some(plot(args![ild.m("subs", args![subs]), range], options))
}

/// The plots of a `Beam3D`; those with an underscore are for one direction.
fn plot_beam3d(me: &V, name: &str, dir: &V, subs: &V) -> Option<V> {
    let one = |name: &str, dir: &str| -> Option<V> {
        let (curve, title, label, colors) = match name {
            "shear_force" => ("shear_force", "Shear Force", "\\mathrm{V(%c)}", "rgb"),
            "bending_moment" => ("bending_moment", "Bending Moment", "\\mathrm{M(%c)}", "gcm"),
            "slope" => ("slope", "Slope", "\\mathrm{\\theta(%c)}", "bmg"),
            "deflection" => ("deflection", "Deflection", "\\mathrm{\\delta(%c)}", "mrc"),
            "shear_stress" => ("shear_stress", "Shear stress", "\\tau(%c)", "rgb"),
            _ => return None,
        };
        let curve = me.m(curve, vec![]);
        let Some(i) = "xyz".find(dir).filter(|_| dir.len() == 1) else {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'dir_num' where it is not associated with a value",
            );
        };
        let (curve, subs) = (curve.at(i as i64), substitutions(subs));
        let x = me.attr("variable");
        check_values(&curve, &x, &subs);
        let mut length = me.attr("length");
        if subs.has(&length) {
            length = subs.at(length);
        }
        let options = vec![
            ("show", hidden()),
            ("title", text(&format!("{title} along {dir} direction"))),
            ("xlabel", text("$\\mathrm{X}$")),
            ("ylabel", text(&format!("${}$", label.replace("%c", dir)))),
            ("line_color", text(&colors[i..=i])),
        ];
        let range = tup(args![x, 0, length]);
        Some(plot(args![curve.m("subs", args![subs]), range], options))
    };
    if let Some(name) = name.strip_prefix("_plot_") {
        return one(name, &dir.str());
    }
    let name = name.strip_prefix("plot_")?;
    let dir = dir.m("lower", vec![]).str();
    if name == "loading_results" {
        let names = ["shear_force", "bending_moment", "slope", "deflection"];
        let plots: Option<Vec<V>> = names.into_iter().map(|n| one(n, &dir)).collect();
        return Some(column(plots?));
    }
    if ["x", "y", "z"].contains(&&*dir) {
        return Some(one(name, &dir)?.m("show", vec![]));
    }
    let plots: Option<Vec<V>> = ["x", "y", "z"].into_iter().map(|d| one(name, d)).collect();
    Some(column(plots?))
}

/// `Beam.draw(pictorial)`.
fn draw_beam(me: &V, pictorial: bool) -> V {
    let loads = loads(me);
    let symbolic = |l: &V| l.at(0).attr("free_symbols").truthy() && l.at(2).cmp(">=", 0);
    if !pictorial && loads.iter().any(symbolic) {
        value_error(
            "`pictorial=False` requires numerical distributed loads. Instead, symbolic loads \
             were found. Cannot continue.",
        );
    }
    let x = me.attr("variable");
    let whole = me.attr("length");
    let symbols: Vec<V> = match &whole.0 {
        Obj::Expr(_) => whole.attr("free_symbols").members(),
        _ => vec![],
    };
    let l = dict(symbols.into_iter().map(|s| (s, 10)));
    let set = |e: V| {
        if l.truthy() { e.m("subs", args![l]) } else { e }
    };
    let length = set(whole.clone());
    let height = &length / 10;
    let beam = record([
        ("xy", tup(args![0, 0]).0),
        ("width", length.0.clone()),
        ("height", height.0.clone()),
        ("facecolor", text("brown")),
    ]);
    let mut rectangles = vec![beam];
    let mut markers = vec![];
    let mut annotations = vec![];

    // _draw_load
    if loads.len() > 1 {
        not_ported("the drawing of several loads: Python's set order");
    }
    let mut equations = [v(crate::numbers::s::zero()), v(crate::numbers::s::zero())];
    for load in &loads {
        let (value, position, order) = (load.at(0), set(load.at(1)), load.at(2));
        let negative = is_load_negative(&value).is_true();
        if order == -1 {
            let (xy, xytext, head) = if negative {
                (v(0), &height - 4 * &height, 5)
            } else {
                (height.clone(), &height * 4, 4)
            };
            let arrow = record([
                ("width", Obj::Float(1.5)),
                ("headlength", v(head).0),
                ("headwidth", v(head).0),
                ("facecolor", text("black")),
            ]);
            annotations.push(record([
                ("text", text("")),
                ("xy", tup(args![position, xy]).0),
                ("xytext", tup(args![position, xytext]).0),
                ("arrowprops", arrow.0),
            ]));
        } else if order == -2 {
            let marker = if negative {
                "$\\circlearrowright$"
            } else {
                "$\\circlearrowleft$"
            };
            markers.push(record([
                ("args", points(&position, &(&height / 2))),
                ("marker", text(marker)),
                ("markersize", v(15).0),
            ]));
        } else if order.cmp(">=", 0) {
            let (start, end) = (load.at(1), load.at(3));
            let mut value = value;
            if pictorial {
                value = if order.cmp(">", 0) {
                    v(10).pow(1 - &order)
                } else {
                    &length / 2
                };
            }
            if negative {
                value = value.abs();
            }
            let step = |at: &V, n: &V| f("SingularityFunction", args![x, at, n]);
            let mut scaled = 0 + &value * step(&start, &order);
            if end.truthy() {
                let f2 = &value * x.pow(&order);
                let order = to_float(&order) as i64;
                for i in 0..=order {
                    let there = f2.m("diff", args![x, i]);
                    let there = there.m("subs", args![x, &end - &start]);
                    scaled = scaled - there * step(&end, &v(i)) / f("factorial", args![i]);
                }
            }
            let terms = if scaled.is_a("sympy.core.add.Add") {
                scaled.attr("args").items()
            } else {
                vec![scaled]
            };
            let terms = terms.iter().map(|i| i.m("subs", args![l]).0).collect();
            let equation = f("Add", terms);
            if negative {
                equations[1] = -equation - &height;
            } else {
                equations[0] = equation;
            }
        }
        // (SymPy warns of the loads that may be of either sign)
    }
    let curves = equations.each_ref().map(|e| &height + e);
    let n = (to_float(&length) / 0.001).ceil().max(0.0) as usize;
    let xx = NdArray::floats((0..n).map(|i| i as f64 * 0.001).collect());
    let piecewise = crate::physics::pyval::class("sympy.functions.elementary.piecewise.Piecewise");
    let y = equations.each_ref().map(|e| {
        let e = &height + e.m("rewrite", vec![piecewise.0.clone()]);
        let f = numeric::lambdify(vec![x.0.clone()], e.0, Obj::None, false);
        let y = numeric::call(&f, &[xx.obj()]);
        match NdArray::read(&y) {
            Some(y) => y,
            None => NdArray::floats(vec![to_float(&V(y)); n]),
        }
    });

    // _draw_supports
    let high = to_float(&height);
    for support in me.attr("_applied_supports").items() {
        let position = set(support.at(0));
        let kind = support.at(1);
        if kind == "pin" || kind == "roller" {
            let pin = kind == "pin";
            let y = if pin { v(0) } else { v(-high / 2.5) };
            markers.push(record([
                ("args", Obj::list(args![position, v(vec![y])])),
                ("marker", if pin { v(6).0 } else { text("o") }),
                ("markersize", v(if pin { 13 } else { 11 }).0),
                ("color", text("black")),
            ]));
        } else if kind == "fixed" {
            let (at, width) = if position == 0 {
                (v(0), -&length / 20)
            } else {
                (length.clone(), &length / 20)
            };
            rectangles.push(record([
                ("xy", tup(args![at, -3.0 * high]).0),
                ("width", width.0),
                ("height", Obj::Float(6.0 * high + high)),
                ("fill", hidden()),
                ("hatch", text("/////")),
            ]));
        }
    }
    for (hinges, marker, size) in [
        ("_applied_rotation_hinges", "o", 6),
        ("_applied_sliding_hinges", "|", 12),
    ] {
        for at in me.attr(hinges).items() {
            let ratio = to_float(&(at / &whole));
            markers.push(record([
                ("args", points(&(v(ratio) * &length), &(&height / 2))),
                ("marker", text(marker)),
                ("markersize", v(size).0),
                ("color", text("white")),
            ]));
        }
    }

    let mut ylim = tup(args![-&length, v(1.25) * &length]);
    let corners: Vec<V> = rectangles.iter().map(|r| r.at("xy").at(1)).collect();
    let extreme = |y: &NdArray, corners: &V, best: fn(f64, f64) -> f64| {
        let y = y.reals().into_iter().reduce(best);
        let y = y.unwrap_or_else(|| value_error("min() iterable argument is empty"));
        best(y, to_float(corners))
    };
    let lowest = extreme(&y[1], &min(&corners), f64::min);
    let highest = extreme(&y[0], &max(&corners), f64::max);
    if ylim.at(0).cmp(">", lowest) || ylim.at(1).cmp("<", highest) {
        let offset = (highest - lowest).abs() * 0.1;
        ylim = tup(args![lowest - offset, highest + offset]);
    }
    let [y1, y2] = y;
    let fill = record([
        ("x", xx.obj()),
        ("y1", y1.obj()),
        ("y2", y2.obj()),
        ("color", text("darkkhaki")),
        ("zorder", v(-1).0),
    ]);
    let [first, second] = curves;
    plot(
        args![first, second, tup(args![x, 0, length])],
        vec![
            ("xlim", tup(args![-&height, &length + &height]).0),
            ("ylim", ylim.0),
            ("annotations", v(annotations).0),
            ("markers", v(markers).0),
            ("rectangles", v(rectangles).0),
            ("line_color", text("brown")),
            ("fill", fill.0),
            ("axis", hidden()),
            ("show", hidden()),
        ],
    )
}

/// `[[x], [y]]`
fn points(x: &V, y: &V) -> Obj {
    Obj::list(args![v(vec![x]), v(vec![y])])
}

/// `set(self.applied_loads) - set(self._support_as_loads)`.
fn loads(me: &V) -> Vec<V> {
    let supports = me.attr("_support_as_loads").items();
    let mut loads: Vec<V> = Vec::new();
    for load in me.attr("applied_loads").items() {
        if !supports.contains(&load) && !loads.contains(&load) {
            loads.push(load);
        }
    }
    loads
}

/// `Beam._is_load_negative(load)`.
fn is_load_negative(load: &V) -> V {
    let negative = load.attr("is_negative");
    if load.attr("is_Atom").truthy() || !negative.is_none() {
        return negative;
    }
    let load = load.m("doit", vec![]).m("expand", vec![]);
    load.attr("is_negative")
}

// ---------------------------------------------------------------------------
// Cable

/// An arrow of `width`, whose head is as wide as it is long.
fn arrow(width: Obj, head: Obj, color: &str) -> Obj {
    record([
        ("width", width),
        ("headlength", head.clone()),
        ("headwidth", head),
        ("facecolor", text(color)),
    ])
    .0
}

fn cosine(degrees: &V) -> V {
    f("cos", args![f("rad", args![degrees])])
}

fn sine(degrees: &V) -> V {
    f("sin", args![f("rad", args![degrees])])
}

fn draw_cable(me: &V) -> V {
    let x = sym("x");
    let left = me.attr("_left_support");
    let right = me.attr("_right_support");
    let lowest = me.attr("_lowest_y_global");
    let low = min(&[left.at(0), lowest.clone()]);
    let high = max(&[right.at(0), max(&[right.at(1), left.at(1)])]);
    let size = &high - &low;
    let width = v(0.075) * &size;
    let support = |x: V, y: V| {
        record([
            ("xy", tup(args![x, y]).0),
            ("width", width.0.clone()),
            ("height", width.0.clone()),
            ("color", text("brown")),
            ("fill", hidden()),
        ])
    };
    let supports = vec![
        support(left.at(0) - &width, left.at(1)),
        support(right.at(0), right.at(1)),
    ];
    let loads = me.attr("_loads");
    let positions = me.attr("_loads_position");
    let mut annotations = vec![];
    if positions.len() != 0 {
        me.set("_cable_eqn", vec![cable_between_loads(me, &x)]);
        let length = &size * 0.1;
        for (key, load) in loads.at("point_load").pairs() {
            let (at, angle) = (positions.at(&key), load.at(1));
            let tip = |factor: Option<f64>| {
                let length = match factor {
                    Some(k) => &length * k,
                    None => length.clone(),
                };
                let x = at.at(0) + &length * cosine(&angle);
                tup(args![x, at.at(1) + &length * sine(&angle)]).0
            };
            annotations.push(record([
                ("text", text("")),
                ("xy", tip(None)),
                ("xytext", tup(args![at.at(0), at.at(1)]).0),
                ("arrowprops", arrow(v(1).0, v(3).0, "black")),
            ]));
            annotations.push(record([
                ("text", text(&format!("{}N", load.at(0).str()))),
                ("xy", tip(Some(1.6))),
            ]));
        }
    } else if loads.at("distributed").len() != 0 {
        let curve = cable_under_load(me, &x);
        let bottom = &lowest - &size * 0.075;
        me.set("_cable_eqn", vec![curve.clone(), bottom.clone()]);
        for i in 1..10 {
            let at = left.at(0) + (right.at(0) - left.at(0)) / 10 * i;
            let y = |e: &V| e.m("subs", args![x, at]);
            annotations.push(record([
                ("text", text("")),
                ("xytext", tup(args![at, y(&curve)]).0),
                ("xy", tup(args![at, y(&bottom)]).0),
                ("arrowprops", arrow(v(1).0, Obj::Float(3.5), "black")),
            ]));
        }
        let all = sum(loads.at("distributed").pairs().into_iter().map(|p| p.1));
        let xy = args![(left.at(0) + right.at(0)) / 2, &lowest - &size * 0.15];
        annotations.push(record([
            ("text", text(&format!("{} N/m", all.str()))),
            ("xy", tup(xy).0),
        ]));
    }
    let equations = me.attr("_cable_eqn");
    if !equations.truthy() {
        value_error(
            "solve method not called and/or values provided for loads and supports not adequate",
        );
    }
    let mut args: Vec<Obj> = equations.items().into_iter().map(|x| x.0).collect();
    args.push(tup(args![x, left.at(0), right.at(0)]).0);
    let limits = tup(args![&low - v(0.5) * &size, &high + v(0.5) * &size]).0;
    plot(
        args,
        vec![
            ("xlim", limits.clone()),
            ("ylim", limits),
            ("rectangles", v(supports).0),
            ("show", hidden()),
            ("annotations", v(annotations).0),
            ("axis", hidden()),
        ],
    )
}

/// `_draw_cable(-1)`: straight between the point loads.
fn cable_between_loads(me: &V, x: &V) -> V {
    let positions: Vec<V> = (me.attr("_loads_position").pairs().into_iter())
        .map(|p| p.1)
        .collect();
    let positions = sorted_by(positions, |p| p.at(0));
    let (left, right) = (me.attr("_left_support"), me.attr("_right_support"));
    let line = |from: &V, to: &V| {
        (to.at(1) - from.at(1)) * (x - from.at(0)) / (to.at(0) - from.at(0)) + from.at(1)
    };
    let until = |e: V, end: &V| tup(args![e, x.op("<=", end.at(0))]).0;
    let mut pieces = vec![];
    let mut from = &left;
    for to in &positions {
        pieces.push(until(line(from, to), to));
        from = to;
    }
    pieces.push(until(line(&right, from), &right));
    f("Piecewise", pieces)
}

/// `_draw_cable(0)`: the parabola through the supports.
fn cable_under_load(me: &V, x: &V) -> V {
    let (a, c, y) = (sym("a"), sym("c"), sym("y"));
    let square = (x - me.attr("_lowest_x_global")).squared();
    let parabola = &a * &square + &c - &y;
    let equations = ["_left_support", "_right_support"].map(|name| {
        let p = me.attr(name);
        let at = dict([(x.clone(), p.at(0)), (y.clone(), p.at(1))]);
        parabola.m("subs", args![at])
    });
    let solution = f("solve", args![v(equations.to_vec()), tup(args![a, c])]);
    solution.at(&a) * square + solution.at(&c)
}

// ---------------------------------------------------------------------------
// Arch

fn draw_arch(me: &V) -> V {
    let x = sym("x");
    let (left, right) = (me.attr("_left_support"), me.attr("_right_support"));
    let crown = [me.attr("_crown_x"), me.attr("_crown_y")];
    let (xmax, xmin) = (right.at(0), left.at(0));
    let (ymax, ymin) = (&crown[1], min(&[left.at(1), right.at(1)]));
    let size = size_of(&[&xmin, &xmax, &ymin, ymax]);
    let shape = me.attr("_shape_eqn");

    // _draw_loads
    let mut annotations = vec![];
    let wide = |head: i64, color: &str| {
        record([
            ("width", Obj::Float(1.5)),
            ("headlength", v(head).0),
            ("headwidth", v(head).0),
            ("facecolor", text(color)),
            ("edgecolor", text(color)),
        ])
        .0
    };
    let bold = |label: String, x: V, y: V| {
        record([
            ("text", text(&label)),
            ("fontsize", v(10).0),
            ("fontweight", text("bold")),
            ("xy", tup(args![x, y]).0),
        ])
    };
    for (label, load) in me.attr("_conc_loads").pairs() {
        let (x, y, angle) = (load.at("x"), load.at("y"), load.at("angle"));
        let tip = |k: f64| {
            (
                &x + cosine(&angle) * &size * k,
                &y + sine(&angle) * &size * k,
            )
        };
        let (tx, ty) = tip(0.08);
        annotations.push(record([
            ("text", text("")),
            ("xy", tup(args![tx, ty]).0),
            ("xytext", tup(args![x, y]).0),
            ("fontsize", v(10).0),
            ("fontweight", text("bold")),
            ("arrowprops", wide(5, "blue")),
        ]));
        let (tx, ty) = tip(0.12);
        let name = format!("{}: {} N", label.str(), load.at("mag").str());
        annotations.push(bold(name, tx, ty));
    }
    let distributed = me.attr("_distributed_loads").pairs();
    let above = |k: f64| ymax + &size * k;
    for (label, load) in &distributed {
        let (start, end, mag) = (load.at("start"), load.at("end"), load.at("f_y"));
        let step = (&end - &start) / (&size * 0.25);
        let mut at = arange(&start, &end, &step);
        at.push(end.clone());
        let down = mag.cmp("<", 0);
        for x in at {
            annotations.push(record([
                ("text", text("")),
                ("xy", tup(args![x, above(if down { 0.05 } else { 0.2 })]).0),
                ("xytext", tup(args![x, above(0.15)]).0),
                ("arrowprops", wide(5, "orange")),
            ]));
        }
        let name = format!("{}: {} N/m", label.str(), mag.abs().str());
        let y = above(if down { 0.175 } else { 0.125 });
        annotations.push(bold(name, (&start + &end) / 2, y));
    }

    // _draw_supports
    let marker = |x: V, y: V, marker: Obj, size: i64, color: &str| {
        record([
            ("args", points(&x, &y)),
            ("marker", marker),
            ("markersize", v(size).0),
            ("color", text(color)),
            ("markerfacecolor", text("none")),
        ])
    };
    let mut markers = vec![];
    for (side, support) in [("left", &left), ("right", &right)] {
        let (x, y) = (support.at(0), support.at(1));
        markers.push(if me.attr("_supports").at(side) == "roller" {
            marker(x, y - v(0.02) * &size, text("o"), 11, "black")
        } else {
            marker(x, y - v(0.007) * &size, v(6).0, 15, "black")
        });
    }
    for support in [&right, &left] {
        let y = support.at(1) - v(0.036) * &size;
        markers.push(marker(support.at(0), y, text("_"), 15, "black"));
    }

    // _draw_rectangles
    let limit = |max: &V, min: &V| max * 1.1 - min * 0.8 + 1;
    let across = limit(&xmax, &xmin);
    let lim = max(&[across.clone(), limit(ymax, &ymin)]);
    let mut rectangles = vec![];
    let member = me.attr("_member");
    let rectangle = |x: V, y: V, width: V, height: V, more: Option<i64>, color: &str| {
        let d = record([
            ("xy", tup(args![x, y]).0),
            ("width", width.0),
            ("height", height.0),
        ]);
        if let Some(angle) = more {
            d.put("angle", angle);
        }
        d.put("color", color);
        d
    };
    if !member.is_none() {
        let (from, to, y) = (member.at(0), member.at(1), member.at(2));
        let bottom = &y - v(0.005) * &size;
        let high = v(0.01) * &size;
        rectangles.push(if y.cmp(">=", max(&[left.at(1), right.at(1)])) {
            let width = &to - &from;
            rectangle(from.clone(), bottom, width, high, Some(0), "brown")
        } else if y.cmp(">=", left.at(1)) {
            let width = right.at(0) - &from;
            rectangle(from.clone(), bottom, width, high, Some(0), "brown")
        } else {
            let width = (left.at(0) - &to).abs();
            rectangle(to.clone(), bottom, width, high, Some(180), "brown")
        });
        for (support, x) in [
            (&right, &to + v(0.005) * &lim),
            (&left, &from - v(0.005) * &lim),
        ] {
            if y.cmp(">=", support.at(1)) {
                markers.push(marker(x, y.clone(), text("o"), 4, "white"));
            }
        }
    }
    for (_, load) in &distributed {
        let (start, end) = (load.at("start"), load.at("end"));
        let width = end - &start;
        rectangles.push(rectangle(
            start,
            above(0.15),
            width,
            &size * 0.01,
            None,
            "orange",
        ));
    }

    // _draw_filler
    let step = (&xmax - &xmin) / (&size * &size);
    for point in arange(&xmin, &xmax, &step) {
        let y = shape.m("subs", args![x, point]) - &size * 0.015;
        let high = &size * 0.015;
        rectangles.push(rectangle(point, y, step.clone(), high, None, "brown"));
    }
    let top = &crown[1] - v(0.005) * &lim;
    markers.push(marker(crown[0].clone(), top, text("o"), 5, "white"));

    let limits = if lim == across {
        tup(args![&xmin - v(0.05) * &lim, &xmax * 1.1])
    } else {
        tup(args![&ymin - v(0.05) * &lim, ymax * 1.1])
    };
    let inner = &shape - v(0.015) * &lim;
    plot(
        args![inner, shape, tup(args![x, xmin, xmax])],
        vec![
            ("markers", v(markers).0),
            ("show", hidden()),
            ("annotations", v(annotations).0),
            ("rectangles", v(rectangles).0),
            ("xlim", limits.0.clone()),
            ("ylim", limits.0),
            ("axis", hidden()),
            ("line_color", text("brown")),
        ],
    )
}

/// `max_diff`: how large the drawing is, from the least and largest `x` and
/// `y`.
fn size_of([xmin, xmax, ymin, ymax]: &[&V; 4]) -> V {
    let across = v(1.1) * xmax - v(0.8) * xmin;
    let up = v(1.1) * ymax - v(0.8) * ymin;
    if across.abs().cmp(">", up.abs()) {
        across
    } else {
        up
    }
}

/// `numpy.arange(start, stop, step)` of SymPy's numbers.
fn arange(start: &V, stop: &V, step: &V) -> Vec<V> {
    let n = to_float(&((stop - start) / step)).ceil();
    if !n.is_finite() {
        value_error("arange: cannot compute length");
    }
    let next = start + step;
    let step = &next - start;
    (0..n.max(0.0) as i64)
        .map(|i| match i {
            0 => start.clone(),
            1 => next.clone(),
            _ => start + &step * i,
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Truss

fn draw_truss(me: &V, subs: &V) -> V {
    let coordinates = me.attr("_node_coordinates");
    // _draw_nodes, which keeps the values
    for (_, node) in coordinates.pairs() {
        for i in [0, 1] {
            put_values(&node, i, subs);
        }
    }
    let nodes = coordinates.pairs();
    let marker = |x: V, y: V, marker: Obj, size: i64| {
        record([
            ("args", points(&x, &y)),
            ("marker", marker),
            ("markersize", v(size).0),
            ("color", text("black")),
        ])
    };
    let mut markers: Vec<V> = (nodes.iter())
        .map(|(_, p)| marker(p.at(0), p.at(1), text("o"), 5))
        .collect();
    let along = |i: i64, best: fn(&[V]) -> V, from: f64| {
        let of = |b: V, p: &(V, V)| best(&[b, p.1.at(i)]);
        nodes.iter().fold(v(from), of)
    };
    let (xmax, xmin) = (
        along(0, max, f64::NEG_INFINITY),
        along(0, min, f64::INFINITY),
    );
    let (ymax, ymin) = (
        along(1, max, f64::NEG_INFINITY),
        along(1, min, f64::INFINITY),
    );
    let size = size_of(&[&xmin, &xmax, &ymin, &ymax]);
    let rectangles: Vec<V> = (me.attr("_members").pairs().iter())
        .map(|(_, ends)| {
            member(
                &coordinates.at(ends.at(0)),
                &coordinates.at(ends.at(1)),
                &size,
            )
        })
        .collect();
    for (node, kind) in me.attr("_supports").pairs() {
        let p = coordinates.at(node);
        let below = |k: f64| p.at(1) - v(k) * &size;
        let hollow = |m: V| {
            m.put("markerfacecolor", "none");
            m
        };
        if kind == "pinned" {
            markers.push(hollow(marker(p.at(0), p.at(1), v(6).0, 15)));
            markers.push(marker(p.at(0), below(0.035), text("_"), 14));
        } else if kind == "roller" {
            markers.push(hollow(marker(p.at(0), below(0.02), text("o"), 11)));
            markers.push(marker(p.at(0), below(0.0375), text("_"), 14));
        }
    }

    // _draw_loads
    let mut annotations = vec![];
    let loads = me.attr("_loads").pairs();
    if !loads.is_empty() {
        let size = &size + 5;
        let far = &size / 100 + (&xmax - &xmin).abs() + (&ymax - &ymin).abs();
        for (node, loads) in loads {
            let p = coordinates.at(&node);
            let reactions = ["x", "y"].map(|d| sym(&format!("R_{}_{d}", node.str())));
            for load in loads.items() {
                if reactions.contains(&load.at(0)) {
                    continue;
                }
                let angle = to_float(
                    &(crate::physics::pyval::v(crate::numbers::s::pi()) * load.at(1) / 180),
                );
                let (c, s) = (v(angle.cos()), v(angle.sin()));
                let xy = args![p.at(0) - &c * (&size / 100), p.at(1) - &s * (&size / 100)];
                let xytext = args![p.at(0) - &far * &c / 20, p.at(1) - &far * &s / 20];
                annotations.push(record([
                    ("text", text("")),
                    ("xy", tup(xy).0),
                    ("xytext", tup(xytext).0),
                    ("arrowprops", arrow(Obj::Float(1.5), v(5).0, "black")),
                ]));
            }
        }
    }

    let limit = |max: &V, min: &V| max * 1.1 - min * 0.8 + 1;
    let across = limit(&xmax, &xmin);
    let lim = max(&[across.clone(), limit(&ymax, &ymin)]);
    let limits = if lim == across {
        tup(args![&xmin - v(0.05) * &lim, &xmax * 1.1])
    } else {
        tup(args![&ymin - v(0.05) * &lim, &ymax * 1.1])
    };
    plot(
        args![1, tup(args![sym("x"), 1, 1])],
        vec![
            ("markers", v(markers).0),
            ("show", hidden()),
            ("annotations", v(annotations).0),
            ("xlim", limits.0.clone()),
            ("ylim", limits.0),
            ("axis", hidden()),
            ("rectangles", v(rectangles).0),
        ],
    )
}

/// Puts the values of `subs` into the coordinate `i` of a node.
fn put_values(node: &V, i: i64, subs: &V) {
    const MESSAGE: &str = "provided substituted dictionary is not adequate";
    let is_name = |x: &V| matches!(&*x.type_name(), "Symbol" | "Quantity");
    let x = node.at(i);
    if is_name(&x) {
        if subs.is_none() {
            crate::parsing::eval::type_error("argument of type 'NoneType' is not iterable");
        }
        if !subs.has(&x) {
            value_error(MESSAGE);
        }
        node.put(i, subs.at(&x));
    } else if x.type_name() == "Mul" {
        for part in x.m("as_coeff_Mul", vec![]).items() {
            if is_name(&part) {
                if subs.is_none() || !subs.has(&part) {
                    value_error(MESSAGE);
                }
                node.put(i, node.at(i) / &part * subs.at(&part));
            }
        }
    }
}

/// The rectangle of the member between two nodes.
fn member(from: &V, to: &V, size: &V) -> V {
    let thick = v(0.005) * size;
    let ([x1, y1], [x2, y2]) = ([from.at(0), from.at(1)], [to.at(0), to.at(1)]);
    let length = f("sqrt", args![(&x1 - &x2).squared() + (&y1 - &y2).squared()]);
    let half = |x: &V| x - &thick / 2;
    let forward = x2.cmp(">", &x1);
    let (xy, width, height, angle) = if x2 != x1 && y2 != y1 {
        // (cmath.atan, which gives a complex number)
        let slope = to_float(&((&y2 - &y1) / (&x2 - &x1))).atan();
        let slope = V(Obj::Complex(slope, 0.0));
        let turned = v(crate::numbers::s::pi()) / 4 + &slope;
        let (x, y) = if forward { (&x1, &y1) } else { (&x2, &y2) };
        let xy = args![
            x - &thick * f("cos", args![turned]) / 2,
            y - &thick * f("sin", args![turned]) / 2
        ];
        let width = length + &thick / std::f64::consts::SQRT_2;
        let angle = 180 * slope / crate::numbers::s::pi();
        (xy, width, thick.clone(), angle)
    } else if y2 == y1 {
        // 90*(1 - math.copysign(1, x2 - x1))
        let (height, angle) = if forward {
            (thick.clone(), 0.0)
        } else {
            (-&thick, if x1 == x2 { 0.0 } else { 180.0 })
        };
        (args![half(&x1), half(&y1)], length, height, v(angle))
    } else if y1.cmp("<", &y2) {
        let xy = args![half(&x1), half(&y1)];
        (xy, length + &thick / 2, thick.clone(), v(90.0))
    } else {
        let xy = args![half(&x2), half(&y2)];
        (xy, -(length + &thick / 2), thick.clone(), v(-90.0))
    };
    record([
        ("xy", tup(xy).0),
        ("width", width.0),
        ("height", height.0),
        ("angle", angle.0),
        ("color", text("brown")),
    ])
}
