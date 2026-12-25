//! `sympy.physics.continuum_mechanics.arch.Arch`.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, dict, f, fk, max, min, or, sorted_by, sym, sympify, tup, v};

fn value_error(message: &str) -> ! {
    raise(ErrorKind::ValueError, message)
}

pub(super) fn method(me: &V, name: &str, args: &mut Args) -> Option<V> {
    match name {
        "__init__" => {
            let options = [args.take("crown_x"), args.take("crown_y")];
            // (any other keyword is ignored)
            let known = ["left_support", "right_support"];
            args.kw.retain(|(k, _)| known.contains(&k.as_str()));
            let [left, right] = args.bind(known, 2);
            init(me, &v(left?), &v(right?), options);
        }
        "apply_load" => {
            let names = ["order", "label", "start", "mag", "end", "angle"];
            let [order, label, start, mag, end, angle] = args.bind(names, 4);
            let [label, start] = [v(label?), v(start?)];
            let [order, mag] = [sympify(&order?), sympify(&mag?)];
            let end = v(or(end, Obj::None));
            apply_load(me, &order, &label, &start, &mag, &end, angle);
        }
        "remove_load" => {
            let [label] = args.bind(["label"], 1);
            remove_load(me, &v(label?));
        }
        "change_support_position" => {
            let supports = args.bind(["left_support", "right_support"], 0);
            for (name, support) in ["_left_support", "_right_support"].iter().zip(supports) {
                let support = v(or(support, Obj::None));
                if !support.is_none() {
                    me.set(name, tup(args![support.at(0), support.at(1)]));
                }
            }
            new_shape(me);
        }
        "change_crown_position" => {
            let [x, y] = args.bind(["crown_x", "crown_y"], 0);
            me.set("_crown_x", or(x, Obj::None));
            me.set("_crown_y", or(y, Obj::None));
            new_shape(me);
        }
        "change_support_type" => {
            let supports = args.bind(["left_support", "right_support"], 0);
            for (side, support) in ["left", "right"].iter().zip(supports) {
                let support = v(or(support, Obj::None));
                if support.truthy() {
                    if support != "roller" && support != "hinge" {
                        value_error("supports must only be roller or hinge");
                    }
                    me.attr("_supports").put(side, support);
                }
            }
        }
        "add_member" => {
            let [y] = args.bind(["y"], 1);
            add_member(me, &v(y?));
        }
        "shear_force_at" => return Some(value_at(me, "_shear_force", "x", args)),
        "bending_moment_at" => return Some(value_at(me, "_bending_moment", "x0", args)),
        "axial_force_at" => return Some(value_at(me, "_axial_force", "x", args)),
        "solve" => {
            let [] = args.bind([], 0);
            solve(me);
        }
        _ => return None,
    }
    Some(v(Obj::None))
}

pub(super) fn property(me: &V, name: &str) -> Option<V> {
    Some(match name {
        "get_shape_eqn" => shape(me),
        "get_loads" => me.attr("_loads"),
        "supports" | "left_support" | "right_support" | "reaction_force" => {
            me.attr(&format!("_{name}"))
        }
        _ => return None,
    })
}

fn init(me: &V, left: &V, right: &V, [crown_x, crown_y]: [Option<Obj>; 2]) {
    let point = |p: &V| tup(args![sympify(&p.at(0).0), sympify(&p.at(1).0)]);
    let empty = || v(Obj::dict(vec![]));
    me.set("_shape_eqn", Obj::None);
    me.set("_left_support", point(left));
    me.set("_right_support", point(right));
    me.set("_crown_x", Obj::None);
    me.set("_crown_y", Obj::None);
    for (name, value) in [("_crown_x", crown_x), ("_crown_y", crown_y)] {
        if let Some(value) = value {
            me.set(name, sympify(&value));
        }
    }
    me.set("_shape_eqn", shape(me));
    let (point_loads, distributed) = (empty(), empty());
    me.set("_conc_loads", &point_loads);
    me.set("_distributed_loads", &distributed);
    let loads = [("concentrated", point_loads), ("distributed", distributed)];
    me.set("_loads", dict(loads));
    me.set("_loads_applied", empty());
    let supports = [("left", "hinge"), ("right", "hinge")];
    me.set("_supports", dict(supports));
    me.set("_member", Obj::None);
    me.set("_member_force", Obj::None);
    let zero = |name| (sym(name), 0);
    me.set(
        "_reaction_force",
        dict(["R_A_x", "R_A_y", "R_B_x", "R_B_y"].map(zero)),
    );
    me.set("_points_disc_x", Obj::Set(Rc::default()));
    me.set("_points_disc_y", Obj::Set(Rc::default()));
    for name in ["_moment_x", "_moment_y", "_load_x", "_load_y"] {
        me.set(name, empty());
    }
    no_functions(me);
    for name in ["_bending_moment", "_shear_force", "_axial_force"] {
        me.set(name, Obj::None);
    }
}

fn no_functions(me: &V) {
    for name in [
        "_moment_x_func",
        "_moment_y_func",
        "_load_x_func",
        "_load_y_func",
    ] {
        me.set(name, f("Piecewise", args![tup(args![0, true])]));
    }
}

fn new_shape(me: &V) {
    me.set("_shape_eqn", Obj::None);
    me.set("_shape_eqn", shape(me));
}

/// `Arch.get_shape_eqn`: the parabola through the crown and the supports.
fn shape(me: &V) -> V {
    let known = me.attr("_shape_eqn");
    if known.truthy() {
        return known;
    }
    let (x, y, c) = (sym("x"), sym("y"), sym("c"));
    let a = fk("Symbol", args!["a"], vec![("positive", Obj::Bool(false))]);
    let (x0, y0) = (me.attr("_crown_x"), me.attr("_crown_y"));
    let (left, right) = (me.attr("_left_support"), me.attr("_right_support"));
    let square = || (&x - &x0).pow(2);
    let at = |eq: &V, p: &V| eq.m("subs", args![dict([(&x, p.at(0)), (&y, p.at(1))])]);
    if x0.truthy() && y0.truthy() {
        let parabola = &a * square() + &y0 - &y;
        let solution = f("solve", args![at(&parabola, &left), a]);
        let parabola = solution.at(0) * square() + &y0;
        if parabola.m("subs", args![dict([(&x, right.at(0))])]) != right.at(1) {
            value_error(
                "provided coordinates of crown and supports are not consistent with parabolic arch",
            );
        }
        parabola
    } else if x0.truthy() {
        let parabola = &a * square() + &c - &y;
        let equations = tup(args![at(&parabola, &left), at(&parabola, &right)]);
        let solution = f("solve", args![equations, tup(args![a, c])]);
        if solution.len() < 2 || solution.at(&a) == 0 {
            value_error(
                "parabolic arch cannot be constructed with the provided coordinates, try providing crown_y",
            );
        }
        me.set("_crown_y", solution.at(&c));
        solution.at(&a) * square() + solution.at(&c)
    } else {
        raise(
            ErrorKind::KeyError,
            "'please provide crown_x to construct arch'",
        )
    }
}

/// `self.name.add(x)` for a set.
fn add_point(me: &V, name: &str, x: &V) {
    let mut points = me.attr(name).members();
    if !points.contains(x) {
        points.push(x.clone());
        set_points(me, name, points);
    }
}

fn set_points(me: &V, name: &str, points: Vec<V>) {
    let points = points.into_iter().map(|p| p.0).collect();
    me.set(name, Obj::Set(Rc::new(points)));
}

/// `self.name.remove(x)` for a set.
fn remove_point(me: &V, name: &str, x: &V) {
    let mut points = me.attr(name).members();
    let Some(at) = points.iter().position(|p| p == x) else {
        raise(ErrorKind::KeyError, x.repr());
    };
    points.remove(at);
    set_points(me, name, points);
}

/// `self.name[start] += value`, or `= value` if there is nothing there yet.
fn add(me: &V, name: &str, start: &V, value: V) {
    let d = me.attr(name);
    let value = if d.has(start) {
        d.at(start) + value
    } else {
        value
    };
    d.put(start, value);
}

/// `self.name[start] -= load*arm`, or `= -load*arm` if there is nothing
/// yet, for a load given by its factors. (`-a*b*c` and `-(a*b*c)` differ: a
/// number is multiplied into the first sum it meets.)
fn subtract(me: &V, name: &str, start: &V, load: &[V], arm: V) {
    let product = |first: V| load[1..].iter().fold(first, |a, b| a * b) * &arm;
    let d = me.attr(name);
    let value = if d.has(start) {
        d.at(start) - product(load[0].clone())
    } else {
        product(-&load[0])
    };
    d.put(start, value);
}

/// `Min(x, end) - start`, how much of a distributed load lies before `x`,
/// and the arm of that part about `x0`.
fn covered(start: &V, end: &V) -> (V, V) {
    let upto = f("Min", args![sym("x"), end]);
    let arm = sym("x0") - (start + &upto) / 2;
    (upto - start, arm)
}

fn apply_load(me: &V, order: &V, label: &V, start: &V, mag: &V, end: &V, angle: Option<Obj>) {
    let applied = me.attr("_loads_applied");
    if applied.has(label) {
        value_error("load with the given label already exists");
    }
    if *label == "A" || *label == "B" {
        value_error("cannot use the given label, reserved for supports");
    }
    if *order == 0 {
        if end.is_none() || end.cmp("<", start) {
            raise(ErrorKind::KeyError, "'provide end greater than start'");
        }
        let entries = [("start", start), ("end", end), ("f_y", mag)];
        me.attr("_distributed_loads").put(label, dict(entries));
        add_point(me, "_points_disc_y", start);
        let (length, arm) = covered(start, end);
        subtract(me, "_moment_y", start, &[mag.clone(), length.clone()], arm);
        add(me, "_load_y", start, mag * length);
        applied.put(label, "distributed");
    }
    if *order == -1 {
        let Some(angle) = angle.filter(|a| !matches!(a, Obj::None)) else {
            crate::parsing::eval::type_error("please provide direction of force");
        };
        let angle = sympify(&angle);
        let height = me.attr("_shape_eqn").m("subs", args![dict([("x", start)])]);
        let part = |name: &str| mag * f(name, args![f("rad", args![angle])]);
        let (f_x, f_y) = (part("cos"), part("sin"));
        let entries = [
            ("x", start),
            ("y", &height),
            ("f_x", &f_x),
            ("f_y", &f_y),
            ("mag", mag),
            ("angle", &angle),
        ];
        me.attr("_conc_loads").put(label, dict(entries));
        add_point(me, "_points_disc_x", start);
        add_point(me, "_points_disc_y", start);
        add(me, "_moment_x", start, &f_x * (sym("y") - height));
        add(me, "_load_x", start, f_x);
        let arm = sym("x0") - start;
        subtract(me, "_moment_y", start, std::slice::from_ref(&f_y), arm);
        add(me, "_load_y", start, f_y);
        applied.put(label, "concentrated");
    }
}

fn remove_load(me: &V, label: &V) {
    let applied = me.attr("_loads_applied");
    let change = |name: &str, start: &V, sign: &str, value: V| {
        let d = me.attr(name);
        d.put(start, d.at(start).op(sign, value));
    };
    let (even, point) = (me.attr("_distributed_loads"), me.attr("_conc_loads"));
    let removed = |load: V| {
        let text = |o: &V| crate::parsing::py_text(&o.0, false);
        crate::parsing::print(&format!("removed load {}: {}\n", text(label), text(&load)));
    };
    if even.has(label) {
        applied.pop(label);
        let load = even.at(label);
        let start = load.at("start");
        remove_point(me, "_points_disc_y", &start);
        let (length, arm) = covered(&start, &load.at("end"));
        let force = load.at("f_y") * length;
        change("_load_y", &start, "-", force.clone());
        change("_moment_y", &start, "+", force * arm);
        even.pop(label);
        removed(load);
    } else if point.has(label) {
        applied.pop(label);
        let load = point.at(label);
        let start = load.at("x");
        remove_point(me, "_points_disc_x", &start);
        remove_point(me, "_points_disc_y", &start);
        let (f_x, f_y) = (load.at("f_x"), load.at("f_y"));
        change("_moment_y", &start, "+", &f_y * (sym("x0") - &start));
        change("_moment_x", &start, "-", &f_x * (sym("y") - load.at("y")));
        change("_load_x", &start, "-", f_x);
        change("_load_y", &start, "-", f_y);
        point.pop(label);
        removed(load);
    } else {
        value_error("label not found");
    }
}

fn add_member(me: &V, y: &V) {
    let (crown_x, crown_y) = (me.attr("_crown_x"), me.attr("_crown_y"));
    let lowest = min(&[
        me.attr("_left_support").at(1),
        me.attr("_right_support").at(1),
    ]);
    if y.cmp(">", &crown_y) || y.cmp("<", &lowest) {
        value_error(&format!(
            "position of support must be between y={} and y={}",
            lowest.str(),
            crown_y.str()
        ));
    }
    let x = sym("x");
    let slope = f("diff", args![me.attr("_shape_eqn"), x]);
    let a = slope.m("subs", args![x, &crown_x + 1]) / 2;
    let x_diff = f("sqrt", args![(y - crown_y) / a]);
    me.set(
        "_member",
        tup(args![&crown_x + &x_diff, &crown_x - &x_diff, y]),
    );
}

/// `shear_force_at`, `bending_moment_at` and `axial_force_at`.
fn value_at(me: &V, name: &str, variable: &str, args: &mut Args) -> V {
    let dir = args.take("dir");
    // (any other keyword is ignored)
    args.kw.retain(|(k, _)| k == "pos");
    let [pos] = args.bind(["pos"], 0);
    let force = me.attr(name);
    match pos.filter(|p| !matches!(p, Obj::None)) {
        None => force,
        Some(pos) => match dir {
            Some(dir) => fk(
                "limit",
                args![force, sym(variable), pos],
                vec![("dir", dir)],
            ),
            None => force.m("subs", args![sym(variable), pos]),
        },
    }
}

fn solve(me: &V) {
    let (x, y, x0) = (&sym("x"), &sym("y"), &sym("x0"));
    let sorted = |name: &str| sorted_by(me.attr(name).members(), V::clone);
    let (points_x, points_y) = (sorted("_points_disc_x"), sorted("_points_disc_y"));
    no_functions(me);
    for (points, axis) in [(points_x, "x"), (points_y, "y")] {
        let names = [format!("_load_{axis}"), format!("_moment_{axis}")];
        let mut totals = [v(0), v(0)];
        for point in points {
            let cond = x.op(">=", &point);
            for (total, name) in totals.iter_mut().zip(&names) {
                *total = &*total + me.attr(name).at(&point);
                let function = format!("{name}_func");
                let pieces = args![
                    tup(args![*total, cond]),
                    tup(args![me.attr(&function), true])
                ];
                me.set(&function, f("Piecewise", pieces));
            }
        }
    }
    let (left, right) = (me.attr("_left_support"), me.attr("_right_support"));
    let (left_x, left_y) = (&left.at(0), &left.at(1));
    let (right_x, right_y) = (&right.at(0), &right.at(1));
    let (crown_x, crown_y) = (&me.attr("_crown_x"), &me.attr("_crown_y"));
    let subs = |e: V, x: &V, value: &V| e.m("subs", args![x, value]);
    // the moments of the loads up to `end` about a point
    let moment_y = |end: &V, about: &V| subs(subs(me.attr("_moment_y_func"), x, end), x0, about);
    let moment_x = |end: &V, about: &V| subs(subs(me.attr("_moment_x_func"), x, end), y, about);
    let moment_a = &(moment_y(right_x, left_x) + moment_x(right_x, left_y));
    let hinge_left = &(moment_y(crown_x, crown_x) + moment_x(crown_x, crown_y));
    let hinge_right = &(moment_y(right_x, crown_x) - moment_y(crown_x, crown_x)
        + moment_x(right_x, crown_y)
        - moment_x(crown_x, crown_y));
    let net_x = &subs(me.attr("_load_x_func"), x, right_x);
    let net_y = &subs(me.attr("_load_y_func"), x, right_x);
    let supports = me.attr("_supports");
    let roller = |side: &str| supports.at(side) == "roller";
    let (roller_left, roller_right) = (roller("left"), roller("right"));
    let member = me.attr("_member");
    if (roller_left || roller_right) && !member.truthy() {
        crate::parsing::print("member must be added if any of the supports is roller\n");
        return;
    }
    let [ax, ay, bx, by, t] = &["R_A_x", "R_A_y", "R_B_x", "R_B_y", "T"].map(sym);
    let eq = |lhs: V| f("Eq", args![lhs, 0]);
    let vertical = || eq(ay + by + net_y);
    let (width, rise) = (&(right_x - left_x), &(right_y - left_y));
    let equations: Vec<V> = if roller_left || roller_right {
        let height = &member.at(2);
        let above_both = height.cmp(">=", max(&[left_y.clone(), right_y.clone()]));
        let above_left = || height.cmp(">=", left_y);
        let above_right = || height.cmp(">=", right_y);
        // the moments about the crown of each half
        let half_left = || hinge_left + ay * (left_x - crown_x);
        let half_right = || hinge_right + by * (right_x - crown_x);
        let unset = || -> ! { not_ported("Arch.solve: a member below both supports") };
        if roller_left && roller_right {
            let [e4, e5] = if above_both {
                if *net_x != 0 {
                    value_error(
                        "net force in x direction not possible under the specified conditions",
                    );
                }
                [
                    by * width - bx * rise + moment_a,
                    half_right() + t * (height - crown_y),
                ]
            } else if above_left() {
                [by * width - t * (height - left_y) + moment_a, t + net_x]
            } else if above_right() {
                [by * width + t * (height - left_y) + moment_a, t - net_x]
            } else {
                unset()
            };
            vec![eq(ax.clone()), eq(bx.clone()), vertical(), eq(e4), eq(e5)]
        } else if roller_left {
            let [e2, e4, e5] = if above_both {
                [
                    bx + net_x,
                    by * width - bx * rise + moment_a,
                    half_left() - t * (height - crown_y),
                ]
            } else if above_left() {
                [
                    bx + t + net_x,
                    // (x of the left support, where y is meant)
                    by * width - bx * rise - t * (height - left_x) + moment_a,
                    half_left() - t * (height - crown_y),
                ]
            } else if height.cmp(">=", right_x) {
                [
                    bx - t + net_x,
                    half_left(),
                    moment_a + by * width - bx * rise + t * (height - left_y),
                ]
            } else {
                unset()
            };
            vec![eq(ax.clone()), eq(e2), vertical(), eq(e4), eq(e5)]
        } else {
            let (e2, e4, e5) = if above_both {
                (
                    ax + net_x,
                    half_right() + t * (height - crown_y),
                    eq(moment_a + by * width),
                )
            } else if above_left() {
                (
                    ax + t + net_x,
                    half_right(),
                    eq(moment_a - t * (height - left_y) + by * width),
                )
            } else if above_right() {
                let e5 = moment_a + t * (height - left_y) + by * width;
                (
                    ax - t + net_x,
                    half_right() + t * (height - crown_y),
                    // (SymPy forgets the right side, a TypeError)
                    f("Eq", args![e5]),
                )
            } else {
                unset()
            };
            vec![eq(bx.clone()), eq(e2), vertical(), eq(e4), e5]
        }
    } else {
        vec![
            eq(ax + bx + net_x),
            vertical(),
            eq(by * width - bx * rise + moment_a),
            eq(hinge_right + by * (right_x - crown_x) - bx * (right_y - crown_y)),
        ]
    };
    let mut unknowns = args![ax, ay, bx, by];
    if equations.len() == 5 {
        unknowns.push(t.0.clone());
    }
    let equations = equations.into_iter().map(|e| e.0).collect();
    let solution = f("solve", args![tup(equations), tup(unknowns)]);
    let reactions = me.attr("_reaction_force");
    for (symbol, _) in reactions.pairs() {
        reactions.put(&symbol, solution.at(&symbol));
    }
    let shape = me.attr("_shape_eqn");
    let bending = subs(me.attr("_moment_x_func"), x, x0) + subs(me.attr("_moment_y_func"), x, x0)
        - solution.at(ay) * (x0 - left_x)
        + solution.at(ax) * (shape.m("subs", args![dict([(x, x0)])]) - left_y);
    me.set("_bending_moment", -bending);
    let angle = f("atan", args![f("diff", args![shape, x])]);
    let (cos, sin) = (&f("cos", args![angle]), &f("sin", args![angle]));
    let fx = &(me.attr("_load_x_func") + solution.at(ax));
    let fy = &(me.attr("_load_y_func") + solution.at(ay));
    me.set("_axial_force", fx * cos + fy * sin);
    me.set("_shear_force", -fx * sin + fy * cos);
}
