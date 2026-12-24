//! `sympy.physics.continuum_mechanics.cable.Cable`.

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, dict, f, fk, max, min, sorted_by, sym, sympify, tup, v};

fn value_error(message: &str) -> ! {
    raise(ErrorKind::ValueError, message)
}

pub(super) fn method(me: &V, name: &str, args: &mut Args) -> Option<V> {
    match name {
        "__init__" => {
            let [a, b] = args.bind(["support_1", "support_2"], 2);
            init(me, &v(a?), &v(b?));
        }
        "tension_at" => {
            let [x] = args.bind(["x"], 1);
            return Some(tension_at(me, &v(x?)));
        }
        "apply_length" => {
            let [length] = args.bind(["length"], 1);
            apply_length(me, &v(length?));
        }
        "change_support" => {
            let [label, support] = args.bind(["label", "new_support"], 2);
            change_support(me, &v(label?), &v(support?));
        }
        "apply_load" => {
            let [order, load] = args.bind(["order", "load"], 2);
            apply_load(me, &v(order?), &v(load?));
        }
        "remove_loads" => {
            args.no_more_keywords();
            args.pos.iter().for_each(|i| remove_load(me, &v(i)));
        }
        "solve" => {
            args.no_more_keywords();
            solve(me, &args.pos);
        }
        _ => return None,
    }
    Some(v(Obj::None))
}

fn init(me: &V, first: &V, second: &V) {
    let list = || v(Obj::list(vec![]));
    let empty = || v(Obj::dict(vec![]));
    me.set("_left_support", list());
    me.set("_right_support", list());
    me.set("_supports", empty());
    me.set("_support_labels", list());
    me.set(
        "_loads",
        dict([("distributed", empty()), ("point_load", empty())]),
    );
    me.set("_loads_position", empty());
    me.set("_length", 0);
    me.set("_reaction_loads", empty());
    me.set("_tension", empty());
    me.set("_lowest_x_global", sympify(&v(0).0));
    me.set("_lowest_y_global", sympify(&v(0).0));
    me.set("_cable_eqn", Obj::None);
    me.set("_tension_func", Obj::None);
    if first.at(0) == second.at(0) {
        value_error("Supports can not have the same label");
    }
    if first.at(1) == second.at(1) {
        value_error("Supports can not be at the same location");
    }
    let point = |s: &V| {
        let p = [sympify(&s.at(1).0), sympify(&s.at(2).0)];
        me.attr("_supports").put(s.at(0), p.to_vec());
        p
    };
    let (a, b) = (point(first), point(second));
    let order = if first.at(1).cmp("<", second.at(1)) {
        [(a, first), (b, second)]
    } else {
        [(b, second), (a, first)]
    };
    set_supports(me, &order[0].0, &order[1].0);
    for (_, support) in &order {
        me.attr("_support_labels").push(support.at(0));
    }
    no_reactions(me);
}

/// Fills `_left_support` and `_right_support`.
fn set_supports(me: &V, left: &[V; 2], right: &[V; 2]) {
    for (name, point) in [("_left_support", left), ("_right_support", right)] {
        point.iter().for_each(|c| me.attr(name).push(c));
    }
}

/// `Symbol('R_' + label + '_x')`.
fn reaction(label: &V, axis: &str) -> V {
    let name = v("R_") + label + "_" + axis;
    sym(&name.str())
}

fn no_reactions(me: &V) {
    for label in me.attr("_support_labels").items() {
        for axis in ["x", "y"] {
            me.attr("_reaction_loads").put(reaction(&label, axis), 0);
        }
    }
}

fn tension_at(me: &V, x: &V) -> V {
    if !me.attr("_tension").has("distributed") {
        value_error("No distributed load added or solve method not called");
    }
    if x.cmp(">", me.attr("_right_support").at(0)) || x.cmp("<", me.attr("_left_support").at(0)) {
        value_error("The value of x should be between the two supports");
    }
    let at = x - me.attr("_lowest_x_global");
    let tension = me.attr("_tension").at("distributed");
    tension.m("subs", args![dict([(sym("X"), at)])])
}

fn apply_length(me: &V, length: &V) {
    let (left, right) = (me.attr("_left_support"), me.attr("_right_support"));
    let square = |i: i64| (left.at(i) - right.at(i)).pow(2);
    if length.cmp("<", (square(0) - square(1)).pow(0.5)) {
        value_error("length should not be less than the distance between the supports");
    }
    me.set("_length", length);
}

fn change_support(me: &V, label: &V, support: &V) {
    let supports = me.attr("_supports");
    let labels = me.attr("_support_labels");
    if !supports.has(label) {
        value_error("No support exists with the given label");
    }
    let other = supports.at(labels.at((labels.index(label) as i64 + 1) % 2));
    let other = [other.at(0), other.at(1)];
    let new = [sympify(&support.at(1).0), sympify(&support.at(2).0)];
    let xs = [new[0].clone(), other[0].clone()];
    // (the keys: SymPy compares the first letter of each label)
    for l in me.attr("_loads_position").items() {
        if l.at(0).cmp(">=", max(&xs)) || l.at(0).cmp("<=", min(&xs)) {
            value_error("The change in support will throw an existing load out of range");
        }
    }
    supports.pop(label);
    for name in ["_left_support", "_right_support", "_reaction_loads"] {
        me.attr(name).clear();
    }
    labels.remove(label);
    supports.put(support.at(0), new.to_vec());
    if other[0].cmp("<", &new[0]) {
        set_supports(me, &other, &new);
        labels.push(support.at(0));
    } else {
        set_supports(me, &new, &other);
        let labels = labels.0.as_list();
        labels.borrow_mut().insert(0, support.at(0).0);
    }
    no_reactions(me);
}

fn apply_load(me: &V, order: &V, load: &V) {
    let loads = me.attr("_loads");
    let positions = me.attr("_loads_position");
    let label = || load.at(0);
    let number = |i: i64| sympify(&load.at(i).0);
    if *order == -1 {
        if loads.at("distributed").len() != 0 {
            value_error("Distributed load already exists");
        }
        if loads.at("point_load").has(label()) {
            value_error("Label already exists");
        }
        let (x, y) = (number(1), number(2));
        if x.cmp(">", me.attr("_right_support").at(0)) || x.cmp("<", me.attr("_left_support").at(0))
        {
            value_error("The load should be positioned between the supports");
        }
        let load = vec![number(3), number(4)];
        loads.at("point_load").put(label(), load);
        positions.put(label(), vec![x, y]);
    } else if *order == 0 {
        if positions.len() != 0 {
            value_error("Point load(s) already exist");
        }
        if loads.at("distributed").has(label()) {
            value_error("Label already exists");
        }
        loads.at("distributed").put(label(), number(1));
    } else {
        value_error("Order should be either -1 or 0");
    }
}

fn remove_load(me: &V, label: &V) {
    let loads = me.attr("_loads");
    let positions = me.attr("_loads_position");
    let missing = || -> ! {
        let message = v("Error removing load ") + label + ": no such load exists";
        value_error(&message.str())
    };
    if positions.len() == 0 {
        if !loads.at("distributed").has(label) {
            missing();
        }
        // (a misspelt key in SymPy)
        loads.at("disrtibuted").pop(label);
    }
    if !loads.at("point_load").has(label) {
        missing();
    }
    loads.at("point_load").pop(label);
    positions.pop(label);
}

fn solve(me: &V, args: &[Obj]) {
    if me.attr("_loads_position").len() != 0 {
        solve_point_loads(me);
    } else if me.attr("_loads").at("distributed").len() != 0 {
        solve_distributed(me, args);
    }
}

/// A point load: where it is and its parts.
struct Point {
    label: V,
    x: V,
    y: V,
    /// `magnitude*cos(angle)`.
    f_x: V,
    f_y: V,
}

fn solve_point_loads(me: &V) {
    let (left, right) = (me.attr("_left_support"), me.attr("_right_support"));
    let labels = me.attr("_support_labels");
    let positions = me.attr("_loads_position");
    let sorted = sorted_by(
        positions
            .pairs()
            .into_iter()
            .map(|(l, p)| tup(args![l, p]))
            .collect(),
        |item| item.at(1).at(0),
    );
    let points: Vec<Point> = sorted
        .iter()
        .map(|item| {
            let load = me.attr("_loads").at("point_load").at(item.at(0));
            let part = |name| {
                let angle = v(crate::numbers::s::pi()) * load.at(1) / 180;
                load.at(0) * f(name, args![angle])
            };
            Point {
                label: item.at(0),
                x: item.at(1).at(0),
                y: item.at(1).at(1),
                f_x: part("cos"),
                f_y: part("sin"),
            }
        })
        .collect();
    me.attr("_tension").clear();
    let trig = |name: &str, angle: &V| f(name, args![angle]);
    let distance =
        |ax: V, ay: V, bx: &V, by: &V| f("sqrt", args![(ax - bx).pow(2) + (ay - by).pow(2)]);
    // the tension that balances a moment about a support, over its arm
    let arm = |support: &V, p: &Point, angle: &V| {
        (support.at(1) - &p.y).abs() * trig("cos", angle)
            + (support.at(0) - &p.x).abs() * trig("sin", angle)
    };
    let (mut from_left, mut from_right) = (v(0), v(0));
    let (mut f_x, mut f_y) = (v(0), v(0));
    me.set("_length", 0);
    let mut function = vec![];
    let x = sym("x");
    for (i, p) in points.iter().enumerate() {
        let before = match i.checked_sub(1).map(|j| &points[j]) {
            Some(q) => distance(q.x.clone(), q.y.clone(), &p.x, &p.y),
            None => distance(left.at(0), left.at(1), &p.x, &p.y),
        };
        me.set("_length", me.attr("_length") + before);
        let next = points.get(i + 1);
        if next.is_none() {
            let last = distance(right.at(0), right.at(1), &p.x, &p.y);
            me.set("_length", me.attr("_length") + last);
        }
        from_left = from_left + &p.f_x * (left.at(1) - &p.y).abs();
        from_left = from_left + &p.f_y * (left.at(0) - &p.x).abs();
        f_x = f_x + &p.f_x;
        f_y = f_y + &p.f_y;
        // (the first letter of the support's label)
        let to = next.map_or_else(|| labels.at(1).at(0), |n| n.label.clone());
        let label = sym(&(&p.label + "_" + to).str());
        let (x1, y1) = match next {
            Some(n) => (n.x.clone(), n.y.clone()),
            None => (right.at(0), right.at(1)),
        };
        let angle = f("atan", args![(y1 - &p.y) / (&x1 - &p.x)]);
        let tension = -&from_left / arm(&left, p, &angle);
        me.attr("_tension").put(label, &tension);
        function.push(tup(args![tension, x.op("<=", x1)]));
        from_right = from_right + &p.f_x * (right.at(1) - &p.y).abs();
        from_right = from_right + &p.f_y * (right.at(0) - &p.x).abs();
    }
    let p = &points[0];
    let label = sym(&(labels.at(0).at(0) + "_" + &p.label).str());
    let angle = -f("atan", args![(&p.y - left.at(1)) / (&p.x - left.at(0))]);
    let tension = -from_right / arm(&right, p, &angle);
    me.attr("_tension").put(label, &tension);
    function.insert(0, tup(args![tension, x.op("<=", &p.x)]));
    let function = function.into_iter().map(|p| p.0).collect();
    me.set("_tension_func", f("Piecewise", function));
    let angle = v(crate::numbers::s::pi()) / 2 - angle;
    let reactions = me.attr("_reaction_loads");
    let label = labels.at(0);
    let r_x = -trig("sin", &angle) * &tension;
    let r_y = trig("cos", &angle) * &tension;
    reactions.put(reaction(&label, "x"), &r_x);
    reactions.put(reaction(&label, "y"), &r_y);
    let label = labels.at(1);
    reactions.put(reaction(&label, "x"), -(f_x + r_x));
    reactions.put(reaction(&label, "y"), -(f_y + r_y));
}

fn solve_distributed(me: &V, args: &[Obj]) {
    let Some(lowest_x) = args.first().map(sympify) else {
        value_error("Provide the lowest point of the cable");
    };
    let (left, right) = (me.attr("_left_support"), me.attr("_right_support"));
    me.set("_lowest_x_global", &lowest_x);
    let a = fk("Symbol", args!["a"], vec![("positive", Obj::Bool(true))]);
    let row = |p: &V| vec![(p.at(0) - &lowest_x).pow(2), v(1), p.at(1)];
    let m = f("Matrix", args![vec![row(&left), row(&right)]]);
    let solutions = f("linsolve", args![m, tup(args![a, sym("c")])]).items();
    let Some(solution) = solutions.first().filter(|s| s.at(0) != 0) else {
        value_error("The lowest point is inconsistent with the supports");
    };
    let a = solution.at(0);
    let c = solution.at(1) + solution.at(0) * lowest_x.pow(2);
    let b = -2 * solution.at(0) * &lowest_x;
    let lowest_y = solution.at(1);
    me.set("_lowest_y_global", &lowest_y);
    let x = sym("X");
    let y = a * (&x + &lowest_x).pow(2) + b * (&x + &lowest_x) + c - &lowest_y;
    let force = me.attr("_loads").at("distributed").pairs()[0].1.clone();
    let horizontal = force * (right.at(0) - &lowest_x).pow(2) / (2 * (right.at(1) - &lowest_y));
    let tension = me.attr("_tension");
    tension.clear();
    let slope = f("diff", args![y, x]);
    let angle = f("atan", args![slope]);
    tension.put("distributed", horizontal / f("cos", args![angle]));
    let labels = me.attr("_support_labels");
    for (i, support) in [(0, &left), (1, &right)] {
        for (axis, name) in [("x", "cos"), ("y", "sin")] {
            let at = slope.m("subs", args![x, support.at(0) - &lowest_x]);
            let part = f(name, args![f("atan", args![at])]);
            // (the left support's tension for both)
            let value = tension_at(me, &left.at(0)) * part;
            me.attr("_reaction_loads")
                .put(reaction(&labels.at(i), axis), value);
        }
    }
}
