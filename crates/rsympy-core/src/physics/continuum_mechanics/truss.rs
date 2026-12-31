//! `sympy.physics.continuum_mechanics.truss.Truss`.

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, f, min, sym, sympify, tup, v};

fn value_error(message: &str) -> ! {
    raise(ErrorKind::ValueError, message)
}

pub(super) fn method(me: &V, name: &str, args: &mut Args) -> Option<V> {
    let each: fn(&V, &V) = match name {
        "add_node" => add_node,
        "remove_node" => remove_node,
        "add_member" => add_member,
        "remove_member" => remove_member,
        "change_node_label" => change_node_label,
        "change_member_label" => change_member_label,
        "apply_load" => apply_load,
        "remove_load" => remove_load,
        "apply_support" => apply_support,
        "remove_support" => remove_support,
        "__init__" | "solve" => {
            let [] = args.bind([], 0);
            if name == "solve" {
                solve(me)
            } else {
                init(me)
            }
            return Some(v(Obj::None));
        }
        _ => return None,
    };
    args.no_more_keywords();
    for i in &args.pos {
        each(me, &v(i));
    }
    Some(v(Obj::None))
}

fn init(me: &V) {
    let list = || Obj::list(vec![]);
    let dict = || Obj::dict(vec![]);
    for (name, value) in [
        ("_nodes", list()),
        ("_members", dict()),
        ("_loads", dict()),
        ("_supports", dict()),
        ("_node_labels", list()),
        ("_node_positions", list()),
        ("_node_position_x", list()),
        ("_node_position_y", list()),
        ("_nodes_occupied", dict()),
        ("_member_lengths", dict()),
        ("_reaction_loads", dict()),
        ("_internal_forces", dict()),
        ("_node_coordinates", dict()),
    ] {
        me.set(name, value);
    }
}

fn add_node(me: &V, i: &V) {
    let (label, x, y) = (i.at(0), sympify(&i.at(1).0), sympify(&i.at(2).0));
    let coordinates = me.attr("_node_coordinates");
    let position = v(vec![&x, &y]);
    if coordinates.has(&label) {
        value_error("Node needs to have a unique label");
    }
    if coordinates.pairs().iter().any(|(_, p)| *p == position) {
        value_error("A node already exists at the given position");
    }
    me.attr("_nodes").push(tup(args![label, x, y]));
    me.attr("_node_labels").push(&label);
    me.attr("_node_positions").push(tup(args![x, y]));
    me.attr("_node_position_x").push(x);
    me.attr("_node_position_y").push(y);
    coordinates.put(label, position);
}

fn remove_node(me: &V, label: &V) {
    let coordinates = me.attr("_node_coordinates");
    if !coordinates.has(label) {
        value_error("No such node exists in the truss");
    }
    let labels = me.attr("_node_labels");
    let last = labels.items().iter().rposition(|l| l == label);
    let i = last.expect("a node has a label") as i64;
    let (x, y) = (
        me.attr("_node_position_x").at(i),
        me.attr("_node_position_y").at(i),
    );
    for (_, member) in me.attr("_members").pairs() {
        if *label == member.at(0) || *label == member.at(1) {
            value_error("The given node already has member attached to it");
        }
    }
    me.attr("_nodes").remove(tup(args![label, x, y]));
    labels.remove(label);
    me.attr("_node_positions").remove(tup(args![x, y]));
    me.attr("_node_position_x").remove(x);
    me.attr("_node_position_y").remove(y);
    for name in ["_loads", "_supports"] {
        let d = me.attr(name);
        if d.has(label) {
            d.pop(label);
        }
    }
    coordinates.pop(label);
}

/// The distance between two nodes as `add_member` and `solve` write it.
fn distance(a: &V, b: &V) -> V {
    let square = |i: i64| (a.at(i) - b.at(i)).pow(2);
    f("sqrt", args![square(0) + square(1)])
}

fn add_member(me: &V, i: &V) {
    let (label, start, end) = (i.at(0), i.at(1), i.at(2));
    let coordinates = me.attr("_node_coordinates");
    let members = me.attr("_members");
    let occupied = me.attr("_nodes_occupied");
    if !coordinates.has(&start) || !coordinates.has(&end) || start == end {
        value_error("The start and end points of the member must be unique nodes");
    }
    if members.has(&label) {
        value_error("A member with the same label already exists for the truss");
    }
    let pair = tup(args![start, end]);
    if occupied.has(&pair) && occupied.at(&pair).truthy() {
        value_error("A member already exists between the two nodes");
    }
    members.put(&label, vec![&start, &end]);
    me.attr("_member_lengths").put(
        &label,
        distance(&coordinates.at(&end), &coordinates.at(&start)),
    );
    occupied.put(pair, true);
    occupied.put(tup(args![end, start]), true);
    me.attr("_internal_forces").put(label, 0);
}

fn remove_member(me: &V, label: &V) {
    let members = me.attr("_members");
    if !members.has(label) {
        value_error("No such member exists in the Truss");
    }
    let member = members.at(label);
    let occupied = me.attr("_nodes_occupied");
    occupied.pop(tup(args![member.at(0), member.at(1)]));
    occupied.pop(tup(args![member.at(1), member.at(0)]));
    members.pop(label);
    me.attr("_member_lengths").pop(label);
    me.attr("_internal_forces").pop(label);
}

/// `Symbol('R_' + str(label) + '_x')`.
fn reaction(label: &V, axis: &str) -> V {
    sym(&reaction_name(label, axis))
}

fn reaction_name(label: &V, axis: &str) -> String {
    format!("R_{}_{axis}", label.str())
}

/// Takes the reaction out of the first load in this direction.
fn drop_reaction(me: &V, label: &V, loads: &V, direction: i64, axis: &str) {
    for load in loads.items() {
        if load.at(1) == direction {
            load.put(0, load.at(0) - reaction(label, axis));
            if load.at(0) == 0 {
                me.attr("_loads").at(label).remove(load);
            }
            break;
        }
    }
}

fn change_node_label(me: &V, i: &V) {
    let (label, new) = (&i.at(0), &i.at(1));
    let coordinates = me.attr("_node_coordinates");
    if !coordinates.has(label) {
        value_error("No such node exists for the Truss");
    }
    if coordinates.has(new) {
        value_error("A node with the given label already exists");
    }
    let nodes = me.attr("_nodes");
    let (labels, supports) = (me.attr("_node_labels"), me.attr("_supports"));
    let (loads, reactions) = (me.attr("_loads"), me.attr("_reaction_loads"));
    for i in 0..nodes.len() as i64 {
        let node = nodes.at(i);
        if node.at(0) != *label {
            continue;
        }
        let at = nodes.index(tup(args![label, node.at(1), node.at(2)])) as i64;
        nodes.put(at, tup(args![new, node.at(1), node.at(2)]));
        labels.put(labels.index(node.at(0)) as i64, new);
        coordinates.put(new, coordinates.at(label));
        coordinates.pop(label);
        if supports.has(node.at(0)) {
            supports.put(new, supports.at(node.at(0)));
            supports.pop(node.at(0));
        }
        if supports.has(new) {
            let pinned = supports.at(new) == "pinned";
            if pinned {
                let name = |label, axis| reaction_name(label, axis);
                if reactions.has(name(label, "x")) && reactions.has(name(label, "y")) {
                    for axis in ["x", "y"] {
                        reactions.put(name(new, axis), reactions.at(name(label, axis)));
                    }
                    for axis in ["x", "y"] {
                        reactions.pop(name(label, axis));
                    }
                }
            }
            if pinned || supports.at(new) == "roller" {
                // the same list under both labels until the old one goes
                loads.put(new, loads.at(label));
                drop_reaction(me, label, &loads.at(new), 90, "y");
                if pinned {
                    drop_reaction(me, label, &loads.at(new), 0, "x");
                }
                // (SymPy forgets the tuple: it reads three loads)
                let axes: &[(&str, i64)] = if pinned {
                    &[("x", 0), ("y", 90)]
                } else {
                    &[("y", 90)]
                };
                for &(axis, direction) in axes {
                    let load = args![new, reaction(new, axis), direction];
                    me.m("apply_load", load);
                }
                loads.pop(label);
            }
        } else if loads.has(label) {
            loads.put(new, loads.at(label));
            loads.pop(label);
        }
        let occupied = me.attr("_nodes_occupied");
        for (_, member) in me.attr("_members").pairs() {
            let end = if member.at(0) == node.at(0) {
                0
            } else if member.at(1) == node.at(0) {
                1
            } else {
                continue;
            };
            member.put(end, new);
            let other = member.at(1 - end);
            let pairs = [
                (args![new, other], args![label, other]),
                (args![other, new], args![other, label]),
            ];
            let order = if end == 0 { [0, 1] } else { [1, 0] };
            for i in order {
                occupied.put(tup(pairs[i].0.clone()), true);
            }
            for i in order {
                occupied.pop(tup(pairs[i].1.clone()));
            }
        }
    }
}

fn change_member_label(me: &V, i: &V) {
    let (label, new) = (&i.at(0), &i.at(1));
    let members = me.attr("_members");
    if !members.has(label) {
        value_error("No such member exists for the Truss");
    }
    let member = members.at(label);
    members.put(new, vec![member.at(0), member.at(1)]);
    members.pop(label);
    for name in ["_member_lengths", "_internal_forces"] {
        let d = me.attr(name);
        d.put(new, d.at(label));
        d.pop(label);
    }
}

/// The location, magnitude and direction of a load.
fn load(i: &V) -> (V, V) {
    let (magnitude, direction) = (i.at(1), i.at(2));
    (
        i.at(0),
        v(vec![sympify(&magnitude.0), sympify(&direction.0)]),
    )
}

fn apply_load(me: &V, i: &V) {
    let (location, load) = load(i);
    let loads = me.attr("_loads");
    if !me.attr("_node_coordinates").has(&location) {
        value_error("Load must be applied at a known node");
    }
    if loads.has(&location) {
        loads.at(location).push(load);
    } else {
        loads.put(location, vec![load]);
    }
}

fn remove_load(me: &V, i: &V) {
    let (location, load) = load(i);
    let loads = me.attr("_loads");
    if !me.attr("_node_coordinates").has(&location) {
        value_error("Load must be removed from a known node");
    }
    let here = loads.at(&location);
    if !here.has(&load) {
        value_error("No load of this magnitude and direction has been applied at this node");
    }
    here.remove(load);
    if here.len() == 0 {
        loads.pop(location);
    }
}

/// The load that a support puts on its node.
fn support_load(location: &V, axis: &str) -> V {
    let direction = if axis == "x" { 0 } else { 90 };
    tup(args![location, reaction(location, axis), direction])
}

fn apply_support(me: &V, i: &V) {
    let (location, kind) = (i.at(0), i.at(1));
    if !me.attr("_node_coordinates").has(&location) {
        value_error("Support must be added on a known node");
    }
    let supports = me.attr("_supports");
    let (pinned, roller) = (kind == "pinned", kind == "roller");
    if !supports.has(&location) {
        if pinned {
            apply_load(me, &support_load(&location, "x"));
        }
        if pinned || roller {
            apply_load(me, &support_load(&location, "y"));
        }
    } else if supports.at(&location) == "pinned" {
        if roller {
            remove_load(me, &support_load(&location, "x"));
        }
    } else if supports.at(&location) == "roller" && pinned {
        apply_load(me, &support_load(&location, "x"));
    }
    supports.put(location, kind);
}

fn remove_support(me: &V, location: &V) {
    if !me.attr("_node_coordinates").has(location) {
        value_error("No such node exists in the Truss");
    }
    let supports = me.attr("_supports");
    if !supports.has(location) {
        value_error("No support has been added to the given node");
    }
    let kind = supports.at(location);
    if kind == "pinned" {
        remove_load(me, &support_load(location, "x"));
    }
    if kind == "pinned" || kind == "roller" {
        remove_load(me, &support_load(location, "y"));
    }
    supports.pop(location);
}

/// `Truss.solve`: the method of joints as one linear system.
fn solve(me: &V) {
    let nodes = me.attr("_nodes").items();
    let (supports, loads) = (me.attr("_supports"), me.attr("_loads"));
    let members = me.attr("_members").pairs();
    let kinds: Vec<Option<bool>> = nodes
        .iter()
        .map(|n| {
            let kind = supports.has(n.at(0)).then(|| supports.at(n.at(0)))?;
            if kind == "pinned" {
                Some(true)
            } else {
                (kind == "roller").then_some(false)
            }
        })
        .collect();
    let count: usize = kinds.iter().flatten().map(|p| 1 + usize::from(*p)).sum();
    let size = 2 * nodes.len();
    if size != members.len() + count {
        value_error("The given truss cannot be solved");
    }
    let mut coefficients = vec![vec![v(0); size]; size];
    let load_matrix = f("zeros", args![size as i64, 1]);
    for (i, node) in nodes.iter().enumerate() {
        let (label, row) = (node.at(0), 2 * i as i64);
        if !loads.has(&label) {
            continue;
        }
        for load in loads.at(&label).items() {
            if load.at(0) == reaction(&label, "x") || load.at(0) == reaction(&label, "y") {
                continue;
            }
            for (row, name) in [(row, "cos"), (row + 1, "sin")] {
                let angle = v(crate::numbers::s::pi()) * load.at(1) / 180;
                let part = load.at(0) * f(name, args![angle]);
                load_matrix.put(row, load_matrix.at(row) - part);
            }
        }
    }
    let mut col = 0;
    let mut add = |row: usize, col: usize, x: V| {
        coefficients[row][col] = &coefficients[row][col] + x;
    };
    for (i, kind) in kinds.iter().enumerate() {
        match kind {
            Some(true) => {
                add(2 * i, col, v(1));
                add(2 * i + 1, col + 1, v(1));
                col += 2;
            }
            Some(false) => {
                add(2 * i + 1, col, v(1));
                col += 1;
            }
            None => {}
        }
    }
    let coordinates = me.attr("_node_coordinates");
    let labels = me.attr("_node_labels");
    for (_, member) in &members {
        let (start, end) = (member.at(0), member.at(1));
        let (a, b) = (coordinates.at(&start), coordinates.at(&end));
        let length = distance(&a, &b);
        let (start, end) = (labels.index(start), labels.index(end));
        add(2 * start, col, (b.at(0) - a.at(0)) / &length);
        add(2 * start + 1, col, (b.at(1) - a.at(1)) / &length);
        add(2 * end, col, (a.at(0) - b.at(0)) / &length);
        add(2 * end + 1, col, (a.at(1) - b.at(1)) / &length);
        col += 1;
    }
    let forces = f("Matrix", args![coefficients]).pow(-1) * load_matrix;
    let reactions = v(Obj::dict(vec![]));
    me.set("_reaction_loads", &reactions);
    // (the types themselves, not their subclasses)
    let symbolic = |x: &V| ["Symbol", "Mul", "Add"].contains(&x.type_name().as_str());
    let mut smallest = v(f64::INFINITY);
    for node in &nodes {
        if loads.has(node.at(0)) {
            for load in loads.at(node.at(0)).items() {
                if !symbolic(&load.at(0)) {
                    smallest = min(&[smallest, load.at(0)]);
                }
            }
        }
    }
    for j in 0..size as i64 {
        let force = forces.at(j);
        if !symbolic(&force) && (force / &smallest).abs().cmp("<", 1e-10) {
            forces.put(j, 0);
        }
    }
    let mut i = 0;
    let mut next = || {
        i += 1;
        forces.at(i - 1)
    };
    for (node, kind) in nodes.iter().zip(&kinds) {
        let label = node.at(0);
        if *kind == Some(true) {
            reactions.put(reaction_name(&label, "x"), next());
        }
        if kind.is_some() {
            reactions.put(reaction_name(&label, "y"), next());
        }
    }
    for (label, _) in &members {
        me.attr("_internal_forces").put(label, next());
    }
}
