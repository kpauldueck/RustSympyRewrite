//! `sympy.physics.continuum_mechanics.beam.Beam`.

use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::parsing::eval::{Args, type_error};
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{
    V, args, call, class, dict, f, max, or, sorted_by, sum, sym, sympify, tup, v,
};

const PIECEWISE: &str = "sympy.functions.elementary.piecewise.Piecewise";
const GEOMETRY: &str = "sympy.geometry.entity.GeometryEntity";
const MUL: &str = "sympy.core.mul.Mul";
const BEAM: &str = "sympy.physics.continuum_mechanics.beam.Beam";

fn value_error(message: &str) -> ! {
    raise(ErrorKind::ValueError, message)
}

fn none() -> V {
    v(Obj::None)
}

fn list() -> V {
    v(Obj::list(vec![]))
}

/// `SingularityFunction(x, a, n)`.
pub(super) fn singularity(x: &V, a: &V, n: &V) -> V {
    f("SingularityFunction", args![x, a, n])
}

pub(super) fn integrate(e: V, x: &V) -> V {
    f("integrate", args![e, x])
}

pub(super) fn subs(e: &V, x: &V, value: &V) -> V {
    e.m("subs", args![x, value])
}

fn limit(e: &V, x: &V, to: &V) -> V {
    f("limit", args![e, x, to])
}

/// `list(linsolve(equations, unknowns).args[0])`.
pub(super) fn first_solution(equations: Vec<V>, unknowns: Vec<V>) -> Vec<V> {
    f(
        "linsolve",
        args![equations, tup(unknowns.into_iter().map(|u| u.0).collect())],
    )
    .attr("args")
    .at(0)
    .items()
}

pub(super) fn property(me: &V, name: &str) -> Option<V> {
    Some(match name {
        "ild_rotation_jumps" => me.attr("_ild_rotations_jumps"),
        "bc_shear_force" | "bc_bending_moment" | "bc_slope" | "bc_deflection" => {
            conditions(me, &name[3..])
        }
        _ => me.attr(&format!("_{name}")),
    })
}

/// `self._boundary_conditions[kind]`.
fn conditions(me: &V, kind: &str) -> V {
    me.attr("_boundary_conditions").at(kind)
}

pub(super) fn set_property(owner: &str, me: &V, name: &str, value: &V) -> Option<()> {
    match (owner, name) {
        ("beam.Beam3D", "second_moment") => match &value.0 {
            Obj::List(_) => {
                let items: Vec<V> = value.items().iter().map(|x| sympify(&x.0)).collect();
                me.set("_second_moment", items);
            }
            _ => me.set("_second_moment", sympify(&value.0)),
        },
        ("beam.Beam", "second_moment") => {
            me.set("_cross_section", Obj::None);
            if value.is_a(GEOMETRY) {
                value_error("To update cross-section geometry use `cross_section` attribute");
            }
            me.set("_second_moment", sympify(&value.0));
        }
        ("beam.Beam", "cross_section") => {
            if value.truthy() {
                me.set(
                    "_second_moment",
                    value.m("second_moment_of_area", vec![]).at(0),
                );
            }
            me.set("_cross_section", value);
        }
        ("beam.Beam", "variable") => {
            if !value.is_a("sympy.core.symbol.Symbol") {
                type_error("The variable should be a Symbol object.");
            }
            me.set("_variable", value);
        }
        ("beam.Beam" | "beam.Beam3D", "length" | "area" | "elastic_modulus" | "shear_modulus") => {
            me.set(&format!("_{name}"), sympify(&value.0));
        }
        ("beam.Beam", "bc_shear_force" | "bc_bending_moment" | "bc_slope" | "bc_deflection") => {
            me.attr("_boundary_conditions").put(&name[3..], value)
        }
        _ => return None,
    }
    Some(())
}

pub(super) fn method(me: &V, name: &str, args: &mut Args) -> Option<V> {
    let default = |o: Option<Obj>, d: V| v(or(o, d));
    Some(match name {
        "__init__" => {
            let names = [
                "length",
                "elastic_modulus",
                "second_moment",
                "area",
                "variable",
                "base_char",
                "ild_variable",
            ];
            let [l, e, i, area, x, c, a] = args.bind(names, 3);
            let options = [
                default(area, sym("A")),
                default(x, sym("x")),
                default(c, v("C")),
                default(a, sym("a")),
            ];
            init(me, &v(l?), &v(e?), &v(i?), options);
            none()
        }
        "__str__" => {
            let section = me.attr("_cross_section");
            let shape = if section.truthy() {
                section
            } else {
                me.attr("_second_moment")
            };
            let sstr = |x: V| {
                crate::printing::str::sstr_obj(
                    &crate::printing::obj_from_py(&x.0),
                    Default::default(),
                )
            };
            v(format!(
                "Beam({}, {}, {})",
                sstr(me.attr("_length")),
                sstr(me.attr("_elastic_modulus")),
                sstr(shape)
            ))
        }
        "join" => {
            let [beam, via] = args.bind(["beam", "via"], 1);
            join(me, &v(beam?), &default(via, v("fixed")))
        }
        "apply_support" => {
            let [loc, kind] = args.bind(["loc", "type"], 1);
            apply_support(me, &sympify(&loc?), &default(kind, v("fixed")))
        }
        "_get_I" => {
            let [loc] = args.bind(["loc"], 1);
            second_moment_at(me, &v(loc?))
        }
        "apply_rotation_hinge" => {
            let [loc] = args.bind(["loc"], 1);
            apply_hinge(me, &sympify(&loc?), true)
        }
        "apply_sliding_hinge" => {
            let [loc] = args.bind(["loc"], 1);
            apply_hinge(me, &sympify(&loc?), false)
        }
        "apply_load" | "remove_load" => {
            let [value, start, order, end] = args.bind(["value", "start", "order", "end"], 3);
            let load = [sympify(&value?), sympify(&start?), sympify(&order?)];
            change_load(me, name == "apply_load", load, &default(end, none()));
            none()
        }
        "solve_for_reaction_loads" => {
            args.no_more_keywords();
            solve_for_reaction_loads(me, &reactions(args));
            none()
        }
        "solve_for_ild_reactions" => {
            let value = positional(args, 1).remove(0);
            solve_for_ild_reactions(me, &value, &reactions(args));
            none()
        }
        "solve_for_ild_shear" | "solve_for_ild_moment" => {
            let given = positional(args, 2);
            let solve = if name == "solve_for_ild_shear" {
                ild_shear
            } else {
                ild_moment
            };
            solve(me, &given[0], &given[1], &reactions(args));
            none()
        }
        _ => {
            let compute: fn(&V) -> V = match name {
                "shear_force" => shear_force,
                "bending_moment" => bending_moment,
                "slope" => slope,
                "deflection" => deflection,
                "max_shear_force" => |me| {
                    let curve = me.m("shear_force", vec![]);
                    max_force(me, &curve, &me.attr("_load"))
                },
                "max_bmoment" => |me| {
                    let curve = me.m("bending_moment", vec![]);
                    max_force(me, &curve, &me.m("shear_force", vec![]))
                },
                "point_cflexure" => point_cflexure,
                "max_deflection" => max_deflection,
                "shear_stress" => |me| me.m("shear_force", vec![]) / me.attr("_area"),
                _ => return super::plots::method(me, name, args),
            };
            let [] = args.bind([], 0);
            compute(me)
        }
    })
}

/// The first `n` arguments of a method that takes `*reactions` after them.
fn positional(args: &mut Args, n: usize) -> Vec<V> {
    if !args.kw.is_empty() || args.pos.len() < n {
        not_ported(format!("{} without its first arguments", args.name));
    }
    args.pos.drain(..n).map(V).collect()
}

fn reactions(args: &Args) -> Vec<V> {
    args.pos.iter().map(v).collect()
}

/// `Beam.__init__`.
pub(super) fn init(me: &V, length: &V, modulus: &V, second_moment: &V, options: [V; 4]) {
    let [area, variable, base_char, ild_variable] = options;
    me.set("length", length);
    me.set("elastic_modulus", modulus);
    if second_moment.is_a(GEOMETRY) {
        me.set("cross_section", second_moment);
    } else {
        me.set("cross_section", Obj::None);
        me.set("second_moment", second_moment);
    }
    me.set("variable", variable);
    me.set("ild_variable", ild_variable);
    me.set("_base_char", base_char);
    let kinds = ["deflection", "slope", "bending_moment", "shear_force"];
    me.set("_boundary_conditions", dict(kinds.map(|k| (k, list()))));
    me.set("_load", 0);
    me.set("area", area);
    for name in [
        "_applied_supports",
        "_applied_rotation_hinges",
        "_applied_sliding_hinges",
        "_rotation_hinge_symbols",
        "_sliding_hinge_symbols",
        "_support_as_loads",
        "_applied_loads",
    ] {
        me.set(name, list());
    }
    me.set("_reaction_loads", Obj::dict(vec![]));
    me.set("_ild_reactions", Obj::dict(vec![]));
    me.set("_ild_shear", 0);
    me.set("_ild_moment", 0);
    me.set("_original_load", 0);
    me.set("_joined_beam", false);
}

fn join(me: &V, beam: &V, via: &V) -> V {
    let x = me.attr("variable");
    let modulus = me.attr("elastic_modulus");
    let length = me.attr("length") + beam.attr("length");
    if modulus != beam.attr("elastic_modulus") {
        raise(
            ErrorKind::NotImplementedError,
            "Joining beams with different Elastic modulus is not implemented.",
        );
    }
    let mut second_moment = me.attr("second_moment");
    let other = beam.attr("second_moment");
    if second_moment != other {
        let pieces = args![
            tup(args![second_moment, x.op("<=", me.attr("length"))]),
            tup(args![other, x.op("<=", &length)])
        ];
        second_moment = f("Piecewise", pieces);
    }
    let hinge = *via == "hinge";
    if *via != "fixed" && !hinge {
        return none();
    }
    // (SymPy passes the variable as the area)
    let new = call(BEAM, args![length, modulus, second_moment, x], vec![]);
    new.set("_joined_beam", true);
    if hinge {
        new.m("apply_rotation_hinge", args![me.attr("length")]);
    }
    new
}

fn apply_support(me: &V, loc: &V, kind: &V) -> V {
    me.attr("_applied_supports").push(tup(args![loc, kind]));
    let load = sym(&format!("R_{}", loc.str()));
    me.m("apply_load", args![load, loc, -1]);
    let fixed = *kind != "pin" && *kind != "roller";
    let as_loads = me.attr("_support_as_loads");
    let moment = sym(&format!("M_{}", loc.str()));
    if fixed {
        me.m("apply_load", args![moment, loc, -2]);
    }
    me.attr("bc_deflection").push(tup(args![loc, 0]));
    if fixed {
        me.attr("bc_slope").push(tup(args![loc, 0]));
        as_loads.push(tup(args![moment, loc, -2, none()]));
    }
    as_loads.push(tup(args![load, loc, -1, none()]));
    if fixed {
        tup(args![load, moment])
    } else {
        load
    }
}

/// `Beam._get_I`: the second moment of the part that `loc` is on.
fn second_moment_at(me: &V, loc: &V) -> V {
    let i = me.attr("second_moment");
    if !i.is_a(PIECEWISE) {
        return i;
    }
    let args = i.attr("args").items();
    let piece = args
        .iter()
        .find(|p| loc.cmp("<=", p.at(1).attr("args").at(1)));
    piece.map_or_else(none, |p| p.at(0))
}

fn apply_hinge(me: &V, loc: &V, rotation: bool) -> V {
    let stiffness = me.attr("elastic_modulus") * second_moment_at(me, loc);
    let (letter, order) = if rotation { ("P", -3) } else { ("W", -4) };
    let [hinges, symbols, zero] = if rotation {
        [
            "_applied_rotation_hinges",
            "_rotation_hinge_symbols",
            "bc_bending_moment",
        ]
    } else {
        [
            "_applied_sliding_hinges",
            "_sliding_hinge_symbols",
            "bc_shear_force",
        ]
    };
    let jump = sym(&format!("{letter}_{}", loc.str()));
    me.attr(hinges).push(loc);
    me.attr(symbols).push(&jump);
    me.m("apply_load", args![stiffness * &jump, loc, order]);
    me.attr(zero).push(tup(args![loc, 0]));
    jump
}

/// `Beam.apply_load` and `Beam.remove_load`.
fn change_load(me: &V, apply: bool, [value, start, order]: [V; 3], end: &V) {
    let x = me.attr("variable");
    let loads = me.attr("_applied_loads");
    let entry = tup(args![value, start, order, end]);
    let change = |sign: &str, term: V| {
        for name in ["_load", "_original_load"] {
            me.set(name, me.attr(name).op(sign, &term));
        }
    };
    if apply {
        loads.push(&entry);
    } else if !loads.has(&entry) {
        value_error("No such load distribution exists on the beam object.");
    }
    change(
        if apply { "+" } else { "-" },
        &value * singularity(&x, &start, &order),
    );
    if !apply {
        loads.remove(entry);
    }
    if !end.truthy() {
        return;
    }
    if order.attr("is_negative").truthy() {
        value_error(
            "If 'end' is provided the 'order' of the load cannot be negative, i.e. 'end' is only valid for distributed loads.",
        );
    }
    // the load ends: subtract its Taylor series there
    let load = value * x.pow(&order);
    let Some(last) = order.expr().as_int().and_then(|i| i.as_i64()) else {
        not_ported("Beam._handle_end: an order that is no Integer");
    };
    for i in 0..=last {
        let slope = subs(&load.m("diff", args![x, i]), &x, &(end - &start));
        let term = slope * singularity(&x, end, &v(i)) / f("factorial", args![i]);
        change(if apply { "-" } else { "+" }, term);
    }
}

/// `sum(arg for arg in eqs.args if not any(num.is_infinite for num in arg.args))`.
fn finite_terms(e: &V) -> V {
    let infinite = |t: &V| {
        t.attr("args")
            .items()
            .iter()
            .any(|n| n.attr("is_infinite").truthy())
    };
    sum(e.attr("args").items().into_iter().filter(|t| !infinite(t)))
}

/// The boundary conditions of a kind, as `(position, value)`.
fn bounds(me: &V, kind: &str) -> Vec<(V, V)> {
    let bounds = conditions(me, kind).items();
    bounds.iter().map(|b| (b.at(0), b.at(1))).collect()
}

/// `curve.subs(x, position) - value` for the boundary conditions of a kind.
fn at_bounds(me: &V, kind: &str, x: &V, curve: &V) -> Vec<V> {
    let bounds = bounds(me, kind).into_iter();
    bounds
        .map(|(p, value)| subs(curve, x, &p) - value)
        .collect()
}

/// Solves for the integration constants, the reactions and the jumps, and
/// returns the last three as dicts.
fn solve_constants(me: &V, equations: Vec<V>, reactions: &[V]) -> [V; 3] {
    let rotations = me.attr("_rotation_hinge_symbols").items();
    let deflections = me.attr("_sliding_hinge_symbols").items();
    let mut unknowns = vec![sym("C3"), sym("C4")];
    for more in [reactions, &rotations, &deflections] {
        unknowns.extend_from_slice(more);
    }
    let mut solution = first_solution(equations, unknowns).into_iter().skip(2);
    [reactions, &rotations, &deflections]
        .map(|symbols| dict(symbols.iter().zip(solution.by_ref().take(symbols.len()))))
}

fn solve_for_reaction_loads(me: &V, reactions: &[V]) {
    let x = &me.attr("variable");
    let l = &me.attr("length");
    let shear = me.m("shear_force", vec![]);
    let moment = me.m("bending_moment", vec![]);
    let mut equations = vec![limit(&shear, x, l), limit(&moment, x, l)];
    for (kind, curve) in [("shear_force", &shear), ("bending_moment", &moment)] {
        equations.extend(at_bounds(me, kind, x, curve).iter().map(finite_terms));
    }
    let slope = integrate(moment, x) + sym("C3");
    equations.extend(at_bounds(me, "slope", x, &slope));
    let deflection = integrate(slope, x) + sym("C4");
    equations.extend(at_bounds(me, "deflection", x, &deflection));
    let solved = solve_constants(me, equations, reactions);
    let names = ["_reaction_loads", "_rotation_jumps", "_deflection_jumps"];
    for (name, value) in names.iter().zip(&solved) {
        me.set(name, value);
    }
    for value in solved {
        me.set("_load", me.attr("_load").m("subs", args![value]));
    }
}

fn shear_force(me: &V) -> V {
    -integrate(me.attr("load"), &me.attr("variable"))
}

fn bending_moment(me: &V) -> V {
    integrate(me.m("shear_force", vec![]), &me.attr("variable"))
}

/// `max_shear_force` and `max_bmoment`: where `|curve|` is largest, given
/// its derivative.
fn max_force(me: &V, curve: &V, derivative: &V) -> V {
    let x = &me.attr("variable");
    let mut places: Vec<V> = vec![];
    for term in curve.attr("args").items() {
        let factor = if term.is_a(MUL) {
            term.attr("args").at(-1)
        } else {
            term
        };
        let place = factor.attr("args").at(1);
        if !places.contains(&place) {
            places.push(place);
        }
    }
    let places = sorted_by(places, V::clone);
    let side = |to: &V, dir: &str| f("limit", args![curve, x, to, dir]);
    let mut intervals = vec![];
    let mut values: Vec<V> = vec![];
    for (i, s) in places.iter().enumerate() {
        if *s == 0 {
            continue;
        }
        // (the last one, before the first)
        let before = if i == 0 {
            &places[places.len() - 1]
        } else {
            &places[i - 1]
        };
        let found = catch_kind(ErrorKind::NotImplementedError, || {
            let nan = v(f64::NAN);
            let pieces = args![
                tup(args![nan, x.op("<=", before)]),
                tup(args![
                    derivative.m("rewrite", args![class(PIECEWISE)]),
                    x.op("<", s)
                ]),
                tup(args![nan, true])
            ];
            let mut points = f("solve", args![f("Piecewise", pieces), x]).items();
            let mut sizes: Vec<V> = points.iter().map(|p| subs(curve, x, p).abs()).collect();
            points.extend([before.clone(), s.clone()]);
            sizes.extend([side(before, "+").abs(), side(s, "-").abs()]);
            let largest = max(&sizes);
            let at = sizes.iter().position(|v| *v == largest);
            (points[at.expect("one of them")].clone(), largest)
        });
        if let Some((point, value)) = found {
            values.push(value);
            intervals.push(point);
            continue;
        }
        let (first, last) = (side(before, "+"), side(s, "-"));
        let middle = subs(curve, x, &((before + s) / 2));
        if middle == (&first + &last) / 2 && first != last {
            values.extend([first, last]);
            intervals.extend([before.clone(), s.clone()]);
        } else {
            values.push(last);
            intervals.push(f("Interval", args![before, s]));
        }
    }
    let values: Vec<V> = values.iter().map(V::abs).collect();
    let largest = max(&values);
    let at = values.iter().position(|v| *v == largest);
    tup(args![intervals[at.expect("one of them")], largest])
}

/// `e` on the beam, NaN outside, as a Piecewise.
pub(super) fn on_beam(me: &V, e: V) -> V {
    let x = me.attr("variable");
    let nan = v(f64::NAN);
    let pieces = args![
        tup(args![nan, x.op("<=", 0)]),
        tup(args![e, x.op("<", me.attr("length"))]),
        tup(args![nan, true])
    ];
    f("Piecewise", pieces).m("rewrite", args![class(PIECEWISE)])
}

/// `solve(curve, variable, domain=S.Reals)`.
pub(super) fn real_zeros(me: &V, curve: V) -> V {
    let reals = v(crate::sets::reals());
    crate::physics::pyval::fk(
        "solve",
        args![curve, me.attr("variable")],
        vec![("domain", reals.0)],
    )
}

fn point_cflexure(me: &V) -> V {
    let moment = me.m("bending_moment", vec![]);
    let terms = moment.attr("args").items().into_iter();
    let regular = sum(terms.filter(|t| !t.attr("args").at(1).attr("args").at(2).cmp("<", 0)));
    let curve = on_beam(me, regular);
    match crate::error::catch(|| real_zeros(me, curve)) {
        Ok(points) => points,
        Err(e)
            if e.kind == ErrorKind::NotImplementedError
                && e.message.contains("An expression is already zero when") =>
        {
            raise(
                ErrorKind::NotImplementedError,
                "This method cannot be used when a whole region of the bending moment line is equal to 0.",
            )
        }
        Err(e) => crate::error::reraise(e),
    }
}

/// The parts of a joined beam: each one's second moment and its end.
fn parts(second_moment: &V) -> Vec<(V, V)> {
    let args = second_moment.attr("args").items();
    args.iter()
        .map(|p| (p.at(0), p.at(1).attr("args").at(1)))
        .collect()
}

/// `value` from `start` up to `end` (or on, for the last part).
fn on_part(x: &V, value: V, start: &V, end: Option<&V>) -> V {
    let from = |a: &V| &value * singularity(x, a, &v(0));
    match end {
        Some(end) => from(start) - from(end),
        None => from(start),
    }
}

/// `integrate(e, (x, a, x))`.
fn integrate_from(e: V, x: &V, a: &V) -> V {
    f("integrate", args![e, tup(args![x, a, x])])
}

/// Whether the beam was joined from parts with their own second moments.
fn joined(me: &V, second_moment: &V) -> bool {
    second_moment.is_a(PIECEWISE) && me.attr("_joined_beam").truthy()
}

fn slope(me: &V) -> V {
    let x = &me.attr("variable");
    let modulus = &me.attr("elastic_modulus");
    let second_moment = &me.attr("second_moment");
    if conditions(me, "slope").len() == 0 {
        return f("diff", args![me.m("deflection", vec![]), x]);
    }
    let one = || v(crate::numbers::s::one());
    if joined(me, second_moment) {
        let parts = parts(second_moment);
        let (mut slope, mut before, mut start) = (v(0), v(0), v(0));
        for (i, (moment, end)) in parts.iter().enumerate() {
            let load = me.m("bending_moment", vec![]) / moment;
            let value = -one() / modulus * integrate_from(load, x, &start);
            let until = (i + 1 != parts.len()).then_some(end);
            slope = slope + on_part(x, before + &value, &start, until);
            before = subs(&value, x, end);
            start = end.clone();
        }
        return slope;
    }
    let c3 = sym("C3");
    let load = one() / (modulus * second_moment) * me.m("bending_moment", vec![]);
    let curve = -integrate(load, x) + &c3;
    let equations = at_bounds(me, "slope", x, &curve);
    let constants = f("linsolve", args![equations, c3]).items();
    let constant = constants_at(&constants, 0);
    curve.m("subs", args![dict([(c3, constant)])])
}

/// `constants[0][i]`.
fn constants_at(constants: &[V], i: i64) -> V {
    match constants.first() {
        Some(c) => c.at(i),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    }
}

/// The deflection of a beam joined from parts; `sign` is that of the slope.
fn joined_deflection(me: &V, sign: i64) -> V {
    let x = &me.attr("variable");
    let factor = v(crate::expr::Expr::integer(sign)) / me.attr("elastic_modulus");
    let parts = parts(&me.attr("second_moment"));
    let (mut slope, mut before, mut start, mut deflection) = (v(0), v(0), v(0), v(0));
    for (i, (moment, end)) in parts.iter().enumerate() {
        let load = me.m("bending_moment", vec![]) / moment;
        let slope_value = &factor * integrate_from(load, x, &start);
        let value = integrate_from(slope + &slope_value, x, &start);
        let until = (i + 1 != parts.len()).then_some(end);
        deflection = deflection + on_part(x, before + &value, &start, until);
        slope = subs(&slope_value, x, end);
        before = subs(&value, x, end);
        start = end.clone();
    }
    deflection
}

fn deflection(me: &V) -> V {
    let x = &me.attr("variable");
    let second_moment = &me.attr("second_moment");
    let stiffness = || me.attr("elastic_modulus") * second_moment;
    let one = || v(crate::numbers::s::one());
    let known = |kind| conditions(me, kind).len() != 0;
    let moment = || me.m("bending_moment", vec![]);
    let constant = |suffix: &str| f("symbols", args![me.attr("_base_char") + suffix]);
    match (known("deflection"), known("slope")) {
        (_, false) if joined(me, second_moment) => joined_deflection(me, -1),
        (false, false) => {
            let constants = constant("3:5");
            let twice = integrate(-integrate(moment(), x), x);
            one() / stiffness() * twice + constants.at(0) * x + constants.at(1)
        }
        (false, true) => integrate(me.m("slope", vec![]), x) + constant("4"),
        (true, false) => {
            let constants = constant("3:5");
            let (c3, c4) = (constants.at(0), constants.at(1));
            let slope = -integrate(moment(), x) + &c3;
            let curve = integrate(slope, x) + &c4;
            let equations = at_bounds(me, "deflection", x, &curve);
            let found = f("linsolve", args![equations, tup(args![c3, c4])]).items();
            let values = [(c3, constants_at(&found, 0)), (c4, constants_at(&found, 1))];
            one() / stiffness() * curve.m("subs", args![dict(values)])
        }
        (true, true) if joined(me, second_moment) => joined_deflection(me, 1),
        (true, true) => {
            let c4 = sym("C4");
            let curve = integrate(me.m("slope", vec![]), x) + &c4;
            let equations = at_bounds(me, "deflection", x, &curve);
            let found = f("linsolve", args![equations, c4]).items();
            curve.m("subs", args![dict([(c4, constants_at(&found, 0))])])
        }
    }
}

fn max_deflection(me: &V) -> V {
    let points = real_zeros(me, on_beam(me, me.m("slope", vec![]))).items();
    let curve = me.m("deflection", vec![]);
    let x = me.attr("variable");
    let sizes: Vec<V> = points.iter().map(|p| subs(&curve, &x, p).abs()).collect();
    if sizes.is_empty() {
        return none();
    }
    let largest = max(&sizes);
    let at = sizes.iter().position(|v| *v == largest);
    tup(args![points[at.expect("one of them")], largest])
}

/// `Beam._solve_for_ild_equations`: shear force and bending moment with a
/// moving load.
fn ild_equations(me: &V, value: &V) -> (V, V) {
    let x = &me.attr("variable");
    let moving = value * singularity(x, &me.attr("ild_variable"), &v(-1));
    let shear = -integrate(me.attr("_load") + moving, x);
    let moment = integrate(shear.clone(), x);
    (shear, moment)
}

fn solve_for_ild_reactions(me: &V, value: &V, reactions: &[V]) {
    let (shear, moment) = ild_equations(me, value);
    let (x, l) = (&me.attr("variable"), &me.attr("length"));
    let a = &me.attr("ild_variable");
    let sing = |at: &V, n: i64| singularity(a, at, &v(n));
    let zero = &v(0);
    let mut equations = vec![
        limit(&shear, x, l) - value * (sing(zero, 0) - sing(l, 0)),
        limit(&moment, x, l) - value * (l * sing(zero, 0) - sing(zero, 1) + sing(l, 1)),
    ];
    let flipped = |at: V, n: i64| singularity(&-a, &at, &v(n));
    for (p, val) in bounds(me, "shear_force") {
        let e = finite_terms(&(subs(&me.m("shear_force", vec![]), x, &p) - val));
        equations.push(e - value * (flipped(-p, 0) - flipped(v(0), 0)));
    }
    for (p, val) in bounds(me, "bending_moment") {
        let e = finite_terms(&(subs(&me.m("bending_moment", vec![]), x, &p) - val));
        equations.push(e - value * (&p * sing(zero, 0) - sing(zero, 1) + sing(&p, 1)));
    }
    let moving = |p: &V, power: i64, divisor: i64| {
        value * (flipped(v(0), 1) + p * flipped(v(0), 0)).pow(power) / divisor
    };
    let slope = integrate(moment, x) + sym("C3");
    for (p, val) in bounds(me, "slope") {
        equations.push(subs(&slope, x, &p) - val + moving(&p, 2, 2));
    }
    let deflection = integrate(slope, x) + sym("C4");
    for (p, val) in bounds(me, "deflection") {
        equations.push(subs(&deflection, x, &p) - val + moving(&p, 3, 6));
    }
    let names = [
        "_ild_reactions",
        "_ild_rotations_jumps",
        "_ild_deflection_jumps",
    ];
    let solved = solve_constants(me, equations, reactions);
    for (name, value) in names.iter().zip(solved) {
        me.set(name, value);
    }
}

/// Puts the solved reactions into a curve.
fn with_reactions(me: &V, curve: V, reactions: &[V]) -> V {
    let solved = me.attr("_ild_reactions");
    reactions
        .iter()
        .fold(curve, |c, r| subs(&c, r, &solved.at(r)))
}

fn ild_shear(me: &V, distance: &V, value: &V, reactions: &[V]) {
    let (x, l) = (&me.attr("variable"), &me.attr("length"));
    let a = &me.attr("ild_variable");
    let (shear, _) = ild_equations(me, value);
    let before = value - limit(&shear, x, distance);
    let after = limit(&shear, x, l) - limit(&shear, x, distance) - value;
    let before = with_reactions(me, before, reactions);
    let after = with_reactions(me, after, reactions);
    let zero = &v(0);
    let shear = &before
        - (&before - after) * singularity(a, distance, zero)
        - value * singularity(&-a, zero, zero)
        + value * singularity(a, l, zero);
    me.set("_ild_shear", shear);
}

fn ild_moment(me: &V, distance: &V, value: &V, reactions: &[V]) {
    let (x, l) = (&me.attr("variable"), &me.attr("length"));
    let a = &me.attr("ild_variable");
    let (_, moment) = ild_equations(me, value);
    let sing = |at: &V, n: i64| singularity(a, at, &v(n));
    let zero = &v(0);
    let load = |d: &V| value * (d * sing(zero, 0) - sing(zero, 1) + sing(d, 1));
    let before = load(distance) - limit(&moment, x, distance);
    let after = limit(&moment, x, l) - limit(&moment, x, distance) - load(l);
    let before = with_reactions(me, before, reactions);
    let after = with_reactions(me, after, reactions);
    me.set(
        "_ild_moment",
        &before - (&before - after) * sing(distance, 0),
    );
}
