//! `sympy.physics.continuum_mechanics.beam.Beam3D`.

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, dict, f, max, or, sum, sym, sympify, tup, v};

use super::beam::{first_solution, init, integrate, on_beam, real_zeros, singularity, subs};

fn none() -> V {
    v(Obj::None)
}

fn zeros() -> V {
    v(vec![0, 0, 0])
}

pub(super) fn method(me: &V, name: &str, args: &mut Args) -> Option<V> {
    Some(match name {
        "__init__" => {
            let names = [
                "length",
                "elastic_modulus",
                "shear_modulus",
                "second_moment",
                "area",
                "variable",
            ];
            let [l, e, g, i, area, x] = args.bind(names, 5);
            let x = v(or(x, sym("x")));
            // (SymPy passes the variable as the area, so it stays `x`)
            let options = [x, sym("x"), v("C"), sym("a")];
            init(me, &v(l?), &v(e?), &v(i?), options);
            me.set("shear_modulus", g?);
            me.set("area", area?);
            me.set("_load_vector", zeros());
            me.set("_moment_load_vector", zeros());
            me.set("_torsion_moment", Obj::dict(vec![]));
            me.set("_load_Singularity", zeros());
            me.set("_slope", zeros());
            me.set("_deflection", zeros());
            me.set("_angular_deflection", 0);
            none()
        }
        "apply_load" | "apply_moment_load" => {
            let [value, start, order, dir] = args.bind(["value", "start", "order", "dir"], 3);
            let load = [sympify(&value?), sympify(&start?), sympify(&order?)];
            apply_load(me, name == "apply_moment_load", &load, &v(or(dir, "y")));
            none()
        }
        "apply_support" => {
            let [loc, kind] = args.bind(["loc", "type"], 1);
            apply_support(me, &v(loc?), &v(or(kind, "fixed")));
            none()
        }
        "solve_for_reaction_loads" => {
            args.no_more_keywords();
            let reactions: Vec<V> = args.pos.iter().map(v).collect();
            solve_for_reaction_loads(me, &reactions);
            none()
        }
        _ => {
            let compute: fn(&V) -> V = match name {
                "polar_moment" => polar_moment,
                "shear_force" => shear_force,
                "axial_force" => |me| me.m("shear_force", vec![]).at(0),
                "shear_stress" => |me| {
                    let area = me.attr("_area");
                    let forces = me.m("shear_force", vec![]).items();
                    v(forces.iter().map(|q| q / &area).collect::<Vec<V>>())
                },
                "axial_stress" => |me| me.m("axial_force", vec![]) / me.attr("_area"),
                "bending_moment" => bending_moment,
                "torsional_moment" => |me| me.m("bending_moment", vec![]).at(0),
                "solve_for_torsion" => solve_for_torsion,
                "solve_slope_deflection" => solve_slope_deflection,
                "slope" => |me| me.attr("_slope"),
                "deflection" => |me| me.attr("_deflection"),
                "angular_deflection" => |me| me.attr("_angular_deflection"),
                "max_shear_force" => {
                    |me| largest(me, &me.m("shear_force", vec![]), &me.attr("_load_vector"))
                }
                "max_bending_moment" | "max_bmoment" => |me| {
                    let derivatives = me.m("shear_force", vec![]);
                    largest(me, &me.m("bending_moment", vec![]), &derivatives)
                },
                "max_deflection" => {
                    |me| largest(me, &me.m("deflection", vec![]), &me.m("slope", vec![]))
                }
                _ => return None,
            };
            let [] = args.bind([], 0);
            compute(me)
        }
    })
}

fn polar_moment(me: &V) -> V {
    let i = me.attr("second_moment");
    match i.0 {
        Obj::List(_) => sum(i.items()),
        _ => 2 * i,
    }
}

/// `max_shear_force`, `max_bending_moment` and `max_deflection`: where the
/// absolute value of each component is largest, given their derivatives.
fn largest(me: &V, curves: &V, derivatives: &V) -> V {
    let x = &me.attr("variable");
    let length = me.attr("length");
    let of = |i: i64| {
        let curve = curves.at(i);
        if !curve.truthy() {
            return tup(args![0, 0]);
        }
        let mut points = real_zeros(me, on_beam(me, derivatives.at(i))).items();
        points.extend([v(0), length.clone()]);
        let sizes: Vec<V> = points.iter().map(|p| subs(&curve, x, p).abs()).collect();
        let size = max(&sizes);
        let at = sizes.iter().position(|v| *v == size);
        tup(args![points[at.expect("one of them")], size])
    };
    v((0..3).map(of).collect::<Vec<V>>())
}

/// `self.name[i] += value`.
fn add(me: &V, name: &str, i: i64, value: V) {
    let vector = me.attr(name);
    vector.put(i, vector.at(i) + value);
}

/// `apply_load` and `apply_moment_load`.
fn apply_load(me: &V, moment: bool, [value, start, order]: &[V; 3], dir: &V) {
    let i = if *dir == "x" {
        0
    } else if *dir == "y" {
        1
    } else {
        2
    };
    let (point, vector) = if moment {
        (-2, "_moment_load_vector")
    } else {
        (-1, "_load_vector")
    };
    if *order != point {
        add(me, vector, i, value.clone());
    } else if moment && i == 0 {
        let torsion = me.attr("_torsion_moment");
        let before = if torsion.has(start) {
            torsion.at(start) + value
        } else {
            value.clone()
        };
        torsion.put(start, before);
    }
    // (SymPy adds every moment load to the first component)
    let term = value * singularity(&me.attr("variable"), start, order);
    add(me, "_load_Singularity", if moment { 0 } else { i }, term);
}

fn apply_support(me: &V, loc: &V, kind: &V) {
    let load = sym(&format!("R_{}", loc.str()));
    let fixed = *kind != "pin" && *kind != "roller";
    let reaction = if fixed {
        let moment = sym(&format!("M_{}", loc.str()));
        v(vec![load.clone(), moment])
    } else {
        load.clone()
    };
    me.attr("_reaction_loads").put(load, reaction);
    me.attr("bc_deflection").push(tup(args![loc, zeros()]));
    if fixed {
        me.attr("bc_slope").push(tup(args![loc, zeros()]));
    }
}

fn solve_for_reaction_loads(me: &V, reactions: &[V]) {
    let x = &me.attr("variable");
    let l = me.attr("length");
    let loads = me.attr("_load_Singularity").items().into_iter();
    let shears: Vec<V> = loads.map(|q| integrate(q, x)).collect();
    let moments: Vec<V> = shears.iter().map(|q| integrate(q.clone(), x)).collect();
    for (shear, moment) in shears.iter().zip(&moments) {
        let has = |e: &V, r: &V| e.m("has", args![r]).truthy();
        let here: Vec<V> = reactions
            .iter()
            .filter(|r| has(shear, r) || has(moment, r))
            .cloned()
            .collect();
        if here.is_empty() {
            continue;
        }
        let at_end = |e: &V| f("limit", args![e, x, l]);
        let solution = first_solution(vec![at_end(shear), at_end(moment)], here.clone());
        let known = me.attr("_reaction_loads");
        for (key, value) in here.iter().zip(&solution) {
            if known.has(key) && *value != known.at(key) {
                raise(
                    ErrorKind::ValueError,
                    format!(
                        "Ambiguous solution for {} in different directions.",
                        key.str()
                    ),
                );
            }
        }
        for (key, value) in here.iter().zip(solution) {
            known.put(key, value);
        }
    }
}

fn shear_force(me: &V) -> V {
    let x = me.attr("variable");
    let loads = me.attr("_load_vector").items();
    v(loads.iter().map(|q| integrate(-q, &x)).collect::<Vec<V>>())
}

fn bending_moment(me: &V) -> V {
    let x = &me.attr("variable");
    let m = me.attr("_moment_load_vector");
    let shear = me.m("shear_force", vec![]);
    v(vec![
        integrate(-m.at(0), x),
        integrate(-m.at(1) + shear.at(2), x),
        integrate(-m.at(2) - shear.at(1), x),
    ])
}

fn solve_for_torsion(me: &V) -> V {
    let x = &me.attr("variable");
    // (SymPy sorts a copy: the points stay in the order they came)
    let points = me.attr("_torsion_moment").pairs();
    let mut total = points.iter().fold(v(0), |a, (_, moment)| a + moment);
    let Some((first, _)) = points.first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let piecewise = |pieces: Vec<(V, V)>| {
        let pieces = pieces.iter().map(|(e, c)| tup(args![e, c]).0);
        f("Piecewise", pieces.collect())
    };
    let mut torque = piecewise(vec![
        (total.clone(), x.op("<=", first)),
        (v(0), x.op(">=", first)),
    ]);
    for pair in points.windows(2) {
        let [(before, moment), (point, _)] = pair else {
            unreachable!("windows of two")
        };
        total = total - moment;
        torque = torque
            + piecewise(vec![
                (v(0), x.op("<=", before)),
                (total.clone(), x.op("<=", point)),
                (v(0), x.op(">=", point)),
            ]);
    }
    let integral = f("integrate", args![torque]);
    let stiffness = me.attr("shear_modulus") * me.m("polar_moment", vec![]);
    me.set("_angular_deflection", integral / stiffness);
    none()
}

fn solve_slope_deflection(me: &V) -> V {
    let x = &me.attr("variable");
    let (e, g) = (&me.attr("elastic_modulus"), me.attr("shear_modulus"));
    let i = me.attr("second_moment");
    let (i_y, i_z) = match i.0 {
        Obj::List(_) => (i.at(0), i.at(1)),
        _ => (i.clone(), i),
    };
    let area = &me.attr("_area");
    let l = me.attr("length");
    let load = me.attr("_load_vector");
    let moment = me.attr("_moment_load_vector");
    let of_x = |name: &str| {
        let function = f("Function", args![name]);
        V(crate::parsing::dispatch::call(
            &function.0,
            args![x],
            vec![],
        ))
    };
    let (defl, theta) = (&of_x("defl"), &of_x("theta"));
    let derivative = |e: V| f("Derivative", args![e, x]);
    let (c1, c2, c_i) = (&sym("C1"), &sym("C2"), &sym("C_i"));
    let solve = |equation: V, of: Option<&V>| {
        let mut args = args![f("Eq", args![equation, 0])];
        args.extend(of.map(|o| o.0.clone()));
        f("dsolve", args).attr("args").at(1)
    };
    // the constants that make `curve` zero at both ends
    let ends = |curve: &V, a: &V, b: &V| {
        let equations = vec![subs(curve, x, &v(0)), subs(curve, x, &l)];
        let found = f("linsolve", args![equations, a, b]).attr("args").at(0);
        let values = [found.at(0), found.at(1)];
        (
            curve.m("subs", args![dict([(a, &values[0]), (b, &values[1])])]),
            values,
        )
    };
    let (deflection, slope) = (me.attr("_deflection"), me.attr("_slope"));

    let equation = derivative(e * area * derivative(defl.clone())) + load.at(0);
    let (def_x, _) = ends(&solve(equation, Some(defl)), c1, c2);
    let slope_x = def_x.m("diff", args![x]);
    deflection.put(0, def_x);
    slope.put(0, slope_x);

    let equation = derivative(e * i_z * derivative(theta.clone()))
        + (integrate(-load.at(1), x) + c_i)
        + moment.at(2);
    let (slope_z, _) = ends(&solve(equation, None), c1, c2);
    let shear = &(g * area);
    let equation = shear * derivative(defl.clone()) + load.at(1) * x - c_i - shear * &slope_z;
    let (def_y, constants) = ends(&solve(equation, Some(defl)), c1, c_i);
    deflection.put(1, def_y);
    slope.put(2, subs(&slope_z, c_i, &constants[1]));

    let equation = derivative(e * i_y * derivative(theta.clone()))
        + (integrate(load.at(2), x) - c_i)
        + moment.at(1);
    let (slope_y, _) = ends(&solve(equation, None), c1, c2);
    let equation = shear * derivative(defl.clone()) + load.at(2) * x - c_i + shear * &slope_y;
    let (def_z, constants) = ends(&solve(equation, None), c1, c_i);
    deflection.put(2, def_z);
    slope.put(1, subs(&slope_y, c_i, &constants[1]));
    none()
}
