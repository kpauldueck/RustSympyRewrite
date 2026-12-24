//! Differential tests against SymPy: replays `oracle/diff/core_mechanics.json`
//! (`sympy.physics.mechanics`; see `oracle/gen_diff_mechanics.py`, whose
//! systems are built here in the same steps).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::parsing::{Obj, dispatch};

const MECHANICS: &str = "sympy.physics.mechanics";
const VECTOR: &str = "sympy.physics.vector";

fn int(n: i64) -> Obj {
    to_obj(&Value::Int(n.into()))
}

/// `path(*args, **kwargs)`.
fn call(path: &str, args: Vec<Obj>, kwargs: Vec<(&str, Obj)>) -> Obj {
    let name = path.rsplit('.').next().expect("a name");
    let class = name.starts_with(|c: char| c.is_ascii_uppercase());
    let kwargs = kwargs.into_iter().map(|(k, v)| (k.to_string(), v));
    dispatch::call(&dispatch::object(path, class), args, kwargs.collect())
}

fn mechanics(name: &str, args: Vec<Obj>) -> Obj {
    call(&format!("{MECHANICS}.{name}"), args, vec![])
}

fn method(o: &Obj, name: &str, args: Vec<Obj>) -> Obj {
    dispatch::method(o, name, args, vec![])
}

fn attr(o: &Obj, name: &str) -> Obj {
    dispatch::attribute(o, name)
}

fn mul(a: &Obj, b: &Obj) -> Obj {
    dispatch::binary("*", a, b)
}

fn add(a: &Obj, b: &Obj) -> Obj {
    dispatch::binary("+", a, b)
}

fn symbol(name: &str) -> Obj {
    Obj::Expr(rsympy_core::symbol::symbol(name))
}

fn dynamic(name: &str) -> Obj {
    let path = format!("{VECTOR}.functions.dynamicsymbols");
    call(&path, vec![Obj::str(name)], vec![])
}

/// `x.diff(t)`.
fn dt(x: &Obj) -> Obj {
    method(x, "diff", vec![symbol("t")])
}

fn matrix(rows: usize, cols: usize, entries: Vec<Obj>) -> Obj {
    let args = vec![int(rows as i64), int(cols as i64), Obj::list(entries)];
    call("sympy.matrices.dense.MutableDenseMatrix", args, vec![])
}

/// The answer as plain values.
fn show(o: &Obj) -> Value {
    match o {
        Obj::Matrix(_) => {
            let shape = dispatch::iterate(&attr(o, "shape"));
            let all = shape.into_iter().chain(dispatch::iterate(o));
            Value::Tuple(all.map(|x| to_value(&x)).collect())
        }
        Obj::Tuple(v) => Value::Tuple(v.iter().map(show).collect()),
        Obj::List(v) => Value::Tuple(v.borrow().iter().map(show).collect()),
        Obj::Dict(d) => {
            let pair = |(k, x): &(Obj, Obj)| Value::Tuple(vec![show(k), show(x)]);
            Value::Tuple(d.borrow().iter().map(pair).collect())
        }
        _ => to_value(o),
    }
}

fn flag(v: &Vector, name: &str, default: bool) -> bool {
    v.params
        .get(name)
        .map_or(default, |x| x.as_bool().expect("a flag"))
}

/// The parameter as a `str`, or `None`.
fn string(v: &Vector, name: &str) -> Obj {
    match v.params.get(name).and_then(|x| x.as_str()) {
        Some(s) => Obj::str(s),
        None => Obj::None,
    }
}

const ATTRIBUTES: [&str; 4] = ["mass_matrix", "forcing", "mass_matrix_full", "forcing_full"];

/// `kane(...)` of the generator: the method, the bodies and the loads.
fn kane(v: &Vector, exprs: Vec<Obj>) -> (Obj, Obj, Obj) {
    let [q1, q2, u1, u2, u3, f] = ["q1", "q2", "u1", "u2", "u3", "f"].map(dynamic);
    let [m, l, g, k, i] = ["m", "l", "g", "k", "i"].map(symbol);
    let aux = flag(v, "aux", false);
    let dependent = flag(v, "dependent", false);
    let point = |n: &str| call(&format!("{VECTOR}.point.Point"), vec![Obj::str(n)], vec![]);

    let frame = format!("{VECTOR}.frame.ReferenceFrame");
    let n = call(&frame, vec![Obj::str("N")], vec![]);
    let (nz, ny) = (attr(&n, "z"), attr(&n, "y"));
    let amounts = Obj::list(vec![q1.clone(), nz.clone()]);
    let a = method(
        &n,
        "orientnew",
        vec![Obj::str("A"), Obj::str("Axis"), amounts],
    );
    let ax = attr(&a, "x");
    method(&a, "set_ang_vel", vec![n.clone(), mul(&u1, &nz)]);
    let o = point("O");
    let slip = if aux { mul(&u3, &ny) } else { int(0) };
    method(&o, "set_vel", vec![n.clone(), slip]);
    let p = method(&o, "locatenew", vec![Obj::str("P"), mul(&q2, &ax)]);
    method(&p, "set_vel", vec![a.clone(), mul(&u2, &ax)]);
    method(&p, "v1pt_theory", vec![o.clone(), n.clone(), a.clone()]);
    let c = method(&o, "locatenew", vec![Obj::str("C"), mul(&l, &ax)]);
    method(&c, "v2pt_theory", vec![o, n.clone(), a.clone()]);
    let inertia = mechanics("inertia.inertia", vec![a.clone(), int(0), i.clone(), i]);
    let rod = mechanics(
        "rigidbody.RigidBody",
        vec![
            Obj::str("rod"),
            c.clone(),
            a.clone(),
            mul(&int(2), &m),
            Obj::tuple(vec![inertia, c]),
        ],
    );
    let bead = mechanics(
        "particle.Particle",
        vec![Obj::str("bead"), p.clone(), m.clone()],
    );
    let kd = if dependent || exprs.is_empty() {
        let minus = |a: &Obj, b: &Obj| dispatch::binary("-", a, b);
        vec![minus(&dt(&q1), &u1), minus(&dt(&q2), &u2)]
    } else {
        exprs.clone()
    };
    let solver = match string(v, "solver") {
        Obj::None => Obj::str("LU"),
        s => s,
    };
    let mut kwargs = vec![
        ("kd_eqs", Obj::list(kd)),
        ("explicit_kinematics", Obj::Bool(flag(v, "explicit", true))),
        ("kd_eqs_solver", solver.clone()),
        ("constraint_solver", solver),
    ];
    if aux {
        kwargs.push(("u_auxiliary", Obj::list(vec![u3])));
    }
    let mut speeds = vec![u1, u2];
    if dependent {
        let u2 = speeds.pop().expect("two speeds");
        kwargs.push(("u_dependent", Obj::list(vec![u2])));
        kwargs.push(("velocity_constraints", Obj::list(exprs.clone())));
        if flag(v, "acceleration", false) {
            let acceleration = Obj::list(vec![dt(&exprs[0])]);
            kwargs.push(("acceleration_constraints", acceleration));
        }
    }
    let coordinates = Obj::list(vec![q1.clone(), q2]);
    let km = call(
        &format!("{MECHANICS}.kane.KanesMethod"),
        vec![n, coordinates, Obj::list(speeds)],
        kwargs,
    );
    let loads = if flag(v, "loads", true) {
        let weight = mul(&mul(&m, &g), &ny);
        let force = dispatch::binary("-", &mul(&f, &ax), &weight);
        let torque = mul(&mul(&dispatch::unary("-", &k), &q1), &nz);
        Obj::list(vec![
            mechanics("loads.Force", vec![p, force]),
            mechanics("loads.Torque", vec![a, torque]),
        ])
    } else {
        Obj::None
    };
    (km, Obj::list(vec![rod, bead]), loads)
}

/// `dict(map(tuple, pairs))`.
fn to_dict(pairs: &[Obj]) -> Obj {
    let pair = |p: &Obj| {
        let p = dispatch::iterate(p);
        (p[0].clone(), p[1].clone())
    };
    Obj::dict(pairs.iter().map(pair).collect())
}

fn replay_kane(v: &Vector, mut args: Vec<Obj>) -> Value {
    let kind = v.param_str("call");
    let point = (kind == "linearize").then(|| dispatch::iterate(&args.remove(0)));
    let (km, bodies, loads) = kane(v, args);
    if kind == "early" {
        let name = v.param_str("name");
        return show(&match name {
            "mass_matrix" | "forcing" | "auxiliary_eqs" => attr(&km, name),
            _ => method(&km, name, vec![]),
        });
    }
    let fr = method(&km, "kanes_equations", vec![bodies, loads]);
    show(&match kind {
        "equations" => {
            let mut out = dispatch::iterate(&fr);
            out.extend(ATTRIBUTES.map(|n| attr(&km, n)));
            if flag(v, "aux", false) {
                out.push(attr(&km, "auxiliary_eqs"));
            }
            out.push(method(&km, "kindiffdict", vec![]));
            Obj::list(out)
        }
        "rhs" => method(&km, "rhs", vec![string(v, "method")]),
        _ => {
            let point = point.expect("a point");
            let (one, two) = point.split_at(point.len() / 2);
            let kwargs = vec![
                (
                    "op_point".to_string(),
                    Obj::list(vec![to_dict(one), to_dict(two)]),
                ),
                ("A_and_B".to_string(), Obj::Bool(flag(v, "a_and_b", false))),
            ];
            dispatch::method(&km, "linearize", vec![], kwargs)
        }
    })
}

fn replay_lagrange(v: &Vector, mut args: Vec<Obj>) -> Value {
    let kind = v.param_str("call");
    let point = (kind == "solve").then(|| dispatch::iterate(&args.remove(0)));
    let [q1, q2, f] = ["q1", "q2", "f"].map(dynamic);
    let [m, g, k] = ["m", "g", "k"].map(symbol);
    let (qd1, qd2) = (dt(&q1), dt(&q2));
    let n = call(
        &format!("{VECTOR}.frame.ReferenceFrame"),
        vec![Obj::str("N")],
        vec![],
    );
    let (nx, ny) = (attr(&n, "x"), attr(&n, "y"));
    let o = call(
        &format!("{VECTOR}.point.Point"),
        vec![Obj::str("O")],
        vec![],
    );
    let position = add(&mul(&q1, &nx), &mul(&q2, &ny));
    let p = method(&o, "locatenew", vec![Obj::str("P"), position]);
    let velocity = add(&mul(&qd1, &nx), &mul(&qd2, &ny));
    method(&p, "set_vel", vec![n.clone(), velocity]);
    let mut kwargs = vec![];
    if !args.is_empty() {
        let name = if flag(v, "holonomic", true) {
            "hol_coneqs"
        } else {
            "nonhol_coneqs"
        };
        kwargs.push((name, Obj::list(args)));
    }
    if flag(v, "force", false) {
        let drag = mul(&mul(&k, &qd2), &ny);
        let force = dispatch::binary("-", &mul(&f, &nx), &drag);
        let force = Obj::tuple(vec![p, force]);
        kwargs.push(("forcelist", Obj::list(vec![force])));
        kwargs.push(("frame", n));
    }
    let square = |x: &Obj| dispatch::binary("**", x, &int(2));
    let speed = add(&square(&qd1), &square(&qd2));
    let kinetic = dispatch::binary("/", &mul(&m, &speed), &int(2));
    let l = add(&kinetic, &mul(&mul(&m, &g), &q1));
    let lm = call(
        &format!("{MECHANICS}.lagrange.LagrangesMethod"),
        vec![l, Obj::list(vec![q1.clone(), q2.clone()])],
        kwargs,
    );
    let eom = method(&lm, "form_lagranges_equations", vec![]);
    show(&match kind {
        "equations" => {
            let mut out = vec![eom];
            out.extend(ATTRIBUTES.map(|n| attr(&lm, n)));
            out.push(attr(&lm, "lam_vec"));
            Obj::list(out)
        }
        "rhs" => method(&lm, "rhs", vec![string(v, "method")]),
        "solve" => method(
            &lm,
            "solve_multipliers",
            vec![to_dict(&point.expect("a point")), string(v, "sol_type")],
        ),
        _ => {
            let list = |x: &[&Obj]| Obj::list(x.iter().map(|x| (*x).clone()).collect());
            // q_ind, qd_ind, q_dep, qd_dep
            let parts = match v.param_str("split") {
                "none" => [list(&[&q1, &q2]), list(&[&qd1, &qd2]), list(&[]), list(&[])],
                "some" => [list(&[&q2]), list(&[&qd2]), list(&[&q1]), list(&[&qd1])],
                "speeds" => [list(&[&q1, &q2]), list(&[&qd2]), list(&[]), list(&[&qd1])],
                _ => [list(&[&q2]), list(&[&qd2]), list(&[&q2]), list(&[&qd2])],
            };
            method(&lm, "linearize", parts.to_vec())
        }
    })
}

fn replay(v: &Vector) -> Value {
    let mut args: Vec<Obj> = v.args.iter().map(to_obj).collect();
    match v.op.as_str() {
        "inv" => {
            let n = (args.len() as f64).sqrt() as usize;
            args.remove(0);
            show(&method(
                &matrix(n, n, args),
                "inv",
                vec![string(v, "method")],
            ))
        }
        "linear" => show(&call(
            "sympy.solvers.solveset.linear_eq_to_matrix",
            args,
            vec![],
        )),
        "permutation" => show(&mechanics("linearize.permutation_matrix", args)),
        "validate" => {
            let aux = args.pop().expect("three arguments");
            let path = format!("{MECHANICS}.functions._validate_coordinates");
            show(&call(&path, args, vec![("u_auxiliary", aux)]))
        }
        "kane" => replay_kane(v, args),
        _ => replay_lagrange(v, args),
    }
}

#[test]
fn mechanics_matches_sympy() {
    // (23 need `simplify` or `Expr.equals`)
    run_partial("mechanics", 23, replay);
}
