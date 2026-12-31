//! `sympy.physics.mechanics.models`: sample systems with their
//! `KanesMethod`.

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::{Args, index, type_error};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::loads::{FRAME, POINT};
use crate::physics::mechanics::particle::PARTICLE;
use crate::physics::mechanics::system::KANE;
use crate::physics::pyval::{V, args, call, f, tup, v};
use crate::physics::vector::functions::{dynamicsymbols, time};

/// `symbols(names)`.
fn symbols(names: &str) -> Vec<V> {
    f("symbols", args![names]).items()
}

/// `dynamicsymbols(names)` for a range of names.
fn functions(names: &str) -> Vec<V> {
    V(dynamicsymbols(names)).items()
}

fn new(path: &str, args: Vec<Obj>) -> V {
    call(path, args, vec![])
}

fn count(n: Option<Obj>) -> i64 {
    n.map_or(Some(1), |n| index(&n).and_then(|i| i.as_i64()))
        .unwrap_or_else(|| type_error("the number of bodies must be an integer"))
}

fn is_true(o: Option<Obj>, default: bool) -> bool {
    o.map_or(default, |o| matches!(o, Obj::Bool(true)))
}

fn kanes_method(
    frame: &V,
    q: Vec<V>,
    u: Vec<V>,
    kd_eqs: Vec<V>,
    particles: Vec<V>,
    forces: Vec<V>,
) -> Obj {
    let kwargs = vec![
        ("q_ind", v(q).0),
        ("u_ind", v(u).0),
        ("kd_eqs", v(kd_eqs).0),
    ];
    let kane = call(KANE, args![frame], kwargs);
    kane.m("kanes_equations", args![particles, forces]);
    kane.0
}

/// `multi_mass_spring_damper(n=1, apply_gravity=False,
/// apply_external_forces=False)`.
fn multi_mass_spring_damper(args: &mut Args) -> Obj {
    let [n, gravity, external] = args.bind(["n", "apply_gravity", "apply_external_forces"], 0);
    let n = count(n);
    let yes = |o: Option<Obj>| o.is_some_and(|o| o.truthy());
    let (gravity, external) = (yes(gravity), yes(external));
    let mass = symbols(&format!("m:{n}"));
    let stiffness = symbols(&format!("k:{n}"));
    let damping = symbols(&format!("c:{n}"));
    let g = f("symbols", args!["g"]);
    let coordinates = functions(&format!("x:{n}"));
    let speeds = functions(&format!("v:{n}"));
    let specifieds = functions(&format!("f:{n}"));

    let ceiling = new(FRAME, args!["N"]);
    let x = || ceiling.attr("x");
    let mut last = new(POINT, args!["origin"]);
    last.m("set_vel", args![ceiling, 0]);
    let (mut kinematic_equations, mut particles, mut forces) = (vec![], vec![], vec![]);
    for i in 0..usize::try_from(n).unwrap_or(0) {
        let (q, u) = (&coordinates[i], &speeds[i]);
        let center = last.m("locatenew", args![format!("center{i}"), q * x()]);
        let velocity = last.m("vel", args![ceiling]) + u * x();
        center.m("set_vel", args![ceiling, velocity]);
        let block = new(PARTICLE, args![format!("block{i}"), center, mass[i]]);
        kinematic_equations.push(u - q.m("diff", vec![]));
        let mut total_force = -&stiffness[i] * q - &damping[i] * u;
        // no force from below on last mass
        if let (Some(k), Some(c)) = (stiffness.get(i + 1), damping.get(i + 1)) {
            total_force = total_force + (k * &coordinates[i + 1] + c * &speeds[i + 1]);
        }
        if gravity {
            total_force = total_force + &mass[i] * &g;
        }
        if external {
            total_force = total_force + &specifieds[i];
        }
        forces.push(tup(args![center, total_force * x()]));
        particles.push(block);
        last = center;
    }
    kanes_method(
        &ceiling,
        coordinates,
        speeds,
        kinematic_equations,
        particles,
        forces,
    )
}

/// `n_link_pendulum_on_cart(n=1, cart_force=True, joint_torques=False)`.
fn n_link_pendulum_on_cart(args: &mut Args) -> Obj {
    let [n, cart_force, joint_torques] = args.bind(["n", "cart_force", "joint_torques"], 0);
    let n = count(n);
    if n <= 0 {
        raise(
            ErrorKind::ValueError,
            "The number of links must be a positive integer.",
        );
    }
    let (cart_force, joint_torques) = (is_true(cart_force, true), is_true(joint_torques, false));
    let q = functions(&format!("q:{}", n + 1));
    let u = functions(&format!("u:{}", n + 1));
    let torques = if joint_torques {
        functions(&format!("T1:{}", n + 1))
    } else {
        vec![]
    };
    let m = symbols(&format!("m:{}", n + 1));
    let l = symbols(&format!("l:{n}"));
    let g = f("symbols", args!["g"]);
    let n = n as usize;

    let inertial = new(FRAME, args!["I"]);
    let axis = |name: &str| inertial.attr(name);
    let origin = new(POINT, args!["O"]);
    origin.m("set_vel", args![inertial, 0]);
    let p0 = new(POINT, args!["P0"]);
    p0.m("set_pos", args![origin, &q[0] * axis("x")]);
    p0.m("set_vel", args![inertial, &u[0] * axis("x")]);

    let mut last = p0.clone();
    let mut particles = vec![new(PARTICLE, args!["Pa0", p0, m[0]])];
    let weight = |m: &V| -m * &g * axis("y");
    let mut forces = vec![tup(args![p0, weight(&m[0])])];
    let rate = |i: usize| q[i].m("diff", args![time()]) - &u[i];
    let mut kindiffs = vec![rate(0)];
    for i in 0..n {
        let turn: Obj = Obj::list(args![q[i + 1], axis("z")]);
        let frame = inertial.m("orientnew", args![format!("B{i}"), "Axis", turn]);
        frame.m("set_ang_vel", args![inertial, &u[i + 1] * axis("z")]);
        let name = format!("P{}", i + 1);
        let point = last.m("locatenew", args![name, &l[i] * frame.attr("y")]);
        point.m("v2pt_theory", args![last, inertial, frame]);
        let name = format!("Pa{}", i + 1);
        particles.push(new(PARTICLE, args![name, point, m[i + 1]]));
        forces.push(tup(args![point, weight(&m[i + 1])]));
        if joint_torques {
            if i == 0 {
                forces.push(tup(args![inertial, -&torques[i] * axis("z")]));
            }
            let torque = if i == n - 1 {
                &torques[i] * axis("z")
            } else {
                &torques[i] * axis("z") - &torques[i + 1] * axis("z")
            };
            forces.push(tup(args![frame, torque]));
        }
        kindiffs.push(rate(i + 1));
        last = point;
    }
    if cart_force {
        let force = V(dynamicsymbols("F"));
        forces.push(tup(args![p0, force * axis("x")]));
    }
    kanes_method(&inertial, q, u, kindiffs, particles, forces)
}

pub(crate) fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path.rsplit('.').next()? {
        "multi_mass_spring_damper" => multi_mass_spring_damper(args),
        "n_link_pendulum_on_cart" => n_link_pendulum_on_cart(args),
        _ => return None,
    })
}
