//! `sympy.physics.optics.utils`: refraction, reflection and lenses.

use crate::error::{ErrorKind, catch, catch_kind, raise, reraise};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, or, sum, sympify, v};

const MATRIX: &str = "sympy.matrices.dense.MutableDenseMatrix";
const MEDIUM: &str = "sympy.physics.optics.medium.Medium";
const RAY: &str = "sympy.geometry.line.Ray3D";
const PLANE: &str = "sympy.geometry.plane.Plane";

fn value_error(msg: &str) -> ! {
    raise(ErrorKind::ValueError, msg)
}

fn type_error(msg: &str) -> ! {
    raise(ErrorKind::TypeError, msg)
}

fn sqrt(x: V) -> V {
    f("sqrt", args![x])
}

fn zero() -> V {
    v(crate::numbers::s::zero())
}

fn oo() -> V {
    v(crate::numbers::s::infinity())
}

fn i() -> V {
    v(crate::numbers::s::imaginary_unit())
}

fn pi() -> V {
    v(crate::numbers::s::pi())
}

/// `refractive_index_of_medium(medium)`.
fn refractive_index(medium: &Obj) -> V {
    let m = V(medium.clone());
    if m.is_a("sympy.physics.optics.medium.Medium") {
        m.attr("refractive_index")
    } else {
        sympify(medium)
    }
}

/// `is_sequence(x)`.
fn is_sequence(x: &V) -> bool {
    matches!(x.0, Obj::List(_) | Obj::Tuple(_)) || x.is_a("sympy.core.containers.Tuple")
}

/// `Matrix(x)`.
fn matrix(x: V) -> V {
    f("Matrix", args![x])
}

/// The `Matrix` of the direction that `x` gives.
fn direction(x: &V, what: &str) -> V {
    if x.is_a(MATRIX) {
        x.clone()
    } else if is_sequence(x) {
        matrix(x.clone())
    } else if x.is_a(RAY) {
        matrix(x.attr("direction_ratio"))
    } else {
        type_error(&format!("{what} should be a Matrix, Ray3D, or sequence"))
    }
}

/// `sqrt(sum(i**2 for i in m))`.
fn magnitude(m: &V) -> V {
    sqrt(sum(m.items().iter().map(|i| i.pow(2))))
}

/// `float(x)`, or `None` where that is a `TypeError`.
fn to_float(x: &V) -> Option<f64> {
    if is_sequence(x)
        || matches!(x.0, Obj::None | Obj::Inst(_) | Obj::Matrix(_))
        || x.is_a(RAY)
        || x.is_a(MATRIX)
        || x.is_a(MEDIUM)
    {
        return None;
    }
    if let Obj::Float(x) = x.0 {
        return Some(x);
    }
    let x = catch_kind(ErrorKind::TypeError, || {
        call("builtins.float", args![x], vec![])
    })?;
    match x.0 {
        Obj::Float(x) => Some(x),
        _ => unreachable!("float() gives a float"),
    }
}

/// `refraction_angle(incident, medium1, medium2, normal, plane)`.
fn refraction_angle(incident: &V, m1: &Obj, m2: &Obj, normal: &V, plane: &V) -> V {
    let (n1, n2) = (refractive_index(m1), refractive_index(m2));
    // check if an incidence angle was supplied instead of a ray
    let angle_of_incidence = to_float(incident);
    let critical = match catch(|| critical_angle(m1, m2)) {
        Ok(a) => Some(a),
        Err(e)
            if e.kind.is_subclass_of(ErrorKind::ValueError)
                || e.kind.is_subclass_of(ErrorKind::TypeError) =>
        {
            None
        }
        Err(e) => reraise(e),
    };
    if let Some(x) = angle_of_incidence {
        let angle = V(Obj::Float(x));
        if !normal.is_none() || !plane.is_none() {
            value_error("Normal/plane not allowed if incident is an angle");
        }
        if !(0.0 <= x && angle.cmp("<", pi() * V(Obj::Float(0.5)))) {
            value_error("Angle of incidence not in range [0:pi/2)");
        }
        if critical.is_some_and(|c| angle.cmp(">", c)) {
            value_error("Ray undergoes total internal reflection");
        }
        return f("asin", args![n1 * f("sin", args![angle]) / n2]);
    }
    // Treat the incident as ray below
    if !plane.is_none() && !normal.is_none() {
        value_error("Either plane or normal is acceptable.");
    }
    let mut incident_ = direction(incident, "incident");
    // the point to return a Ray3D from
    let mut intersection_pt = None;
    // If plane is provided, get direction ratios of the normal
    // to the plane from the plane else go with `normal` param.
    let mut normal_ = if !plane.is_none() {
        if !plane.is_a(PLANE) {
            type_error("plane should be an instance of geometry.plane.Plane");
        }
        // If we have the plane, we can get the intersection
        // point of incident ray and the plane and thus return
        // an instance of Ray3D.
        if incident.is_a(RAY) {
            intersection_pt = Some(plane.m("intersection", args![incident]).at(0));
        }
        matrix(plane.attr("normal_vector"))
    } else {
        let m = direction(normal, "Normal");
        if normal.is_a(RAY) && incident.is_a(RAY) {
            let points = call(
                "sympy.geometry.util.intersection",
                args![incident, normal],
                vec![],
            )
            .items();
            match points.first() {
                None => value_error("Normal isn't concurrent with the incident ray."),
                p => intersection_pt = p.cloned(),
            }
        }
        m
    };
    let eta = n1 / n2; // Relative index of refraction
    let mag_incident = magnitude(&incident_);
    let mag_normal = magnitude(&normal_);
    // Converting vectors to unit vectors by dividing
    // them with their magnitudes
    incident_ = incident_ / &mag_incident;
    normal_ = normal_ / mag_normal;
    let c1 = -incident_.m("dot", args![normal_]); // cos(angle_of_incidence)
    let cs2 = 1 - eta.pow(2) * (1 - c1.pow(2)); // cos(angle_of_refraction)**2
    if cs2.attr("is_negative").is_true() {
        // This is the case of total internal reflection(TIR).
        return zero();
    }
    let drs = &eta * &incident_ + (&eta * c1 - sqrt(cs2)) * normal_;
    // Multiplying unit vector by its magnitude
    let drs = drs * mag_incident;
    match intersection_pt {
        None => drs,
        Some(p) => call(RAY, args![p], vec![("direction_ratio", drs.0)]),
    }
}

/// `fresnel_coefficients(angle_of_incidence, medium1, medium2)`.
fn fresnel_coefficients(angle: &V, m1: &Obj, m2: &Obj) -> V {
    let twice = 2 * angle;
    if !(v(0).cmp("<=", &twice) && twice.cmp("<", pi())) {
        value_error("Angle of incidence not in range [0:pi/2)");
    }
    let (n1, n2) = (refractive_index(m1), refractive_index(m2));
    let sin = |x: &V| f("sin", args![x]);
    let cos = |x: &V| f("cos", args![x]);
    let tan = |x: &V| f("tan", args![x]);
    let refraction = f("asin", args![&n1 * sin(angle) / &n2]);
    let onset = catch_kind(ErrorKind::ValueError, || critical_angle(&n1.0, &n2.0));
    if onset.is_none_or(|a| a.cmp(">", angle)) {
        let (minus, plus) = (angle - &refraction, angle + &refraction);
        let r_s = -sin(&minus) / sin(&plus);
        let r_p = tan(&minus) / tan(&plus);
        let t_s = 2 * sin(&refraction) * cos(angle) / sin(&plus);
        let t_p = 2 * sin(&refraction) * cos(angle) / (sin(&plus) * cos(&minus));
        return v(vec![r_p, r_s, t_p, t_s]);
    }
    let n = n2 / n1;
    let root = i() * sqrt(sin(angle).pow(2) - n.pow(2));
    let cancel = |x: V| f("cancel", args![x]);
    let r_s = cancel((cos(angle) - &root) / (cos(angle) + &root));
    let r_p = cancel((n.pow(2) * cos(angle) - &root) / (n.pow(2) * cos(angle) + &root));
    v(vec![r_p, r_s])
}

/// `deviation(incident, medium1, medium2, normal, plane)`.
fn deviation(incident: &V, m1: &Obj, m2: &Obj, normal: &V, plane: &V) -> V {
    let mut refracted = refraction_angle(incident, m1, m2, normal, plane);
    if to_float(incident).is_some() {
        let angle_of_incidence = f("Float", args![incident]);
        return call("builtins.float", args![refracted], vec![]) - angle_of_incidence;
    }
    if refracted == 0 {
        return V(Obj::None);
    }
    if refracted.is_a(RAY) {
        refracted = matrix(refracted.attr("direction_ratio"));
    }
    let incident_ = direction(incident, "incident");
    let normal_ = if plane.is_none() {
        direction(normal, "normal")
    } else {
        matrix(plane.attr("normal_vector"))
    };
    let mag_incident = magnitude(&incident_);
    let mag_normal = magnitude(&normal_);
    let mag_refracted = magnitude(&refracted);
    let incident_ = incident_ / mag_incident;
    let normal_ = normal_ / mag_normal;
    let refracted = refracted / mag_refracted;
    let i = f("acos", args![incident_.m("dot", args![normal_])]);
    let r = f("acos", args![refracted.m("dot", args![normal_])]);
    i - r
}

/// `critical_angle(medium1, medium2)`.
fn critical_angle(m1: &Obj, m2: &Obj) -> V {
    let (n1, n2) = (refractive_index(m1), refractive_index(m2));
    if n2.cmp(">", &n1) {
        value_error("Total internal reflection impossible for n1 < n2");
    }
    f("asin", args![n2 / n1])
}

/// `lens_makers_formula(n_lens, n_surr, r1, r2, d)`.
fn lens_makers_formula(n_lens: &Obj, n_surr: &Obj, r1: V, r2: V, d: &Obj) -> V {
    let (n_lens, n_surr) = (refractive_index(n_lens), refractive_index(n_surr));
    let d = sympify(d);
    let focal_length = 1
        / ((&n_lens - &n_surr) / &n_surr
            * (1 / &r1 - 1 / &r2 + ((&n_lens - &n_surr) * d) / (&n_lens * &r1 * &r2)));
    if focal_length == v(crate::numbers::s::complex_infinity()) {
        return oo();
    }
    focal_length
}

/// `mirror_formula(focal_length, u, v)` (`sign` 1) and
/// `lens_formula(focal_length, u, v)` (`sign` -1): the mirror's
/// `v*u/(v + u)`, `v*f/(v - f)`, `u*f/(u - f)` against the lens's
/// `v*u/(u - v)`, `v*f/(f - v)`, `u*f/(u + f)`.
fn formula(mirror: bool, given: [Option<Obj>; 3]) -> V {
    let given = given.map(|o| V(o.unwrap_or(Obj::None)));
    if given.iter().all(V::truthy) {
        value_error("Please provide only two parameters");
    }
    let names = ["f", "u", "v"];
    let [focal, u, w] = given.map(|x| sympify(&x.0));
    let is_oo = |x: &V| x.as_oo();
    // a symbol for what goes to infinity
    let var = |k: usize| v(crate::symbol::symbol(names[k]));
    let all = [&focal, &u, &w];
    let Some(missing) = all.iter().position(|x| x.is_none()) else {
        return V(Obj::None);
    };
    let value = |k: usize| {
        if is_oo(all[k]) {
            var(k)
        } else {
            all[k].clone()
        }
    };
    let body = match (missing, mirror) {
        (0, true) => value(2) * value(1) / (value(2) + value(1)),
        (0, false) => value(2) * value(1) / (value(1) - value(2)),
        (1, true) => value(2) * value(0) / (value(2) - value(0)),
        (1, false) => value(2) * value(0) / (value(0) - value(2)),
        (_, true) => value(1) * value(0) / (value(1) - value(0)),
        (_, false) => value(1) * value(0) / (value(1) + value(0)),
    };
    // the inner limit first
    let order: [usize; 2] = match missing {
        0 => [1, 2],
        1 => [2, 0],
        _ => [1, 0],
    };
    let mut out = body;
    let mut any = false;
    for k in order {
        if is_oo(all[k]) {
            out = f("Limit", args![out, var(k), oo()]);
            any = true;
        }
    }
    if any { out.m("doit", vec![]) } else { out }
}

impl V {
    /// `self is oo`.
    fn as_oo(&self) -> bool {
        matches!(&self.0, Obj::Expr(e) if e.is_cls(crate::generated::ClassId::Infinity))
    }
}

/// The module's functions.
pub(super) fn function(name: &str, mut a: Args) -> Result<Obj, Args> {
    let need = |o: Option<Obj>| o.expect("required");
    let none = |o: Option<Obj>| V(o.unwrap_or(Obj::None));
    Ok(match name {
        "refraction_angle" | "deviation" => {
            let [incident, m1, m2, normal, plane] =
                a.bind(["incident", "medium1", "medium2", "normal", "plane"], 3);
            let g = if name == "deviation" {
                deviation
            } else {
                refraction_angle
            };
            g(
                &V(need(incident)),
                &need(m1),
                &need(m2),
                &none(normal),
                &none(plane),
            )
        }
        "fresnel_coefficients" => {
            let [angle, m1, m2] = a
                .bind(["angle_of_incidence", "medium1", "medium2"], 3)
                .map(need);
            fresnel_coefficients(&V(angle), &m1, &m2)
        }
        "refractive_index_of_medium" => {
            let [medium] = a.bind(["medium"], 1).map(need);
            refractive_index(&medium)
        }
        "brewster_angle" => {
            let [m1, m2] = a.bind(["medium1", "medium2"], 2).map(need);
            f("atan2", args![refractive_index(&m2), refractive_index(&m1)])
        }
        "critical_angle" => {
            let [m1, m2] = a.bind(["medium1", "medium2"], 2).map(need);
            critical_angle(&m1, &m2)
        }
        "lens_makers_formula" => {
            let [n_lens, n_surr, r1, r2, d] = a.bind(["n_lens", "n_surr", "r1", "r2", "d"], 4);
            lens_makers_formula(
                &need(n_lens),
                &need(n_surr),
                V(need(r1)),
                V(need(r2)),
                &or(d, 0),
            )
        }
        "mirror_formula" | "lens_formula" => formula(
            name == "mirror_formula",
            a.bind(["focal_length", "u", "v"], 0),
        ),
        "hyperfocal_distance" => {
            let [x, n, c] = a.bind(["f", "N", "c"], 3).map(|o| sympify(&need(o)));
            1 / (n * c) * x.pow(2)
        }
        "transverse_magnification" => {
            let [si, so] = a.bind(["si", "so"], 2).map(|o| sympify(&need(o)));
            -(si / so)
        }
        _ => return Err(a),
    }
    .0)
}
