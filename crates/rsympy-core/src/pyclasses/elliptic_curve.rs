//! `sympy.ntheory.elliptic_curve`.

use rsympy_num::InOrder;
use std::rc::Rc;

use rsympy_num::Int;
use rsympy_poly::Dom;

use crate::error::{ErrorKind, not_ported, raise};
use crate::numbers::s;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, py_eq};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{ObjectArea, isinstance};
use crate::parsing::pyobj::Obj;
use crate::physics::py::{self, V};
use crate::relational::CmpOp;

const CURVE: &str = "sympy.ntheory.elliptic_curve.EllipticCurve";
const POINT: &str = "sympy.ntheory.elliptic_curve.EllipticCurvePoint";

pub(crate) const OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.ntheory.elliptic_curve.",
    method: |owner, name, obj, args| match owner {
        CURVE => curve_method(name, obj, args),
        _ => point_method(name, obj, args),
    },
    property: |_, name, obj| curve_property(name, obj),
    class_method: |_, name, _, args| {
        (name == "point_at_infinity").then(|| {
            let [curve] = args.bind(["curve"], 1);
            infinity(&curve.expect("required"))
        })
    },
    ..ObjectArea::NONE
};

fn n(i: i64) -> V {
    V::int(i)
}

fn is(a: &V, i: i64) -> bool {
    py_eq(&a.0, &int(i))
}

fn convert(domain: &Obj, x: &Obj) -> V {
    V(py::method(domain, "convert", [x]))
}

/// `self._poly.subs({x: ..., y: ..., z: ...})`.
fn subs(curve: &Rc<Inst>, at: &[(&str, &Obj)]) -> Obj {
    let pairs = (at.iter()).map(|(name, v)| (curve.get(name), (*v).clone()));
    let pairs = Obj::Dict(Rc::new(std::cell::RefCell::new(pairs.collect())));
    py::method(&curve.get("_poly"), "subs", [&pairs])
}

fn over_rationals(domain: &Obj) -> bool {
    matches!(domain, Obj::Domain(Dom::QQ))
}

fn curve_init(obj: &Rc<Inst>, args: &mut Args) {
    let [a4, a6, a1, a2, a3, modulus] = args.bind(["a4", "a6", "a1", "a2", "a3", "modulus"], 2);
    let modulus = modulus.unwrap_or_else(|| int(0));
    let rational = py_eq(&modulus, &int(0));
    let domain = if rational {
        Obj::Domain(Dom::QQ)
    } else {
        py::call_global("FF", vec![modulus.clone()])
    };
    let given = |a: Option<Obj>| convert(&domain, &a.unwrap_or_else(|| int(0)));
    let [a1, a2, a3, a4, a6] = [a1, a2, a3, a4, a6].map(given);
    obj.set("_domain", domain.clone());
    obj.set("modulus", modulus);
    // Calculate discriminant
    let b2 = a1.pow(2) + n(4) * &a2;
    let b4 = n(2) * &a4 + &a1 * &a3;
    let b6 = a3.pow(2) + n(4) * &a6;
    let b8 = a1.pow(2) * &a6 + n(4) * &a2 * &a6 - &a1 * &a3 * &a4 + &a2 * a3.pow(2) - a4.pow(2);
    let discrim =
        b2.pow(2).neg() * &b8 - n(8) * b4.pow(3) - n(27) * b6.pow(2) + n(9) * &b2 * &b4 * &b6;
    for (name, b) in [
        ("_b2", b2),
        ("_b4", b4),
        ("_b6", b6),
        ("_b8", b8),
        ("_discrim", discrim),
        ("_a1", a1.clone()),
        ("_a2", a2.clone()),
        ("_a3", a3.clone()),
        ("_a4", a4.clone()),
        ("_a6", a6.clone()),
    ] {
        obj.set(name, b.0);
    }
    let [x, y, z] = ["x", "y", "z"].map(|t| {
        let t = Obj::Expr(crate::symbol::symbol(t));
        V(t)
    });
    for (name, v) in [("x", &x), ("y", &y), ("z", &z)] {
        obj.set(name, v.0.clone());
    }
    let f = y.pow(2) * &z + &a1 * &x * &y * &z + &a3 * &y * z.pow(2)
        - x.pow(3)
        - &a2 * x.pow(2) * &z
        - &a4 * &x * z.pow(2)
        - &a6 * z.pow(3);
    let poly =
        crate::parsing::eval::call_global("Poly", vec![f.0], vec![("domain".into(), domain)]);
    obj.set("_poly", poly);
    obj.set("_rank", if rational { Obj::None } else { int(0) });
}

fn characteristic(obj: &Rc<Inst>) -> Obj {
    py::method(&obj.get("_domain"), "characteristic", [])
}

fn builtin_int(o: &Obj) -> Obj {
    py::new("builtins.int", [o])
}

fn curve_property(name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let get = |n: &str| V(obj.get(n));
    Some(match name {
        "characteristic" => characteristic(obj),
        "discriminant" => builtin_int(&obj.get("_discrim")),
        "is_singular" => Obj::Bool(is(&V(builtin_int(&obj.get("_discrim"))), 0)),
        "j_invariant" => {
            let c4 = get("_b2").pow(2) - n(24) * get("_b4");
            let j = c4.pow(3) / get("_discrim");
            py::method(&obj.get("_domain"), "to_sympy", [&j.0])
        }
        "order" => {
            if is(&V(characteristic(obj)), 0) {
                raise(ErrorKind::NotImplementedError, "Still not implemented");
            }
            int(points(obj).len() as i64)
        }
        "rank" => match obj.get("_rank") {
            Obj::None => raise(ErrorKind::NotImplementedError, "Still not implemented"),
            rank => rank,
        },
        _ => return None,
    })
}

/// The solutions of the curve's equation at `x`, over a finite field.
fn congruence(obj: &Rc<Inst>, x: &Obj, char: &Obj) -> Vec<Obj> {
    let eq = dispatch::attribute(&subs(obj, &[("x", x), ("z", &int(1))]), "expr");
    let f = dispatch::object("sympy.ntheory.residue_ntheory.polynomial_congruence", false);
    let sol = dispatch::call(&f, vec![eq, char.clone()], vec![]);
    dispatch::iterate(&sol)
}

fn points(obj: &Rc<Inst>) -> Vec<Obj> {
    let char = characteristic(obj);
    let Obj::Int(p) = &char else {
        not_ported("a characteristic that is no int");
    };
    let Some(p) = p.as_i64().filter(|p| *p >= 1) else {
        raise(ErrorKind::ValueError, "Infinitely many points");
    };
    let mut all = vec![];
    for i in 0..p {
        for num in congruence(obj, &int(i), &char) {
            let pt = Obj::tuple(vec![int(i), num]);
            if !all.iter().any(|q| py_eq(q, &pt)) {
                all.push(pt);
            }
        }
    }
    all
}

fn curve_contains(obj: &Rc<Inst>, point: &Obj) -> bool {
    let (x1, y1, z1) = match point {
        Obj::Tuple(_) | Obj::List(_) => {
            let v = dispatch::iterate(point);
            let z = if v.len() == 2 {
                int(1)
            } else {
                (v.get(2).cloned()).unwrap_or_else(|| raise(ErrorKind::IndexError, "point[2]"))
            };
            (v[0].clone(), v[1].clone(), z)
        }
        p if isinstance(p, POINT) => (p.attr("x"), p.attr("y"), p.attr("z")),
        Obj::Inst(_) | Obj::Int(_) | Obj::Expr(_) => raise(ErrorKind::ValueError, "Invalid point."),
        _ => not_ported("a point of this type"),
    };
    if is(&V(characteristic(obj)), 0) && is(&V(z1.clone()), 0) {
        return true;
    }
    py_eq(&subs(obj, &[("x", &x1), ("y", &y1), ("z", &z1)]), &int(0))
}

/// The rational ones of `solve(self._poly.subs({y: ..., z: 1}))`, which are
/// in its answer in the order of their values.
fn rational_solutions(obj: &Rc<Inst>, y: &Obj) -> Vec<Obj> {
    let f = subs(obj, &[("y", y), ("z", &int(1))]);
    let factors = dispatch::iterate(&py::method(&f, "factor_list", []));
    let mut roots = vec![];
    for factor in dispatch::iterate(&factors[1]) {
        let g = &dispatch::iterate(&factor)[0];
        let c = dispatch::iterate(&py::method(g, "all_coeffs", []));
        if let [a, b] = &c[..] {
            let Obj::Expr(x) = (V(b.clone()).neg() / V(a.clone())).0 else {
                not_ported("a coefficient that is no Expr");
            };
            roots.push(x);
        }
    }
    roots.in_order_by(|a, b| match (a.as_rational(), b.as_rational()) {
        (Some(a), Some(b)) => a.cmp(&b),
        _ => not_ported("a root that is not rational"),
    });
    roots.into_iter().map(Obj::Expr).collect()
}

fn torsion_points(obj: &Rc<Inst>) -> Obj {
    let me = Obj::Inst(obj.clone());
    let mut l = vec![infinity(&me)];
    for xx in rational_solutions(obj, &int(0)) {
        l.push(point(&xx, &int(0), &int(1), obj));
    }
    let f = dispatch::object("sympy.ntheory.factor_.divisors", false);
    let discriminant = builtin_int(&obj.get("_discrim"));
    let all = dispatch::call(
        &f,
        vec![discriminant],
        vec![("generator".into(), Obj::Bool(true))],
    );
    for i in dispatch::iterate(&all) {
        let Obj::Int(i) = i else {
            not_ported("a divisor that is no int");
        };
        // (where i**.5 is exact enough to find it)
        let root = i.to_f64().map(f64::sqrt);
        let root = root.unwrap_or_else(|| raise(ErrorKind::OverflowError, "int too large"));
        let j = Int::from(root as i64);
        if &j * &j != i {
            continue;
        }
        let j = Obj::Int(j);
        for xx in rational_solutions(obj, &j) {
            let p = point(&xx, &j, &int(1), obj);
            if !matches!(py::method(&p, "order", []), Obj::Expr(_)) {
                let minus = V(p.clone()).neg().0;
                l.extend([p, minus]);
            }
        }
    }
    Obj::list(l)
}

fn curve(args: &[&V], modulus: Obj, a2: Option<V>) -> Obj {
    let pos = args.iter().map(|a| a.0.clone()).collect();
    let mut kw = vec![("modulus".to_string(), modulus)];
    kw.extend(a2.map(|a| ("a2".to_string(), a.0)));
    dispatch::call(&dispatch::object(CURVE, true), pos, kw)
}

fn curve_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let get = |n: &str| V(obj.get(n));
    Some(match name {
        "__init__" => {
            curve_init(obj, args);
            Obj::None
        }
        "__call__" => {
            let [x, y, z] = args.bind(["x", "y", "z"], 2);
            let z = z.unwrap_or_else(|| int(1));
            point(&x.expect("required"), &y.expect("required"), &z, obj)
        }
        "__contains__" => {
            let [point] = args.bind(["point"], 1);
            Obj::Bool(curve_contains(obj, &point.expect("required")))
        }
        "__repr__" => Obj::str(&py::repr(&obj.get("_poly"))),
        "minimal" => {
            let char = V(characteristic(obj));
            if is(&char, 2) {
                return Some(Obj::Inst(obj.clone()));
            }
            if is(&char, 3) {
                let a2 = get("_b2") / n(4);
                let [a4, a6] = [get("_b4") / n(2), get("_b6") / n(4)];
                return Some(curve(&[&a4, &a6], obj.get("modulus"), Some(a2)));
            }
            let c4 = get("_b2").pow(2) - n(24) * get("_b4");
            let c6 =
                get("_b2").pow(3).neg() + n(36) * get("_b2") * get("_b4") - n(216) * get("_b6");
            curve(&[&(n(-27) * c4), &(n(-54) * c6)], obj.get("modulus"), None)
        }
        "points" => Obj::set(points(obj)),
        "points_x" => {
            let [x] = args.bind(["x"], 1);
            let x = x.expect("required");
            if over_rationals(&obj.get("_domain")) {
                let ys = crate::solver_calls::solve_obj(py::method(
                    &obj.get("_poly"),
                    "subs",
                    [&obj.get("x"), &x],
                ));
                let pairs = ys.into_iter().map(|y| Obj::tuple(vec![x.clone(), y]));
                return Some(Obj::list(pairs.collect()));
            }
            let ys = congruence(obj, &x, &characteristic(obj));
            Obj::list(
                ys.into_iter()
                    .map(|y| Obj::tuple(vec![x.clone(), y]))
                    .collect(),
            )
        }
        "torsion_points" => {
            if matches!(characteristic(obj), Obj::Int(p) if p.is_positive()) {
                raise(ErrorKind::ValueError, "No torsion point for Finite Field.");
            }
            torsion_points(obj)
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------

fn point(x: &Obj, y: &Obj, z: &Obj, curve: &Rc<Inst>) -> Obj {
    py::new(POINT, [x, y, z, &Obj::Inst(curve.clone())])
}

/// `EllipticCurvePoint.point_at_infinity(curve)`.
fn infinity(curve: &Obj) -> Obj {
    py::new(POINT, [&int(0), &int(1), &int(0), curve])
}

fn the_curve(obj: &Rc<Inst>) -> Rc<Inst> {
    match obj.get("_curve") {
        Obj::Inst(c) => c,
        _ => not_ported("a point of no EllipticCurve"),
    }
}

/// `x != y`.
fn ne(x: &V, y: &V) -> bool {
    !py_eq(&x.0, &y.0)
}

fn add(obj: &Rc<Inst>, p: &Obj) -> Obj {
    let get = |n: &str| V(obj.get(n));
    if is(&get("z"), 0) {
        return p.clone();
    }
    let other = |n: &str| V(p.attr(n));
    if is(&other("z"), 0) {
        return Obj::Inst(obj.clone());
    }
    let (x1, y1) = (get("x") / get("z"), get("y") / get("z"));
    let (x2, y2) = (other("x") / other("z"), other("y") / other("z"));
    let curve = the_curve(obj);
    let [a1, a2, a3, a4, a6] = ["_a1", "_a2", "_a3", "_a4", "_a6"].map(|a| V(curve.get(a)));
    let (slope, yint);
    if ne(&x1, &x2) {
        slope = (&y1 - &y2) / (&x1 - &x2);
        yint = (&y1 * &x2 - &y2 * &x1) / (&x2 - &x1);
    } else {
        if is(&(&y1 + &y2), 0) {
            return infinity(&Obj::Inst(curve));
        }
        slope = (n(3) * x1.pow(2) + n(2) * &a2 * &x1 + &a4 - &a1 * &y1)
            / (&a1 * &x1 + &a3 + n(2) * &y1);
        yint =
            (x1.pow(3).neg() + &a4 * &x1 + n(2) * &a6 - &a3 * &y1) / (&a1 * &x1 + &a3 + n(2) * &y1);
    }
    let x3 = slope.pow(2) + &a1 * &slope - &a2 - &x1 - &x2;
    let y3 = (&slope + &a1).neg() * &x3 - &yint - &a3;
    point(&x3.0, &y3.0, &int(1), &curve)
}

fn neg(obj: &Rc<Inst>) -> Obj {
    let get = |n: &str| V(obj.get(n));
    let curve = the_curve(obj);
    let y = get("y").neg() - V(curve.get("_a1")) * get("x") - V(curve.get("_a3"));
    point(&obj.get("x"), &y.0, &obj.get("z"), &curve)
}

fn mul(obj: &Rc<Inst>, n: &Int) -> Obj {
    let mut r = V(infinity(&obj.get("_curve")));
    if n.is_zero() {
        return r.0;
    }
    if n.is_negative() {
        return (V(neg(obj)) * V(Obj::Int(-n))).0;
    }
    let mut p = V(Obj::Inst(obj.clone()));
    for i in 0..n.bit_length() {
        if n.bit(i) {
            r = &r + &p;
        }
        p = &p + &p;
    }
    r.0
}

fn order(obj: &Rc<Inst>) -> Obj {
    let get = |n: &str| V(obj.get(n));
    if is(&get("z"), 0) {
        return int(1);
    }
    if is(&get("y"), 0) {
        // P = -P
        return int(2);
    }
    let me = V(Obj::Inst(obj.clone()));
    let mut p = &me * &n(2);
    if !ne(&V(p.0.attr("y")), &get("y").neg()) {
        // 2P = -P
        return int(3);
    }
    let mut i = 2;
    let rational = over_rationals(&obj.get("_domain"));
    let whole = |v: Obj| {
        let part = if rational {
            v.attr("numerator")
        } else {
            builtin_int(&v)
        };
        py_eq(&part, &v)
    };
    while whole(p.0.attr("x")) && whole(p.0.attr("y")) {
        p = &me + &p;
        i += 1;
        if rational && i > 12 {
            break;
        }
        if is(&V(p.0.attr("z")), 0) {
            return int(i);
        }
    }
    Obj::Expr(s::infinity())
}

fn point_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let mut one = |what: &str| {
        let [x] = args.bind([what], 1);
        x.expect("required")
    };
    Some(match name {
        "__init__" => {
            let [x, y, z, curve] = args.bind(["x", "y", "z", "curve"], 4);
            let curve = curve.expect("required");
            let domain = curve.attr("_domain");
            for (name, v) in [("x", x), ("y", y), ("z", z)] {
                obj.set(name, convert(&domain, &v.expect("required")).0);
            }
            obj.set("_curve", curve);
            obj.set("_domain", domain);
            if !curve_contains(&the_curve(obj), &Obj::Inst(obj.clone())) {
                raise(
                    ErrorKind::ValueError,
                    "The curve does not contain this point",
                );
            }
            Obj::None
        }
        "__add__" => add(obj, &one("p")),
        "__sub__" => {
            let other = V(one("other")).neg();
            add(obj, &other.0)
        }
        "__mul__" | "__rmul__" => mul(obj, &crate::parsing::routes::as_int(&one("n"))),
        "__neg__" => neg(obj),
        "__lt__" => {
            let other = one("other");
            let all = |f: &dyn Fn(&str) -> Obj| Obj::tuple(["x", "y", "z"].map(f).to_vec());
            let [a, b] = [all(&|n| obj.get(n)), all(&|n| other.attr(n))];
            crate::parsing::eval::order(CmpOp::Lt, &a, &b)
        }
        "__repr__" => {
            if is(&V(obj.get("z")), 0) {
                return Some(Obj::str("O"));
            }
            let domain = the_curve(obj).get("_domain");
            let text = |n: &str| py::str(&py::method(&domain, "to_sympy", [&obj.get(n)]));
            Obj::str(&format!("({}, {})", text("x"), text("y")))
        }
        "order" => order(obj),
        _ => return None,
    })
}
