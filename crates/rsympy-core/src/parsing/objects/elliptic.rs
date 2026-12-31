//! `sympy.ntheory.elliptic_curve`: curves over the rationals and over the
//! integers modulo a number, their points and the addition of points.
//!
//! The coordinates are elements of the curve's domain, and all arithmetic is
//! theirs, as in SymPy.

use super::*;
use rsympy_num::InOrder;
use rsympy_poly::Dom;

const CURVE: &str = "sympy.ntheory.elliptic_curve.EllipticCurve";
const POINT: &str = "sympy.ntheory.elliptic_curve.EllipticCurvePoint";

pub(super) fn ours(i: &Instance) -> bool {
    i.is(CURVE) || i.is(POINT)
}

fn object(name: &str, is_class: bool) -> Obj {
    super::super::dispatch::object(name, is_class)
}

fn method_of(o: &Obj, name: &str, args: Vec<Obj>) -> Obj {
    super::super::dispatch::method(o, name, args, vec![])
}

fn op(sign: &str, a: &Obj, b: &Obj) -> Obj {
    super::super::dispatch::binary(sign, a, b)
}

fn add(terms: &[Obj]) -> Obj {
    let sum = terms.iter().cloned().reduce(|a, b| op("+", &a, &b));
    sum.expect("a term")
}

fn mul(factors: &[&Obj]) -> Obj {
    let product = factors.iter().map(|f| (*f).clone());
    product.reduce(|a, b| op("*", &a, &b)).expect("a factor")
}

fn neg(a: &Obj) -> Obj {
    super::super::eval::unary(Kind::USub, a)
}

fn is_zero(a: &Obj) -> bool {
    super::super::eval::py_eq(a, &int(0))
}

fn field(i: &Instance, name: &str) -> Obj {
    i.find(name)
        .unwrap_or_else(|| not_ported(format!("an elliptic curve object without {name}")))
}

fn fields<const N: usize>(i: &Instance, names: [&str; N]) -> [Obj; N] {
    names.map(|name| field(i, name))
}

fn curve_of(p: &Instance) -> Rc<Instance> {
    match field(p, "_curve") {
        Obj::Inst(c) => c,
        _ => not_ported("a point of another curve"),
    }
}

/// `modulus == 0`: a curve over the rationals.
fn over_rationals(curve: &Instance) -> bool {
    matches!(field(curve, "_domain"), Obj::Domain(Dom::QQ))
}

fn convert(curve: &Instance, x: &Obj) -> Obj {
    method_of(&field(curve, "_domain"), "convert", vec![x.clone()])
}

fn to_sympy(curve: &Instance, x: &Obj) -> Obj {
    method_of(&field(curve, "_domain"), "to_sympy", vec![x.clone()])
}

/// `EllipticCurve(a4, a6, a1, a2, a3, modulus)`.
fn new_curve([a4, a6, a1, a2, a3]: [Obj; 5], modulus: Obj) -> Obj {
    let domain = if is_zero(&modulus) {
        Obj::Domain(Dom::QQ)
    } else {
        let field = object("sympy.polys.domains.finitefield.FiniteField", true);
        super::super::dispatch::call(&field, vec![modulus.clone()], vec![])
    };
    let [a1, a2, a3, a4, a6] = [a1, a2, a3, a4, a6].map(|a| method_of(&domain, "convert", vec![a]));
    let n = |n: i64| int(n);
    let square = |a: &Obj| op("**", a, &n(2));
    let b2 = add(&[square(&a1), mul(&[&n(4), &a2])]);
    let b4 = add(&[mul(&[&n(2), &a4]), mul(&[&a1, &a3])]);
    let b6 = add(&[square(&a3), mul(&[&n(4), &a6])]);
    let b8 = add(&[
        mul(&[&square(&a1), &a6]),
        mul(&[&n(4), &a2, &a6]),
        neg(&mul(&[&a1, &a3, &a4])),
        mul(&[&a2, &square(&a3)]),
        neg(&square(&a4)),
    ]);
    let discriminant = add(&[
        neg(&mul(&[&square(&b2), &b8])),
        neg(&mul(&[&n(8), &op("**", &b4, &n(3))])),
        neg(&mul(&[&n(27), &square(&b6)])),
        mul(&[&n(9), &b2, &b4, &b6]),
    ]);
    let [x, y, z] = ["x", "y", "z"].map(|name| Obj::Expr(crate::symbol::symbol(name)));
    let number = |a: &Obj| method_of(&domain, "to_sympy", vec![a.clone()]);
    let cubic = add(&[
        mul(&[&square(&y), &z]),
        mul(&[&number(&a1), &x, &y, &z]),
        mul(&[&number(&a3), &y, &square(&z)]),
        neg(&op("**", &x, &n(3))),
        neg(&mul(&[&number(&a2), &square(&x), &z])),
        neg(&mul(&[&number(&a4), &x, &square(&z)])),
        neg(&mul(&[&number(&a6), &op("**", &z, &n(3))])),
    ]);
    let poly = super::super::dispatch::call(
        &object("sympy.polys.polytools.Poly", true),
        vec![cubic],
        vec![("domain".to_string(), domain.clone())],
    );
    let rank = if is_zero(&modulus) { Obj::None } else { n(0) };
    Obj::Inst(Instance::new(
        CURVE,
        Obj::None,
        vec![
            ("_domain", domain),
            ("modulus", modulus),
            ("_b2", b2),
            ("_b4", b4),
            ("_b6", b6),
            ("_b8", b8),
            ("_discrim", discriminant),
            ("_a1", a1),
            ("_a2", a2),
            ("_a3", a3),
            ("_a4", a4),
            ("_a6", a6),
            ("x", x),
            ("y", y),
            ("z", z),
            ("_poly", poly),
            ("_rank", rank),
        ],
    ))
}

/// `curve(x, y, z)`: the point, a ValueError if the curve does not have it.
fn point(curve: &Rc<Instance>, x: &Obj, y: &Obj, z: &Obj) -> Rc<Instance> {
    let [x, y, z] = [x, y, z].map(|a| convert(curve, a));
    if !has_coordinates(curve, [&x, &y, &z]) {
        value_error("The curve does not contain this point");
    }
    Instance::new(
        POINT,
        Obj::None,
        vec![
            ("x", x),
            ("y", y),
            ("z", z),
            ("_curve", Obj::Inst(curve.clone())),
            ("_domain", field(curve, "_domain")),
        ],
    )
}

/// Whether the cubic is zero there.
fn has_coordinates(curve: &Instance, [x, y, z]: [&Obj; 3]) -> bool {
    if over_rationals(curve) && is_zero(z) {
        return true;
    }
    let [a1, a2, a3, a4, a6] = fields(curve, ["_a1", "_a2", "_a3", "_a4", "_a6"]);
    let value = add(&[
        mul(&[y, y, z]),
        mul(&[&a1, x, y, z]),
        mul(&[&a3, y, z, z]),
        neg(&mul(&[x, x, x])),
        neg(&mul(&[&a2, x, x, z])),
        neg(&mul(&[&a4, x, z, z])),
        neg(&mul(&[&a6, z, z, z])),
    ]);
    is_zero(&value)
}

/// `item in curve`.
pub(super) fn contains(curve: &Rc<Instance>, item: &Obj) -> bool {
    if !curve.is(CURVE) {
        not_ported("in for an EllipticCurvePoint");
    }
    let coordinates = match item {
        Obj::Inst(p) if p.is(POINT) => fields(p, ["x", "y", "z"]).to_vec(),
        Obj::Tuple(_) | Obj::List(_) => items(item),
        _ => value_error("Invalid point."),
    };
    let numbers = |o: &Obj| {
        index(o).is_some() || over_rationals(curve) && matches!(o, Obj::Expr(e) if e.is_Rational())
    };
    if !matches!(item, Obj::Inst(_)) && !coordinates.iter().all(numbers) {
        not_ported("whether a curve has a point with these coordinates");
    }
    let coordinates: Vec<Obj> = coordinates.iter().map(|x| convert(curve, x)).collect();
    match coordinates.as_slice() {
        [x, y] => has_coordinates(curve, [x, y, &convert(curve, &int(1))]),
        [x, y, z, ..] => has_coordinates(curve, [x, y, z]),
        _ => value_error("not enough values to unpack (expected 2)"),
    }
}

fn infinity(curve: &Rc<Instance>) -> Rc<Instance> {
    point(curve, &int(0), &int(1), &int(0))
}

/// `p + q`.
fn add_points(p: &Rc<Instance>, q: &Rc<Instance>) -> Rc<Instance> {
    let [x1, y1, z1] = fields(p, ["x", "y", "z"]);
    let [x2, y2, z2] = fields(q, ["x", "y", "z"]);
    if is_zero(&z1) {
        return q.clone();
    }
    if is_zero(&z2) {
        return p.clone();
    }
    let (x1, y1) = (op("/", &x1, &z1), op("/", &y1, &z1));
    let (x2, y2) = (op("/", &x2, &z2), op("/", &y2, &z2));
    let curve = curve_of(p);
    let [a1, a2, a3, a4, a6] = fields(&curve, ["_a1", "_a2", "_a3", "_a4", "_a6"]);
    let (two, three) = (int(2), int(3));
    let sub = |a: &Obj, b: &Obj| op("-", a, b);
    let (slope, yint) = if !super::super::eval::py_eq(&x1, &x2) {
        (
            op("/", &sub(&y1, &y2), &sub(&x1, &x2)),
            op(
                "/",
                &sub(&mul(&[&y1, &x2]), &mul(&[&y2, &x1])),
                &sub(&x2, &x1),
            ),
        )
    } else {
        if is_zero(&op("+", &y1, &y2)) {
            return infinity(&curve);
        }
        let below = add(&[mul(&[&a1, &x1]), a3.clone(), mul(&[&two, &y1])]);
        let slope = add(&[
            mul(&[&three, &x1, &x1]),
            mul(&[&two, &a2, &x1]),
            a4.clone(),
            neg(&mul(&[&a1, &y1])),
        ]);
        let yint = add(&[
            neg(&mul(&[&x1, &x1, &x1])),
            mul(&[&a4, &x1]),
            mul(&[&two, &a6]),
            neg(&mul(&[&a3, &y1])),
        ]);
        (op("/", &slope, &below), op("/", &yint, &below))
    };
    let x3 = add(&[
        mul(&[&slope, &slope]),
        mul(&[&a1, &slope]),
        neg(&a2),
        neg(&x1),
        neg(&x2),
    ]);
    let y3 = add(&[
        neg(&mul(&[&op("+", &slope, &a1), &x3])),
        neg(&yint),
        neg(&a3),
    ]);
    point(&curve, &x3, &y3, &int(1))
}

/// `-p`.
fn negative(p: &Rc<Instance>) -> Rc<Instance> {
    let curve = curve_of(p);
    let [x, y, z] = fields(p, ["x", "y", "z"]);
    let [a1, a3] = fields(&curve, ["_a1", "_a3"]);
    let y = add(&[neg(&y), neg(&mul(&[&a1, &x])), neg(&a3)]);
    point(&curve, &x, &y, &z)
}

/// `p * n`.
fn times(p: &Rc<Instance>, n: &Int) -> Rc<Instance> {
    if n.is_negative() {
        return times(&negative(p), &-n);
    }
    let mut r = infinity(&curve_of(p));
    let (mut p, mut n) = (p.clone(), n.clone());
    while !n.is_zero() {
        if n.is_odd() {
            r = add_points(&r, &p);
        }
        n = &n >> 1;
        p = add_points(&p, &p);
    }
    r
}

/// `p.order()`; `None` is `oo`.
fn order_of(p: &Rc<Instance>) -> Option<i64> {
    let [y, z] = fields(p, ["y", "z"]);
    if is_zero(&z) {
        return Some(1);
    }
    if is_zero(&y) {
        return Some(2);
    }
    let rational = over_rationals(&curve_of(p));
    let mut q = times(p, &Int::from(2));
    if super::super::eval::py_eq(&field(&q, "y"), &neg(&y)) {
        return Some(3);
    }
    let whole = |x: Obj| matches!(to_sympy(&curve_of(p), &x), Obj::Expr(e) if e.is_Integer());
    let mut i = 2;
    while whole(field(&q, "x")) && whole(field(&q, "y")) {
        q = add_points(p, &q);
        i += 1;
        if rational && i > 12 {
            return None;
        }
        if is_zero(&field(&q, "z")) {
            return Some(i);
        }
    }
    None
}

/// The `y` of the points with this `x`, over a finite field.
fn solutions(curve: &Instance, x: &Obj) -> Vec<Obj> {
    let [a1, a2, a3, a4, a6] = fields(curve, ["_a1", "_a2", "_a3", "_a4", "_a6"]);
    let x = convert(curve, x);
    let y = Obj::Expr(crate::symbol::symbol("y"));
    let number = |a: &Obj| to_sympy(curve, a);
    let linear = add(&[mul(&[&a1, &x]), a3]);
    let constant = add(&[
        neg(&mul(&[&x, &x, &x])),
        neg(&mul(&[&a2, &x, &x])),
        neg(&mul(&[&a4, &x])),
        neg(&a6),
    ]);
    let congruence = add(&[
        mul(&[&y, &y]),
        mul(&[&number(&linear), &y]),
        number(&constant),
    ]);
    let solve = object("sympy.ntheory.residue_ntheory.polynomial_congruence", false);
    let modulus = field(curve, "modulus");
    items(&super::super::dispatch::call(
        &solve,
        vec![congruence, modulus],
        vec![],
    ))
}

fn points(curve: &Instance) -> Vec<Obj> {
    if over_rationals(curve) {
        value_error("Infinitely many points");
    }
    let n = small(&field(curve, "modulus"));
    let at = |i: i64| {
        let i = int(i);
        let all = solutions(curve, &i).into_iter();
        all.map(move |y| Obj::tuple(vec![i.clone(), y]))
    };
    (0..n).flat_map(at).collect()
}

/// The rational `x` of the points with this `y`, in SymPy's order.
fn rational_x(curve: &Instance, y: &Obj) -> Vec<Obj> {
    let [a1, a2, a3, a4, a6] = fields(curve, ["_a1", "_a2", "_a3", "_a4", "_a6"]);
    let x = Obj::Expr(crate::symbol::symbol("x"));
    let number = |a: &Obj| to_sympy(curve, a);
    let y = convert(curve, y);
    let constant = add(&[a6, neg(&mul(&[&a3, &y])), neg(&mul(&[&y, &y]))]);
    let linear = add(&[a4, neg(&mul(&[&a1, &y]))]);
    let cubic = add(&[
        mul(&[&x, &x, &x]),
        mul(&[&number(&a2), &x, &x]),
        mul(&[&number(&linear), &x]),
        number(&constant),
    ]);
    let roots = object("sympy.polys.polytools.ground_roots", false);
    let found = super::super::dispatch::call(&roots, vec![cubic, x], vec![]);
    let mut found: Vec<Obj> = items(&found);
    let number = |r: &Obj| {
        r.as_expr()
            .and_then(|r| r.as_rational())
            .expect("a rational root")
    };
    found.in_order_by_key(number);
    found
}

fn torsion_points(curve: &Rc<Instance>) -> Vec<Obj> {
    if !over_rationals(curve) {
        value_error("No torsion point for Finite Field.");
    }
    let mut all = vec![infinity(curve)];
    let one = int(1);
    for x in rational_x(curve, &int(0)) {
        all.push(point(curve, &x, &int(0), &one));
    }
    let divisors = super::super::dispatch::call(
        &object("sympy.ntheory.factor_.divisors", false),
        vec![discriminant(curve)],
        vec![("generator".to_string(), Obj::Bool(true))],
    );
    for d in items(&divisors) {
        let d = index(&d).expect("a divisor");
        // (the root is taken in floats)
        if d.bit_length() > 1000 {
            not_ported("torsion points with a discriminant of this size");
        }
        let root = d.to_f64().and_then(|d| Int::from_f64_trunc(d.sqrt()));
        let root = root.expect("a finite number");
        if &root * &root != d {
            continue;
        }
        let y = Obj::Int(root);
        for x in rational_x(curve, &y) {
            let p = point(curve, &x, &y, &one);
            if order_of(&p).is_some() {
                let opposite = negative(&p);
                all.extend([p, opposite]);
            }
        }
    }
    all.into_iter().map(Obj::Inst).collect()
}

/// `int(self._discrim)`.
fn discriminant(curve: &Instance) -> Obj {
    let int_class = object("builtins.int", true);
    super::super::dispatch::call(&int_class, vec![field(curve, "_discrim")], vec![])
}

/// `curve.minimal()`.
fn minimal(curve: &Rc<Instance>) -> Obj {
    let modulus = field(curve, "modulus");
    let [b2, b4, b6] = fields(curve, ["_b2", "_b4", "_b6"]);
    let zero = || int(0);
    if super::super::eval::py_eq(&modulus, &int(2)) {
        return Obj::Inst(curve.clone());
    }
    if super::super::eval::py_eq(&modulus, &int(3)) {
        let (a4, a6) = (op("/", &b4, &int(2)), op("/", &b6, &int(4)));
        let a2 = op("/", &b2, &int(4));
        return new_curve([a4, a6, zero(), a2, zero()], modulus);
    }
    let c6 = add(&[
        neg(&op("**", &b2, &int(3))),
        mul(&[&int(36), &b2, &b4]),
        neg(&mul(&[&int(216), &b6])),
    ]);
    let (a4, a6) = (mul(&[&int(-27), &c4(curve)]), mul(&[&int(-54), &c6]));
    new_curve([a4, a6, zero(), zero(), zero()], modulus)
}

fn c4(curve: &Instance) -> Obj {
    let [b2, b4] = fields(curve, ["_b2", "_b4"]);
    op("-", &op("**", &b2, &int(2)), &mul(&[&int(24), &b4]))
}

pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "elliptic_curve.EllipticCurve" => {
            let [a4, a6, a1, a2, a3, modulus] =
                args.bind(["a4", "a6", "a1", "a2", "a3", "modulus"], 2);
            let a = [a4, a6, a1, a2, a3].map(|a| a.unwrap_or_else(|| int(0)));
            new_curve(a, modulus.unwrap_or_else(|| int(0)))
        }
        "elliptic_curve.EllipticCurvePoint" => {
            let [x, y, z, curve] = args.bind(["x", "y", "z", "curve"], 4).map(required);
            match curve {
                Obj::Inst(c) if c.is(CURVE) => Obj::Inst(point(&c, &x, &y, &z)),
                _ => not_ported("a point of another curve"),
            }
        }
        _ => return Err(args),
    })
}

/// `curve(x, y, z=1)`.
pub(super) fn call_inst(curve: &Rc<Instance>, mut args: Args) -> Obj {
    let [x, y, z] = args.bind(["x", "y", "z"], 2);
    let z = z.unwrap_or_else(|| int(1));
    Obj::Inst(point(curve, &required(x), &required(y), &z))
}

pub(super) fn method(i: &Rc<Instance>, name: &str, mut args: Args) -> Option<Obj> {
    if name == "points_x" && i.is(CURVE) {
        let [x] = args.bind(["x"], 1).map(required);
        let pair = |y: Obj| Obj::tuple(vec![x.clone(), y]);
        if over_rationals(i) {
            let call = super::super::dispatch::call;
            let subs = super::super::eval::getattr(&i.get("_poly"), "subs");
            let poly = call(&subs, vec![i.get("x"), x.clone()], vec![]);
            let solve = object("sympy.solvers.solvers.solve", false);
            let found = items(&call(&solve, vec![poly], vec![]));
            return Some(Obj::list(found.into_iter().map(pair).collect()));
        }
        return Some(Obj::list(solutions(i, &x).into_iter().map(pair).collect()));
    }
    if name == "point_at_infinity" && i.is(POINT) {
        let [curve] = args.bind(["curve"], 1).map(required);
        return match curve {
            Obj::Inst(c) if c.is(CURVE) => Some(Obj::Inst(infinity(&c))),
            _ => None,
        };
    }
    let v = match (i.is(CURVE), name) {
        (true, "minimal") => minimal(i),
        (true, "points") => Obj::set(points(i)),
        (true, "torsion_points") => Obj::list(torsion_points(i)),
        (false, "order") => match order_of(i) {
            Some(n) => int(n),
            None => Obj::Expr(crate::numbers::s::infinity()),
        },
        _ => return None,
    };
    let [] = args.bind([], 0);
    Some(v)
}

/// The properties.
pub(super) fn attribute(i: &Rc<Instance>, name: &str) -> Option<Obj> {
    let method = |i: &Rc<Instance>| Obj::Method(Rc::new((Obj::Inst(i.clone()), name.to_string())));
    let missing = || -> ! { raise(ErrorKind::NotImplementedError, "Still not implemented") };
    if i.is(POINT) {
        return matches!(name, "order" | "point_at_infinity").then(|| method(i));
    }
    Some(match name {
        "minimal" | "points" | "points_x" | "torsion_points" => method(i),
        "characteristic" => match over_rationals(i) {
            true => int(0),
            false => field(i, "modulus"),
        },
        "discriminant" => discriminant(i),
        "is_singular" => Obj::Bool(is_zero(&discriminant(i))),
        "j_invariant" => {
            let cube = op("**", &c4(i), &int(3));
            to_sympy(i, &op("/", &cube, &field(i, "_discrim")))
        }
        "order" => {
            if over_rationals(i) {
                missing()
            }
            int(points(i).len() as i64)
        }
        "rank" => match field(i, "_rank") {
            Obj::None => missing(),
            r => r,
        },
        _ => return None,
    })
}

pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let point = |o: &Obj| match o {
        Obj::Inst(p) if p.is(POINT) => Some(p.clone()),
        _ => None,
    };
    let r = match (op, point(a), point(b)) {
        (Kind::Add, Some(p), Some(q)) => add_points(&p, &q),
        (Kind::Sub, Some(p), Some(q)) => add_points(&p, &negative(&q)),
        (Kind::Mult, Some(p), None) => times(&p, &index(b)?),
        (Kind::Mult, None, Some(p)) => times(&p, &index(a)?),
        _ => return None,
    };
    Some(Obj::Inst(r))
}

pub(super) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    match a {
        Obj::Inst(p) if op == Kind::USub && p.is(POINT) => Some(Obj::Inst(negative(p))),
        _ => None,
    }
}
