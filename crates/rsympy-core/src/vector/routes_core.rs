//! What the evaluator sees of the classes themselves: `vector.py`,
//! `dyadic.py`, `scalar.py`, `coordsysrect.py`, `orienters.py`, `point.py`,
//! `deloperator.py` and the operators of `basisdependent.py`.

use std::cell::RefCell;
use std::rc::Rc;

use super::basisdependent::{self as bd, Family};
use super::coordsys::{self, Names, Options};
use super::{deps, dyadic, express, matrix, operators, orienters, point, scalar, vector};
use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::{Chop, EvalfOptions};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::{ClassId as C, Tag};
use crate::matrices::{MatClass, special};
use crate::numbers::s;
use crate::ops;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::calls::class_has_attribute;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, convert, sympify_expr, type_error, type_name};
use crate::parsing::matobj;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun::Closure;
use crate::parsing::routes::{basic, dict, expr, exprs, flag, fuzzy, given, small, sympified};
use crate::parsing::routes_simp::simplify_options;

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    unary,
    eq,
    iterate,
    call_object,
    ..Area::NONE
};

/// `str(o)` for a name: a Python string or a SymPy object.
fn text(o: &Obj) -> String {
    match o {
        Obj::Str(t) => t.to_string(),
        Obj::Expr(e) => point::name_of(e),
        Obj::Int(i) => i.to_string(),
        _ => not_ported(format!("a {} as a name", type_name(o))),
    }
}

/// `vector_names` or `variable_names`.
fn names(o: Option<Obj>) -> Option<Vec<String>> {
    let items = match given(o)? {
        Obj::List(v) => v.borrow().clone(),
        Obj::Tuple(v) => v.to_vec(),
        o => not_ported(format!("names given as a {}", type_name(&o))),
    };
    if items.len() == 3 && items.iter().any(|x| !matches!(x, Obj::Str(_))) {
        not_ported("names that are no strings");
    }
    let text = |x: &Obj| match x {
        Obj::Str(t) => t.to_string(),
        _ => String::new(),
    };
    Some(items.iter().map(text).collect())
}

fn expr3(v: [Expr; 3]) -> Obj {
    Obj::tuple(exprs(v.to_vec()))
}

fn system(o: Option<Obj>, what: &str) -> Expr {
    let e = basic(o, what);
    if !coordsys::is_system(&e) {
        not_ported(format!("{what} with a {}", e.class_name()));
    }
    e
}

/// `transformation` as `CoordSys3D` takes it: `Err` for a Python tuple or
/// list of a matrix and a location, which stays one.
fn transformation(o: Option<Obj>) -> Result<Option<Expr>, (Expr, Expr)> {
    let items = match given(o) {
        None => return Ok(None),
        Some(Obj::Str(t)) => return Ok(Some(point::str_node(&t))),
        Some(Obj::Expr(e)) => return Ok(Some(e)),
        Some(Obj::Tuple(v)) => v.to_vec(),
        Some(Obj::List(v)) => v.borrow().clone(),
        // Lambda((x1, x2, x3), transformation(x1, x2, x3))
        Some(o @ (Obj::Lambda(_) | Obj::Run(_))) => {
            let x = ["x1", "x2", "x3"].map(|n| Obj::Expr(crate::symbol::dummy(Some(n), &[])));
            let v = dispatch::call(&o, x.to_vec(), vec![]);
            let lambda = dispatch::object("sympy.core.function.Lambda", true);
            let e = dispatch::call(&lambda, vec![Obj::tuple(x.to_vec()), v], vec![]);
            return Ok(Some(sympify_expr(&e)));
        }
        Some(Obj::Dict(_)) => type_error("transformation: wrong type <class 'dict'>"),
        Some(o) => not_ported(format!("CoordSys3D transformed by a {}", type_name(&o))),
    };
    let [a, b, ..] = items.as_slice() else {
        raise(ErrorKind::IndexError, "tuple index out of range")
    };
    match a {
        Obj::Expr(m) if matrix::is_matrix(m) => Err((m.clone(), sympify_expr(b))),
        _ => Ok(Some(crate::construct::raw(
            C::Tuple,
            vec![sympify_expr(a), sympify_expr(b)],
        ))),
    }
}

/// `CoordSys3D(name, transformation, parent, location, rotation_matrix,
/// vector_names, variable_names)`.
fn new_system(mut args: Args) -> Expr {
    let [name, t, parent, location, rotation, vectors, variables] = args.bind(
        [
            "name",
            "transformation",
            "parent",
            "location",
            "rotation_matrix",
            "vector_names",
            "variable_names",
        ],
        1,
    );
    let parent = given(parent).map(|o| sympify_expr(&o));
    let location = given(location).map(|o| sympify_expr(&o));
    let rotation = given(rotation).map(|o| basic(Some(o), "a rotation matrix"));
    make_system(
        &text(&name.expect("required")),
        t,
        parent.as_ref(),
        location.as_ref(),
        rotation.as_ref(),
        &names(vectors),
        &names(variables),
    )
}

fn make_system(
    name: &str,
    t: Option<Obj>,
    parent: Option<&Expr>,
    location: Option<&Expr>,
    rotation_matrix: Option<&Expr>,
    vector_names: &Option<Vec<String>>,
    variable_names: &Option<Vec<String>>,
) -> Expr {
    let t = transformation(t);
    let mut options = Options {
        name,
        transformation: None,
        parent,
        location,
        rotation_matrix,
        vector_names: vector_names.as_deref(),
        variable_names: variable_names.as_deref(),
    };
    match &t {
        Ok(t) => {
            options.transformation = t.as_ref();
            coordsys::new(&options)
        }
        Err((m, l)) => {
            if location.is_some() || rotation_matrix.is_some() {
                raise(
                    ErrorKind::ValueError,
                    "specify either `transformation` or `location`/`rotation_matrix`",
                );
            }
            options.rotation_matrix = Some(m);
            options.location = Some(l);
            coordsys::new(&options);
            // (only a Tuple is taken apart)
            raise(
                ErrorKind::AttributeError,
                "type object 'CoordSys3D' has no attribute '_calculate_lame_coefficients'",
            )
        }
    }
}

/// `VectorAdd(*args, evaluate=...)` and its like.
fn assoc(f: Family, make: fn(Family, Vec<Expr>, bool) -> Expr, mut args: Args) -> Expr {
    let evaluate = args.take("evaluate");
    args.no_more_keywords();
    let evaluate = evaluate.map_or_else(crate::ctx::evaluate, |v| v.truthy());
    make(f, args.sympify(), evaluate)
}

fn two(mut args: Args, names: [&str; 2]) -> (Expr, Expr) {
    let [a, b] = args.bind(names, 2);
    (sympified(a), sympified(b))
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if matches!(
        target,
        "sympy.simplify.simplify.simplify"
            | "sympy.simplify.trigsimp.trigsimp"
            | "sympy.polys.polytools.factor"
    ) {
        // expr._eval_simplify(**kwargs), expr._eval_trigsimp(**opts)
        let f = match args.pos.as_slice() {
            [Obj::Expr(e)]
                if Family::of(e).is_some()
                    && !args.kw.is_empty()
                    && target.ends_with(".simplify") =>
            {
                let e = e.clone();
                bd::simplify_with(&e, &simplify_options(&mut args))
            }
            [Obj::Expr(e)] if Family::of(e).is_some() && args.kw.is_empty() => {
                match target.rsplit('.').next() {
                    Some("simplify") => bd::simplify(e),
                    Some("trigsimp") => bd::trigsimp(e),
                    _ => return Err(args),
                }
            }
            _ => return Err(args),
        };
        return Ok(expr(f));
    }
    let Some(name) = target.strip_prefix("sympy.vector.") else {
        return Err(args);
    };
    let none = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    let form = |o: Option<Obj>| given(o).map(|o| text(&o));
    Ok(expr(match name {
        "vector.BaseVector" | "scalar.BaseScalar" => {
            let [i, sys, pretty, latex] =
                args.bind(["index", "system", "pretty_str", "latex_str"], 2);
            let make = if name == "vector.BaseVector" {
                vector::base_vector
            } else {
                scalar::base_scalar
            };
            make(
                &sympified(i),
                &sympified(sys),
                form(pretty).as_deref(),
                form(latex).as_deref(),
            )
        }
        "vector.VectorAdd" => assoc(Family::Vector, bd::add_with, args),
        "vector.VectorMul" => assoc(Family::Vector, bd::mul_with, args),
        "dyadic.DyadicAdd" => assoc(Family::Dyadic, bd::add_with, args),
        "dyadic.DyadicMul" => assoc(Family::Dyadic, bd::mul_with, args),
        "vector.VectorZero" => {
            none(&mut args);
            vector::zero()
        }
        "dyadic.DyadicZero" => {
            none(&mut args);
            dyadic::zero()
        }
        "vector.Cross" => {
            let (a, b) = two(args, ["expr1", "expr2"]);
            vector::cross_node(&a, &b)
        }
        "vector.Dot" => {
            let (a, b) = two(args, ["expr1", "expr2"]);
            vector::dot_node(&a, &b)
        }
        "vector.cross" => {
            let (a, b) = two(args, ["vect1", "vect2"]);
            vector::cross_of(&a, &b)
        }
        "vector.dot" => {
            let (a, b) = two(args, ["vect1", "vect2"]);
            vector::dot_of(&a, &b)
        }
        "dyadic.BaseDyadic" => {
            let (a, b) = two(args, ["vector1", "vector2"]);
            dyadic::base_dyadic(&a, &b)
        }
        "coordsysrect.CoordSys3D" => new_system(args),
        "deloperator.Del" => {
            none(&mut args);
            super::del::new()
        }
        "point.Point" => {
            let [name, position, parent] = args.bind(["name", "position", "parent_point"], 1);
            let position = position.map_or_else(vector::zero, |o| sympify_expr(&o));
            let parent = given(parent).map(|o| sympify_expr(&o));
            point::new(&text(&name.expect("required")), &position, parent.as_ref())
        }
        "orienters.AxisOrienter" => {
            let (angle, axis) = two(args, ["angle", "axis"]);
            orienters::axis(&angle, &axis)
        }
        "orienters.BodyOrienter" | "orienters.SpaceOrienter" => {
            let cls = if name.ends_with("BodyOrienter") {
                C::BodyOrienter
            } else {
                C::SpaceOrienter
            };
            let [a, b, c, order] = args.bind(["angle1", "angle2", "angle3", "rot_order"], 4);
            three_angle(cls, [a, b, c], order)
        }
        "orienters.QuaternionOrienter" => {
            let q = args.bind(["q0", "q1", "q2", "q3"], 4).map(sympified);
            orienters::quaternion(q.each_ref())
        }
        "functions.express" => {
            let [e, sys, sys2, variables] =
                args.bind(["expr", "system", "system2", "variables"], 2);
            let sys2 = given(sys2).map(|o| sympify_expr(&o));
            express::express(
                &sympified(e),
                &sympified(sys),
                sys2.as_ref(),
                flag(variables, false),
            )
        }
        "functions.matrix_to_vector" => {
            let [m, sys] = args.bind(["matrix", "system"], 2);
            let m = m.map(|m| expr(sympify_expr(&m)));
            let m = basic(m, "matrix_to_vector");
            if !matrix::is_matrix(&m) {
                not_ported(format!("matrix_to_vector of a {}", m.class_name()));
            }
            express::matrix_to_vector(&m, &system(sys, "matrix_to_vector"))
        }
        _ => return Err(args),
    }))
}

fn three_angle(cls: C, angles: [Option<Obj>; 3], order: Option<Obj>) -> Expr {
    let angles = angles.map(sympified);
    orienters::three_angle(cls, angles.each_ref(), &text(&order.expect("required")))
}

/// `**hints` that are all bools.
fn hints(args: &Args) -> Hints {
    let mut hints = Hints::default();
    if !args.pos.is_empty() {
        type_error("doit() takes 1 positional argument");
    }
    for (k, v) in &args.kw {
        match v {
            Obj::Bool(b) => hints.set(k, HintValue::Bool(*b)),
            _ => not_ported("doit with this hint"),
        }
    }
    hints
}

/// `e.evalf(...)` and `e.n(...)` of a vector or a dyadic.
fn evalf(e: &Expr, mut args: Args) -> Expr {
    let [n, subs, maxn, chop, strict, quad, _verbose] = args.bind(
        ["n", "subs", "maxn", "chop", "strict", "quad", "verbose"],
        0,
    );
    if given(quad).is_some() {
        not_ported("evalf with quad");
    }
    let subs = given(subs).map(|o| match o {
        Obj::Dict(d) => d
            .borrow()
            .iter()
            .map(|(k, v)| (sympify_expr(k), sympify_expr(v)))
            .collect(),
        o => not_ported(format!("evalf with subs a {}", type_name(&o))),
    });
    let count = |o: Option<Obj>, default| o.map_or(default, |o| small(&o, "a precision"));
    let options = EvalfOptions {
        subs,
        text_subs: vec![],
        quadosc: false,
        maxn: count(maxn, 100),
        chop: match chop {
            None | Some(Obj::Bool(false)) => Chop::No,
            Some(Obj::Bool(true)) => Chop::Yes,
            _ => not_ported("evalf with this chop"),
        },
        strict: flag(strict, false),
    };
    bd::evalf(e, count(n, 15), &options)
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Expr(e) = obj else { return Err(args) };
    if !e.info().area {
        return Err(args);
    }
    match e.cls() {
        C::CoordSys3D => return system_method(e, name, args),
        C::VectorPoint => return point_method(e, name, args),
        C::Del => return del_method(name, args),
        C::BaseVector | C::BaseScalar if name == "__str__" => {
            args.bind::<0>([], 0);
            return Ok(Obj::str(&e.to_string()));
        }
        C::Dot if name == "doit" => {
            return Ok(expr(e.doit(&hints(&args))));
        }
        _ => {}
    }
    if orienters::is_orienter(e) {
        return orienter_method(e, name, args);
    }
    let Some(f) = Family::of(e) else {
        return Err(args);
    };
    let mut args = args;
    let one = |args: &mut Args| {
        let [other] = args.bind(["other"], 1);
        sympified(other)
    };
    let none = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    // what both have
    let r = match name {
        "doit" => Some(e.doit(&hints(&args))),
        "evalf" | "n" => return Ok(expr(evalf(e, args))),
        "simplify" if args.pos.is_empty() => {
            Some(bd::simplify_with(e, &simplify_options(&mut args)))
        }
        "simplify" | "trigsimp" | "factor" => {
            if !args.pos.is_empty() || !args.kw.is_empty() {
                not_ported(format!("{name} with arguments"));
            }
            Some(match name {
                "simplify" => bd::simplify(e),
                "trigsimp" => bd::trigsimp(e),
                _ => bd::factor(e),
            })
        }
        "diff" => {
            args.no_more_keywords();
            Some(bd::diff(e, &args.sympify(), crate::derivative::EVALUATED))
        }
        "as_numer_denom" => {
            none(&mut args);
            return Ok(Obj::tuple(vec![expr(e.clone()), expr(s::one())]));
        }
        "as_coeff_Mul" => {
            args.bind(["rational"], 0);
            return Ok(Obj::tuple(vec![expr(s::one()), expr(e.clone())]));
        }
        "as_coeff_add" => {
            args.no_more_keywords();
            let terms = bd::as_coeff_add(e).1;
            return Ok(Obj::tuple(vec![
                Obj::Int(0.into()),
                Obj::tuple(exprs(terms)),
            ]));
        }
        _ => None,
    };
    if let Some(r) = r {
        return Ok(expr(r));
    }
    if f == Family::Dyadic {
        return Ok(expr(match name {
            "dot" => dyadic::dot(e, &one(&mut args)),
            "cross" => dyadic::cross(e, &one(&mut args)),
            "to_matrix" => {
                let [sys, second] = args.bind(["system", "second_system"], 1);
                let second = given(second).map(|o| system(Some(o), "Dyadic.to_matrix"));
                let sys = system(sys, "Dyadic.to_matrix");
                dyadic::to_matrix(e, &sys, second.as_ref())
            }
            "normalize" if bd::is_zero(e) => {
                none(&mut args);
                e.clone()
            }
            _ => return Err(args),
        }));
    }
    Ok(expr(match name {
        "dot" => {
            let other = one(&mut args);
            if other.is_cls(C::Del) {
                return Ok(directional_derivative(e));
            }
            vector::dot(e, &other)
        }
        "cross" => vector::cross(e, &one(&mut args)),
        "outer" => vector::outer(e, &one(&mut args)),
        "magnitude" => {
            none(&mut args);
            vector::magnitude(e)
        }
        "normalize" => {
            none(&mut args);
            vector::normalize(e)
        }
        "equals" => {
            let other = one(&mut args);
            return Ok(fuzzy(vector::equals(e, &other)));
        }
        "projection" => {
            let [other, scalar] = args.bind(["other", "scalar"], 1);
            vector::projection(e, &sympified(other), flag(scalar, false))
        }
        "to_matrix" => {
            let [sys] = args.bind(["system"], 1);
            vector::to_matrix(e, &system(sys, "Vector.to_matrix"))
        }
        "separate" => {
            none(&mut args);
            let parts = vector::separate(e);
            return Ok(dict(
                parts.iter().map(|(k, v)| (k.clone(), expr(v.clone()))),
                expr,
            ));
        }
        _ => return Err(args),
    }))
}

fn system_method(this: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    let none = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    Ok(match name {
        "base_vectors" => {
            none(&mut args);
            expr3(coordsys::base_vectors(this))
        }
        "base_scalars" => {
            none(&mut args);
            expr3(coordsys::base_scalars(this))
        }
        "lame_coefficients" => {
            none(&mut args);
            expr3(coordsys::lame_coefficients(this))
        }
        "transformation_to_parent" => {
            none(&mut args);
            let v = coordsys::transformation_to_parent(this);
            if coordsys::transformation(this).is_cls(C::Lambda) {
                // (what the Lambda gives: a Tuple)
                return Ok(expr(crate::construct::raw(C::Tuple, v.to_vec())));
            }
            expr3(v)
        }
        "transformation_from_parent_function" => {
            none(&mut args);
            let t = coordsys::transformation(this);
            match t.cls() {
                C::Str => {
                    let at = NAMED.iter().position(|n| t.name() == Some(n));
                    let at = at.expect("a known transformation") as i64;
                    Closure::object(SYSTEMS, INVERSE, at, vec![])
                }
                C::Lambda => CALCULATED.with_borrow(|v| {
                    let found = v.iter().find(|(e, _)| e == this);
                    found.map_or(Obj::None, |(_, f)| f.clone())
                }),
                _ => not_ported("CoordSys3D.transformation_from_parent_function"),
            }
        }
        "_calculate_inv_trans_equations" => {
            none(&mut args);
            let f = calculated_inverse(this);
            CALCULATED.with_borrow_mut(|v| {
                v.retain(|(e, _)| e != this);
                v.push((this.clone(), f));
            });
            Obj::None
        }
        "transformation_from_parent" => {
            none(&mut args);
            expr3(coordsys::transformation_from_parent(this))
        }
        "rotation_matrix" => {
            let [other] = args.bind(["other"], 1);
            let other = sympified(other);
            if other == *this {
                return Ok(matobj::wrap(special::eye(MatClass::Dense, 3, 3)));
            }
            expr(coordsys::rotation_matrix(this, &other))
        }
        "position_wrt" => {
            let [other] = args.bind(["other"], 1);
            expr(coordsys::position_wrt(this, &sympified(other)))
        }
        "scalar_map" => {
            let [other] = args.bind(["other"], 1);
            let map = coordsys::scalar_map(this, &system(other, "CoordSys3D.scalar_map"));
            dict(map.iter().map(|(k, v)| (k.clone(), expr(v.clone()))), expr)
        }
        "locate_new" => {
            let [name, position, vectors, variables] =
                args.bind(["name", "position", "vector_names", "variable_names"], 2);
            let (vectors, variables) = (names(vectors), names(variables));
            expr(coordsys::locate_new(
                this,
                &text(&name.expect("required")),
                &sympified(position),
                Names {
                    location: None,
                    vector_names: vectors.as_deref(),
                    variable_names: variables.as_deref(),
                },
            ))
        }
        "orient_new" => {
            let [name, o, location, vectors, variables] = args.bind(
                [
                    "name",
                    "orienters",
                    "location",
                    "vector_names",
                    "variable_names",
                ],
                2,
            );
            let list = match o.expect("required") {
                Obj::Expr(e) if orienters::is_orienter(&e) => {
                    return Ok(oriented(this, name, &e, [location, vectors, variables]));
                }
                Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().to_vec(),
                Obj::Tuple(v) => v.iter().map(sympify_expr).collect(),
                Obj::List(v) => v.borrow().iter().map(sympify_expr).collect(),
                o => not_ported(format!("orient_new with a {}", type_name(&o))),
            };
            with_names([location, vectors, variables], |n| {
                coordsys::orient_new_all(this, &text(&name.expect("required")), &list, n)
            })
        }
        "orient_new_axis" => {
            let [name, angle, axis, l, v, w] = args.bind(
                [
                    "name",
                    "angle",
                    "axis",
                    "location",
                    "vector_names",
                    "variable_names",
                ],
                3,
            );
            let o = orienters::axis(&sympified(angle), &sympified(axis));
            oriented(this, name, &o, [l, v, w])
        }
        "orient_new_body" | "orient_new_space" => {
            let [name_, a, b, c, order, l, v, w] = args.bind(
                [
                    "name",
                    "angle1",
                    "angle2",
                    "angle3",
                    "rotation_order",
                    "location",
                    "vector_names",
                    "variable_names",
                ],
                5,
            );
            let cls = if name == "orient_new_body" {
                C::BodyOrienter
            } else {
                C::SpaceOrienter
            };
            oriented(this, name_, &three_angle(cls, [a, b, c], order), [l, v, w])
        }
        "orient_new_quaternion" => {
            let [name, a, b, c, d, l, v, w] = args.bind(
                [
                    "name",
                    "q0",
                    "q1",
                    "q2",
                    "q3",
                    "location",
                    "vector_names",
                    "variable_names",
                ],
                5,
            );
            let q = [a, b, c, d].map(sympified);
            oriented(this, name, &orienters::quaternion(q.each_ref()), [l, v, w])
        }
        "create_new" => {
            let [name, t, variables, vectors] = args.bind(
                ["name", "transformation", "variable_names", "vector_names"],
                2,
            );
            let name = text(&name.expect("required"));
            let (vectors, variables) = (names(vectors), names(variables));
            expr(make_system(
                &name,
                t,
                Some(this),
                None,
                None,
                &vectors,
                &variables,
            ))
        }
        "_rotation_trans_equations" => {
            let [m, equations] = args.bind(["matrix", "equations"], 2);
            let m = basic(m, "a rotation matrix");
            if !matrix::is_matrix(&m) {
                not_ported("_rotation_trans_equations of another matrix");
            }
            let v = crate::parsing::routes::expr_items(
                &equations.expect("required"),
                "_rotation_trans_equations",
            );
            Obj::tuple(exprs(coordsys::rotation_trans_equations(&m, &v)))
        }
        "_check_orthogonality" => {
            let [l] = args.bind(["equations"], 1);
            let l = basic(l, "_check_orthogonality");
            if !matches!(l.cls(), C::Lambda | C::IdentityFunction) {
                not_ported(format!("_check_orthogonality of a {}", l.class_name()));
            }
            Obj::Bool(coordsys::check_orthogonality(&l))
        }
        "_inverse_rotation_matrix" => {
            none(&mut args);
            let m = matrix::inverse(&coordsys::parent_rotation_matrix(this));
            let (r, c) = matrix::shape(&m);
            let flat = matrix::flat(&m).iter().map(deps::simplify).collect();
            expr(matrix::matrix(r, c, flat))
        }
        _ => return Err(args),
    })
}

/// Calls `f` with `[location, vector_names, variable_names]`.
fn with_names(given_: [Option<Obj>; 3], f: impl FnOnce(Names) -> Expr) -> Obj {
    let [location, vectors, variables] = given_;
    let location = given(location).map(|o| sympify_expr(&o));
    let (vectors, variables) = (names(vectors), names(variables));
    expr(f(Names {
        location: location.as_ref(),
        vector_names: vectors.as_deref(),
        variable_names: variables.as_deref(),
    }))
}

fn oriented(this: &Expr, name: Option<Obj>, orienter: &Expr, names: [Option<Obj>; 3]) -> Obj {
    let name = text(&name.expect("required"));
    with_names(names, |n| coordsys::orient_new(this, &name, orienter, n))
}

fn point_method(this: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "position_wrt" => {
            let [other] = args.bind(["other"], 1);
            expr(point::position_wrt(this, &sympified(other)))
        }
        "locate_new" => {
            let [name, position] = args.bind(["name", "position"], 2);
            expr(point::locate_new(
                this,
                &text(&name.expect("required")),
                &sympified(position),
            ))
        }
        "express_coordinates" => {
            let [sys] = args.bind(["coordinate_system"], 1);
            let sys = system(sys, "Point.express_coordinates");
            Obj::tuple(exprs(point::express_coordinates(this, &sys)))
        }
        _ => return Err(args),
    })
}

fn del_method(name: &str, mut args: Args) -> Result<Obj, Args> {
    let (f, what): (fn(&Expr, bool) -> Expr, _) = match name {
        "gradient" | "__call__" => (operators::gradient, "scalar_field"),
        "dot" => (operators::divergence, "vect"),
        "cross" => (operators::curl, "vect"),
        _ => return Err(args),
    };
    let [field, doit] = args.bind([what, "doit"], 1);
    Ok(expr(f(&sympified(field), flag(doit, false))))
}

fn orienter_method(this: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if name != "rotation_matrix" {
        return Err(args);
    }
    let sys = if this.is_cls(C::AxisOrienter) {
        let [sys] = args.bind(["system"], 1);
        system(sys, "AxisOrienter.rotation_matrix")
    } else {
        args.bind::<0>([], 0);
        s::zero()
    };
    Ok(expr(orienters::rotation_matrix(this, &sys)))
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let e = match obj {
        Obj::Expr(e) if e.info().area => e,
        // Expr.is_scalar
        Obj::Expr(e)
            if name == "is_scalar"
                && e.is_a(Tag::Expr)
                && !e.is_a(Tag::MatrixExpr)
                && e.as_mat().is_none()
                && e.class_name() != "ArrayDerivative" =>
        {
            return Some(Obj::Bool(true));
        }
        // Vector.zero, Dyadic.zero
        Obj::Entry(entry) if name == "zero" => {
            return match entry.target.strip_prefix("sympy.vector.")? {
                "vector.Vector" => Some(expr(vector::zero())),
                "dyadic.Dyadic" => Some(expr(dyadic::zero())),
                _ => None,
            };
        }
        _ => return None,
    };
    if !super::owns(e.cls()) {
        return None;
    }
    if name == "func" || name == "__class__" {
        return Some(dispatch::object(e.info().path, true));
    }
    let family = Family::of(e);
    let or_none = |e: Option<&Expr>| e.map_or(Obj::None, |e| expr(e.clone()));
    let v = match (e.cls(), name) {
        (_, "kind") => return Some(Obj::Kind(Rc::new(crate::kind::kind(e)))),
        (_, "args") => return Some(Obj::tuple(exprs(e.args().to_vec()))),
        (C::CoordSys3D, _) => {
            if let Some(v) = coordsys::base_attribute(e, name) {
                return Some(expr(v));
            }
            match name {
                "origin" | "_origin" => coordsys::origin(e),
                "_parent" => return Some(or_none(coordsys::parent(e))),
                "_root" => coordsys::root(e),
                "_parent_rotation_matrix" => coordsys::parent_rotation_matrix(e),
                "_transformation" => coordsys::transformation(e).clone(),
                "_name" => return Some(Obj::str(coordsys::name(e))),
                // (all that __new__ sets starts with "_", but for the
                // names of the vectors and scalars)
                _ if !name.starts_with('_') && !class_has_attribute(e, name) => raise(
                    ErrorKind::AttributeError,
                    format!("'CoordSys3D' object has no attribute '{name}'"),
                ),
                _ => return None,
            }
        }
        (C::BaseVector | C::BaseScalar, "system" | "_system") => e.arg(1).clone(),
        (C::BaseVector | C::BaseScalar, "_pretty_form") => {
            return Some(Obj::str(&super::pretty::pretty_form(e)));
        }
        (C::BaseVector | C::BaseScalar, "_latex_form") => {
            return Some(Obj::str(&super::printing::latex_form(e)));
        }
        (C::BaseVector | C::BaseScalar, "_name") => return Some(Obj::str(&e.to_string())),
        (C::VectorPoint, "_name") => return Some(Obj::str(point::name(e))),
        (C::VectorPoint, "_pos") => point::position(e).clone(),
        (C::VectorPoint, "_parent") => return Some(or_none(point::parent(e))),
        (C::VectorPoint, "_root") => point::root(e),
        (C::AxisOrienter, "angle") => e.arg(0).clone(),
        (C::AxisOrienter, "axis") => e.arg(1).clone(),
        (C::BodyOrienter | C::SpaceOrienter, "angle1") => e.arg(0).clone(),
        (C::BodyOrienter | C::SpaceOrienter, "angle2") => e.arg(1).clone(),
        (C::BodyOrienter | C::SpaceOrienter, "angle3") => e.arg(2).clone(),
        (C::QuaternionOrienter, "q0") => e.arg(0).clone(),
        (C::QuaternionOrienter, "q1") => e.arg(1).clone(),
        (C::QuaternionOrienter, "q2") => e.arg(2).clone(),
        (C::QuaternionOrienter, "q3") => e.arg(3).clone(),
        (C::VectorMul, "base_vector") | (C::DyadicMul, "base_dyadic") => bd::base_instance(e),
        (C::VectorMul | C::DyadicMul, "measure_number") => bd::measure_number(e),
        (_, "components") if family.is_some() => {
            let components = bd::components(e);
            return Some(dict(
                components.iter().map(|(k, v)| (k.clone(), expr(v.clone()))),
                expr,
            ));
        }
        (_, "_projections") if family == Some(Family::Vector) => {
            return Some(Obj::tuple(exprs(vector::projections(e).to_vec())));
        }
        (_, "is_scalar") if family == Some(Family::Vector) => return Some(Obj::Bool(false)),
        (_, "is_Vector") if family == Some(Family::Vector) => return Some(Obj::Bool(true)),
        (_, "zero") => family?.zero(),
        _ => return None,
    };
    Some(expr(v))
}

/// The function that `v.dot(Del())` is, and its answer for `field`.
fn directional_derivative(v: &Expr) -> Obj {
    let captured = vec![("self".to_string(), expr(v.clone()))];
    Closure::object(VECTOR, DERIVATIVE, 0, captured)
}

const VECTOR: &str = "sympy.vector.vector";
const DERIVATIVE: &str = "Vector.dot.<locals>.directional_derivative";

const SYSTEMS: &str = "sympy.vector.coordsysrect";
const INVERSE: &str = "CoordSys3D._set_inv_trans_equations.<locals>.<lambda>";
/// The transformations with a name, in the order of the lambdas there.
const NAMED: [&str; 3] = ["cartesian", "spherical", "cylindrical"];

const CALCULATED_INVERSE: &str = "CoordSys3D._calculate_inv_trans_equations.<locals>.<lambda>";

thread_local! {
    /// The systems whose `_calculate_inv_trans_equations` was called, with
    /// the function that it leaves in them.
    static CALCULATED: RefCell<Vec<(Expr, Obj)>> = const { RefCell::new(Vec::new()) };
}

/// The function that `_calculate_inv_trans_equations` makes.
fn calculated_inverse(this: &Expr) -> Obj {
    let dummies = |names: [&str; 3]| names.map(|n| crate::symbol::dummy(Some(n), &[]));
    let (of, to) = (dummies(["x1", "x2", "x3"]), dummies(["x", "y", "z"]));
    let equations = coordsys::equations_at(coordsys::transformation(this), &of);
    let equations = [0, 1, 2].map(|i| ops::sub(&equations[i], &to[i]));
    let found = crate::solver_calls::solve_dicts(&equations, &of);
    let Some(found) = found.first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    let solved = of.iter().map(|x| {
        let value = found.iter().find(|(k, _)| k == x);
        let (_, v) =
            value.unwrap_or_else(|| raise(ErrorKind::KeyError, crate::printing::str_of(x)));
        expr(v.clone())
    });
    let mut captured = vec![("solved".to_string(), Obj::tuple(solved.collect()))];
    let names = ["x", "y", "z"].into_iter().map(str::to_string);
    captured.extend(names.zip(to.map(expr)));
    Closure::object(SYSTEMS, CALCULATED_INVERSE, 0, captured)
}

/// Calls what `transformation_from_parent_function` gives.
pub(crate) fn call_inverse(f: &Closure, args: &Args) -> Option<Obj> {
    if f.module != SYSTEMS || !args.kw.is_empty() {
        return None;
    }
    let [x, y, z] = args.pos.as_slice() else {
        return None;
    };
    if f.name == CALCULATED_INVERSE {
        // tuple(i.subs([(x, x1), (y, x2), (z, x3)]) for i in solved)
        let captured = f.captured.borrow();
        let get = |name: &str| {
            captured
                .iter()
                .find(|(k, _)| k == name)
                .map(|(_, v)| v.clone())
        };
        let pairs = [("x", x), ("y", y), ("z", z)]
            .map(|(n, v)| Some(Obj::tuple(vec![get(n)?, v.clone()])))
            .into_iter()
            .collect::<Option<Vec<_>>>()?;
        let values = dispatch::iterate(&get("solved")?);
        let values = values
            .iter()
            .map(|v| dispatch::method(v, "subs", vec![Obj::list(pairs.clone())], vec![]));
        return Some(Obj::tuple(values.collect()));
    }
    if f.name != INVERSE {
        return None;
    }
    let name = NAMED.get(usize::try_from(f.index).ok()?)?;
    if *name == "cartesian" {
        return Some(Obj::tuple(args.pos.clone()));
    }
    let xyz = [x, y, z].map(sympify_expr);
    Some(expr3(coordsys::named_inverse(name, &xyz)))
}

pub(crate) fn call_closure(f: &Closure, field: &Obj) -> Option<Obj> {
    if (f.module.as_str(), f.name.as_str()) != (VECTOR, DERIVATIVE) {
        return None;
    }
    let captured = f.captured.borrow();
    let (_, Obj::Expr(v)) = captured.first()? else {
        return None;
    };
    let field = sympify_expr(field);
    Some(expr(super::functions::directional_derivative(&field, v)))
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let family = |o: &Obj| match o {
        Obj::Expr(e) => Family::of(e),
        _ => None,
    };
    let (fa, fb) = (family(a), family(b));
    if let Obj::Expr(e) = a
        && e.is_cls(C::Del)
    {
        // Del.__and__ and Del.__xor__
        return Some(expr(match op {
            Kind::BitAnd => operators::divergence(&sympify_expr(b), false),
            Kind::BitXor => operators::curl(&sympify_expr(b), false),
            _ => return None,
        }));
    }
    if fa.is_none() && fb.is_none() {
        return None;
    }
    if let (Kind::BitAnd, Some(Family::Vector), Obj::Expr(v), Obj::Expr(del)) = (op, fa, a, b)
        && del.is_cls(C::Del)
    {
        return Some(directional_derivative(v));
    }
    let number = |o: &Obj| match o {
        Obj::Expr(e) => e.clone(),
        Obj::Int(_) | Obj::Float(_) => convert(o).expect("a number"),
        o => not_ported(format!("a vector and a {}", type_name(o))),
    };
    let f: fn(&Expr, &Expr) -> Expr = match (op, fa) {
        (Kind::Add, _) => ops::add,
        (Kind::Sub, _) => ops::sub,
        (Kind::Mult, _) => ops::mul,
        (Kind::Div, _) => ops::div,
        (Kind::BitAnd, Some(Family::Vector)) => vector::dot,
        (Kind::BitXor, Some(Family::Vector)) => vector::cross,
        (Kind::BitOr, Some(Family::Vector)) => vector::outer,
        (Kind::BitAnd, Some(Family::Dyadic)) => dyadic::dot,
        (Kind::BitXor, Some(Family::Dyadic)) => dyadic::cross,
        _ => return None,
    };
    Some(expr(f(&number(a), &number(b))))
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    match (op, a) {
        (Kind::USub, Obj::Expr(e)) => bd::neg(e).map(expr),
        _ => None,
    }
}

/// `BasisDependentZero.__eq__`.
fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let zero = |o: &Obj| matches!(o, Obj::Expr(e) if bd::is_zero(e));
    match (a, b) {
        (Obj::Expr(x), Obj::Expr(y)) if zero(a) || zero(b) => Some(x == y),
        _ if zero(a) || zero(b) => Some(false),
        _ => None,
    }
}

fn iterate(obj: &Obj) -> Option<Vec<Obj>> {
    match obj {
        Obj::Expr(e) if coordsys::is_system(e) => Some(exprs(coordsys::base_vectors(e).to_vec())),
        _ => None,
    }
}

fn call_object(obj: &Obj, args: Args) -> Result<Obj, Args> {
    match obj {
        Obj::Expr(e) if e.is_cls(C::Del) => del_method("__call__", args),
        _ => Err(args),
    }
}
