//! The names and methods of `sympy.liealgebras` (see `parsing::areas`).

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AttrValue, Expr};
use crate::generated::ClassId as C;
use crate::parsing::areas::Area;
use crate::parsing::eval::{Args, type_error, type_name};
use crate::parsing::pyobj::Obj;

use rsympy_num::Int;

use super::cartan_type::{self, CartanType, Count, Series};
use super::weyl_group::{self, ElementOrder, GroupOrder};
use super::{Coef, Root, root_system};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    eq,
    ..Area::NONE
};

const CLASSES: [(Series, C); 7] = [
    (Series::A, C::TypeA),
    (Series::B, C::TypeB),
    (Series::C, C::TypeC),
    (Series::D, C::TypeD),
    (Series::E, C::TypeE),
    (Series::F, C::TypeF),
    (Series::G, C::TypeG),
];

/// `TypeA(n)`, ...: atoms that are equal whatever their `n`.
fn node(cls: C, series: &str, n: i64) -> Expr {
    let attrs = vec![
        ("n", AttrValue::Int(Int::from(n))),
        ("series", AttrValue::Str(series.into())),
    ];
    Expr::make_with_attrs(cls, vec![], attrs)
}

fn type_node(t: &CartanType) -> Expr {
    let cls = CLASSES.iter().find(|(s, _)| *s == t.series);
    node(cls.expect("one of them").1, t.series.letter(), t.n)
}

/// What a `TypeA(n)`, ... stands for.
fn type_of(e: &Expr) -> Option<CartanType> {
    let (series, _) = CLASSES.iter().find(|(_, c)| e.is_cls(*c))?;
    match e.attr("n") {
        Some(AttrValue::Int(n)) => Some(CartanType::new(*series, n.as_i64()?)),
        _ => None,
    }
}

fn small(i: i64) -> Obj {
    Obj::Int(Int::from(i))
}

fn int(o: Option<Obj>) -> i64 {
    match o {
        Some(Obj::Int(i)) => i
            .as_i64()
            .unwrap_or_else(|| not_ported("an int this large")),
        Some(o) => not_ported(format!("a {} for an int", type_name(&o))),
        None => unreachable!("a required argument"),
    }
}

/// `CartanType(c)`.
fn cartan_type(c: &Obj) -> Option<CartanType> {
    match c {
        Obj::Str(t) => cartan_type::cartan_type_str(t),
        Obj::List(l) => match l.borrow().as_slice() {
            [] | [_] => raise(ErrorKind::IndexError, "list index out of range"),
            [Obj::Str(letter), n, ..] => cartan_type::cartan_type(letter, int(Some(n.clone()))),
            _ => not_ported("CartanType of this list"),
        },
        _ => type_error("Argument must be a string (e.g. 'A3') or a list (e.g. ['A', 3])"),
    }
}

/// `None` has no method `name`.
fn there(t: Option<CartanType>, name: &str) -> CartanType {
    t.unwrap_or_else(|| {
        raise(
            ErrorKind::AttributeError,
            format!("'NoneType' object has no attribute '{name}'"),
        )
    })
}

fn root(r: &Root) -> Obj {
    let coef = |c: &Coef| match c {
        Coef::Int(i) => Obj::Int(i.clone()),
        Coef::Float(x) => Obj::Float(*x),
        Coef::Expr(e) => Obj::Expr(e.clone()),
    };
    Obj::list(r.iter().map(coef).collect())
}

fn root_arg(o: Option<Obj>) -> Root {
    let coef = |o: &Obj| match o {
        Obj::Int(i) => Coef::Int(i.clone()),
        Obj::Float(x) => Coef::Float(*x),
        Obj::Expr(e) => Coef::Expr(e.clone()),
        o => not_ported(format!("a {} in a root", type_name(o))),
    };
    match o {
        Some(Obj::List(l)) => l.borrow().iter().map(coef).collect(),
        Some(Obj::Tuple(t)) => t.iter().map(coef).collect(),
        _ => not_ported("a root that is no list"),
    }
}

/// `{1: roots[0], 2: roots[1], ...}`.
fn numbered(roots: &[Root]) -> Obj {
    let items = roots.iter().zip(1i64..);
    let items = items.map(|(r, i)| (small(i), root(r))).collect();
    Obj::Dict(Rc::new(RefCell::new(items)))
}

/// A `Matrix`.
fn matrix() -> ! {
    not_ported("sympy.matrices.dense.MutableDenseMatrix")
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.liealgebras.") else {
        return Err(args);
    };
    Ok(match name {
        "cartan_type.CartanType" => {
            args.no_more_keywords();
            let Some(c) = args.pos.first() else {
                raise(ErrorKind::IndexError, "tuple index out of range");
            };
            cartan_type(c).map_or(Obj::None, |t| Obj::Expr(type_node(&t)))
        }
        "cartan_type.Standard_Cartan" => {
            let [series, n] = args.bind(["series", "n"], 2);
            let Some(Obj::Str(series)) = series else {
                not_ported("a series that is no string")
            };
            Obj::Expr(node(C::StandardCartan, &series, int(n)))
        }
        "cartan_matrix.CartanMatrix" => {
            let [ct] = args.bind(["ct"], 1);
            let t = there(cartan_type(&ct.expect("required")), "cartan_matrix");
            t.cartan_matrix();
            matrix()
        }
        "dynkin_diagram.DynkinDiagram" => {
            let [t] = args.bind(["t"], 1);
            let t = there(cartan_type(&t.expect("required")), "dynkin_diagram");
            Obj::str(&t.dynkin_diagram())
        }
        "root_system.RootSystem" | "weyl_group.WeylGroup" => {
            let (cls, param) = match name {
                "root_system.RootSystem" => (C::RootSystem, "cartantype"),
                _ => (C::WeylGroup, "cartantype"),
            };
            let [t] = args.bind([param], 1);
            let t = cartan_type(&t.expect("required"));
            let t = t.map_or(AttrValue::None, |t| AttrValue::Expr(type_node(&t)));
            Obj::Expr(Expr::make_with_attrs(cls, vec![], vec![("cartan_type", t)]))
        }
        _ => {
            let Some((series, _)) = CLASSES.iter().find(|(s, _)| {
                let low = s.letter().to_ascii_lowercase();
                name == format!("type_{low}.Type{}", s.letter())
            }) else {
                return Err(args);
            };
            let [n] = args.bind(["n"], 1);
            Obj::Expr(type_node(&CartanType::new(*series, int(n))))
        }
    })
}

fn type_method(t: &CartanType, name: &str, mut args: Args) -> Result<Obj, Args> {
    use Series::*;
    Ok(match (name, t.series) {
        ("simple_root", _) => {
            let [i] = args.bind(["i"], 1);
            t.simple_root(int(i)).map_or(Obj::None, |r| root(&r))
        }
        ("basic_root", A | B | C | D | E | F) => {
            let [i, j] = args.bind(["i", "j"], 2);
            root(&t.basic_root(int(i), int(j)))
        }
        (
            "rank" | "dimension" | "roots" | "basis" | "positive_roots" | "cartan_matrix"
            | "dynkin_diagram",
            _,
        )
        | ("highest_root", A)
        | ("lie_algebra", A | B | C | D) => {
            args.bind::<0>([], 0);
            match name {
                "rank" => small(t.rank()),
                "dimension" => small(t.dimension()),
                "roots" => small(t.roots()),
                "basis" => match t.basis() {
                    Count::Int(i) => small(i),
                    Count::Float(x) => Obj::Float(x),
                },
                "positive_roots" => numbered(&t.positive_roots()),
                "cartan_matrix" => {
                    t.cartan_matrix();
                    matrix()
                }
                "dynkin_diagram" => Obj::str(&t.dynkin_diagram()),
                "highest_root" => root(&t.highest_root()),
                _ => Obj::str(&t.lie_algebra()),
            }
        }
        _ => return Err(args),
    })
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Expr(e) = obj else { return Err(args) };
    if let Some(t) = type_of(e) {
        return type_method(&t, name, args);
    }
    let cls = e.cls();
    if cls == C::StandardCartan {
        return match name {
            "rank" => Ok(attribute(obj, "n").expect("an attribute")),
            _ => Err(args),
        };
    }
    if !matches!(cls, C::RootSystem | C::WeylGroup) {
        return Err(args);
    }
    let Some(AttrValue::Expr(t)) = e.attr("cartan_type") else {
        not_ported("a method of a RootSystem or WeylGroup without a type");
    };
    let t = type_of(t).expect("a type");
    Ok(match (cls, name) {
        (C::RootSystem, "add_simple_roots") => {
            let [a, b] = args.bind(["root1", "root2"], 2);
            root(&root_system::add_simple_roots(&t, int(a), int(b)))
        }
        (C::RootSystem, "add_as_roots") => {
            let [a, b] = args.bind(["root1", "root2"], 2);
            match root_system::add_as_roots(&t, &root_arg(a), &root_arg(b)) {
                Some(r) => root(&r),
                None => Obj::str("The sum of these two roots is not a root"),
            }
        }
        (C::WeylGroup, "element_order" | "matrix_form") => {
            let [w] = args.bind(["weylelt"], 1);
            let Some(Obj::Str(w)) = w else {
                not_ported("an element that is no string")
            };
            if name == "matrix_form" {
                weyl_group::matrix_form(&t, &w);
                matrix()
            }
            match weyl_group::element_order(&t, &w) {
                ElementOrder::Int(n) => Obj::Int(Int::from(n)),
                ElementOrder::Float(x) => Obj::Float(x),
            }
        }
        (C::RootSystem, "simple_roots" | "all_roots" | "root_space" | "cartan_matrix")
        | (C::RootSystem, "dynkin_diagram")
        | (C::WeylGroup, "generators" | "group_order" | "group_name" | "coxeter_diagram") => {
            args.bind::<0>([], 0);
            match name {
                "simple_roots" => numbered(&root_system::simple_roots(&t)),
                "all_roots" => numbered(&root_system::all_roots(&t)),
                "root_space" => Obj::str(&root_system::root_space(&t)),
                "cartan_matrix" => {
                    t.cartan_matrix();
                    matrix()
                }
                "dynkin_diagram" => Obj::str(&t.dynkin_diagram()),
                "generators" => {
                    let names = weyl_group::generators(&t);
                    Obj::list(names.iter().map(|n| Obj::str(n)).collect())
                }
                "group_name" => Obj::str(&weyl_group::group_name(&t)),
                "coxeter_diagram" => Obj::str(&weyl_group::coxeter_diagram(&t)),
                _ => match weyl_group::group_order(&t) {
                    GroupOrder::Int(n) => small(n),
                    GroupOrder::Mpf(_) => not_ported("mpmath.ctx_mp_python.mpf"),
                },
            }
        }
        _ => return Err(args),
    })
}

fn is_ours(e: &Expr) -> bool {
    e.info().path.starts_with("sympy.liealgebras.")
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = obj else { return None };
    if !is_ours(e) {
        return None;
    }
    Some(match e.attr(name)? {
        AttrValue::None => Obj::None,
        AttrValue::Int(i) => Obj::Int(i.clone()),
        AttrValue::Str(s) => Obj::str(s),
        AttrValue::Expr(e) => Obj::Expr(e.clone()),
        _ => return None,
    })
}

/// `Basic.__eq__`: these atoms have no args, and nothing of what they hold
/// is in their hash.
fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (a, b) {
        (Obj::Expr(x), Obj::Expr(y)) if is_ours(x) || is_ours(y) => Some(x.cls() == y.cls()),
        _ => None,
    }
}
