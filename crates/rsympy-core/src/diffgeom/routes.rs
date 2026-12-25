//! The names, methods and operators of `sympy.diffgeom` (see
//! `parsing::areas`).

use std::cell::RefCell;
use std::rc::Rc;

use super::{coords, fields, metric, rn};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::parsing::areas::Area;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_expr, sympify_strict, type_error, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::matobj;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr, exprs, flag, given, small};
use crate::rcall::{call as call_expr, rcall};
use crate::tensor::array::{Class, NDimArray};

thread_local! {
    /// `CoordSystem.transforms` of each system, by its node: `connect_to`
    /// fills them.
    static TRANSFORMS: RefCell<Vec<(Expr, Obj)>> = const { RefCell::new(Vec::new()) };
}

/// Forgets what `connect_to` told.
pub(crate) fn reset() {
    TRANSFORMS.take();
}

fn transforms(system: &Expr) -> Obj {
    let known = |t: &Vec<(Expr, Obj)>| t.iter().find(|(e, _)| e == system).map(|t| t.1.clone());
    TRANSFORMS.with_borrow(known).unwrap_or_else(|| {
        let new = no_transforms();
        TRANSFORMS.with_borrow_mut(|t| t.push((system.clone(), new.clone())));
        new
    })
}

fn no_transforms() -> Obj {
    let message = "
            CoordSystem.transforms is deprecated. The CoordSystem class is now
            immutable. Use the 'relations' keyword argument to the
            CoordSystems() constructor to specify relations.
            ";
    let path = format!("{}dict", super::DEPRECATED);
    let empty = Obj::Dict(Rc::new(RefCell::new(Vec::new().into())));
    Obj::Inst(Instance::new(
        &path,
        empty,
        vec![("message", Obj::str(message))],
    ))
}

const MODULE: &str = "sympy.diffgeom.diffgeom.";

/// `Str(name)` unless it is one already.
fn str_arg(o: &Obj) -> Expr {
    match o {
        Obj::Expr(e) if e.is_cls(C::Str) => e.clone(),
        Obj::Str(t) => coords::str_node(t),
        _ => type_error("name should be a string"),
    }
}

/// A call argument, `None` for Python's.
fn field(o: &Obj) -> Option<Expr> {
    match o {
        Obj::None => None,
        Obj::Expr(e) => Some(e.clone()),
        o => not_ported(format!("a field called with a {}", type_name(o))),
    }
}

fn required(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

/// `Matrix(o)`.
fn coordinates(o: &Obj) -> Mat {
    if let Some(m) = matobj::matrix(o) {
        return m.convert(MatClass::ImmutableDense);
    }
    let items = match o {
        Obj::List(_) | Obj::Tuple(_) => dispatch::iterate(o),
        Obj::Expr(e) if e.is_cls(C::Tuple) => exprs(e.args().to_vec()),
        o => not_ported(format!("coordinates in a {}", type_name(o))),
    };
    if items
        .iter()
        .any(|i| matches!(i, Obj::List(_) | Obj::Tuple(_)) || matobj::matrix(i).is_some())
    {
        not_ported("coordinates in rows");
    }
    coords::column(items.iter().map(sympify_expr).collect())
}

fn matrix(rows: coords::Rows) -> Obj {
    matobj::wrap(coords::matrix(rows))
}

fn column(entries: Vec<Expr>) -> Obj {
    matobj::wrap(coords::column(entries))
}

/// An `ImmutableDenseNDimArray` with these entries.
fn array(shape: &[usize], entries: Vec<Expr>) -> Obj {
    let shape: Vec<i64> = shape.iter().map(|n| *n as i64).collect();
    expr(crate::tensor::array::dense(entries, &shape))
}

/// `ImmutableDenseNDimArray(o)`.
fn christoffel(o: &Obj) -> Expr {
    NDimArray::new(Class::DENSE, Some(o), None).to_expr()
}

fn is_expr(o: &Obj, cls: C) -> bool {
    matches!(o, Obj::Expr(e) if e.is_cls(cls))
}

/// `CoordSystem(name, patch, symbols, relations, names=names)`.
fn coord_system(mut args: Args) -> Obj {
    let names = given(args.take("names"));
    let [name, patch, symbols, relations] = args.bind(["name", "patch", "symbols", "relations"], 2);
    let real = |n: &str| crate::symbol::symbol_with(n, &[(crate::facts::Fact::Real, true)]);
    let symbols = match (given(symbols), names) {
        (Some(v), _) => Some(
            dispatch::iterate(&v)
                .iter()
                .filter_map(|s| match s {
                    Obj::Expr(e) if e.symbol_data().is_some() => Some(coords::canonical_symbol(e)),
                    Obj::Str(n) => {
                        crate::ctx::warn_deprecated();
                        Some(real(n))
                    }
                    _ => None,
                })
                .collect(),
        ),
        (None, Some(v)) => {
            crate::ctx::warn_deprecated();
            Some(
                dispatch::iterate(&v)
                    .iter()
                    .map(|n| match n {
                        Obj::Str(n) => real(n),
                        _ => type_error("name should be a string"),
                    })
                    .collect(),
            )
        }
        (None, None) => None,
    };
    let items: Vec<(Obj, Obj)> = match relations {
        None => Vec::new(),
        Some(Obj::Dict(d)) => d.borrow().to_vec(),
        Some(Obj::Expr(d)) if d.is_cls(C::Dict) => crate::containers::dict_items(&d)
            .into_iter()
            .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
            .collect(),
        Some(o) => not_ported(format!("relations in a {}", type_name(&o))),
    };
    let sequence =
        |o: &Obj| -> Vec<Expr> { dispatch::iterate(o).iter().map(sympify_expr).collect() };
    let relations = items
        .iter()
        .map(|(k, v)| {
            let k = dispatch::iterate(k);
            let [s1, s2] = k.as_slice() else {
                raise(ErrorKind::ValueError, "not two names to unpack")
            };
            let (variables, values) = match v {
                // Old version used Lambda as a value.
                Obj::Expr(l) if l.is_cls(C::Lambda) => {
                    let body = Obj::Expr(l.arg(1).clone());
                    (l.arg(0).args().to_vec(), sequence(&body))
                }
                v => match dispatch::iterate(v).as_slice() {
                    [a, b, ..] => (sequence(a), sequence(b)),
                    _ => raise(ErrorKind::IndexError, "list index out of range"),
                },
            };
            ((str_arg(s1), str_arg(s2)), (variables, values))
        })
        .collect();
    expr(coords::coord_system(
        str_arg(&required(name)),
        basic(patch, "patch"),
        symbols,
        relations,
    ))
}

/// The two strict arguments of `covariant_order(expr, _strict)`.
fn order(mut args: Args, f: fn(&Expr, bool) -> i64) -> Obj {
    let [e, strict] = args.bind(["expr", "_strict"], 1);
    let e = sympify_expr(&required(e));
    Obj::Int(f(&e, flag(strict, false)).into())
}

fn one(mut args: Args) -> Expr {
    let [e] = args.bind(["expr"], 1);
    basic(e, "expr")
}

/// Calls a class or function of the module.
fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    let two = |args: &mut Args, names: [&str; 2]| args.bind(names, 2).map(required);
    Ok(match name {
        "Manifold" => {
            let [name, dim] = two(&mut args, ["name", "dim"]);
            expr(coords::manifold(str_arg(&name), sympify_strict(&dim)))
        }
        "Patch" => {
            let [name, manifold] = args.bind(["name", "manifold"], 2);
            expr(coords::patch(
                str_arg(&required(name)),
                basic(manifold, "manifold"),
            ))
        }
        "CoordSystem" => coord_system(args),
        "CoordinateSymbol" => {
            let index = args.pos.get(1).map(|i| small(i, "index"));
            let (Some(index), Some(Obj::Expr(sys)), 2) = (index, args.pos.first(), args.pos.len())
            else {
                not_ported("CoordinateSymbol with these arguments")
            };
            let facts = crate::parsing::eval::assumptions(&args.kw);
            expr(coords::coordinate_symbol(sys, index, &facts))
        }
        "Point" => {
            let [sys, c] = args.bind(["coord_sys", "coords"], 2);
            let c = coordinates(&required(c));
            expr(coords::point(&basic(sys, "coord_sys"), &c))
        }
        "BaseScalarField" | "BaseVectorField" => {
            let [sys, index] = args.bind(["coord_sys", "index"], 2);
            let (sys, index) = (basic(sys, "coord_sys"), sympify_strict(&required(index)));
            expr(if name == "BaseScalarField" {
                fields::base_scalar_field(&sys, &index)
            } else {
                fields::base_vector_field(&sys, &index)
            })
        }
        "Commutator" => {
            let [a, b] = two(&mut args, ["v1", "v2"]);
            expr(fields::commutator(&sympify_expr(&a), &sympify_expr(&b)))
        }
        "Differential" => {
            let [f] = args.bind(["form_field"], 1);
            expr(fields::differential(&basic(f, "form_field")))
        }
        "TensorProduct" | "WedgeProduct" => {
            args.no_more_keywords();
            let factors = args.sympify();
            expr(if name == "TensorProduct" {
                fields::tensor_product(&factors)
            } else {
                fields::wedge_product(&factors)
            })
        }
        "LieDerivative" => {
            let [v, e] = args.bind(["v_field", "expr"], 2);
            expr(fields::lie_derivative(
                &basic(v, "v_field"),
                &basic(e, "expr"),
            ))
        }
        "BaseCovarDerivativeOp" => {
            let [sys, index, c] = args.bind(["coord_sys", "index", "christoffel"], 3);
            let index = sympify_strict(&required(index));
            expr(fields::base_covar_derivative_op(
                &basic(sys, "coord_sys"),
                &index,
                &christoffel(&required(c)),
            ))
        }
        "CovarDerivativeOp" => {
            let [wrt, c] = args.bind(["wrt", "christoffel"], 2);
            let wrt = basic(wrt, "wrt");
            fields::check_wrt(&wrt);
            expr(fields::covar_derivative_op(
                &wrt,
                &christoffel(&required(c)),
            ))
        }
        "contravariant_order" => order(args, fields::contravariant_order),
        "covariant_order" => order(args, fields::covariant_order),
        "vectors_in_basis" => {
            let [e, sys] = args.bind(["expr", "to_sys"], 2);
            expr(fields::vectors_in_basis(
                &basic(e, "expr"),
                &basic(sys, "to_sys"),
            ))
        }
        "twoform_to_matrix" => matrix(metric::twoform_to_matrix(&one(args))),
        "metric_to_Christoffel_1st" => array3(metric::metric_to_christoffel_1st(&one(args))),
        "metric_to_Christoffel_2nd" => array3(metric::metric_to_christoffel_2nd(&one(args))),
        "metric_to_Riemann_components" => {
            let v = metric::metric_to_riemann_components(&one(args));
            let n = v.len();
            let entries = v.into_iter().flatten().flatten().flatten().collect();
            array(&[n, n, n, n], entries)
        }
        "metric_to_Ricci_components" => {
            let v = metric::metric_to_ricci_components(&one(args));
            let n = v.len();
            array(&[n, n], v.into_iter().flatten().collect())
        }
        "intcurve_series" => {
            let [v, param, start, n, sys, coeffs] = args.bind(
                [
                    "vector_field",
                    "param",
                    "start_point",
                    "n",
                    "coord_sys",
                    "coeffs",
                ],
                3,
            );
            let n = n.map_or(6, |n| small(&n, "n"));
            let sys = given(sys).map(|sys| basic(Some(sys), "coord_sys"));
            let terms = metric::taylor_terms(
                &basic(v, "vector_field"),
                &sympify_expr(&required(param)),
                &basic(start, "start_point"),
                usize::try_from(n).unwrap_or(0),
                sys.as_ref(),
            );
            if flag(coeffs, false) {
                let columns = (0..terms.first().map_or(0, Vec::len))
                    .map(|i| column(terms.iter().map(|t| t[i].clone()).collect()))
                    .collect();
                Obj::list(columns)
            } else {
                let sum = |t: &Vec<Expr>| t.iter().fold(s::zero(), |a, b| crate::ops::add(&a, b));
                column(terms.iter().map(sum).collect())
            }
        }
        "intcurve_diffequ" => {
            let [v, param, start, sys] =
                args.bind(["vector_field", "param", "start_point", "coord_sys"], 3);
            let sys = given(sys).map(|sys| basic(Some(sys), "coord_sys"));
            let (equations, init_cond) = metric::intcurve_diffequ(
                &basic(v, "vector_field"),
                &sympify_expr(&required(param)),
                &basic(start, "start_point"),
                sys.as_ref(),
            );
            Obj::tuple(vec![
                Obj::list(exprs(equations)),
                Obj::list(exprs(init_cond)),
            ])
        }
        _ => return Err(args),
    })
}

fn array3(v: metric::Array3) -> Obj {
    let n = v.len();
    array(&[n, n, n], v.into_iter().flatten().flatten().collect())
}

const SYSTEM_METHODS: &[&str] = &[
    "transformation",
    "transform",
    "coord_tuple_transform_to",
    "jacobian",
    "jacobian_matrix",
    "jacobian_determinant",
    "point",
    "point_to_coords",
    "base_scalar",
    "coord_function",
    "base_scalars",
    "coord_functions",
    "base_vector",
    "base_vectors",
    "base_oneform",
    "base_oneforms",
];

fn is_method(e: &Expr, name: &str) -> bool {
    match e.cls() {
        C::CoordSystem => SYSTEM_METHODS.contains(&name),
        C::DiffgeomPoint => name == "coords",
        _ => false,
    }
}

/// The methods of a `CoordSystem`.
fn system_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    let index = |args: &mut Args| {
        let [i] = args.bind(["coord_index"], 1);
        sympify_strict(&required(i))
    };
    match name {
        "transformation" => {
            let [sys] = args.bind(["sys"], 1);
            let (signature, exprs) = coords::transformation(e, &basic(sys, "sys"));
            expr(crate::functions::lambda::lambda(
                &crate::containers::tuple(signature),
                &coords::column(exprs).to_expr(),
            ))
        }
        "transform" => {
            let [sys, c] = args.bind(["sys", "coordinates"], 1);
            let c = given(c).map(|c| coordinates(&c));
            let sys = basic(sys, "sys");
            match c {
                Some(c) if *e == sys => matobj::wrap(c),
                c => column(coords::transform(e, &sys, c.map(|c| c.flat()).as_deref())),
            }
        }
        "coord_tuple_transform_to" => {
            let [sys, c] = args.bind(["to_sys", "coords"], 2);
            crate::ctx::warn_deprecated();
            let (sys, c) = (basic(sys, "to_sys"), coordinates(&required(c)));
            if *e == sys {
                return matobj::wrap(c);
            }
            if let Some(v) = rn::transform_coordinates(e, &sys, &c.flat()) {
                return column(v);
            }
            // transf = self.transforms[to_sys]
            // coords = transf[1].subs(list(zip(transf[0], coords)))
            let known = transforms(e);
            let Obj::Inst(known) = &known else {
                unreachable!("a _deprecated_dict")
            };
            let transf = dispatch::subscript(&known.base(), &expr(sys));
            let part = |i: i64| dispatch::subscript(&transf, &Obj::Int(i.into()));
            let from = dispatch::iterate(&part(0)).into_iter();
            let pairs = from
                .zip(c.flat())
                .map(|(a, b)| Obj::tuple(vec![a, expr(b)]));
            dispatch::method(&part(1), "subs", vec![Obj::list(pairs.collect())], vec![])
        }
        "jacobian" | "jacobian_matrix" | "jacobian_determinant" => {
            let [sys, c] = args.bind(["sys", "coordinates"], 1);
            let c = given(c).map(|c| coordinates(&c).flat());
            let j = coords::matrix(coords::jacobian(e, &basic(sys, "sys"), c.as_deref()));
            if name == "jacobian_determinant" {
                return expr(j.det("bareiss"));
            }
            matobj::wrap(j)
        }
        "point" => {
            let [c] = args.bind(["coords"], 1);
            expr(coords::point(e, &coordinates(&required(c))))
        }
        "point_to_coords" => {
            let [p] = args.bind(["point"], 1);
            matobj::wrap(coords::point_coords(&basic(p, "point"), Some(e)))
        }
        "base_scalar" | "coord_function" => expr(fields::base_scalar_field(e, &index(&mut args))),
        "base_vector" => expr(fields::base_vector_field(e, &index(&mut args))),
        "base_oneform" => expr(fields::differential(&fields::base_scalar_field(
            e,
            &index(&mut args),
        ))),
        _ => {
            args.bind::<0>([], 0);
            Obj::list(exprs(match name {
                "base_vectors" => coords::base_vectors(e),
                "base_oneforms" => coords::base_oneforms(e),
                _ => coords::base_scalars(e),
            }))
        }
    }
}

fn method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if e.is_cls(C::DiffgeomPoint) {
        let [sys] = args.bind(["sys"], 0);
        let sys = given(sys).map(|sys| basic(Some(sys), "sys"));
        return matobj::wrap(coords::point_coords(e, sys.as_ref()));
    }
    system_method(e, name, args)
}

/// `e(*args)`: `Differential()()` is the Python int 0.
fn call_object(e: &Expr, args: &Args) -> Obj {
    args.no_more_keywords();
    if e.is_cls(C::Differential) && args.pos.is_empty() {
        return Obj::Int(0.into());
    }
    if e.is_cls(C::BaseScalarField)
        && !args.pos.is_empty()
        && !args.pos.iter().any(|a| matches!(a, Obj::Expr(_)))
    {
        // (it is a function of Points only)
        return expr(e.clone());
    }
    expr(call_expr(
        e,
        &args.pos.iter().map(field).collect::<Vec<_>>(),
    ))
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = obj else { return None };
    // (Basic.rcall is of use to these objects only)
    if name == "rcall" {
        return Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    }
    if !e.info().path.starts_with(MODULE) {
        return None;
    }
    if is_method(e, name) {
        return Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    }
    let arg = |i: usize| Some(expr(e.arg(i).clone()));
    let system = |sys: &Expr| {
        Some(expr(match name {
            "coord_sys" => sys.clone(),
            "patch" => coords::patch_of(sys).clone(),
            "manifold" => coords::manifold_of(sys).clone(),
            "dim" => coords::manifold_of(sys).arg(1).clone(),
            _ => return None,
        }))
    };
    let own = match (e.cls(), name) {
        (C::Manifold | C::Patch | C::CoordSystem, "name") => arg(0),
        (C::Manifold, "dim") | (C::Patch, "manifold") | (C::CoordSystem, "patch") => arg(1),
        (C::Patch, "dim") => arg(1).and_then(|m| attribute(&m, name)),
        (C::CoordSystem, "transforms") if !rn::is_ours(e) => Some(transforms(e)),
        (C::CoordSystem, "symbols") => Some(Obj::tuple(exprs(coords::symbols(e)))),
        (C::CoordSystem, "relations") => arg(3),
        (C::CoordSystem, "manifold" | "dim") => system(e),
        (C::CoordinateSymbol, "coord_sys") => Some(expr(coords::system_and_index(e).0)),
        (C::CoordinateSymbol, "index") => Some(Obj::Int(coords::system_and_index(e).1.into())),
        (C::BaseScalarField | C::DiffgeomPoint, "free_symbols") => {
            Some(Obj::Set(Rc::new(exprs(e.free_symbols()))))
        }
        (C::DiffgeomPoint, "patch" | "manifold" | "dim") => system(e.arg(0)),
        (C::BaseScalarField | C::BaseVectorField, "index")
        | (C::BaseCovarDerivativeOp, "index")
        | (C::DiffgeomCommutator, "v2")
        | (C::LieDerivative, "expr")
        | (C::CovarDerivativeOp, "christoffel") => arg(1),
        (C::BaseScalarField | C::BaseVectorField, _) => system(e.arg(0)),
        (C::BaseCovarDerivativeOp, "coord_sys")
        | (C::DiffgeomCommutator, "v1")
        | (C::Differential, "form_field")
        | (C::LieDerivative, "v_field")
        | (C::CovarDerivativeOp, "wrt") => arg(0),
        (C::BaseCovarDerivativeOp, "christoffel") => arg(2),
        _ => None,
    };
    if own.is_some() {
        return own;
    }
    match e.cls() {
        C::Manifold | C::Patch | C::CoordSystem => rn::attribute(e, name).map(expr),
        _ => None,
    }
}

/// Whether an object of `sympy.diffgeom` is in `e`.
fn holds_ours(e: &Expr) -> bool {
    e.info().path.starts_with("sympy.diffgeom.") || e.args().iter().any(holds_ours)
}

pub(crate) static AREA: Area = Area {
    call,
    method: |obj, name, mut args| match obj {
        Obj::Expr(e) if is_method(e, name) => Ok(method(e, name, args)),
        Obj::Expr(e) if name == "rcall" && holds_ours(e) => {
            args.no_more_keywords();
            let args: Vec<Option<Expr>> = args.pos.iter().map(field).collect();
            Ok(expr(rcall(e, &args)))
        }
        // expr.rewrite(coord_system)
        Obj::Expr(e)
            if name == "rewrite"
                && args.pos.len() == 1
                && is_expr(&args.pos[0], C::CoordSystem) =>
        {
            args.no_more_keywords();
            Ok(expr(coords::rewrite(e, &sympify_expr(&args.pos.remove(0)))))
        }
        Obj::Expr(e) if name == "_eval_rewrite" && e.is_cls(C::CoordinateSymbol) => {
            Ok(match is_expr(&args.pos[0], C::CoordSystem) {
                true => expr(coords::rewrite(e, &sympify_expr(&args.pos[0]))),
                false => Obj::None,
            })
        }
        _ => Err(args),
    },
    attribute,
    // Basic.__eq__ with CoordinateSymbol._hashable_content
    eq: |a, b| match (a, b) {
        (Obj::Expr(a), Obj::Expr(b))
            if a.is_cls(C::CoordinateSymbol) || b.is_cls(C::CoordinateSymbol) =>
        {
            Some(a == b)
        }
        _ => None,
    },
    subscript: |obj, index| match obj {
        Obj::Inst(i) if i.path().starts_with(super::DEPRECATED) => {
            crate::ctx::warn_deprecated();
            Some(dispatch::subscript(&i.base(), index))
        }
        _ => None,
    },
    iterate: |obj| match obj {
        Obj::Inst(i) if i.path().starts_with(super::DEPRECATED) => {
            crate::ctx::warn_deprecated();
            Some(dispatch::iterate(&i.base()))
        }
        _ => None,
    },
    call_object: |obj, args| match obj {
        Obj::Expr(e) if fields::is_operator(e) || e.is_cls(C::BaseScalarField) => {
            Ok(call_object(e, &args))
        }
        _ => Err(args),
    },
    ..Area::NONE
};
