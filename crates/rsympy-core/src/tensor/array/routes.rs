//! The names, methods and operators of `sympy.tensor.array` and
//! `sympy.tensor.functions` (see `parsing::areas`).

use std::cell::RefCell;
use std::rc::Rc;

use crate::containers;
use crate::derivative::{self, Options};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::dispatch::{self, iterate};
use crate::parsing::eval::{
    self, Args, index, is_plain, py_eq, sympify_expr, sympify_strict, type_error, type_name,
};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{given, small};
use crate::parsing::routes_array::variables;

use super::{Class, NDimArray, arrayop, comprehension, derivatives, expressions, int, is_iterable};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    unary,
    eq,
    subscript,
    contains,
    iterate: items,
    ..Area::NONE
};

fn expr(e: Expr) -> Obj {
    Obj::Expr(e)
}

fn exprs(v: Vec<Expr>) -> Vec<Obj> {
    v.into_iter().map(expr).collect()
}

/// Whether `o` is an array, without copying it.
fn is_array(o: &Obj) -> bool {
    match o {
        Obj::Array(_) => true,
        Obj::Expr(e) => e.is_a(Tag::NDimArray),
        _ => false,
    }
}

fn array(o: &Obj) -> NDimArray {
    NDimArray::of(o).expect("an array")
}

/// A group of axes.
fn axes(args: &[Obj]) -> Vec<Vec<i64>> {
    args.iter()
        .map(|o| {
            if !is_iterable(o) {
                raise(
                    ErrorKind::ValueError,
                    "collections of contraction/diagonal axes expected",
                );
            }
            iterate(o).iter().map(|i| small(i, "an axis")).collect()
        })
        .collect()
}

fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let mut args = match expressions::routes::call(target, args) {
        Ok(o) => return Ok(o),
        Err(args) => args,
    };
    if let Some(name) = target.strip_prefix("builtins.") {
        return builtin(name, args);
    }
    if let Some(class) = Class::made_by(target) {
        let required = usize::from(class == Class::DENSE);
        let [items, shape] = args.bind(["iterable", "shape"], required);
        let items = items.map(|o| match o {
            Obj::Iter(_) => type_error(format!("object of type '{}' has no len()", type_name(&o))),
            o if crate::parsing::core::views::is_view(&o) => Obj::list(iterate(&o)),
            o => crate::parsing::numpy::as_lists(&o).unwrap_or(o),
        });
        return Ok(NDimArray::new(class, items.as_ref(), shape.as_ref()).into_obj());
    }
    Ok(match target {
        "sympy.tensor.array.arrayop.tensorproduct" => {
            args.no_more_keywords();
            arrayop::tensorproduct(&args.pos)
        }
        "sympy.tensor.array.arrayop.tensorcontraction"
        | "sympy.tensor.array.arrayop.tensordiagonal" => {
            args.no_more_keywords();
            let Some((a, rest)) = args.pos.split_first() else {
                type_error("missing 1 required positional argument: 'array'");
            };
            if target.ends_with("contraction") {
                arrayop::tensorcontraction(a, &axes(rest))
            } else {
                if let Some(o) = rest.iter().find(|o| !is_iterable(o)) {
                    type_error(format!("object of type '{}' has no len()", type_name(o)));
                }
                arrayop::tensordiagonal(a, &axes(rest))
            }
        }
        "sympy.tensor.array.arrayop.derive_by_array" => {
            let [e, dx] = args.bind(["expr", "dx"], 2);
            arrayop::derive_by_array(&e.expect("required"), &dx.expect("required"))
        }
        "sympy.tensor.array.arrayop.permutedims" => {
            let [e, perm, old, new] =
                args.bind(["expr", "perm", "index_order_old", "index_order_new"], 1);
            let e = e.expect("required");
            arrayop::permutedims(&e, &permutation(&e, given(perm), given(old), given(new)))
        }
        "sympy.tensor.array.array_comprehension.ArrayComprehension"
        | "sympy.tensor.array.array_comprehension.ArrayComprehensionMap" => {
            args.no_more_keywords();
            let Some((function, limits)) = args.pos.split_first() else {
                type_error("missing 1 required positional argument: 'function'");
            };
            let limits: Vec<Vec<Obj>> = limits
                .iter()
                .map(|l| match l {
                    l if is_iterable(l) => iterate(l),
                    l => type_error(format!("object of type '{}' has no len()", type_name(l))),
                })
                .collect();
            if limits.iter().any(|l| l.len() != 3) {
                raise(
                    ErrorKind::ValueError,
                    "ArrayComprehension requires values lower and upper bound for the expression",
                );
            }
            // isLambda(function)
            let map = target.ends_with("Map");
            if map && !matches!(function, Obj::Lambda(f) if f.name == "<lambda>") {
                raise(ErrorKind::ValueError, "Data type not supported");
            }
            let limits: Vec<[Expr; 3]> = limits
                .iter()
                .map(|l| {
                    let sup = match &l[2] {
                        Obj::List(v) => {
                            containers::tuple(v.borrow().iter().map(sympify_expr).collect())
                        }
                        o => sympify_strict(o),
                    };
                    [sympify_strict(&l[0]), sympify_strict(&l[1]), sup]
                })
                .collect();
            if map {
                return Ok(expr(comprehension::comprehension_map(function, &limits)));
            }
            expr(comprehension::comprehension(
                &sympify_expr(function),
                &limits,
            ))
        }
        "sympy.tensor.array.array_derivatives.ArrayDerivative" => {
            let options = Options {
                evaluate: args.take("evaluate").is_some_and(|v| v.truthy()),
                simplify: args.take("simplify").is_none_or(|v| v.truthy()),
            };
            if !args.kw.is_empty() {
                not_ported("ArrayDerivative with these keywords");
            }
            let Some((e, v)) = args.pos.split_first() else {
                type_error("missing 1 required positional argument: 'expr'");
            };
            if matches!(e, Obj::List(_)) {
                type_error("Cannot represent derivative of <class 'list'>");
            }
            expr(derivative::construct(
                C::ArrayDerivative,
                &sympify_expr(e),
                &variables(v),
                options,
            ))
        }
        "sympy.tensor.functions.TensorProduct" => {
            let evaluate = args
                .take("evaluate")
                .map_or_else(crate::ctx::evaluate, |v| v.truthy());
            args.no_more_keywords();
            expr(crate::tensor::functions::tensor_product(
                &args.pos, evaluate,
            ))
        }
        "sympy.tensor.functions.shape" => {
            let [e] = args.bind(["expr"], 1);
            let mut e = e.expect("required");
            // shape.register(Integral)
            while let Obj::Expr(i) = &e
                && i.is_cls(C::Integral)
            {
                e = expr(i.arg(0).clone());
            }
            match e {
                Obj::Array(a) => Obj::tuple(a.borrow().shape().to_vec()),
                Obj::Expr(e) if e.is_a(Tag::NDimArray) => expr(e.arg(1).clone()),
                Obj::Expr(e) if !crate::parsing::has_attribute(&e, "shape") => {
                    Obj::tuple(exprs(crate::tensor::functions::shape(&e)))
                }
                o @ (Obj::Str(_)
                | Obj::Int(_)
                | Obj::Float(_)
                | Obj::None
                | Obj::Bool(_)
                | Obj::Tuple(_)
                | Obj::List(_)
                | Obj::Dict(_)) => raise(
                    ErrorKind::NoShapeError,
                    format!(
                        "{} does not have shape, or its type is not registered to shape().",
                        crate::printing::obj_from_py(&o)
                    ),
                ),
                o => eval::getattr(&o, "shape"),
            }
        }
        _ => return Err(args),
    })
}

/// The array form `permutedims` is to use.
fn permutation(e: &Obj, perm: Option<Obj>, old: Option<Obj>, new: Option<Obj>) -> Vec<usize> {
    let error = |msg: &str| -> ! { raise(ErrorKind::ValueError, msg) };
    match (perm, old, new) {
        (None, Some(old), Some(new)) => {
            arrayop::permutation_from_orders(&iterate(&old), &iterate(&new), arrayop::rank(e))
        }
        (None, ..) => error("Permutation not defined"),
        (Some(_), _, Some(_)) => error("index_order_new cannot be defined with permutation"),
        (Some(_), Some(_), _) => error("index_order_old cannot be defined with permutation"),
        (Some(p), ..) => array_form(&p),
    }
}

/// `Permutation(p).array_form`.
pub(super) fn array_form(p: &Obj) -> Vec<usize> {
    if let Obj::Expr(e) = p
        && let Some(p) = e.permutation()
    {
        return p.to_vec();
    }
    let is_list = matches!(
        p,
        Obj::List(_) | Obj::Tuple(_) | Obj::PyRange(..) | Obj::Iter(_)
    ) || matches!(p, Obj::Expr(e) if e.is_cls(C::Tuple));
    if !is_list {
        not_ported(format!("a permutation that is a {}", type_name(p)));
    }
    let items = iterate(p);
    if items.iter().any(is_iterable) {
        let p = &Obj::list(items);
        let path = "sympy.combinatorics.permutations.Permutation";
        let class = crate::parsing::dispatch::object(path, true);
        let p = crate::parsing::dispatch::call(&class, vec![p.clone()], vec![]);
        return array_form(&p);
    }
    let v: Vec<usize> = items
        .iter()
        .map(|i| match index(i).and_then(|i| i.as_usize()) {
            Some(i) => i,
            None => not_ported("a permutation that is not a list of numbers"),
        })
        .collect();
    expressions::check_permutation(&v);
    v
}

/// Whether the evaluator's own `f(o)` does not know `o`.
fn builtin(name: &str, args: Args) -> Result<Obj, Args> {
    let Some(o) = args.pos.first() else {
        return Err(args);
    };
    let comprehension = matches!(o, Obj::Expr(e) if is_comprehension(e));
    if !is_array(o) && !comprehension {
        return Err(args);
    }
    let mutable = matches!(o, Obj::Array(_));
    Ok(match (name, args.pos.len()) {
        ("len", 1) if comprehension => {
            let Obj::Expr(e) = o else { unreachable!() };
            Obj::Int(comprehension::len(e))
        }
        ("len", 1) => int(array(o).len()),
        ("str" | "repr", 1) if mutable => {
            let print = |o: &Obj| {
                crate::printing::str::sstr_obj(&crate::printing::obj_from_py(o), Default::default())
            };
            Obj::str(&array(o).text(&print))
        }
        ("type", 1) if mutable => dispatch::object(array(o).class().path(), true),
        ("isinstance", 2) if mutable => {
            let class = array(o).class();
            fn is_a(class: Class, of: &Obj) -> bool {
                match of {
                    Obj::Tuple(t) => t.iter().any(|c| is_a(class, c)),
                    Obj::Entry(e) => class.is_a(e.target),
                    o => not_ported(format!("isinstance with a {}", type_name(o))),
                }
            }
            Obj::Bool(is_a(class, &args.pos[1]))
        }
        _ => return Err(args),
    })
}

fn method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let mut args = match expressions::routes::method(obj, name, args) {
        Ok(o) => return Ok(o),
        Err(args) => args,
    };
    if let Obj::Entry(e) = obj
        && let Some(class) = Class::made_by(e.target)
        && name == "zeros"
        && has_zeros(class, e.target)
    {
        args.no_more_keywords();
        return Ok(NDimArray::zeros(class, args.pos).into_obj());
    }
    if name == "doit"
        && let Obj::Expr(e) = obj
        && (is_comprehension(e) || e.is_cls(C::ArrayDerivative) || expressions::is_codegen(e))
    {
        return Ok(crate::parsing::routes_array::call_method(e, name, args));
    }
    if let Obj::Expr(e) = obj {
        match e.cls() {
            C::ArrayComprehension | C::ArrayComprehensionMap => {
                return comprehension_method(e, name, args);
            }
            C::TensorProduct if name == "rank" => {
                args.bind::<0>([], 0);
                return Ok(int(crate::tensor::functions::shape(e).len() as i64));
            }
            _ => {}
        }
    }
    if !is_array(obj) {
        return Err(args);
    }
    let a = array(obj);
    let mutable = a.class().mutable;
    let none = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    Ok(match name {
        "rank" => {
            none(&mut args);
            int(a.rank() as i64)
        }
        "reshape" => {
            args.no_more_keywords();
            a.reshape(args.pos).into_obj()
        }
        "zeros" => {
            args.no_more_keywords();
            NDimArray::zeros(a.class(), args.pos).into_obj()
        }
        "tolist" => {
            none(&mut args);
            a.tolist()
        }
        "tomatrix" => {
            none(&mut args);
            to_matrix(&a)
        }
        "applyfunc" => {
            let [f] = args.bind(["f"], 1);
            let f = f.expect("required");
            a.applyfunc(&mut |x| eval::call(&f, vec![x.clone()], vec![]))
                .into_obj()
        }
        "as_immutable" => {
            none(&mut args);
            expr(a.to_expr())
        }
        "as_mutable" => {
            none(&mut args);
            if mutable {
                obj.clone()
            } else {
                a.to_class(Class {
                    mutable: true,
                    ..a.class()
                })
                .into_obj()
            }
        }
        "diff" => {
            let options = Options {
                evaluate: args.take("evaluate").is_none_or(|v| v.truthy()),
                simplify: args.take("simplify").is_none_or(|v| v.truthy()),
            };
            if !args.kw.is_empty() {
                not_ported("diff with these keywords");
            }
            expr(derivative::construct(
                C::ArrayDerivative,
                &a.to_expr(),
                &variables(&args.pos),
                options,
            ))
        }
        "transpose" | "adjoint" | "conjugate" => {
            none(&mut args);
            conjugated(a, name).into_obj()
        }
        "_get_tuple_index" => {
            let [i] = args.bind(["integer_index"], 1);
            let i = small(&i.expect("required"), "a position");
            Obj::tuple(a.tuple_index(i))
        }
        _ if mutable => not_ported(format!("the method {name} of a {}", a.class().name())),
        _ => return Err(args),
    })
}

/// `a.transpose()`, `a.conjugate()` or `a.adjoint()`.
fn conjugated(mut a: NDimArray, name: &str) -> NDimArray {
    if name != "conjugate" {
        if a.rank() != 2 {
            raise(ErrorKind::ValueError, "array rank not 2");
        }
        a = array(&arrayop::permutedims(&a.into_obj(), &[1, 0]));
    }
    if name != "transpose" {
        if a.class().mutable {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'func'", a.class().name()),
            );
        }
        let items = a
            .flat()
            .iter()
            .map(|x| match x {
                Obj::Int(_) => x.clone(),
                x => dispatch::method(x, "conjugate", vec![], vec![]),
            })
            .collect();
        a = NDimArray::from_list(a.class(), items, a.shape().to_vec());
    }
    a
}

/// What `transpose(e)`, `conjugate(e)` and `adjoint(e)` find in an array `e`:
/// its `_eval_transpose()`, ...
pub(crate) fn eval_conjugated(e: &Expr, name: &str) -> Expr {
    let a = NDimArray::of_expr(e).expect("an array");
    conjugated(a, name).to_expr()
}

/// `a.tomatrix()`.
fn to_matrix(a: &NDimArray) -> Obj {
    if a.rank() != 2 {
        raise(ErrorKind::ValueError, "Dimensions must be of size of 2");
    }
    use crate::matrices::{Mat, MatClass};
    let [r, c] = [0, 1].map(|i| a.dims()[i] as usize);
    crate::parsing::matobj::wrap(match a.sparse_items() {
        None => {
            let flat = a.flat().iter().map(sympify_expr).collect();
            Mat::new(MatClass::Dense, r, c, flat)
        }
        Some(items) => {
            let dok = items
                .iter()
                .filter(|(_, v)| v.truthy())
                .map(|(k, v)| ((*k as usize / c, *k as usize % c), sympify_expr(v)));
            Mat::from_dok(MatClass::Sparse, r, c, dok.collect())
        }
    })
}

fn is_comprehension(e: &Expr) -> bool {
    matches!(e.cls(), C::ArrayComprehension | C::ArrayComprehensionMap)
}

fn comprehension_method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !["rank", "tolist", "tomatrix"].contains(&name) {
        return Err(args);
    }
    args.bind::<0>([], 0);
    if name == "rank" {
        return Ok(int(comprehension::limits(e).len() as i64));
    }
    if !comprehension::is_shape_numeric(e) {
        raise(ErrorKind::ValueError, "A symbolic array cannot be expanded");
    }
    if name == "tomatrix" && comprehension::limits(e).len() != 2 {
        raise(ErrorKind::ValueError, "Dimensions must be of size of 2");
    }
    let a = comprehension::expand(e);
    Ok(if name == "tolist" {
        a.tolist()
    } else {
        to_matrix(&a)
    })
}

/// `o.name` of what every class here has from Basic.
pub(super) fn basic_attribute(e: &Expr, name: &str) -> Option<Obj> {
    if !name.starts_with('_') && !crate::parsing::has_attribute(e, name) {
        // (only names with an underscore are set by the constructors)
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", e.class_name()),
        );
    }
    if let Some(fact) = name.strip_prefix("is_").and_then(Fact::from_name) {
        return Some(e.is(fact).map_or(Obj::None, Obj::Bool));
    }
    Some(match name {
        "args" => Obj::tuple(exprs(e.args().to_vec())),
        "func" | "__class__" => crate::parsing::routes::class_of(e),
        "free_symbols" => Obj::set(exprs(e.free_symbols().to_vec())),
        _ => return None,
    })
}

fn sparse_dict(a: &NDimArray) -> Option<Obj> {
    let d = a.sparse_items()?.iter().map(|(k, v)| (int(*k), v.clone()));
    Some(Obj::Dict(Rc::new(RefCell::new(d.collect()))))
}

/// Whether `zeros` of the class called `path`, that makes a `made`, works.
/// (`DenseNDimArray.zeros` has no `_new` to call.)
fn has_zeros(made: Class, path: &str) -> bool {
    made.path() == path || path == "sympy.tensor.array.sparse_ndim_array.SparseNDimArray"
}

/// What [`method`] knows of an array.
const METHODS: [&str; 13] = [
    "rank",
    "reshape",
    "zeros",
    "tolist",
    "tomatrix",
    "applyfunc",
    "as_immutable",
    "as_mutable",
    "diff",
    "transpose",
    "adjoint",
    "conjugate",
    "_get_tuple_index",
];

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    if let Obj::Expr(e) = obj
        && let Some(o) = expressions::routes::attribute(e, name)
    {
        return Some(o);
    }
    let bound = match obj {
        Obj::Entry(e) => {
            name == "zeros" && Class::made_by(e.target).is_some_and(|c| has_zeros(c, e.target))
        }
        Obj::Expr(e) if is_comprehension(e) => {
            ["rank", "tolist", "tomatrix", "doit"].contains(&name)
        }
        Obj::Expr(e) if e.is_cls(C::ArrayDerivative) || expressions::is_codegen(e) => {
            name == "doit"
        }
        Obj::Expr(e) if e.is_cls(C::TensorProduct) => name == "rank",
        o => is_array(o) && METHODS.contains(&name),
    };
    if bound {
        return Some(Obj::Method(Rc::new((obj.clone(), name.to_string()))));
    }
    let e = match obj {
        Obj::Array(a) => {
            let a = a.borrow();
            return Some(match name {
                "shape" | "_shape" => Obj::tuple(a.shape().to_vec()),
                "_rank" => int(a.rank() as i64),
                "_loop_size" => int(a.len()),
                "_sparse_array" if a.class().sparse => sparse_dict(&a)?,
                "free_symbols" => Obj::set(exprs(a.free_symbols())),
                "is_scalar" => Obj::Bool(false),
                "_diff_wrt" => Obj::Bool(true),
                _ => not_ported(format!("the attribute {name} of a {}", a.class().name())),
            });
        }
        Obj::Expr(e) => e,
        _ => return None,
    };
    let tuple = |v: Vec<Expr>| Obj::tuple(exprs(v));
    match (e.cls(), name) {
        (C::ImmutableDenseNDimArray | C::ImmutableSparseNDimArray, _) => match name {
            "shape" | "_shape" => Some(expr(e.arg(1).clone())),
            "_rank" => Some(int(e.arg(1).args().len() as i64)),
            "_loop_size" => Some(match array(obj).len() {
                n if e.arg(1).args().is_empty() => int(n),
                n => expr(Expr::integer(n)),
            }),
            "_sparse_array" if e.is_cls(C::ImmutableSparseNDimArray) => {
                Some(expr(e.arg(0).clone()))
            }
            "is_scalar" => Some(Obj::Bool(false)),
            "_diff_wrt" => Some(Obj::Bool(true)),
            _ => basic_attribute(e, name),
        },
        (C::ArrayComprehension | C::ArrayComprehensionMap, _) => Some(match name {
            "function" => expr(e.arg(0).clone()),
            "limits" | "_limits" => tuple(comprehension::limits(e).to_vec()),
            "variables" | "bound_symbols" => {
                let v = comprehension::limits(e).iter().map(|l| l.arg(0).clone());
                Obj::list(exprs(v.collect()))
            }
            "shape" | "_shape" => tuple(comprehension::shape(e)),
            "is_shape_numeric" => Obj::Bool(comprehension::is_shape_numeric(e)),
            // (a class that puts the function in front)
            "func" if let Some(f) = e.attr("_lambda") => {
                let class = "sympy.tensor.array.array_comprehension.ArrayComprehensionMap";
                let class = crate::parsing::dispatch::object(class, true);
                crate::parsing::pyrun::library::partial(class, vec![f.to_obj()])
            }
            _ => return basic_attribute(e, name),
        }),
        (C::ArrayDerivative, _) => Some(match name {
            "shape" | "_shape" => {
                // (the lengths of arrays are Integers)
                Obj::tuple(derivatives::shape(e))
            }
            "expr" => expr(e.arg(0).clone()),
            "variables" => tuple(derivative::variables(e)),
            "variable_count" => tuple(e.args()[1..].to_vec()),
            "derivative_count" => expr(derivative::derivative_count(e)),
            "canonical" => expr(derivative::canonical(e)),
            "is_scalar" => Obj::Bool(false),
            _ => return basic_attribute(e, name),
        }),
        (C::TensorProduct, "shape") => {
            let shape = crate::tensor::functions::shape(e);
            // sum(shape_list, ())
            Some(if e.args().is_empty() {
                Obj::tuple(vec![])
            } else {
                expr(containers::tuple(shape))
            })
        }
        (C::TensorProduct, _) => basic_attribute(e, name),
        _ => None,
    }
}

/// Whether the operators of `o` with an array are those of the array.
fn yields(o: &Obj) -> bool {
    match o {
        Obj::Expr(e) => is_plain(e) || e.is_a(Tag::NDimArray) || e.is_cls(C::Tuple),
        Obj::Entry(e) => eval::is_opaque(e),
        _ => true,
    }
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let contraction = |o: &Obj| matches!(o, Obj::Expr(e) if e.is_cls(C::ArrayContraction));
    if op == Kind::Mult && (contraction(a) || contraction(b)) {
        let (e, other) = if contraction(a) { (a, b) } else { (b, a) };
        if py_eq(other, &int(1)) {
            return Some(e.clone());
        }
        raise(
            ErrorKind::NotImplementedError,
            "Product of N-dim arrays is not uniquely defined. Use another method.",
        );
    }
    let (left, right) = (is_array(a), is_array(b));
    if !left && !right || !yields(if left { b } else { a }) {
        return None;
    }
    let unsupported = || -> ! {
        type_error(format!(
            "unsupported operand type(s) for {op:?}: '{}' and '{}'",
            type_name(a),
            type_name(b)
        ))
    };
    Some(
        match op {
            Kind::Add | Kind::Sub if left && right => array(a).add(op, &array(b)),
            Kind::Mult | Kind::Div if left => array(a).scale(op, b, false),
            Kind::Mult => array(b).scale(op, a, true),
            Kind::Div => raise(
                ErrorKind::NotImplementedError,
                "unsupported operation on NDimArray",
            ),
            _ => unsupported(),
        }
        .into_obj(),
    )
}

fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    if !is_array(a) {
        return None;
    }
    match op {
        Kind::USub => Some(array(a).neg().into_obj()),
        Kind::UAdd | Kind::Invert => type_error(format!(
            "bad operand type for unary {op:?}: '{}'",
            type_name(a)
        )),
        _ => None,
    }
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (is_array(a), is_array(b)) {
        (false, false) => {
            let own = |o: &Obj| {
                matches!(o, Obj::Expr(e) if matches!(e.cls(),
                C::ArrayComprehension | C::ArrayComprehensionMap | C::ArrayDerivative | C::TensorProduct)
                    || expressions::is_codegen(e) || expressions::is_array_expr(e)
                    || e.is_cls(C::ArrayElement))
            };
            match (a, b) {
                (Obj::Expr(x), Obj::Expr(y)) if own(a) || own(b) => Some(x == y),
                _ => None,
            }
        }
        (true, true) => Some(array(a).equals(&array(b))),
        (left, _) => yields(if left { b } else { a }).then_some(false),
    }
}

fn subscript(obj: &Obj, idx: &Obj) -> Option<Obj> {
    if is_array(obj) {
        return Some(array(obj).getitem(idx));
    }
    match obj {
        Obj::Expr(e) if expressions::is_array_expr(e) => expressions::routes::subscript(e, idx),
        Obj::Expr(e) if e.is_cls(C::TensorProduct) => {
            if !is_iterable(idx) {
                type_error(format!("'{}' object is not iterable", type_name(idx)));
            }
            Some(expr(crate::tensor::functions::getitem(e, &iterate(idx))))
        }
        _ => None,
    }
}

fn contains(obj: &Obj, item: &Obj) -> Option<bool> {
    is_array(obj).then(|| array(obj).rows().iter().any(|x| py_eq(x, item)))
}

fn items(obj: &Obj) -> Option<Vec<Obj>> {
    is_array(obj).then(|| array(obj).rows())
}
