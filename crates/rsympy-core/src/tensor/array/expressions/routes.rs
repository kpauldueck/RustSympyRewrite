//! The names and methods of `sympy.tensor.array.expressions`, for
//! [`super::super::routes`].

use super::indexed::Name;
use super::*;
use crate::parsing::dispatch::iterate;
use crate::parsing::eval::{Args, sympify_expr, sympify_strict, type_error, type_name};
use crate::parsing::routes::{given, small};
use crate::tensor::array::is_iterable;

fn expr(e: Expr) -> Obj {
    Obj::Expr(e)
}

fn exprs(v: &[Expr]) -> Vec<Obj> {
    v.iter().cloned().map(Obj::Expr).collect()
}

fn axis(i: i64) -> Obj {
    super::super::int(i)
}

fn axes_of(o: &Obj) -> Vec<i64> {
    iterate(o).iter().map(|i| small(i, "an axis")).collect()
}

fn group_list(args: &[Obj]) -> Groups {
    args.iter()
        .map(|o| {
            if !is_iterable(o) {
                type_error(format!("'{}' object is not iterable", type_name(o)));
            }
            axes_of(o)
        })
        .collect()
}

fn optional(i: Option<i64>) -> Obj {
    i.map_or(Obj::None, axis)
}

/// An `ArraySymbol` or `ArrayElement` may be named by a string.
fn name(o: &Obj) -> Expr {
    match o {
        Obj::Str(s) => symbol::symbol(s),
        o => sympify_strict(o),
    }
}

/// `PermuteDims._get_permutation_from_arguments(...)`, as an array form.
fn permutation_of(p: Option<Obj>, old: Option<Obj>, new: Option<Obj>, rank: i64) -> Vec<usize> {
    let error = |msg: &str| -> ! { raise(ErrorKind::ValueError, msg) };
    match (p, old, new) {
        (None, Some(old), Some(new)) => {
            let letters = |o: &Obj| -> Vec<Expr> {
                iterate(o)
                    .iter()
                    .map(|o| match o {
                        Obj::Str(s) => symbol::str(s),
                        o => sympify_expr(o),
                    })
                    .collect()
            };
            permutation_from_orders(&letters(&old), &letters(&new), rank)
                .into_iter()
                .map(|i| i as usize)
                .collect()
        }
        (None, ..) => error("Permutation not defined"),
        (Some(_), _, Some(_)) => error("index_order_new cannot be defined with permutation"),
        (Some(_), Some(_), _) => error("index_order_old cannot be defined with permutation"),
        (Some(p), ..) => super::super::routes::array_form(&p),
    }
}

pub(crate) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(target) = target.strip_prefix("sympy.tensor.array.expressions.") else {
        return Err(args);
    };
    let (module, name_) = target.rsplit_once('.').unwrap_or(("", target));
    if module.starts_with("conv_") {
        // "module has been renamed by replacing 'conv_' with 'from_' in its name"
        crate::ctx::warn_deprecated();
    }
    let first = |args: &Args| -> Expr {
        match args.pos.first() {
            Some(o) => sympify_strict(o),
            None => type_error("missing 1 required positional argument: 'expr'"),
        }
    };
    let private = name_.starts_with('_');
    let canonical =
        |args: &mut Args| -> bool { args.take("canonicalize").map_or(private, |v| v.truthy()) };
    Ok(match name_ {
        "ArraySymbol" => {
            let [n, shape] = args.bind(["symbol", "shape"], 2);
            let shape = iterate(&shape.expect("required"));
            let n = match n.expect("required") {
                Obj::Str(s) => symbol::symbol(&s),
                Obj::Expr(e) => e,
                _ => not_ported("an ArraySymbol named by no SymPy object"),
            };
            expr(array_symbol(&n, shape.iter().map(sympify_strict).collect()))
        }
        "ArrayElement" => {
            let [n, i] = args.bind(["name", "indices"], 2);
            let i = i.expect("required");
            let i = if is_iterable(&i) {
                iterate(&i)
            } else {
                vec![i]
            };
            let i: Vec<Expr> = i.iter().map(sympify_strict).collect();
            expr(array_element(&name(&n.expect("required")), &i))
        }
        "ZeroArray" | "OneArray" => {
            args.no_more_keywords();
            let shape = args.pos.iter().map(sympify_strict).collect();
            expr(if name_ == "ZeroArray" {
                zero_array(shape)
            } else {
                one_array(shape)
            })
        }
        "ArrayTensorProduct" | "_array_tensor_product" | "ArrayAdd" | "_array_add" => {
            let canonical = canonical(&mut args);
            // (other keywords are not looked at)
            args.kw.clear();
            let v: Vec<Expr> = args.pos.iter().map(sympify_strict).collect();
            expr(match (name_.ends_with("roduct"), canonical) {
                (true, true) => tensor_product(v),
                (true, false) => tensor_product_node(v),
                (false, true) => array_add(v),
                (false, false) => array_add_node(v),
            })
        }
        "PermuteDims" | "_permute_dims" => {
            let canonical = canonical(&mut args);
            args.kw.retain(|(k, _)| {
                ["expr", "permutation", "index_order_old", "index_order_new"].contains(&k.as_str())
            });
            let [e, p, old, new] = args.bind(
                ["expr", "permutation", "index_order_old", "index_order_new"],
                1,
            );
            let e = sympify_strict(&e.expect("required"));
            let p = permutation_of(given(p), given(old), given(new), get_rank(&e));
            expr(if canonical {
                permute_dims(&e, &p)
            } else {
                permute_dims_node(&e, &p)
            })
        }
        "ArrayDiagonal" | "_array_diagonal" => {
            let canonical = canonical(&mut args);
            let trivial = args.take("allow_trivial_diags").is_some_and(|v| v.truthy());
            args.kw.clear();
            let e = first(&args);
            let g = group_list(&args.pos[1..]);
            expr(if canonical {
                diagonal_with(&e, &g, trivial)
            } else {
                diagonal_node(&e, &g, trivial)
            })
        }
        "ArrayContraction" | "_array_contraction" => {
            let canonical = canonical(&mut args);
            args.kw.clear();
            let e = first(&args);
            let g = group_list(&args.pos[1..]);
            expr(if canonical {
                contraction(&e, &g)
            } else {
                contraction_node(&e, &g)
            })
        }
        "ArrayElementwiseApplyFunc" => {
            let [f, e] = args.bind(["function", "element"], 2);
            let (f, e) = (f.expect("required"), e.expect("required"));
            let f = match &f {
                Obj::Expr(f) if f.is_cls(C::Lambda) => f.clone(),
                f => {
                    lambda_of(|d| sympify_expr(&eval::call(f, vec![Obj::Expr(d.clone())], vec![])))
                }
            };
            expr(elementwise(&f, &sympify_strict(&e)))
        }
        "Reshape" => {
            let [e, shape] = args.bind(["expr", "shape"], 2);
            let e = sympify_strict(&e.expect("required"));
            let shape = match shape.expect("required") {
                Obj::Expr(t) if t.is_cls(C::Tuple) => t.args().to_vec(),
                o if is_iterable(&o) => iterate(&o).iter().map(sympify_strict).collect(),
                o => vec![sympify_strict(&o)],
            };
            expr(reshape(&e, shape))
        }
        "get_rank" => axis(get_rank(&first(&args))),
        "get_shape" => {
            let [e] = args.bind(["expr"], 1);
            let e = sympify_strict(&e.expect("required"));
            if has_attribute(&e, "shape") {
                shape_object(&e)
            } else {
                Obj::tuple(vec![])
            }
        }
        "nest_permutation" => {
            let [e] = args.bind(["expr"], 1);
            if let Some(e @ Obj::Int(_)) = e {
                return Ok(e);
            }
            expr(nest_permutation(&sympify_strict(&e.expect("required"))))
        }
        "convert_array_to_matrix" => {
            let [e] = args.bind(["expr"], 1);
            expr(to_matrix::convert_array_to_matrix(&sympify_strict(
                &e.expect("required"),
            )))
        }
        "convert_matrix_to_array" => {
            let [e] = args.bind(["expr"], 1);
            if let Some(e @ Obj::Int(_)) = e {
                return Ok(e);
            }
            expr(from_matrix::convert_matrix_to_array(&sympify_strict(
                &e.expect("required"),
            )))
        }
        "convert_array_to_indexed" => {
            let [e, i] = args.bind(["expr", "indices"], 2);
            let i: Vec<Expr> = iterate(&i.expect("required"))
                .iter()
                .map(sympify_strict)
                .collect();
            expr(indexed::convert_array_to_indexed(
                &sympify_strict(&e.expect("required")),
                &i,
            ))
        }
        "convert_indexed_to_array" => {
            let [e, i] = args.bind(["expr", "first_indices"], 1);
            let i: Vec<Expr> =
                given(i).map_or(vec![], |i| iterate(&i).iter().map(sympify_strict).collect());
            expr(indexed::convert_indexed_to_array(
                &sympify_strict(&e.expect("required")),
                &i,
            ))
        }
        "_convert_indexed_to_array" => {
            let [e] = args.bind(["expr"], 1);
            let (x, names) = indexed::convert(&sympify_strict(&e.expect("required")));
            let names = names
                .iter()
                .map(|n| match n {
                    Name::One(e) => expr(e.clone()),
                    Name::Set(v) => Obj::FrozenSet(std::rc::Rc::new(exprs(v))),
                })
                .collect();
            Obj::tuple(vec![expr(x), Obj::tuple(names)])
        }
        "array_derive" | "matrix_derive" => {
            let [e, x] = args.bind(["expr", "x"], 2);
            let [e, x] = [e, x].map(|o| sympify_strict(&o.expect("required")));
            expr(if name_ == "array_derive" {
                derive::array_derive(&e, &x)
            } else {
                derive::matrix_derive(&e, &x)
            })
        }
        "_array2matrix" => expr(to_matrix::array2matrix(&first(&args))),
        "_array_diag2contr_diagmatrix" => expr(to_matrix::diagonal_to_contraction(&first(&args))),
        "identify_hadamard_products" => expr(to_matrix::identify_hadamard_products(&first(&args))),
        "identify_removable_identity_matrices" => expr(
            to_matrix::identify_removable_identity_matrices(&first(&args)),
        ),
        "_remove_trivial_dims"
        | "remove_identity_matrices"
        | "_array_contraction_to_diagonal_multiple_identity" => {
            let f = match name_ {
                "_remove_trivial_dims" => to_matrix::remove_trivial_dims,
                "remove_identity_matrices" => to_matrix::remove_identity_matrices,
                _ => to_matrix::contraction_to_diagonal_multiple_identity,
            };
            let (x, removed) = f(&first(&args));
            let removed = removed.into_iter().map(axis).collect();
            Obj::tuple(vec![expr(x), Obj::list(removed)])
        }
        "_support_function_tp1_recognize" => {
            let [g, v] = args.bind(["contraction_indices", "args"], 2);
            let g = group_list(&iterate(&g.expect("required")));
            let v = iterate(&v.expect("required"))
                .iter()
                .map(sympify_strict)
                .collect();
            expr(to_matrix::recognize_products(&g, v))
        }
        "_combine_removed" => {
            let [_, a, b] = args.bind(["dim", "removed1", "removed2"], 3);
            let [a, b] = [a, b].map(|o| axes_of(&o.expect("required")));
            let v = to_matrix::combine_removed(&a, &b);
            Obj::list(v.into_iter().map(axis).collect())
        }
        _ => return Err(args),
    })
}

/// `e.shape`, a tuple or a Tuple.
fn shape_object(e: &Expr) -> Obj {
    match e.cls() {
        C::ArrayAdd => shape_object(e.arg(0)),
        C::ArrayElementwiseApplyFunc => shape_object(e.arg(1)),
        C::ArraySymbol => expr(e.arg(1).clone()),
        _ if is_array_expr(e) || is_codegen(e) => {
            shape(e).map_or(Obj::None, |v| Obj::tuple(exprs(&v)))
        }
        _ => eval::getattr(&Obj::Expr(e.clone()), "shape"),
    }
}

fn is_mine(e: &Expr) -> bool {
    is_array_expr(e) || is_codegen(e) || e.is_cls(C::ArrayElement)
}

const METHODS: [&str; 9] = [
    "as_explicit",
    "_canonicalize",
    "nest_permutation",
    "sort_args_by_name",
    "split_multiple_contractions",
    "flatten_contraction_of_diagonal",
    "_get_contraction_tuples",
    "_get_contraction_links",
    "subrank",
];

pub(crate) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if !is_mine(e) {
        return None;
    }
    let is = |c: C| e.is_cls(c);
    let codegen = is_codegen(e);
    let bound =
        METHODS.contains(&name) && has_attribute(e, name) && (codegen || name == "as_explicit");
    if bound {
        return Some(Obj::Method(std::rc::Rc::new((
            Obj::Expr(e.clone()),
            name.to_string(),
        ))));
    }
    Some(match name {
        "shape" if !is(C::ArrayElement) => shape_object(e),
        "name" if is(C::ArraySymbol) || is(C::ArrayElement) => expr(e.arg(0).clone()),
        "indices" if is(C::ArrayElement) => expr(e.arg(1).clone()),
        "is_symbol" | "is_commutative" | "_diff_wrt" if is(C::ArrayElement) => Obj::Bool(true),
        "subranks" if codegen => Obj::list(subranks(e).into_iter().map(axis).collect()),
        "function" if is(C::ArrayElementwiseApplyFunc) => expr(e.arg(0).clone()),
        "expr" if is(C::ArrayElementwiseApplyFunc) => expr(e.arg(1).clone()),
        "expr"
            if is(C::PermuteDims)
                || is(C::ArrayDiagonal)
                || is(C::ArrayContraction)
                || is(C::Reshape) =>
        {
            expr(e.arg(0).clone())
        }
        "permutation" if is(C::PermuteDims) => expr(e.arg(1).clone()),
        "contraction_indices" if is(C::ArrayContraction) => Obj::tuple(exprs(&e.args()[1..])),
        "free_indices_to_position" if is(C::ArrayContraction) => {
            let contracted = super::classes::contraction_indices(e);
            let total: i64 = super::subranks(e).iter().sum();
            let free = (0..total).filter(|i| !contracted.iter().any(|c| c.contains(i)));
            let pairs = free.map(|i| (axis(i), axis(i))).collect();
            crate::parsing::objects::dict(pairs)
        }
        "diagonal_indices" if is(C::ArrayDiagonal) => Obj::tuple(exprs(&e.args()[1..])),
        _ => return super::super::routes::basic_attribute(e, name),
    })
}

/// The static methods, asked of a class or an object.
fn static_method(class: &str, name: &str, mut args: Args) -> Result<Obj, Args> {
    let tuple = |v: Vec<Obj>| Obj::tuple(v);
    match (class, name) {
        ("ArrayContraction", "_get_index_shifts") => {
            let [e] = args.bind(["expr"], 1);
            let Some(Obj::Expr(e)) = e else {
                not_ported("_get_index_shifts of no expression")
            };
            let mut inner: Vec<i64> = groups(&e).concat();
            inner.sort_unstable();
            let outer = subranks(&e).iter().sum::<i64>() - inner.len() as i64;
            let (mut counter, mut pointer) = (0, 0);
            let shifts = (0..outer).map(|_| {
                while pointer < inner.len() && counter >= inner[pointer] {
                    counter += 1;
                    pointer += 1;
                }
                counter += 1;
                axis(pointer as i64)
            });
            Ok(Obj::list(shifts.collect()))
        }
        ("ArrayContraction", "_push_indices_down" | "_push_indices_up") => {
            let [g, v] = args.bind(["contraction_indices", "indices"], 2);
            let g = group_list(&iterate(&g.expect("required")));
            let v = v.expect("required");
            let parts = iterate(&v);
            let nested = parts.iter().any(is_iterable);
            let v: Groups = if nested {
                group_list(&parts)
            } else {
                vec![axes_of(&v)]
            };
            let out: Vec<Obj> = if name.ends_with("down") {
                push_down(&g, &v)
                    .into_iter()
                    .map(|g| tuple(g.into_iter().map(axis).collect()))
                    .collect()
            } else {
                push_up(&g, &v)
                    .into_iter()
                    .map(|g| tuple(g.into_iter().map(optional).collect()))
                    .collect()
            };
            Ok(if nested { tuple(out) } else { out[0].clone() })
        }
        ("ArrayDiagonal", "_push_indices_down" | "_push_indices_up") => {
            let [g, v, rank] = args.bind(["diagonal_indices", "indices", "rank"], 3);
            let g = group_list(&iterate(&g.expect("required")));
            let v = axes_of(&v.expect("required"));
            let rank = small(&rank.expect("required"), "a rank");
            Ok(tuple(if name.ends_with("down") {
                diagonal_down(&g, &v, rank)
                    .into_iter()
                    .map(|p| match p {
                        None => Obj::None,
                        Some(Position::Axis(i)) => axis(i),
                        Some(Position::Joined(v)) => tuple(v.into_iter().map(axis).collect()),
                    })
                    .collect()
            } else {
                diagonal_up(&g, &v, rank)
                    .into_iter()
                    .map(optional)
                    .collect()
            }))
        }
        ("ArrayContraction", "_contraction_tuples_to_contraction_indices") => {
            let [e, v] = args.bind(["expr", "contraction_tuples"], 2);
            let pairs: Vec<Vec<(usize, usize)>> = iterate(&v.expect("required"))
                .iter()
                .map(|g| {
                    iterate(g)
                        .iter()
                        .map(|p| match axes_of(p)[..] {
                            [a, b] if a >= 0 && b >= 0 => (a as usize, b as usize),
                            _ => not_ported("a contraction tuple that is no pair"),
                        })
                        .collect()
                })
                .collect();
            let g = tuples_to_indices(&sympify_strict(&e.expect("required")), &pairs);
            Ok(Obj::list(
                g.into_iter()
                    .map(|g| tuple(g.into_iter().map(axis).collect()))
                    .collect(),
            ))
        }
        _ => Err(args),
    }
}

/// `MatrixExpr.from_index_summation(expr, first_index, last_index, dimensions)`.
fn from_index_summation(mut args: Args) -> Obj {
    let [e, first, last, _] = args.bind(["expr", "first_index", "last_index", "dimensions"], 1);
    let given = [first, last].into_iter().flatten();
    let first: Vec<Expr> = given
        .filter(|o| !matches!(o, Obj::None))
        .map(|o| sympify_strict(&o))
        .collect();
    let array = indexed::convert_indexed_to_array(&sympify_strict(&e.expect("required")), &first);
    Obj::Expr(to_matrix::convert_array_to_matrix(&array))
}

pub(crate) fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if name == "from_index_summation"
        && match obj {
            Obj::Entry(e) => e.target.starts_with("sympy.matrices.expressions."),
            Obj::Expr(e) => e.is_a(Tag::MatrixExpr),
            _ => false,
        }
    {
        return Ok(from_index_summation(args));
    }
    let e = match obj {
        Obj::Entry(e) => {
            return match e
                .target
                .strip_prefix("sympy.tensor.array.expressions.array_expressions.")
            {
                Some(class) => static_method(class, name, args),
                None => Err(args),
            };
        }
        Obj::Expr(e) if is_mine(e) => e,
        _ => return Err(args),
    };
    args = match static_method(e.class_name(), name, args) {
        Ok(o) => return Ok(o),
        Err(args) => args,
    };
    if !METHODS.contains(&name)
        || !has_attribute(e, name)
        || !is_codegen(e) && name != "as_explicit"
    {
        return Err(args);
    }
    args.bind::<0>([], 0);
    Ok(match name {
        "as_explicit" => as_explicit(e),
        "_canonicalize" => expr(canonicalize(e)),
        "nest_permutation" => expr(nest_permutation(e)),
        "sort_args_by_name" => expr(sort_args_by_name(e)),
        "split_multiple_contractions" => expr(editor::split_multiple_contractions(e)),
        "flatten_contraction_of_diagonal" => expr(flatten_contraction_of_diagonal(e)),
        "_get_contraction_links" => {
            let links = contraction_links(e).into_iter().map(|(a, by)| {
                let by = by.into_iter().map(|(i, (b, j))| {
                    let to = [b, j].map(|n| axis(n as i64));
                    (axis(i as i64), Obj::tuple(to.into()))
                });
                (axis(a as i64), Obj::dict(by.collect()))
            });
            Obj::dict(links.collect())
        }
        "subrank" => axis(subranks(e).iter().sum()),
        _ => Obj::list(
            contraction_tuples(e)
                .into_iter()
                .map(|g| {
                    let pair =
                        |(a, b): (usize, usize)| Obj::tuple(vec![axis(a as i64), axis(b as i64)]);
                    Obj::list(g.into_iter().map(pair).collect())
                })
                .collect(),
        ),
    })
}

pub(crate) fn subscript(e: &Expr, idx: &Obj) -> Option<Obj> {
    if !is_array_expr(e) {
        return None;
    }
    let idx = if is_iterable(idx) {
        iterate(idx)
    } else {
        vec![idx.clone()]
    };
    let idx: Vec<Expr> = idx.iter().map(sympify_strict).collect();
    Some(expr(getitem(e, &idx)))
}
