//! The names and methods of `sympy.tensor.array.expressions` (see
//! `parsing::areas`).

use super::*;
use crate::parsing::areas::Area;
use crate::parsing::eval::{self, Args, index, sympify_expr, sympify_strict, type_error};
use crate::parsing::{Obj, dispatch};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    subscript,
    ..Area::NONE
};

const PACKAGE: &str = "sympy.tensor.array.expressions.";

fn int(i: usize) -> Obj {
    Obj::Int((i as i64).into())
}

fn is_ours(e: &Expr) -> bool {
    is_codegen(e) || is_array_expr(e) || e.is_cls(C::ArrayElement)
}

/// The items of an iterable, `None` for what is none.
fn items(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::Expr(e) if !e.is_cls(C::Tuple) => None,
        Obj::Int(_) | Obj::Bool(_) | Obj::None | Obj::Str(_) => None,
        o => Some(dispatch::iterate(o)),
    }
}

fn expressions(o: &Obj) -> Vec<Expr> {
    match items(o) {
        Some(v) => v.iter().map(sympify_strict).collect(),
        None => type_error(format!("'{}' object is not iterable", eval::type_name(o))),
    }
}

/// Axes that Python code gives.
fn axes(o: &Obj) -> Vec<usize> {
    let place = |o: &Obj| match index(o).and_then(|i| i.as_usize()) {
        Some(i) => i,
        None => not_ported("an array expression with such axes"),
    };
    match items(o) {
        Some(v) => v.iter().map(place).collect(),
        None => type_error(format!("'{}' object is not iterable", eval::type_name(o))),
    }
}

fn permutation(o: &Obj) -> Vec<usize> {
    if let Obj::Expr(e) = o
        && let Some(p) = e.permutation()
    {
        return p.to_vec();
    }
    let class = dispatch::object("sympy.combinatorics.permutations.Permutation", true);
    match eval::call(&class, vec![o.clone()], vec![]) {
        Obj::Expr(e) => e.permutation().expect("a Permutation").to_vec(),
        _ => not_ported("PermuteDims with such a permutation"),
    }
}

/// A `Lambda` of what may be one, or a class of functions.
fn function(o: &Obj) -> Expr {
    if let Obj::Expr(e) = o
        && e.is_cls(C::Lambda)
    {
        return e.clone();
    }
    let d = crate::symbol::dummy(Some("d"), &[]);
    let body = eval::call(o, vec![Obj::Expr(d.clone())], vec![]);
    lambda::lambda(&d, &sympify_expr(&body))
}

fn list(v: Vec<usize>) -> Obj {
    Obj::list(v.into_iter().map(int).collect())
}

fn tuple_obj(v: Vec<usize>) -> Obj {
    Obj::tuple(v.into_iter().map(int).collect())
}

fn sizes(v: Vec<Expr>) -> Obj {
    Obj::tuple(v.into_iter().map(Obj::Expr).collect())
}

fn nested(f: &dyn Fn(usize) -> Obj, o: &Obj) -> Obj {
    match items(o) {
        Some(v) => Obj::tuple(v.iter().map(|o| nested(f, o)).collect()),
        None => match index(o).and_then(|i| i.as_usize()) {
            Some(i) => f(i),
            None => not_ported("an array expression with such axes"),
        },
    }
}

fn groups_of(args: &[Obj]) -> Groups {
    args.iter().map(axes).collect()
}

fn flag(args: &mut Args, name: &str) -> bool {
    args.take(name).is_some_and(|v| v.truthy())
}

/// The first argument, sympified.
fn first(args: &Args) -> Expr {
    match args.pos.first() {
        Some(o) => sympify_strict(o),
        None => type_error("missing 1 required positional argument: 'expr'"),
    }
}

fn permute(mut args: Args, canonicalize: bool) -> Expr {
    let canonicalize = flag(&mut args, "canonicalize") || canonicalize;
    args.take("nest_permutation"); // (nothing reads it)
    let [e, p, old, new] = args.bind(
        ["expr", "permutation", "index_order_old", "index_order_new"],
        1,
    );
    let e = sympify_strict(&e.expect("required"));
    let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
    let rank = get_rank(&e);
    let p = match (given(p), given(old), given(new)) {
        (Some(p), None, None) => permutation(&p),
        (Some(_), _, Some(_)) => value_error("index_order_new cannot be defined with permutation"),
        (Some(_), Some(_), _) => value_error("index_order_old cannot be defined with permutation"),
        (None, Some(old), Some(new)) => permutation_from_orders(&order(&old), &order(&new), rank),
        _ => value_error("Permutation not defined"),
    };
    if canonicalize {
        permute_dims(&e, p)
    } else {
        permute_dims_node(&e, p)
    }
}

/// An index order: a string counts by its letters.
fn order(o: &Obj) -> Vec<Expr> {
    match o {
        Obj::Str(t) => t
            .chars()
            .map(|c| crate::symbol::symbol(&c.to_string()))
            .collect(),
        o => {
            let letter = |o: &Obj| match o {
                Obj::Str(t) => crate::symbol::symbol(t),
                o => sympify_strict(o),
            };
            items(o).unwrap_or_default().iter().map(letter).collect()
        }
    }
}

/// `e.shape` as Python has it: the tuple or `Tuple` it was made of, with
/// `int`s from explicit matrices.
fn shape_of(e: &Expr) -> Obj {
    match e.cls() {
        _ if e.as_mat().is_some() => dispatch::attribute(&Obj::Expr(e.clone()), "shape"),
        C::ArraySymbol => Obj::Expr(e.arg(1).clone()),
        C::ArrayAdd if get_shape(e).is_some() => shape_of(e.arg(0)),
        C::ArrayElementwiseApplyFunc => shape_of(e.arg(1)),
        C::ArrayTensorProduct if get_shape(e).is_some() => {
            let parts = e.args().iter().filter(|a| has_shape(a).is_some());
            Obj::tuple(
                parts
                    .flat_map(|a| dispatch::iterate(&shape_of(a)))
                    .collect(),
            )
        }
        C::ArrayDerivative => {
            let mut shape = Vec::new();
            for (v, count) in crate::derivative::variable_count(e) {
                if has_shape(&v).is_some() {
                    let count = count.as_int().and_then(|n| n.as_usize());
                    let v = dispatch::iterate(&shape_of(&v));
                    // (a symbolic order was refused by known_shape)
                    shape.extend(std::iter::repeat_n(v, count.unwrap_or(0)).flatten());
                }
            }
            if has_shape(e.arg(0)).is_some() {
                shape.extend(dispatch::iterate(&shape_of(e.arg(0))));
            }
            Obj::tuple(shape)
        }
        _ => {
            if is_codegen(e) && explicit_inside(e) {
                not_ported("the shape of an array expression of explicit matrices");
            }
            get_shape(e).map_or(Obj::None, sizes)
        }
    }
}

fn explicit_inside(e: &Expr) -> bool {
    e.as_mat().is_some() || is_codegen(e) && e.args().iter().any(explicit_inside)
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "sympy.matrices.expressions.matexpr.MatrixExpr.from_index_summation" {
        return Ok(from_index_summation(args));
    }
    if target == "sympy.tensor.array.array_derivatives.ArrayDerivative" {
        let evaluate = flag(&mut args, "evaluate");
        args.no_more_keywords();
        if args.pos.is_empty() {
            type_error("ArrayDerivative.__new__() missing 1 required positional argument: 'expr'");
        }
        let v: Vec<Expr> = args.pos.iter().map(sympify_expr).collect();
        let options = crate::derivative::Options {
            evaluate,
            simplify: true,
        };
        return Ok(Obj::Expr(crate::derivative::array_derivative(
            &v[0],
            &v[1..],
            options,
        )));
    }
    let Some(path) = target.strip_prefix(PACKAGE) else {
        return Err(args);
    };
    // (the old modules conv_a_to_b are the new ones under other names)
    let Some((_, name)) = path.split_once('.') else {
        return Err(args);
    };
    let e = match name {
        "_array_tensor_product" => tensor_product(args.sympify_strict()),
        "_array_add" => array_add(args.sympify_strict()),
        "_array_contraction" => contraction(&first(&args), groups_of(&args.pos[1..])),
        "_array_diagonal" => {
            let trivial = flag(&mut args, "allow_trivial_diags");
            diagonal_with(&first(&args), groups_of(&args.pos[1..]), trivial)
        }
        "_permute_dims" => permute(args, true),
        "ArrayTensorProduct" | "ArrayAdd" | "ArrayContraction" | "ArrayDiagonal" => {
            let canonicalize = flag(&mut args, "canonicalize");
            let trivial = flag(&mut args, "allow_trivial_diags");
            match (name, canonicalize) {
                ("ArrayTensorProduct", true) => tensor_product(args.sympify_strict()),
                ("ArrayTensorProduct", false) => tensor_product_node(args.sympify_strict()),
                ("ArrayAdd", true) => array_add(args.sympify_strict()),
                ("ArrayAdd", false) => add_node(args.sympify_strict()),
                _ => {
                    let (e, groups) = (first(&args), groups_of(&args.pos[1..]));
                    match (name, canonicalize) {
                        ("ArrayContraction", true) => contraction(&e, groups),
                        ("ArrayContraction", false) => contraction_node(&e, groups),
                        (_, true) => diagonal_with(&e, groups, trivial),
                        (_, false) => diagonal_node(&e, groups, trivial),
                    }
                }
            }
        }
        "PermuteDims" => permute(args, false),
        "ArraySymbol" => {
            let [symbol, shape] = args.bind(["symbol", "shape"], 2);
            let name = match symbol.expect("required") {
                Obj::Str(t) => crate::symbol::symbol(&t),
                o => sympify_strict(&o),
            };
            array_symbol(&name, expressions(&shape.expect("required")))
        }
        "ArrayElement" => {
            let [name, indices] = args.bind(["name", "indices"], 2);
            let name = match name.expect("required") {
                Obj::Str(t) => crate::symbol::symbol(&t),
                o => sympify_strict(&o),
            };
            array_element(&name, one_or_more(&indices.expect("required")))
        }
        "ZeroArray" => zero_array(args.sympify_strict()),
        "OneArray" => one_array(args.sympify_strict()),
        "ArrayElementwiseApplyFunc" => {
            let [f, e] = args.bind(["function", "element"], 2);
            let f = function(&f.expect("required"));
            elementwise(&f, &sympify_strict(&e.expect("required")))
        }
        "Reshape" => {
            let [e, shape] = args.bind(["expr", "shape"], 2);
            let e = sympify_strict(&e.expect("required"));
            reshape(&e, expressions(&shape.expect("required")))
        }
        "convert_matrix_to_array" => convert_matrix_to_array(&first(&args)),
        "convert_array_to_matrix" => convert_array_to_matrix(&first(&args)),
        "_array2matrix" => to_matrix::array2matrix(&first(&args)),
        "_array_diag2contr_diagmatrix" => to_matrix::diagonal_to_diag_matrix(&first(&args)),
        "identify_hadamard_products" => to_matrix::identify_hadamard_products(&first(&args)),
        "identify_removable_identity_matrices" => {
            to_matrix::identify_removable_identity_matrices(&first(&args))
        }
        "nest_permutation" => nest_permutation(&first(&args)),
        "_support_function_tp1_recognize" => {
            let [groups, v] = args.bind(["contraction_indices", "args"], 2);
            let groups = items(&groups.expect("required")).unwrap_or_default();
            to_matrix::recognize(groups_of(&groups), expressions(&v.expect("required")))
        }
        "_remove_trivial_dims"
        | "remove_identity_matrices"
        | "_array_contraction_to_diagonal_multiple_identity" => {
            let f = match name {
                "_remove_trivial_dims" => remove_trivial_dims,
                "remove_identity_matrices" => to_matrix::remove_identity_matrices,
                _ => to_matrix::contraction_to_diagonal,
            };
            let (e, removed) = f(&first(&args));
            return Ok(Obj::tuple(vec![Obj::Expr(e), list(removed)]));
        }
        "_combine_removed" => {
            let [_, a, b] = args.bind(["dim", "removed1", "removed2"], 3);
            let (a, b) = (axes(&a.expect("required")), axes(&b.expect("required")));
            return Ok(list(to_matrix::combine_removed(a, b)));
        }
        "array_derive" | "matrix_derive" => {
            let [e, x] = args.bind(["expr", "x"], 2);
            let e = sympify_strict(&e.expect("required"));
            let x = sympify_strict(&x.expect("required"));
            if name == "array_derive" {
                array_derive(&e, &x)
            } else {
                matrix_derivative(&e, &x).doit(&crate::functions::Hints::default())
            }
        }
        "convert_array_to_indexed" => {
            let [e, indices] = args.bind(["expr", "indices"], 2);
            let e = sympify_strict(&e.expect("required"));
            convert_array_to_indexed(&e, expressions(&indices.expect("required")))
        }
        "convert_indexed_to_array" => {
            let [e, indices] = args.bind(["expr", "first_indices"], 1);
            let e = sympify_strict(&e.expect("required"));
            let indices = indices.filter(|o| !matches!(o, Obj::None));
            convert_indexed_to_array(&e, indices.map_or(vec![], |o| expressions(&o)))
        }
        "_convert_indexed_to_array" => {
            let (e, indices) = indexed::from_indexed(&first(&args));
            let index = |i: indexed::Index| match i {
                indexed::Index::One(i) => Obj::Expr(i),
                indexed::Index::Same(v) => {
                    Obj::FrozenSet(std::rc::Rc::new(v.into_iter().map(Obj::Expr).collect()))
                }
            };
            let indices = Obj::tuple(indices.into_iter().map(index).collect());
            return Ok(Obj::tuple(vec![Obj::Expr(e), indices]));
        }
        "get_rank" => return Ok(int(get_rank(&first(&args)))),
        "_get_subrank" => return Ok(int(get_subrank(&first(&args)))),
        "_get_subranks" => return Ok(list(get_subranks(&first(&args)))),
        "get_shape" => {
            return Ok(shape_of(&first(&args)));
        }
        _ => {
            let Some((class, name)) = name.split_once('.') else {
                return Err(args);
            };
            return class_method(class, name, args);
        }
    };
    Ok(Obj::Expr(e))
}

/// `MatrixExpr.from_index_summation(expr, first_index, last_index, dimensions)`.
fn from_index_summation(mut args: Args) -> Obj {
    let [e, first, last, _] = args.bind(["expr", "first_index", "last_index", "dimensions"], 1);
    let given = [first, last].into_iter().flatten();
    let first = given.filter(|o| !matches!(o, Obj::None));
    let first = first.map(|o| sympify_strict(&o)).collect();
    let array = convert_indexed_to_array(&sympify_strict(&e.expect("required")), first);
    Obj::Expr(convert_array_to_matrix(&array))
}

/// `ArrayContraction._push_indices_up(...)` and their like.
fn class_method(class: &str, name: &str, mut args: Args) -> Result<Obj, Args> {
    let up_or_none = |i: Option<usize>| i.map_or(Obj::None, int);
    match (class, name) {
        ("ArrayContraction", "_push_indices_down" | "_push_indices_up") => {
            let [groups, indices] = args.bind(["contraction_indices", "indices"], 2);
            let groups = groups_of(&items(&groups.expect("required")).unwrap_or_default());
            let indices = indices.expect("required");
            Ok(if name == "_push_indices_up" {
                let up = Up::new(&groups);
                nested(&|i| up_or_none(up.at(i)), &indices)
            } else {
                let down = contraction_down(&groups);
                nested(&|i| int(down(i)), &indices)
            })
        }
        ("ArrayDiagonal", "_push_indices_down" | "_push_indices_up") => {
            let [groups, indices, rank] = args.bind(["diagonal_indices", "indices", "rank"], 3);
            let given = items(&groups.expect("required")).unwrap_or_default();
            let groups = groups_of(&given);
            let rank = index(&rank.expect("required")).and_then(|i| i.as_usize());
            let at = positions(rank.expect("a rank"), &groups);
            let indices = indices.expect("required");
            Ok(if name == "_push_indices_up" {
                nested(&|i| up_or_none(diagonal_up(&at, i)), &indices)
            } else {
                // the groups come last, as they were given
                let single = at.len() - given.len();
                let down = |i: usize| match at.get(i) {
                    None => Obj::None,
                    Some(Position::One(i)) => int(*i),
                    Some(Position::Many(_)) => given[i - single].clone(),
                };
                nested(&down, &indices)
            })
        }
        ("ArrayContraction", "_contraction_tuples_to_contraction_indices") => {
            let [e, tuples] = args.bind(["expr", "contraction_tuples"], 2);
            let cumul = cumulated(&get_subranks(&sympify_strict(&e.expect("required"))));
            let groups = items(&tuples.expect("required")).unwrap_or_default();
            let group = |g: &Obj| {
                let pairs = groups_of(&items(g).unwrap_or_default());
                tuple_obj(pairs.iter().map(|p| cumul[p[0]] + p[1]).collect())
            };
            Ok(Obj::list(groups.iter().map(group).collect()))
        }
        _ => Err(args),
    }
}

fn one_or_more(o: &Obj) -> Vec<Expr> {
    match items(o) {
        Some(v) => v.iter().map(sympify_strict).collect(),
        None => vec![sympify_strict(o)],
    }
}

/// The names that [`method`] answers.
const METHODS: [&str; 13] = [
    "_canonicalize",
    "_contraction_tuples_to_contraction_indices",
    "_get_contraction_links",
    "_get_contraction_tuples",
    "_push_indices_down",
    "_push_indices_up",
    "as_explicit",
    "doit",
    "flatten_contraction_of_diagonal",
    "nest_permutation",
    "sort_args_by_name",
    "split_multiple_contractions",
    "subrank",
];

fn method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    if name == "from_index_summation"
        && (matches!(obj, Obj::Entry(e) if e.target.starts_with("sympy.matrices.expressions."))
            || matches!(obj, Obj::Expr(e) if e.is_a(Tag::MatrixExpr)))
    {
        return Ok(from_index_summation(args));
    }
    if let Some(class) = class_with(obj, name) {
        return class_method(class, name, args);
    }
    let Obj::Expr(e) = obj else {
        return Err(args);
    };
    if !is_ours(e) {
        return Err(args);
    }
    let contraction = e.is_cls(C::ArrayContraction);
    let found = match name {
        "split_multiple_contractions" if contraction => {
            Obj::Expr(edit::split_multiple_contractions(e))
        }
        "flatten_contraction_of_diagonal" if contraction => {
            Obj::Expr(flatten_contraction_of_diagonal(e))
        }
        "sort_args_by_name" if contraction => Obj::Expr(sort_args_by_name(e)),
        "nest_permutation" if e.is_cls(C::PermuteDims) => Obj::Expr(nest_permutation(e)),
        "_canonicalize" if is_codegen(e) => Obj::Expr(canonicalize(e)),
        "subrank" if is_codegen(e) => int(get_subrank(e)),
        "_get_contraction_tuples" if contraction => {
            let mapping = axes_of(&get_subranks(e));
            let pair = |j: &usize| tuple_obj(vec![mapping[*j].0, mapping[*j].1]);
            let groups = index_groups(e);
            let groups = groups
                .iter()
                .map(|g| Obj::list(g.iter().map(pair).collect()));
            Obj::list(groups.collect())
        }
        "_get_contraction_links" if contraction => {
            let dict = |v| Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(v)));
            let links = contraction_links(e).into_iter().map(|(k, v)| {
                let pair = |(k, (a, b))| (int(k), tuple_obj(vec![a, b]));
                (int(k), dict(v.into_iter().map(pair).collect()))
            });
            dict(links.collect())
        }
        "_push_indices_down"
        | "_push_indices_up"
        | "_contraction_tuples_to_contraction_indices" => {
            return class_method(e.class_name(), name, args);
        }
        "doit" => {
            let hints = crate::functions::Hints::from_kwargs(&args.kw);
            Obj::Expr(if is_codegen(e) {
                doit(e, &hints)
            } else {
                e.doit(&hints)
            })
        }
        "as_explicit" => not_ported("as_explicit of an array expression"),
        _ => return Err(args),
    };
    args.no_more_keywords();
    Ok(found)
}

/// The class of this package that `obj` is, for its static methods.
fn class_with(obj: &Obj, name: &str) -> Option<&'static str> {
    let Obj::Entry(e) = obj else {
        return None;
    };
    let class = e.target.strip_prefix(PACKAGE)?.split_once('.')?.1;
    let known = matches!(class, "ArrayContraction" | "ArrayDiagonal")
        && matches!(
            name,
            "_push_indices_down"
                | "_push_indices_up"
                | "_contraction_tuples_to_contraction_indices"
        );
    known.then_some(class)
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    if class_with(obj, name).is_some() {
        return Some(Obj::Method(std::rc::Rc::new((
            obj.clone(),
            name.to_string(),
        ))));
    }
    let Obj::Expr(e) = obj else {
        return None;
    };
    if e.is_cls(C::ArrayDerivative) && name == "shape" {
        known_shape(e);
        return Some(shape_of(e));
    }
    if !is_ours(e) {
        return None;
    }
    if METHODS.contains(&name) && e.has_own(name) {
        return Some(Obj::Method(std::rc::Rc::new((
            obj.clone(),
            name.to_string(),
        ))));
    }
    let arg = |i: usize| Some(Obj::Expr(e.arg(i).clone()));
    let rest = || {
        let v = e.args()[1..].iter().cloned();
        Some(Obj::tuple(v.map(Obj::Expr).collect()))
    };
    match (e.cls(), name) {
        (C::ArraySymbol, "shape") => arg(1),
        (C::ArrayElement, "indices") => arg(1),
        (C::ArraySymbol | C::ArrayElement, "name") => arg(0),
        (C::ArrayElement, "shape") => None,
        (_, "shape") => Some(shape_of(e)),
        (C::ArrayElementwiseApplyFunc, "function") => arg(0),
        (C::ArrayElementwiseApplyFunc, "expr") => arg(1),
        (C::PermuteDims, "permutation") => arg(1),
        (C::ArrayContraction, "contraction_indices") => rest(),
        (C::ArrayDiagonal, "diagonal_indices") => rest(),
        (C::ArrayContraction | C::ArrayDiagonal | C::PermuteDims | C::Reshape, "expr") => arg(0),
        (_, "subranks") if is_codegen(e) => Some(list(get_subranks(e))),
        (C::ArrayContraction, "free_indices_to_position") => {
            let gone = index_groups(e).concat();
            let free = (0..get_subrank(e)).filter(|i| !gone.contains(i));
            let pairs = free.map(|i| (int(i), int(i))).collect();
            Some(Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(pairs))))
        }
        _ => None,
    }
}

fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    let Obj::Expr(e) = obj else {
        return None;
    };
    if !is_array_expr(e) {
        return None;
    }
    if matches!(index, Obj::Slice(_)) {
        not_ported("a slice of an array symbol");
    }
    Some(Obj::Expr(getitem(e, one_or_more(index))))
}
