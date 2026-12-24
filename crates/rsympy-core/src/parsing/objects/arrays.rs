//! The helper objects of `sympy.tensor.array`: `Flatten`, and
//! `_EditArrayContraction` with its `_ArgE` and `_IndPos`.

use std::rc::Rc;

use super::{int, required, value_error};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, index, sympify_expr};
use crate::parsing::instance::Instance;
use crate::parsing::matobj::matrix;
use crate::parsing::pyobj::Obj;
use crate::tensor::array::expressions::editor::{ArgE, Editor, Index};
use crate::tensor::array::{Class, NDimArray, is_iterable};

pub(super) const FLATTEN: &str = "sympy.tensor.array.arrayop.Flatten";
pub(super) const EDITOR: &str =
    "sympy.tensor.array.expressions.array_expressions._EditArrayContraction";
pub(super) const ARG: &str = "sympy.tensor.array.expressions.array_expressions._ArgE";
pub(super) const POSITION: &str = "sympy.tensor.array.expressions.array_expressions._IndPos";

pub(super) const OURS: &[&str] = &[FLATTEN, EDITOR, ARG, POSITION];

/// The methods of an `_EditArrayContraction` that [`method`] has.
const METHODS: &[&str] = &[
    "count_args_with_index",
    "get_absolute_free_range",
    "get_absolute_range",
    "get_args_with_index",
    "get_contraction_indices",
    "get_contraction_indices_to_ind_rel_pos",
    "get_mapping_for_index",
    "get_new_contraction_index",
    "insert_after",
    "refresh_indices",
    "to_array_contraction",
    "track_permutation_merge",
    "track_permutation_start",
];

pub(super) fn ours(i: &Instance) -> bool {
    OURS.contains(&i.path().as_str())
}

fn inst(i: Rc<Instance>) -> Obj {
    Obj::Inst(i)
}

fn small(o: &Obj) -> i64 {
    super::small(o)
}

fn position((arg, rel): (usize, usize)) -> Obj {
    let fields = vec![("arg", int(arg as i64)), ("rel", int(rel as i64))];
    inst(Instance::new(POSITION, Obj::None, fields))
}

// ---------------------------------------------------------------------------
// _ArgE

fn indices_obj(v: &[Index]) -> Obj {
    Obj::list(v.iter().map(|i| i.map_or(Obj::None, int)).collect())
}

fn indices_of(o: &Obj) -> Vec<Index> {
    let index = |o: &Obj| match o {
        Obj::None => None,
        o => Some(small(o)),
    };
    dispatch::iterate(o).iter().map(index).collect()
}

fn arg_obj(a: &ArgE) -> Rc<Instance> {
    let fields = vec![
        ("element", Obj::Expr(a.element().clone())),
        ("indices", indices_obj(&a.indices)),
    ];
    Instance::new(ARG, Obj::None, fields)
}

fn is_arg(o: &Obj) -> Rc<Instance> {
    match o {
        Obj::Inst(i) if i.is(ARG) => i.clone(),
        _ => not_ported("a factor of an _EditArrayContraction that is no _ArgE"),
    }
}

// ---------------------------------------------------------------------------
// _EditArrayContraction

/// The editor that the object is, and the objects of its factors by `id`.
fn read(e: &Instance) -> (Editor, Vec<Rc<Instance>>) {
    let mut objects: Vec<Rc<Instance>> = Vec::new();
    let mut args = Vec::new();
    for o in dispatch::iterate(&e.get("args_with_ind")) {
        let o = is_arg(&o);
        let id = number(&mut objects, &o);
        args.push(ArgE {
            id,
            element: Some(sympify_expr(&o.get("element"))),
            indices: indices_of(&o.get("indices")),
        });
    }
    let track = match e.get("_track_permutation") {
        Obj::None => None,
        o => Some(
            dispatch::iterate(&o)
                .iter()
                .map(|v| dispatch::iterate(v).iter().map(small).collect())
                .collect(),
        ),
    };
    let contractions = small(&e.get("number_of_contraction_indices"));
    (Editor::from_parts(args, contractions, track), objects)
}

/// The place of the object in `objects`.
fn number(objects: &mut Vec<Rc<Instance>>, o: &Rc<Instance>) -> usize {
    match objects.iter().position(|x| Rc::ptr_eq(x, o)) {
        Some(i) => i,
        None => {
            objects.push(o.clone());
            objects.len() - 1
        }
    }
}

/// Makes the object what the editor is now.
fn write(e: &Instance, editor: &Editor, objects: &[Rc<Instance>]) {
    let mut args = Vec::new();
    for a in &editor.args {
        let o = match objects.get(a.id) {
            Some(o) => {
                if indices_of(&o.get("indices")) != a.indices {
                    o.set("indices", indices_obj(&a.indices));
                }
                o.set("element", Obj::Expr(a.element().clone()));
                o.clone()
            }
            None => arg_obj(a),
        };
        args.push(inst(o));
    }
    match e.get("args_with_ind") {
        Obj::List(l) => *l.borrow_mut() = args,
        _ => e.set("args_with_ind", Obj::list(args)),
    }
    e.set("number_of_contraction_indices", int(editor.contractions));
    let track = editor.track.as_ref().map_or(Obj::None, |t| {
        Obj::list(
            t.iter()
                .map(|v| super::int_list(v.iter().copied()))
                .collect(),
        )
    });
    e.set("_track_permutation", track);
}

// ---------------------------------------------------------------------------
// dispatch

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        FLATTEN => {
            let [iterable] = args.bind(["iterable"], 1);
            let mut o = required(iterable);
            let known = is_iterable(&o) || matrix(&o).is_some();
            if !known {
                raise(
                    ErrorKind::NotImplementedError,
                    "Data type not yet supported",
                );
            }
            if matches!(o, Obj::List(_)) {
                let path = "sympy.tensor.array.dense_ndim_array.ImmutableDenseNDimArray";
                o = dispatch::call(&dispatch::object(path, true), vec![o], vec![]);
            }
            let fields = vec![("_iter", o), ("_idx", int(0))];
            inst(Instance::new(FLATTEN, Obj::None, fields))
        }
        ARG => {
            let [element, indices] = args.bind(["element", "indices"], 1);
            let element = required(element);
            let indices = match indices {
                None | Some(Obj::None) => {
                    let rank = match &element {
                        Obj::Expr(e) => crate::tensor::array::expressions::get_rank(e),
                        _ => not_ported("an _ArgE of this object"),
                    };
                    Obj::list(vec![Obj::None; rank.max(0) as usize])
                }
                Some(o) => o,
            };
            let fields = vec![("element", element), ("indices", indices)];
            inst(Instance::new(ARG, Obj::None, fields))
        }
        POSITION => {
            let [arg, rel] = args.bind(["arg", "rel"], 2);
            let fields = vec![("arg", required(arg)), ("rel", required(rel))];
            inst(Instance::new(POSITION, Obj::None, fields))
        }
        EDITOR => {
            let [base] = args.bind(["base_array"], 1);
            let editor = match required(base) {
                Obj::Expr(e) => Editor::new(&e),
                _ => raise(ErrorKind::NotImplementedError, ""),
            };
            let factors = editor.args.iter().map(|a| inst(arg_obj(a))).collect();
            let fields = vec![
                ("args_with_ind", Obj::list(factors)),
                ("number_of_contraction_indices", int(editor.contractions)),
                ("_track_permutation", Obj::None),
            ];
            inst(Instance::new(EDITOR, Obj::None, fields))
        }
        _ => return Err(args),
    })
}

pub(super) fn method(i: &Rc<Instance>, name: &str, mut args: Args) -> Option<Obj> {
    if i.is(FLATTEN) && name == "next" {
        args.no_more_keywords();
        return Some(next(i).unwrap_or_else(|| not_ported("StopIteration of a Flatten")));
    }
    if !i.is(EDITOR) {
        return None;
    }
    let (mut editor, mut objects) = read(i);
    let range = |r: std::ops::Range<i64>| Obj::tuple(vec![int(r.start), int(r.end)]);
    let v = match name {
        "to_array_contraction" => Obj::Expr(editor.rebuild()),
        "refresh_indices" => {
            editor.refresh_indices();
            Obj::None
        }
        "track_permutation_start" => {
            editor.track_start();
            Obj::None
        }
        "get_new_contraction_index" => int(editor.new_index()),
        "insert_after" => {
            let [arg, new] = args.bind(["arg", "new_arg"], 2);
            let id = number(&mut objects, &is_arg(&required(arg)));
            let new = is_arg(&required(new));
            let a = ArgE {
                id: number(&mut objects, &new),
                element: Some(sympify_expr(&new.get("element"))),
                indices: indices_of(&new.get("indices")),
            };
            editor.insert_after(id, a);
            Obj::None
        }
        "track_permutation_merge" => {
            let [to, from] = args.bind(["destination", "from_element"], 2);
            let to = number(&mut objects, &is_arg(&required(to)));
            let from = number(&mut objects, &is_arg(&required(from)));
            // (`list.index` before the tracked lists are looked at)
            let _ = (editor.position(to), editor.position(from));
            if editor.track.is_none() {
                raise(
                    ErrorKind::TypeError,
                    "'NoneType' object is not subscriptable",
                );
            }
            editor.track_merge(to, from);
            Obj::None
        }
        "get_contraction_indices" => Obj::list(
            editor
                .contraction_indices()
                .into_iter()
                .map(super::int_list)
                .collect(),
        ),
        "get_contraction_indices_to_ind_rel_pos" => Obj::list(
            editor
                .relative_positions()
                .into_iter()
                .map(|g| Obj::list(g.into_iter().map(position).collect()))
                .collect(),
        ),
        "get_mapping_for_index" => {
            let [ind] = args.bind(["ind"], 1);
            let found = editor.mapping_for_index(small(&required(ind)));
            Obj::list(found.into_iter().map(position).collect())
        }
        "count_args_with_index" | "get_args_with_index" => {
            let [ind] = args.bind(["index"], 1);
            let ind = indices_of(&Obj::list(vec![required(ind)]))[0];
            if name == "count_args_with_index" {
                int(editor.count_with(ind) as i64)
            } else {
                let found = editor.args.iter().filter(|a| a.indices.contains(&ind));
                Obj::list(found.map(|a| inst(objects[a.id].clone())).collect())
            }
        }
        "get_absolute_free_range" | "get_absolute_range" => {
            let [arg] = args.bind(["arg"], 1);
            let id = number(&mut objects, &is_arg(&required(arg)));
            if editor.args.iter().all(|a| a.id != id) {
                raise(ErrorKind::IndexError, "argument not found");
            }
            range(if name == "get_absolute_range" {
                editor.absolute_range(id)
            } else {
                editor.absolute_free_range(id)
            })
        }
        _ => return None,
    };
    args.no_more_keywords();
    write(i, &editor, &objects);
    Some(v)
}

pub(super) fn attribute(i: &Rc<Instance>, name: &str) -> Option<Obj> {
    if i.is(EDITOR) && name == "number_of_diagonal_indices" {
        return Some(int(read(i).0.diagonal_count()));
    }
    let bound = i.is(EDITOR) && METHODS.contains(&name) || i.is(FLATTEN) && name == "next";
    bound.then(|| Obj::Method(Rc::new((inst(i.clone()), name.to_string()))))
}

/// `Flatten.__next__()`; `None` at the end.
fn next(i: &Instance) -> Option<Obj> {
    let (o, at) = (i.get("_iter"), i.get("_idx"));
    let at = index(&at).and_then(|i| i.as_usize());
    let Some(at) = at else {
        value_error("an index that is no number");
    };
    // (an array inside of the text of an object is read as an object)
    let array = match &o {
        Obj::Inst(i) if i.is(super::NDARRAY) => {
            let args = i.args();
            Some(NDimArray::new(Class::DENSE, args.first(), args.get(1)))
        }
        o => NDimArray::of(o),
    };
    let v = match (array, &o) {
        (Some(a), _) => a.flat(),
        (None, Obj::Tuple(_)) => dispatch::iterate(&o),
        _ if matrix(&o).is_some() => dispatch::iterate(&o),
        _ => not_ported(format!("Flatten of a {}", super::type_name(&o))),
    };
    let v = v.into_iter().nth(at)?;
    i.set("_idx", int(at as i64 + 1));
    Some(v)
}

pub(super) fn iterate(i: &Rc<Instance>) -> Option<Vec<Obj>> {
    match () {
        () if i.is(FLATTEN) => Some(std::iter::from_fn(|| next(i)).collect()),
        () if i.is(POSITION) => Some(vec![i.get("arg"), i.get("rel")]),
        () => None,
    }
}

pub(super) fn py_str(i: &Rc<Instance>) -> Option<String> {
    let str = |name: &str| super::py_str(&i.get(name), false);
    match () {
        () if i.is(FLATTEN) => Some(format!("Flatten({})", str("_iter"))),
        () if i.is(ARG) => Some(format!("_ArgE({}, {})", str("element"), str("indices"))),
        () if i.is(POSITION) => Some(format!("_IndPos({}, {})", str("arg"), str("rel"))),
        () => None,
    }
}
