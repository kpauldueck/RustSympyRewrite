//! Differential tests against SymPy: replays `oracle/diff/core_sets.json`
//! (`sympy.sets`, `AccumulationBounds`, `Boolean.as_set` and the methods of
//! `Tuple` and `Dict`; see `oracle/gen_diff_sets.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::accumbounds as ab;
use rsympy_core::compare::{SortKey, default_sort_key, key_eq, key_lt, py_sort_by};
use rsympy_core::containers;
use rsympy_core::relational::CmpOp;
use rsympy_core::sets::{self, arith, as_set, iter, range};
use rsympy_core::{ClassId as C, Expr, Tag};
use rsympy_core::{binding, construct, evalf, functions, ops, relational, testing};

/// Argument `i`, given as `enc()` text or a Python int.
fn ex(v: &Vector, i: usize) -> Expr {
    match &v.args[i] {
        Value::Str(s) => testing::parse(s),
        Value::Int(n) => Expr::integer(n.clone()),
        other => panic!("not an expression argument: {other:?}"),
    }
}

/// The arguments from `i` on.
fn rest(v: &Vector, i: usize) -> Vec<Expr> {
    (i..v.args.len()).map(|i| ex(v, i)).collect()
}

/// A Python int argument, or None.
fn int(v: &Vector, i: usize) -> Option<i64> {
    match v.args.get(i)? {
        Value::Int(n) => Some(n.as_i64().expect("a small int")),
        Value::None => None,
        other => panic!("not an int: {other:?}"),
    }
}

/// `text(e)` in the generator.
fn text(e: &Expr) -> Value {
    Value::Str(testing::encode(e))
}

fn texts(v: &[Expr]) -> Value {
    Value::List(v.iter().map(text).collect())
}

fn maybe(e: Option<Expr>) -> Value {
    e.as_ref().map_or(Value::None, text)
}

/// `by_key(items)` in the generator: sorted by `(default_sort_key, enc)`.
fn by_key(items: Vec<Expr>) -> Value {
    let mut v: Vec<(SortKey, String)> = items
        .iter()
        .map(|e| (default_sort_key(e, None), testing::encode(e)))
        .collect();
    py_sort_by(&mut v, |a, b| {
        if key_eq(&a.0, &b.0) {
            a.1 < b.1
        } else {
            key_lt(&a.0, &b.0)
        }
    });
    Value::List(v.into_iter().map(|(_, s)| Value::Str(s)).collect())
}

/// `getattr(set, name)`.
fn prop(name: &str, e: &Expr) -> Value {
    match name {
        "inf" => text(&sets::inf(e)),
        "sup" => text(&sets::sup(e)),
        "boundary" => text(&sets::boundary(e)),
        "interior" => text(&sets::interior(e)),
        "closure" => text(&sets::closure(e)),
        "is_open" => Value::fuzzy(sets::is_open(e)),
        "is_closed" => Value::fuzzy(sets::is_closed(e)),
        "is_empty" => Value::fuzzy(sets::is_empty(e)),
        "is_finite_set" => Value::fuzzy(sets::is_finite_set(e)),
        "is_iterable" => Value::fuzzy(sets::is_iterable(e)),
        _ => panic!("no property {name}"),
    }
}

fn bin(name: &str, a: &Expr, b: &Expr) -> Expr {
    let two = || vec![a.clone(), b.clone()];
    match name {
        "add" => ops::add(a, b),
        "sub" => ops::sub(a, b),
        "mul" => ops::mul(a, b),
        "div" => ops::div(a, b),
        "pow" => ops::pow(a, b),
        "mod" => ops::rem(a, b),
        "and" => ops::bitand(a, b),
        "or" => ops::bitor(a, b),
        "xor" => ops::bitxor(a, b),
        "lt" => ops::lt(a, b),
        "le" => ops::le(a, b),
        "gt" => ops::gt(a, b),
        "ge" => ops::ge(a, b),
        "Eq" => relational::equality(a, b),
        "Ne" => relational::unequality(a, b),
        "Add" => rsympy_core::add::add(two()),
        "Mul" => rsympy_core::mul::mul(two()),
        "Pow" => rsympy_core::power::pow(a, b),
        _ => panic!("no operator {name}"),
    }
}

/// `cls(*args)`.
fn new(name: &str, args: Vec<Expr>) -> Expr {
    let cls = testing::class_by_name(name).unwrap_or_else(|| panic!("no class {name}"));
    if matches!(cls, C::Sin | C::Cos | C::Atan | C::Atanh) {
        return functions::call(cls, args);
    }
    construct::rebuild(&construct::raw(cls, vec![Expr::integer(0); 2]), args)
}

fn new_unevaluated(name: &str, mut args: Vec<Expr>) -> Expr {
    match name {
        "Union" => sets::union_with(args, false),
        "Intersection" => sets::intersection_with(args, false),
        _ => {
            let b = args.pop().expect("two args");
            let a = args.pop().expect("two args");
            if name == "Complement" {
                sets::complement_with(&a, &b, false)
            } else {
                sets::symmetric_difference_with(&a, &b, false)
            }
        }
    }
}

fn contains_py(container: &Expr, x: &Expr) -> bool {
    match container.cls() {
        C::Tuple => containers::tuple_contains(container, x),
        C::Dict => containers::dict_get(container, x).is_some(),
        C::AccumulationBounds => ab::contains(container, x),
        _ => sets::is_in(x, container),
    }
}

fn fact(name: &str, e: &Expr) -> Option<bool> {
    match name {
        "real" => e.is_real(),
        "extended_real" => e.is_extended_real(),
        "finite" => e.is_finite(),
        "zero" => e.is_zero(),
        "positive" => e.is_positive(),
        "extended_nonnegative" => e.is_extended_nonnegative(),
        "commutative" => e.is_commutative(),
        "number" => Some(e.is_number()),
        "comparable" => Some(e.is_comparable()),
        _ => panic!("no fact {name}"),
    }
}

fn dispatch(v: &Vector) -> Value {
    let e = |i: usize| ex(v, i);
    match v.op.as_str() {
        "new" => text(&new(v.str(0), rest(v, 1))),
        "new_unevaluated" => text(&new_unevaluated(v.str(0), rest(v, 1))),
        "union" => text(&sets::union(rest(v, 0))),
        "intersection" => text(&sets::intersection(rest(v, 0))),
        "complement" => text(&sets::complement(&e(0), &e(1))),
        "symmetric_difference" => text(&sets::symmetric_difference(&e(0), &e(1))),
        "contains" => text(&sets::contains(&e(0), &e(1))),
        "Contains" => text(&sets::contains_new(&e(0), &e(1), None)),
        "in" => Value::Bool(contains_py(&e(1), &e(0))),
        "is_subset" => Value::fuzzy(sets::is_subset(&e(0), &e(1))),
        "is_superset" => Value::fuzzy(sets::is_superset(&e(0), &e(1))),
        "is_proper_subset" => Value::fuzzy(sets::is_proper_subset(&e(0), &e(1))),
        "is_proper_superset" => Value::fuzzy(sets::is_proper_superset(&e(0), &e(1))),
        "is_disjoint" => Value::Bool(sets::is_disjoint(&e(0), &e(1))),
        "prop" => prop(v.str(0), &e(1)),
        "measure" => text(&sets::measure(&e(0))),
        "bool" => Value::Bool(e(0).truthy()),
        "powerset" => text(&sets::powerset(&e(0))),
        "free_symbols" => by_key(e(0).free_symbols()),
        "as_relational" => text(&sets::as_relational(&e(0), &rest(v, 1))),
        "subs" => text(&e(0).subs(&e(1), &e(2))),
        "evalf" => text(&evalf::evalf(&e(0), int(v, 1).expect("dps"))),
        "as_dummy" => text(&binding::as_dummy(&e(0))),
        "doit" => match e(0).cls() {
            C::ImageSet => text(&arith::doit(&e(0))),
            _ => rsympy_core::error::not_ported("Basic.doit"),
        },
        "flatten" => text(&sets::product_flatten(&e(0))),
        "iter" => {
            let n = int(v, 1).expect("a count") as usize;
            let e = e(0);
            if e.is_cls(C::Tuple) {
                return texts(&e.args()[..n.min(e.args().len())]);
            }
            texts(&iter::iter(&e).take(n).collect::<Vec<Expr>>())
        }
        "imageset" => text(&arith::imageset(&e(0), rest(v, 1))),
        "set_add" => text(&arith::set_add(&e(0), &e(1))),
        "set_sub" => text(&arith::set_sub(&e(0), &e(1))),
        "set_mul" => text(&arith::set_mul(&e(0), &e(1))),
        "set_div" => text(&arith::set_div(&e(0), &e(1))),
        "set_pow" => text(&arith::set_pow(&e(0), &e(1))),
        "bin" => {
            let (a, b) = (e(1), e(2));
            let op = match v.str(0) {
                "lt" => CmpOp::Lt,
                "le" => CmpOp::Le,
                "gt" => CmpOp::Gt,
                "ge" => CmpOp::Ge,
                name => return text(&bin(name, &a, &b)),
            };
            // FiniteSet's own comparisons, as they are or reflected, give a
            // Python bool or None
            if a.is_cls(C::FiniteSet) && b.is_a(Tag::Set) {
                Value::fuzzy(sets::finite_set_compare(&a, &b, op))
            } else if b.is_cls(C::FiniteSet) && a.is_a(Tag::Set) {
                Value::fuzzy(sets::finite_set_compare(&b, &a, op.reflected()))
            } else {
                text(&bin(v.str(0), &a, &b))
            }
        }
        "py_eq" => Value::Bool(e(0) == e(1)),
        "str" => Value::Str(e(0).to_string()),
        "latex" => Value::Str(rsympy_core::printing::latex::latex(&e(0))),
        "srepr" => Value::Str(rsympy_core::printing::repr::srepr(&e(0))),
        "size" => text(&range::size(&e(0))),
        "len" => Value::Int(match e(0).cls() {
            C::Range => range::len(&e(0)),
            C::Dict => (containers::dict_items(&e(0)).len() as i64).into(),
            _ => (e(0).args().len() as i64).into(),
        }),
        "reversed" => text(&range::reversed(&e(0))),
        "item" => {
            let i = int(v, 1).expect("an index");
            match e(0).cls() {
                C::Range => text(&range::item(&e(0), &i.into())),
                _ => text(&containers::tuple_item(&e(0), i)),
            }
        }
        "slice" => {
            let (i, j, k) = (int(v, 1), int(v, 2), int(v, 3));
            match e(0).cls() {
                C::Range => text(&range::slice(&e(0), i, j, k)),
                _ => text(&containers::tuple_slice(&e(0), i, j, k)),
            }
        }
        "neg" => text(&ops::neg(&e(0))),
        "abs" => text(&ops::abs(&e(0))),
        "delta" => text(&ab::delta(&e(0))),
        "mid" => text(&ab::mid(&e(0))),
        "bounds_intersection" => maybe(ab::intersection(&e(0), &e(1))),
        "bounds_union" => maybe(ab::union(&e(0), &e(1))),
        "is_ge" => Value::fuzzy(relational::is_ge(&e(0), &e(1))),
        "is_le" => Value::fuzzy(relational::is_le(&e(0), &e(1))),
        "exp" => text(&functions::exp(&e(0))),
        "log" => text(&functions::log(&e(0))),
        "fact" => Value::fuzzy(fact(v.str(0), &e(1))),
        "as_set" => text(&as_set::as_set(&e(0))),
        "tuple_count" => Value::Int((containers::tuple_count(&e(0), &e(1)) as i64).into()),
        "index" => {
            Value::Int((containers::tuple_index(&e(0), &e(1), int(v, 2), int(v, 3)) as i64).into())
        }
        "keys" => by_key(containers::dict_keys(&e(0))),
        "values" => by_key(containers::dict_values(&e(0))),
        "items" => {
            let mut items: Vec<[String; 2]> = containers::dict_items(&e(0))
                .iter()
                .map(|(k, x)| [testing::encode(k), testing::encode(x)])
                .collect();
            items.sort();
            let pair = |p: [String; 2]| Value::List(p.map(Value::Str).to_vec());
            Value::List(items.into_iter().map(pair).collect())
        }
        "get" => maybe(containers::dict_get(&e(0), &e(1))),
        "getitem" => text(&containers::dict_item(&e(0), &e(1))),
        _ => v.unknown_op(),
    }
}

/// Replays the vectors, of which `unported` reach code that is not ported.
pub fn replay(unported: usize) {
    run_partial("sets", unported, dispatch);
}

#[test]
fn sets_match_sympy() {
    // (`rsympy-solvers` replays them with its solvers in a test of its own)
    if env!("CARGO_PKG_NAME") == "rsympy-core" {
        replay(352);
    }
}
