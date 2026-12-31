//! The smaller structures of `sympy.combinatorics`: partitions, Prufer
//! codes, subsets, Gray codes, Schur numbers, polyhedra, and the interface
//! of `tensor_can`.

use rsympy_num::InOrder;
use std::collections::BTreeMap;

use rsympy_num::Int;

use crate::combinatorics::group::{Group, P};
use crate::combinatorics::perm as pm;
use crate::combinatorics::pyset::PySet;
use crate::combinatorics::tensor_can as tc;
use crate::compare::{self, SortKey};
use crate::ctx::with_py_random;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::ops;
use crate::tensor::array::{Class, NDimArray};

use super::super::dispatch;
use super::super::eval::{Args, index, py_eq, sympify_expr, sympify_strict, type_error};
use super::super::routes::{as_int, expr, flag, given};
use super::groups::{self, ps, ps_obj};
use super::perm::{af, array_form, point, point_obj, points, usizes};
use super::random::Random;
use super::*;

pub(super) const INTEGER_PARTITION: &str = "sympy.combinatorics.partitions.IntegerPartition";
pub(super) const PARTITION: &str = "sympy.combinatorics.partitions.Partition";
pub(super) const PRUFER: &str = "sympy.combinatorics.prufer.Prufer";
pub(super) const SCHUR: &str = "sympy.combinatorics.schur_number.SchurNumber";
pub(super) const SUBSET: &str = "sympy.combinatorics.subsets.Subset";
pub(super) const GRAY: &str = "sympy.combinatorics.graycode.GrayCode";
pub(super) const POLYHEDRON: &str = "sympy.combinatorics.polyhedron.Polyhedron";

/// The classes that this module answers for.
pub(super) fn ours(i: &Instance) -> bool {
    let path = i.path();
    [
        INTEGER_PARTITION,
        PARTITION,
        PRUFER,
        SCHUR,
        SUBSET,
        GRAY,
        POLYHEDRON,
    ]
    .contains(&path)
}

fn integer(i: impl Into<Int>) -> Obj {
    expr(Expr::integer(i.into()))
}

fn plain(path: &str, args: Vec<Obj>) -> Obj {
    Obj::Inst(Instance::plain(path, args))
}

fn tuple_of(v: &[Obj]) -> Expr {
    let class = dispatch::object("sympy.core.containers.Tuple", true);
    match dispatch::call(&class, v.to_vec(), vec![]) {
        Obj::Expr(e) => e,
        _ => not_ported("a Tuple of these"),
    }
}

fn finite_set(v: Vec<Expr>) -> Expr {
    crate::sets::finite_set(v)
}

fn lt(a: &Obj, b: &Obj) -> bool {
    dispatch::binary("<", a, b).truthy()
}

fn sorted(mut v: Vec<Obj>) -> Vec<Obj> {
    compare::py_sort_by(&mut v, lt);
    v
}

/// `a op b`.
fn arith(op: &str, a: &Obj, b: &Obj) -> Obj {
    dispatch::binary(op, a, b)
}

// ---------------------------------------------------------------------------
// sort keys as Python objects

fn key_obj(k: &SortKey) -> Obj {
    match k {
        SortKey::Int(i) => int(*i),
        SortKey::Str(s) => Obj::str(s),
        SortKey::Num(e) => Obj::Expr(e.clone()),
        SortKey::Tuple(v) => Obj::tuple(v.iter().map(key_obj).collect()),
        SortKey::Bool(b) => Obj::Bool(*b),
        SortKey::Float(x) => Obj::Float(*x),
    }
}

/// `default_sort_key(item, order)`.
pub(super) fn default_sort_key(o: &Obj, order: Option<&str>) -> Obj {
    let one = Obj::Expr(s::one());
    let one_key = key_obj(&compare::sort_key(&s::one(), None));
    let (class, name, args) = match o {
        Obj::Expr(e) => return key_obj(&compare::default_sort_key(e, order)),
        // (a mutable matrix is no Basic: a sequence of its entries)
        Obj::Matrix(m) => {
            let flat = m.borrow().flat();
            let keys: Vec<Obj> = (flat.iter())
                .map(|e| key_obj(&compare::default_sort_key(e, order)))
                .collect();
            let args = vec![int(keys.len() as i64), Obj::tuple(keys)];
            (10, type_name(o), args)
        }
        Obj::Inst(i) if i.is(PARTITION) => return partition_sort_key(i, order),
        Obj::Inst(i) if is_basic(i.path()) => {
            not_ported(format!("the sort key of a {}", i.class_name()))
        }
        Obj::List(_) | Obj::Tuple(_) | Obj::PyRange(..) | Obj::Set(_) | Obj::Dict(_) => {
            let v = match o {
                Obj::Dict(d) => (d.borrow().iter())
                    .map(|(k, v)| Obj::tuple(vec![k.clone(), v.clone()]))
                    .collect(),
                o => items(o),
            };
            let mut keys: Vec<Obj> = v.iter().map(|x| default_sort_key(x, order)).collect();
            if matches!(o, Obj::Set(_) | Obj::Dict(_)) {
                keys = sorted(keys);
            }
            let args = vec![int(keys.len() as i64), Obj::tuple(keys)];
            (10, type_name(o), args)
        }
        Obj::Str(t) => {
            let args = vec![int(1), Obj::tuple(vec![Obj::str(t)])];
            (0, "str".to_string(), args)
        }
        // (str() of a function shows its address: only the same function
        // compares equal, and ordering two is not ported)
        Obj::Lambda(_) => {
            let text = Obj::Method(Rc::new((o.clone(), "__str__".to_string())));
            let args = vec![int(1), Obj::tuple(vec![text])];
            (0, "function".to_string(), args)
        }
        Obj::Run(_) | Obj::Method(_) => not_ported(format!("the sort key of a {}", type_name(o))),
        // what sympify does not take: its str()
        Obj::Inst(i) if matches!(i.class(), Obj::Run(_)) => {
            match crate::parsing::pyrun::classes::converted(o) {
                Some(v) => return default_sort_key(&Obj::Expr(sympify_strict(&v)), None),
                None => {
                    let text = super::super::eval::call(
                        &super::super::dispatch::object("builtins.str", true),
                        vec![o.clone()],
                        vec![],
                    );
                    (0, type_name(o), vec![int(1), Obj::tuple(vec![text])])
                }
            }
        }
        Obj::None => {
            let args = vec![int(1), Obj::tuple(vec![Obj::str("None")])];
            (0, "NoneType".to_string(), args)
        }
        // (a function's class, of which `str` is the name)
        Obj::UndefFunction(f) => {
            let args = vec![int(1), Obj::tuple(vec![Obj::str(&f.name)])];
            (0, "UndefinedFunction".to_string(), args)
        }
        Obj::Entry(e) if e.kind == NsKind::Type => {
            if crate::parsing::eval::application_class(o).is_none() {
                not_ported("the sort key of a class");
            }
            let name = e.target.rsplit('.').next().expect("a name");
            let args = vec![int(1), Obj::tuple(vec![Obj::str(name)])];
            (0, "FunctionClass".to_string(), args)
        }
        o => return default_sort_key(&Obj::Expr(sympify_strict(o)), None),
    };
    Obj::tuple(vec![
        Obj::tuple(vec![int(class), int(0), Obj::str(&name)]),
        Obj::tuple(args),
        one_key,
        one,
    ])
}

/// `least_rotation(x, key)`, with the keys of the items.
fn least_rotation(x: &[(Obj, Obj)]) -> usize {
    let at = |i: usize| &x[i % x.len()];
    let n = 2 * x.len();
    let mut f = vec![-1i64; n];
    let mut k = 0usize;
    for j in 1..n {
        let sj = at(j);
        let mut i = f[j - k - 1];
        while i != -1 && !py_eq(&sj.0, &at(k + i as usize + 1).0) {
            if lt(&sj.1, &at(k + i as usize + 1).1) {
                k = j - i as usize - 1;
            }
            i = f[i as usize];
        }
        if i == -1 && !py_eq(&sj.0, &at(k).0) {
            if lt(&sj.1, &at(k).1) {
                k = j;
            }
            f[j - k] = -1;
        } else {
            f[j - k] = i + 1;
        }
    }
    k
}

/// `minlex(seq, directed=False, key=default_sort_key)`, or without a key.
fn minlex(seq: &[Obj], by_key: bool) -> Vec<Obj> {
    let key = |o: &Obj| {
        if by_key {
            default_sort_key(o, None)
        } else {
            o.clone()
        }
    };
    let turned = |v: Vec<Obj>| {
        if v.is_empty() {
            return v;
        }
        let keyed: Vec<(Obj, Obj)> = v.into_iter().map(|o| (o.clone(), key(&o))).collect();
        let k = least_rotation(&keyed) % keyed.len();
        let mut v: Vec<Obj> = keyed.into_iter().map(|p| p.0).collect();
        v.rotate_left(k);
        v
    };
    let best = turned(seq.to_vec());
    let other = turned(seq.iter().rev().cloned().collect());
    if lt(
        &key(&Obj::list(other.clone())),
        &key(&Obj::list(best.clone())),
    ) {
        other
    } else {
        best
    }
}

// ---------------------------------------------------------------------------
// IntegerPartition

/// `IntegerPartition(partition)`, for a sum that is known or not.
fn new_integer_partition(parts: Vec<Int>, sum: Option<Int>) -> Obj {
    let total = parts.iter().fold(Int::ZERO, |a, b| &a + b);
    if sum.is_some_and(|s| s != total) {
        value_error("Partition did not add to the integer");
    }
    if parts.iter().any(|i| !i.is_positive()) {
        value_error("All integer summands must be greater than one");
    }
    let parts: Vec<Obj> = parts.into_iter().map(integer).collect();
    plain(
        INTEGER_PARTITION,
        vec![integer(total), Obj::Expr(tuple_of(&parts))],
    )
}

/// The summands from a list, or a dict of how often each occurs.
fn summands(o: &Obj) -> Vec<Int> {
    let pairs = match o {
        Obj::Dict(d) => Some(d.borrow().clone()),
        Obj::Expr(e) if e.is_cls(C::Dict) => Some(
            (e.args().iter())
                .map(|p| {
                    (
                        Obj::Expr(p.args()[0].clone()),
                        Obj::Expr(p.args()[1].clone()),
                    )
                })
                .collect(),
        ),
        _ => None,
    };
    let mut out = Vec::new();
    match pairs {
        Some(pairs) => {
            for (k, v) in pairs {
                if v.truthy() {
                    let (k, v) = (as_int(&k), as_int(&v));
                    let v = if v.is_negative() {
                        0
                    } else {
                        v.as_usize().unwrap_or(usize::MAX)
                    };
                    if v > 10_000_000 {
                        not_ported("a partition of this length");
                    }
                    out.extend(rsympy_num::limit::repeated(k, v));
                }
            }
        }
        None => out.extend(items(o).iter().map(as_int)),
    }
    out.in_order_by(|a, b| b.cmp(a));
    out
}

fn parts(i: &Instance) -> Vec<i64> {
    match &i.args()[1] {
        Obj::Expr(e) => (e.args().iter())
            .map(|x| small(&Obj::Expr(x.clone())))
            .collect(),
        _ => not_ported("an IntegerPartition of this shape"),
    }
}

fn from_counts(d: &BTreeMap<i64, i64>, sum: i64) -> Obj {
    let parts = (d.iter().rev())
        .flat_map(|(&k, &v)| rsympy_num::limit::repeated(Int::from(k), v.max(0) as usize))
        .collect();
    new_integer_partition(parts, Some(Int::from(sum)))
}

/// `next_lex()` and `prev_lex()`.
fn integer_partition_step(p: &[i64], forward: bool) -> Obj {
    let sum: i64 = p.iter().sum();
    let mut d: BTreeMap<i64, i64> = BTreeMap::new();
    for &k in p {
        *d.entry(k).or_default() += 1;
    }
    // from the largest on, as as_dict() has them
    let keys: Vec<i64> = d.keys().rev().copied().collect();
    let Some(&a) = keys.last() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let before = || keys[keys.len() - 2];
    let count = |d: &BTreeMap<i64, i64>, k: i64| d.get(&k).copied().unwrap_or(0);
    if forward {
        if a == sum {
            d.clear();
            d.insert(1, sum);
        } else if a == 1 {
            if count(&d, 1) > 1 {
                *d.entry(2).or_default() += 1;
                *d.entry(1).or_default() -= 2;
            } else {
                let b = before();
                *d.entry(b + 1).or_default() += 1;
                let n = (count(&d, b) - 1) * b;
                d.insert(1, n);
                d.insert(b, 0);
            }
        } else if count(&d, a) > 1 {
            if keys.len() == 1 {
                d.clear();
                d.insert(a + 1, 1);
                d.insert(1, sum - a - 1);
            } else {
                *d.entry(a + 1).or_default() += 1;
                let n = count(&d, a) * a - (a + 1);
                d.insert(1, n);
                d.insert(a, 0);
            }
        } else {
            let b = before();
            *d.entry(b + 1).or_default() += 1;
            let need = count(&d, b) * b + count(&d, a) * a - (b + 1);
            d.insert(a, 0);
            d.insert(b, 0);
            d.insert(1, need);
        }
        return from_counts(&d, sum);
    }
    if keys == [1] {
        return new_integer_partition(vec![Int::from(sum)], None);
    }
    if a != 1 {
        *d.entry(a).or_default() -= 1;
        if a == 2 {
            d.insert(1, 2);
        } else {
            d.insert(a - 1, 1);
            d.insert(1, 1);
        }
    } else {
        let mut new = before();
        *d.entry(new).or_default() -= 1;
        let mut left = count(&d, 1) + new;
        d.insert(1, 0);
        while left != 0 {
            new -= 1;
            if left - new >= 0 {
                *d.entry(new).or_default() += left / new;
                left -= count(&d, new) * new;
            }
        }
    }
    from_counts(&d, sum)
}

fn conjugate(p: &[i64]) -> Obj {
    let most = p.first().copied().unwrap_or(0);
    int_list((1..=most).map(|k| p.iter().filter(|&&x| x >= k).count() as i64))
}

// ---------------------------------------------------------------------------
// Partition

fn blocks(i: &Instance) -> Vec<Vec<Expr>> {
    (i.args().iter())
        .map(|b| match b {
            Obj::Expr(e) => e.args().to_vec(),
            _ => not_ported("a Partition of this shape"),
        })
        .collect()
}

fn new_partition(args: &[Obj]) -> Obj {
    let mut sets = Vec::new();
    for a in args {
        let set = match a {
            Obj::List(l) => {
                let l = l.borrow();
                let again = |i: usize| l[..i].iter().any(|x| py_eq(x, &l[i]));
                if (0..l.len()).any(again) {
                    value_error("Partition contained duplicate elements.");
                }
                finite_set(l.iter().map(sympify_expr).collect())
            }
            Obj::Set(v) => finite_set(v.iter().map(sympify_expr).collect()),
            Obj::Inst(_) => not_ported("a Partition of other objects"),
            o => sympify_strict(o),
        };
        sets.push(set);
    }
    if !sets.iter().all(|e| e.is_cls(C::FiniteSet)) {
        // (an empty one is the EmptySet)
        value_error("Each argument to Partition should be a list, set, or a FiniteSet");
    }
    if sets.is_empty() {
        not_ported("Partition()");
    }
    let total: usize = sets.iter().map(|s| s.args().len()).sum();
    let union = crate::sets::union(sets.clone());
    if !union.is_cls(C::FiniteSet) {
        not_ported("a Partition of sets whose union is no FiniteSet");
    }
    if union.args().len() < total {
        value_error("Partition contained duplicate elements.");
    }
    let whole = finite_set(sets);
    plain(PARTITION, exprs(whole.args()))
}

/// The `FiniteSet` of a `Partition`'s parts.
pub(super) fn partition_set(i: &Instance) -> Expr {
    finite_set(i.args().iter().map(sympify_strict).collect())
}

fn exprs(v: &[Expr]) -> Vec<Obj> {
    v.iter().cloned().map(Obj::Expr).collect()
}

/// `Partition.members`.
fn members(i: &Instance) -> Vec<Obj> {
    let all: Vec<Expr> = blocks(i).concat();
    exprs(finite_set(all).args())
}

/// `Partition.partition`.
fn partition_lists(i: &Instance) -> Vec<Obj> {
    let lists = (blocks(i).into_iter())
        .map(|mut b| {
            compare::sorted_default(&mut b);
            Obj::list(exprs(&b))
        })
        .collect();
    sorted(lists)
}

fn rgs(i: &Instance) -> Vec<usize> {
    let mut all: Vec<(Expr, usize)> = Vec::new();
    for (k, part) in partition_lists(i).iter().enumerate() {
        for x in items(part) {
            if let Obj::Expr(x) = x {
                all.push((x, k));
            }
        }
    }
    let mut order: Vec<Expr> = all.iter().map(|p| p.0.clone()).collect();
    compare::sorted_default(&mut order);
    let place = |x: &Expr| all.iter().find(|p| p.0 == *x).expect("a member").1;
    order.iter().map(place).collect()
}

/// `RGS_generalized(m)`, the part that is not zero, by rows.
fn rgs_table(m: usize) -> Vec<Vec<Int>> {
    let mut d = vec![vec![Int::ZERO; m + 1]; m + 1];
    d[0] = vec![Int::ONE; m + 1];
    for i in 1..=m {
        for j in 0..=m - i {
            if j < m {
                d[i][j] = &(&Int::from(j as i64) * &d[i - 1][j]) + &d[i - 1][j + 1];
            }
        }
    }
    d
}

/// `RGS_rank(rgs)`: an int if nothing is added.
fn rgs_rank(rgs: &[i64]) -> Obj {
    let n = rgs.len();
    let d = rgs_table(n);
    let mut rank = Int::ZERO;
    for i in 1..n {
        let m = *rgs[..i].iter().max().expect("not empty") + 1;
        let row = &d[n - i - 1];
        let k = if m < 0 { m + row.len() as i64 } else { m };
        let Some(x) = row.get(k as usize) else {
            raise(ErrorKind::IndexError, "Index out of range");
        };
        rank = &rank + &(x * &Int::from(rgs[i]));
    }
    if n < 2 { Obj::Int(rank) } else { integer(rank) }
}

/// `RGS_enum(m)`.
fn rgs_enum(m: i64) -> Int {
    if m < 1 {
        return Int::ZERO;
    }
    // the first column of the table: the Bell numbers
    let m = m as usize;
    if m > 2000 {
        not_ported("Bell numbers of this size");
    }
    rgs_table(m)[m][0].clone()
}

fn rgs_unrank(rank: &Int, m: i64) -> Vec<i64> {
    if m < 1 {
        value_error("The superset size must be >= 1");
    }
    if rank.is_negative() || rgs_enum(m) <= *rank {
        value_error("Invalid arguments");
    }
    let m = m as usize;
    let d = rgs_table(m);
    let mut rank = rank.clone();
    let mut out = vec![0i64; m];
    let mut j = 1usize;
    for i in 2..=m {
        let v = &d[m - i][j];
        let cr = v * &Int::from(j as i64);
        if cr <= rank {
            out[i - 1] = j as i64;
            rank = &rank - &cr;
            j += 1;
        } else {
            let (q, r) = rank.div_mod(v).expect("not zero");
            out[i - 1] = q.as_i64().expect("small");
            rank = r;
        }
    }
    out
}

fn from_rgs(rgs: &[i64], elements: &[Obj]) -> Obj {
    if rgs.len() != elements.len() {
        value_error("mismatch in rgs and element lengths");
    }
    let Some(max) = rgs.iter().max() else {
        value_error("max() iterable argument is empty");
    };
    let n = (max + 1).max(0) as usize;
    let mut parts: Vec<Vec<Obj>> = vec![vec![]; n];
    for (&i, x) in rgs.iter().zip(elements) {
        let i = if i < 0 { i + n as i64 } else { i };
        match parts.get_mut(i as usize) {
            Some(p) => p.push(x.clone()),
            None => raise(ErrorKind::IndexError, "list index out of range"),
        }
    }
    if parts.iter().any(Vec::is_empty) {
        value_error("some blocks of the partition were empty.");
    }
    let parts: Vec<Obj> = parts.into_iter().map(Obj::list).collect();
    new_partition(&parts)
}

fn partition_rank(i: &Instance) -> Obj {
    let r: Vec<i64> = rgs(i).iter().map(|&x| x as i64).collect();
    rgs_rank(&r)
}

fn partition_sort_key(i: &Instance, order: Option<&str>) -> Obj {
    let mut m = members(i);
    if order.is_some() {
        let keys: Vec<Obj> = m.iter().map(|x| default_sort_key(x, order)).collect();
        let mut v: Vec<usize> = (0..m.len()).collect();
        compare::py_sort_by(&mut v, |&a, &b| lt(&keys[a], &keys[b]));
        m = v.into_iter().map(|k| m[k].clone()).collect();
    }
    let parts = [int(m.len() as i64), Obj::tuple(m), partition_rank(i)];
    Obj::tuple(parts.iter().map(|x| default_sort_key(x, None)).collect())
}

fn partition_add(i: &Instance, n: &Int) -> Obj {
    let m = members(i);
    let rank = &as_int(&partition_rank(i)) + n;
    let all = rgs_enum(m.len() as i64);
    let rank = rank.py_mod(&all).expect("not zero");
    from_rgs(&rgs_unrank(&rank, m.len() as i64), &m)
}

// ---------------------------------------------------------------------------
// Prufer

/// A node, and whether it is an `Integer`, not an int.
type Node = (i64, bool);

fn node(o: &Obj) -> Node {
    (small(o), matches!(o, Obj::Expr(_)))
}

fn node_obj(n: &Node) -> Obj {
    if n.1 { integer(n.0) } else { int(n.0) }
}

fn tree_obj(t: &[[Node; 2]]) -> Obj {
    Obj::list(
        t.iter()
            .map(|e| Obj::list(e.iter().map(node_obj).collect()))
            .collect(),
    )
}

fn edge(o: &Obj) -> [Node; 2] {
    match &items(o)[..] {
        [a, b] => [node(a), node(b)],
        _ => not_ported("an edge that has not two nodes"),
    }
}

/// The array that a `Prufer` holds: its items and shape.
fn array(o: &Obj) -> (Vec<Obj>, Vec<usize>) {
    match NDimArray::of(o) {
        Some(a) => (a.flat(), usizes(&Obj::tuple(a.shape().to_vec()))),
        None => (vec![], vec![0]),
    }
}

fn missing_nodes(mut missing: Vec<i64>) -> ! {
    missing.sort_unstable();
    value_error(match &missing[..] {
        [n] => format!("Node {n} is missing."),
        v => format!("Nodes {v:?} are missing."),
    })
}

fn is_list(o: &Obj) -> bool {
    matches!(o, Obj::List(_) | Obj::Tuple(_)) || matches!(o, Obj::Expr(e) if e.is_cls(C::Tuple))
}

fn new_prufer(args: &[Obj]) -> Obj {
    let Some(first) = args.first() else {
        raise(ErrorKind::IndexError, "tuple index out of range");
    };
    let first = &match first {
        o if NDimArray::of(o).is_some() => match array(first) {
            (flat, shape) if shape.len() == 2 && shape[1] > 0 => Obj::tuple(
                (flat.chunks(shape[1]))
                    .map(|c| Obj::tuple(c.to_vec()))
                    .collect(),
            ),
            (flat, shape) if shape.len() == 1 => Obj::tuple(flat),
            _ => not_ported("Prufer of an array of this shape"),
        },
        o if is_list(o) => o.clone(),
        // [list(e) for e in edges], in the order of Python's set
        Obj::Set(v) => {
            let pair = |o: &Obj| match (o, &items(o)[..]) {
                (Obj::Tuple(_), [Obj::Int(a), Obj::Int(b)]) => {
                    Some(vec![a.as_u64()? as usize, b.as_u64()? as usize])
                }
                _ => None,
            };
            let pairs: Option<PySet<Vec<usize>>> = v
                .iter()
                .map(pair)
                .collect::<Option<Vec<_>>>()
                .map(|v| v.into_iter().collect());
            let pairs = pairs.unwrap_or_else(|| not_ported("Prufer of a set of other items"));
            let row = |e: &Vec<usize>| {
                Obj::list(e.iter().map(|&n| Obj::Int(Int::from(n as i64))).collect())
            };
            Obj::list(pairs.iter().map(row).collect())
        }
        o => not_ported(format!("Prufer of a {}", type_name(o))),
    };
    let v = items(first);
    let rows = v.iter().filter(|x| is_list(x)).count();
    let mut out = Vec::new();
    if v.is_empty() {
        out.push(Obj::Expr(tuple_of(&[])));
    } else if rows == 0 {
        let flat: Vec<Obj> = v.iter().map(|x| Obj::Expr(sympify_strict(x))).collect();
        out.push(ndarray(flat, vec![v.len()]));
    } else {
        let lists: Vec<Vec<Obj>> = (v.iter())
            .map(|x| if is_list(x) { items(x) } else { vec![] })
            .collect();
        let width = lists[0].len();
        if rows < v.len() || lists.iter().any(|l| l.len() != width) {
            value_error("could not determine shape of array");
        }
        if width == 0 {
            value_error("Prufer expects at least one edge in the tree.");
        }
        let flat: Vec<Expr> = lists.iter().flatten().map(sympify_strict).collect();
        let mut nodes: Vec<i64> = (flat.iter())
            .map(|x| small(&Obj::Expr(x.clone())))
            .collect();
        nodes.sort_unstable();
        nodes.dedup();
        let n = nodes[nodes.len() - 1] + 1;
        if n != nodes.len() as i64 {
            missing_nodes((0..n).filter(|x| !nodes.contains(x)).collect());
        }
        out.push(ndarray(exprs(&flat), vec![v.len(), width]));
    }
    out.extend(args[1..].iter().map(|x| Obj::Expr(sympify_strict(x))));
    plain(PRUFER, out)
}

fn ndarray(flat: Vec<Obj>, shape: Vec<usize>) -> Obj {
    let shape = Obj::tuple(shape.iter().map(|&n| point_obj(n)).collect());
    NDimArray::new(Class::DENSE, Some(&Obj::tuple(flat)), Some(&shape)).into_obj()
}

/// The code, or the tree, that the object was made from.
fn prufer_data(i: &Instance) -> Result<Vec<Node>, Vec<[Node; 2]>> {
    let (flat, shape) = array(&i.args()[0]);
    let nodes: Vec<Node> = flat.iter().map(node).collect();
    match shape[..] {
        [_] => Ok(nodes),
        [_, 2] => Err(nodes.chunks(2).map(|c| [c[0], c[1]]).collect()),
        _ => not_ported("a Prufer of longer edges"),
    }
}

fn prufer_nodes(i: &Instance) -> Node {
    match prufer_data(i) {
        Ok(code) => (code.len() as i64 + 2, false),
        Err(tree) => {
            let max = tree.iter().flatten().map(|n| n.0).max();
            (max.unwrap_or(0) + 1, true)
        }
    }
}

/// `Prufer.to_prufer(tree, n)`.
fn to_prufer(tree: &[[Node; 2]], n: i64) -> Vec<Node> {
    let mut tree = tree.to_vec();
    let mut d: BTreeMap<i64, i64> = BTreeMap::new();
    for e in &tree {
        *d.entry(e[0].0).or_default() += 1;
        *d.entry(e[1].0).or_default() += 1;
    }
    let mut out = Vec::new();
    for _ in 0..n - 2 {
        let x = (0..n).find(|x| d.get(x) == Some(&1)).unwrap_or(n - 1);
        let k = (tree.iter()).position(|e| e[0].0 == x || e[1].0 == x);
        let Some(k) = k else {
            not_ported("to_prufer of what is no tree");
        };
        let e = tree.remove(k);
        let y = if e[0].0 == x { e[1] } else { e[0] };
        out.push(y);
        for j in [x, y.0] {
            *d.entry(j).or_default() -= 1;
        }
    }
    out
}

/// `Prufer.to_tree(prufer)`.
fn to_tree(code: &[Node]) -> Vec<[Node; 2]> {
    let n = code.len() as i64 + 2;
    let mut d: BTreeMap<i64, i64> = (0..n).map(|i| (i, 1)).collect();
    for p in code {
        *d.entry(p.0).or_insert(1) += 1;
    }
    let mut tree = Vec::new();
    for &i in code {
        let j = (0..n).find(|j| d[j] == 1).unwrap_or(n - 1);
        *d.entry(i.0).or_insert(1) -= 1;
        *d.entry(j).or_insert(1) -= 1;
        let j = (j, false);
        tree.push(if j.0 < i.0 { [j, i] } else { [i, j] });
    }
    let last: Vec<Node> = ((0..n).filter(|i| d[i] == 1)).map(|i| (i, false)).collect();
    match last[..] {
        [a, b] => tree.push([a, b]),
        [] => tree.push([(0, false), (1, false)]),
        _ => not_ported("to_tree of what is no code"),
    }
    tree
}

fn prufer_code(i: &Instance) -> Vec<Node> {
    prufer_data(i).unwrap_or_else(|tree| to_prufer(&tree, prufer_nodes(i).0))
}

/// `Prufer.rank`: an int if there is nothing to add.
fn prufer_rank(i: &Instance) -> Obj {
    let n = prufer_nodes(i);
    let mut r = int(0);
    let mut p = int(1);
    for x in prufer_code(i).iter().rev() {
        r = arith("+", &r, &arith("*", &p, &node_obj(x)));
        p = arith("*", &p, &node_obj(&n));
    }
    r
}

fn prufer_unrank(rank: &Int, n: &Int) -> Obj {
    let mut rank = rank.clone();
    let mut l = Vec::new();
    for _ in 0..small(&Obj::Int(n.clone())) - 2 {
        let (q, r) = rank.div_mod(n).expect("not zero");
        rank = q;
        l.push(Obj::Int(r));
    }
    l.reverse();
    new_prufer(&[Obj::list(l)])
}

fn prufer_step(i: &Instance, delta: &Int) -> Obj {
    let rank = &as_int(&prufer_rank(i)) + delta;
    prufer_unrank(&rank, &Int::from(prufer_nodes(i).0))
}

/// `Prufer.edges(*runs)`.
fn edges(runs: &[Obj]) -> Obj {
    let mut e: Vec<[Node; 2]> = Vec::new();
    for r in runs {
        let r: Vec<Node> = items(r).iter().map(node).collect();
        for w in r.windows(2) {
            let (a, b) = if w[1].0 < w[0].0 {
                (w[1], w[0])
            } else {
                (w[0], w[1])
            };
            if !e.iter().any(|x| x[0].0 == a.0 && x[1].0 == b.0) {
                e.push([a, b]);
            }
        }
    }
    let nodes = || e.iter().flatten().copied();
    let (Some(min), Some(max)) = (nodes().min(), nodes().max()) else {
        if runs.is_empty() {
            raise(ErrorKind::IndexError, "tuple index out of range");
        }
        type_error("unsupported operand type(s) for +: 'NoneType' and 'int'");
    };
    if nodes().any(|n| n.1) {
        not_ported("Prufer.edges of Integers");
    }
    let missing: Vec<i64> = (min.0..=max.0)
        .filter(|x| nodes().all(|n| n.0 != *x))
        .map(|x| x + min.0)
        .collect();
    if !missing.is_empty() {
        missing_nodes(missing);
    }
    e.sort_unstable();
    for n in e.iter_mut().flatten() {
        n.0 -= min.0;
    }
    Obj::tuple(vec![tree_obj(&e), int(max.0 - min.0 + 1)])
}

// ---------------------------------------------------------------------------
// GrayCode

fn text(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        o => (items(o).iter())
            .map(|x| match x {
                Obj::Str(s) => s.to_string(),
                o => not_ported(format!("a {} as a bit", type_name(o))),
            })
            .collect(),
    }
}

/// `len(start)`.
fn text_len(o: &Obj) -> usize {
    match o {
        Obj::Int(_) => type_error("object of type 'int' has no len()"),
        Obj::Str(s) => s.chars().count(),
        o => items(o).len(),
    }
}

/// `bin(n)[2:].rjust(width, '0')`.
fn bits(n: &Int, width: usize) -> String {
    if n.is_negative() {
        not_ported("the bits of a negative number");
    }
    let two = Int::from(2);
    let mut n = n.clone();
    let mut out = Vec::new();
    while !n.is_zero() {
        out.push(if n.is_even() { '0' } else { '1' });
        n = n.floor_div(&two).expect("two");
    }
    if out.is_empty() {
        out.push('0');
    }
    while out.len() < width {
        out.push('0');
    }
    out.iter().rev().collect()
}

/// `int(bits, 2)`.
fn from_bits(t: &str) -> Int {
    if t.is_empty() || t.chars().any(|c| c != '0' && c != '1') {
        value_error("invalid literal for int() with base 2");
    }
    let mut n = Int::ZERO;
    for c in t.chars() {
        n = &(&n * &Int::from(2)) + &Int::from((c == '1') as i64);
    }
    n
}

fn gray_to_bin(t: &str) -> String {
    let c: Vec<char> = t.chars().collect();
    let Some(&first) = c.first() else {
        raise(ErrorKind::IndexError, "string index out of range");
    };
    let mut b = vec![first];
    for i in 1..c.len() {
        b.push(if b[i - 1] != c[i] { '1' } else { '0' });
    }
    b.into_iter().collect()
}

fn bin_to_gray(t: &str) -> String {
    let c: Vec<char> = t.chars().collect();
    let Some(&first) = c.first() else {
        raise(ErrorKind::IndexError, "string index out of range");
    };
    let digit = |c: char| match c.to_digit(10) {
        Some(d) => d,
        None => value_error("invalid literal for int() with base 10"),
    };
    let mut b = first.to_string();
    for w in c.windows(2) {
        b.push_str(&(digit(w[1]) ^ digit(w[0])).to_string());
    }
    b
}

/// `GrayCode.unrank(n, rank)`.
fn gray_unrank(n: usize, rank: &Int) -> String {
    // the last place looks at k % 2 alone, the others at k as it is
    let mut k = rank.clone();
    let mut out = String::new();
    for n in (2..=n).rev() {
        let m = Int::from(2).pow(n as u64 - 1);
        if k < m {
            out.push('0');
        } else {
            out.push('1');
            k = &(&m - &k.py_mod(&m).expect("not zero")) - &Int::ONE;
        }
    }
    out.push(if k.is_even() { '0' } else { '1' });
    out
}

fn gray_n(i: &Instance) -> usize {
    point(&i.args()[0])
}

fn new_gray(n: &Obj, start: Option<Obj>, rank: Option<Obj>) -> Obj {
    let n =
        index(n).unwrap_or_else(|| value_error("Gray code dimension must be a positive integer"));
    if !n.is_positive() {
        value_error(format!(
            "Gray code dimension must be a positive integer, not {n}"
        ));
    }
    let size = point(&Obj::Int(n.clone()));
    let base = Obj::tuple(vec![integer(n)]);
    let mut attributes = Vec::new();
    if let Some(start) = start {
        if text_len(&start) > size {
            value_error("Gray code start is too long");
        }
        attributes.push(("_current", start));
    } else if let Some(rank) = rank {
        let r = as_int(&rank);
        let r = r.py_mod(&Int::from(2).pow(size as u64)).expect("not zero");
        attributes.push(("_rank", integer(r.clone())));
        attributes.push(("_current", Obj::str(&gray_unrank(size, &r))));
    }
    Obj::Inst(Instance::new(GRAY, base, attributes))
}

fn gray_current(i: &Instance) -> String {
    let n = gray_n(i);
    match i.find("_current") {
        Some(Obj::Int(k)) => bits(&k, n),
        Some(Obj::Expr(e)) => bits(&as_int(&Obj::Expr(e)), n),
        Some(o) if o.truthy() => format!("{:0>n$}", text(&o)),
        _ => "0".repeat(n),
    }
}

fn gray_rank(i: &Instance) -> Obj {
    match i.find("_rank") {
        Some(r) if !is_none(&r) => r,
        _ => {
            let r = Obj::Int(from_bits(&gray_to_bin(&gray_current(i))));
            i.set("_rank", r.clone());
            r
        }
    }
}

/// `gray.generate_gray(start, rank)`: a generator, which `skip` changes while
/// it runs.
fn generate_gray(i: &Rc<Instance>, start: Option<Obj>, rank: Option<Obj>) -> Obj {
    let gray = i.clone();
    let begin = move |i: &Instance| {
        let n = gray_n(i);
        match (&start, &rank) {
            (Some(s), _) if !is_none(s) => i.set("_current", s.clone()),
            (None, Some(r)) => i.set("_current", Obj::str(&gray_unrank(n, &as_int(r)))),
            _ => {}
        }
        let current = gray_current(i);
        if current.len() > n {
            value_error("Gray code start is too long");
        }
        i.set("_current", Obj::Int(from_bits(&current)));
        from_bits(&gray_to_bin(&current))
    };
    // the number that comes next, once it runs; whether it was given
    let mut next: Option<(Int, bool)> = None;
    let mut done = false;
    Obj::Iter(Rc::new(crate::parsing::PyIter::new(std::iter::from_fn(
        move || {
            while !done {
                let (k, given) = match next.take() {
                    Some(at) => at,
                    None => (begin(&gray), false),
                };
                if !given {
                    if k >= Int::from(2).pow(gray_n(&gray) as u64) {
                        gray.set("_current", int(0));
                        done = true;
                        break;
                    }
                    if !gray.find("_skip").is_some_and(|s| s.truthy()) {
                        next = Some((k, true));
                        return Some(Obj::str(&gray_current(&gray)));
                    }
                    gray.set("_skip", Obj::Bool(false));
                }
                let after = &k + &Int::ONE;
                // (i ^ (i + 1)) ^ ((i ^ (i + 1)) >> 1) is the last bit of i + 1
                let two = Int::from(2);
                let mut bit = Int::ONE;
                while after.py_mod(&(&bit * &two)).expect("not zero").is_zero() {
                    bit = &bit * &two;
                }
                let Some(Obj::Int(now)) = gray.find("_current") else {
                    not_ported("a GrayCode whose code changed while it was iterated");
                };
                let is_set = now.py_mod(&(&bit * &two)).expect("not zero") >= bit;
                let now = if is_set { &now - &bit } else { &now + &bit };
                gray.set("_current", Obj::Int(now));
                next = Some((after, false));
            }
            None
        },
    ))))
}

fn subset_of_bits(superset: &Obj, bits: &[Obj]) -> Vec<Obj> {
    let all = items(superset);
    if all.len() != bits.len() {
        value_error("The sizes of the lists are not equal");
    }
    let on = |b: &Obj| matches!(b, Obj::Str(s) if &**s == "1");
    (all.into_iter().zip(bits))
        .filter(|(_, b)| on(b))
        .map(|p| p.0)
        .collect()
}

fn chars(t: &str) -> Vec<Obj> {
    t.chars().map(|c| Obj::str(&c.to_string())).collect()
}

// ---------------------------------------------------------------------------
// Subset

fn new_subset(subset: Obj, superset: Obj) -> Obj {
    let (a, b) = (items(&subset), items(&superset));
    if a.len() > b.len() {
        value_error("Invalid arguments have been provided.");
    }
    if !a.iter().all(|x| b.iter().any(|y| py_eq(x, y))) {
        value_error("The superset provided is invalid");
    }
    Obj::Inst(Instance::new(
        SUBSET,
        Obj::None,
        vec![("_subset", subset), ("_superset", superset)],
    ))
}

/// `Subset.subset_indices(subset, superset)`.
fn subset_indices(subset: &[Obj], superset: &[Obj]) -> Vec<i64> {
    let place = |x: &Obj| superset.iter().position(|y| py_eq(x, y));
    let all: Option<Vec<i64>> = subset.iter().map(|x| place(x).map(|i| i as i64)).collect();
    all.unwrap_or_default()
}

fn bitlist(subset: &[Obj], superset: &[Obj]) -> String {
    let on = subset_indices(subset, superset);
    (0..superset.len() as i64)
        .map(|i| if on.contains(&i) { '1' } else { '0' })
        .collect()
}

fn subset_method(i: &Instance, name: &str, args: &mut Args) -> Option<Obj> {
    let (sub, sup) = (i.get("_subset"), i.get("_superset"));
    let (a, b) = (items(&sub), items(&sup));
    let n = b.len();
    let from_text = |t: &str| {
        let picked = subset_of_bits(&sup, &chars(t));
        new_subset(Obj::list(picked), sup.clone())
    };
    let full = Int::from(2).pow(n as u64);
    let delta = |args: &mut Args| {
        let [k] = args.bind(["k"], 1);
        as_int(&required(k))
    };
    let binary = |k: &Int| {
        let r = &from_bits(&bitlist(&a, &b)) + k;
        from_text(&bits(&r.py_mod(&full).expect("not zero"), n))
    };
    let gray = |k: &Int| {
        let r = &as_int(&subset_attribute(i, "rank_gray").expect("known")) + k;
        from_text(&gray_unrank(n, &r.py_mod(&full).expect("not zero")))
    };
    let minus = -&Int::ONE;
    let mut on = subset_indices(&a, &b);
    let remove = |on: &mut Vec<i64>, x: i64| match on.iter().position(|&y| y == x) {
        Some(k) => {
            on.remove(k);
        }
        None => value_error("list.remove(x): x not in list"),
    };
    let last = n as i64 - 1;
    Some(match name {
        "iterate_binary" => binary(&delta(args)),
        "next_binary" => binary(&Int::ONE),
        "prev_binary" => binary(&minus),
        "iterate_graycode" => gray(&delta(args)),
        "next_gray" => gray(&Int::ONE),
        "prev_gray" => gray(&minus),
        "next_lexicographic" | "prev_lexicographic" => {
            let mut i = last;
            if name == "next_lexicographic" {
                if on.contains(&i) {
                    if on.contains(&(i - 1)) {
                        remove(&mut on, i - 1);
                    } else {
                        remove(&mut on, i);
                        i -= 1;
                        while i >= 0 && !on.contains(&i) {
                            i -= 1;
                        }
                        if i >= 0 {
                            remove(&mut on, i);
                            on.push(i + 1);
                        }
                    }
                } else {
                    while !on.contains(&i) && i >= 0 {
                        i -= 1;
                    }
                    on.push(i + 1);
                }
            } else {
                while i >= 0 && !on.contains(&i) {
                    i -= 1;
                }
                if i == 0 || on.contains(&(i - 1)) {
                    remove(&mut on, i);
                } else {
                    if i >= 0 {
                        remove(&mut on, i);
                        on.push(i - 1);
                    }
                    on.push(last);
                }
            }
            let picked = (on.iter())
                .map(|&i| {
                    let k = if i < 0 { i + n as i64 } else { i };
                    (b.get(k as usize).cloned())
                        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
                })
                .collect();
            new_subset(Obj::list(picked), sup)
        }
        _ => return subset_static(name, args),
    })
}

fn subset_static(name: &str, args: &mut Args) -> Option<Obj> {
    let of_subset = |o: Obj| match &o {
        Obj::Inst(i) if i.is(SUBSET) => items(&i.get("_subset")),
        o => items(o),
    };
    Some(match name {
        "subset_from_bitlist" => {
            let [sup, bits] = args.bind(["super_set", "bitlist"], 2);
            let sup = required(sup);
            let picked = subset_of_bits(&sup, &items(&required(bits)));
            new_subset(Obj::list(picked), sup)
        }
        "bitlist_from_subset" => {
            let [sub, sup] = args.bind(["subset", "superset"], 2);
            Obj::str(&bitlist(&of_subset(required(sub)), &items(&required(sup))))
        }
        "subset_indices" => {
            let [sub, sup] = args.bind(["subset", "superset"], 2);
            int_list(subset_indices(
                &items(&required(sub)),
                &items(&required(sup)),
            ))
        }
        "unrank_binary" | "unrank_gray" => {
            let [rank, sup] = args.bind(["rank", "superset"], 2);
            let (rank, sup) = (as_int(&required(rank)), required(sup));
            let n = items(&sup).len();
            let t = if name == "unrank_gray" {
                gray_unrank(n, &rank)
            } else {
                bits(&rank, n)
            };
            let picked = subset_of_bits(&sup, &chars(&t));
            new_subset(Obj::list(picked), sup)
        }
        _ => return None,
    })
}

fn subset_attribute(i: &Instance, name: &str) -> Option<Obj> {
    let cache = |key: &str, f: &dyn Fn() -> Obj| match i.find(key) {
        Some(v) if !is_none(&v) => v,
        _ => {
            let v = f();
            i.set(key, v.clone());
            v
        }
    };
    let (sub, sup) = (i.get("_subset"), i.get("_superset"));
    let (a, b) = (items(&sub), items(&sup));
    let n = b.len();
    Some(match name {
        "subset" => sub,
        "superset" => sup,
        "size" => point_obj(a.len()),
        "superset_size" => point_obj(n),
        "cardinality" => Obj::Int(Int::from(2).pow(n as u64)),
        "rank_binary" => cache("_rank_binary", &|| Obj::Int(from_bits(&bitlist(&a, &b)))),
        "rank_gray" => cache("_rank_graycode", &|| {
            Obj::Int(from_bits(&gray_to_bin(&bitlist(&a, &b))))
        }),
        "rank_lexicographic" => cache("_rank_lex", &|| {
            // (SymPy's answer for a set with an element twice is a float)
            if (0..b.len()).any(|i| (0..i).any(|j| py_eq(&b[i], &b[j]))) {
                not_ported("rank_lexicographic of a superset with an element twice");
            }
            let mut on = subset_indices(&a, &b);
            let mut r = Int::ZERO;
            for i in 0..=n as i64 {
                if on.is_empty() {
                    break;
                }
                match on.iter().position(|&x| x == i) {
                    Some(k) => {
                        on.remove(k);
                        r = &r + &Int::ONE;
                    }
                    None => r = &r + &Int::from(2).pow((n as i64 - i - 1) as u64),
                }
            }
            Obj::Int(r)
        }),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// SchurNumber

fn new_schur(k: &Expr) -> Obj {
    if k.is_a(Tag::Number) {
        if *k == s::infinity() {
            return Obj::Expr(k.clone());
        }
        if k.is_zero() == Some(true) {
            return Obj::Expr(s::zero());
        }
        if k.is_integer() != Some(true) || k.is_negative() == Some(true) {
            value_error("k should be a positive integer");
        }
        let known = [1, 4, 13, 44, 160];
        if let Some(i) = k.p().as_usize().filter(|i| *i <= 5) {
            return integer(known[i - 1]);
        }
    }
    plain(SCHUR, vec![Obj::Expr(k.clone())])
}

fn schur_bound(k: &Expr) -> Expr {
    let int = |i: i64| Expr::integer(Int::from(i));
    if !k.is_a(Tag::Integer) {
        return ops::div(&ops::sub(&ops::pow(&int(3), k), &int(1)), &int(2));
    }
    let k = k.p();
    // 3*(the bound for k - 1) - 1 down to k = 7
    let mut b = match k.as_i64() {
        Some(6) => return int(536),
        Some(k) if (7..100_000).contains(&k) => Int::from(1680),
        _ => not_ported("SchurNumber.lower_bound here"),
    };
    for _ in 7..k.as_i64().expect("small") {
        b = &(&b * &Int::from(3)) - &Int::ONE;
    }
    Expr::integer(b)
}

fn schur_partition(n: &Obj) -> Obj {
    if let Obj::Expr(e) = n {
        if !e.is_a(Tag::Number) {
            value_error("Input value must be a number");
        }
        if *e == s::infinity() {
            value_error("Input must be finite");
        }
    }
    let typed = matches!(n, Obj::Expr(_));
    let n = small(n);
    if n <= 0 {
        value_error("n must be a non-zero positive integer.");
    }
    if n > 5_000_000 {
        not_ported("schur_partition of a number of this size");
    }
    let count = if n <= 3 {
        1
    } else {
        // math.log(x, 3)
        (((2 * n + 1) as f64).ln() / 3f64.ln()).ceil() as usize
    };
    let mut sets: Vec<Vec<i64>> = match n {
        1 => vec![vec![1]],
        2 => vec![vec![1, 2]],
        3 => vec![vec![1, 2, 3]],
        _ => vec![vec![1, 4], vec![2, 3]],
    };
    while sets.len() < count {
        let mut next: Vec<Vec<i64>> = (sets.iter())
            .map(|v| {
                let a = v.iter().map(|x| x * 3).filter(|x| *x <= n);
                let b = v.iter().map(|x| x * 3 - 1).filter(|x| *x <= n);
                a.chain(b).collect()
            })
            .collect();
        next.push(
            (0..=sets.len() as i64)
                .map(|k| 3 * k + 1)
                .filter(|x| *x <= n)
                .collect(),
        );
        let missed = (next.len() as i64..(n - 1) / 3 + 1).map(|k| 3 * k + 1);
        next.last_mut().expect("not empty").extend(missed);
        sets = next;
    }
    let _ = typed;
    Obj::list(sets.into_iter().map(int_list).collect())
}

// ---------------------------------------------------------------------------
// Polyhedron

fn new_polyhedron(corners: &Obj, faces: Option<Obj>, pgroup: Option<Obj>) -> Obj {
    let faces: Vec<Obj> = faces.map(|f| items(&f)).unwrap_or_default();
    let faces: Vec<Obj> = (faces.iter())
        .map(|f| Obj::tuple(minlex(&items(f), true)))
        .collect();
    let corners = tuple_of(&items(corners));
    let faces = tuple_of(&faces);
    let gens: Vec<Obj> = pgroup.map(|g| items(&g)).unwrap_or_default();
    let n = corners.args().len();
    if let Some(g) = gens.first()
        && af(g).len() != n
    {
        value_error("Permutation size unequal to number of corners.");
    }
    let group = if gens.is_empty() {
        Group::trivial(n)
    } else {
        Group::new(gens.iter().map(groups::p).collect())
    };
    let base = Obj::tuple(vec![
        Obj::Expr(corners.clone()),
        Obj::Expr(faces.clone()),
        Obj::Expr(tuple_of(&gens)),
    ]);
    let set = finite_set(faces.args().to_vec());
    Obj::Inst(Instance::new(
        POLYHEDRON,
        base,
        vec![
            ("_corners", Obj::tuple(exprs(corners.args()))),
            ("_faces", Obj::Expr(set)),
            ("_pgroup", groups::obj(&group)),
        ],
    ))
}

fn polyhedron_array(i: &Instance) -> Vec<usize> {
    let first = items(&i.args()[0]);
    (items(&i.get("_corners")).iter())
        .map(|c| {
            (first.iter().position(|x| py_eq(x, c)))
                .unwrap_or_else(|| value_error("the corner is not in list"))
        })
        .collect()
}

fn rotated(i: &Instance, a: &[usize]) -> Vec<Obj> {
    let c = items(&i.get("_corners"));
    a.iter().map(|&k| c[k].clone()).collect()
}

fn polyhedron_attribute(i: &Instance, name: &str) -> Option<Obj> {
    Some(match name {
        "corners" | "vertices" => i.get("_corners"),
        "faces" => i.get("_faces"),
        "pgroup" => i.get("_pgroup"),
        "size" => point_obj(items(&i.get("_corners")).len()),
        "array_form" => points(&polyhedron_array(i)),
        "cyclic_form" => Obj::list(
            (pm::cyclic_form(&polyhedron_array(i)).iter())
                .map(|c| points(c))
                .collect(),
        ),
        "edges" => {
            if let Some(e) = i.find("_edges")
                && !is_none(&e)
            {
                return Some(e);
            }
            let mut out = Vec::new();
            for face in items(&i.get("_faces")) {
                let face = items(&face);
                for k in 0..face.len() {
                    let before = if k == 0 { face.len() - 1 } else { k - 1 };
                    out.push(tuple_of(&sorted(vec![
                        face[k].clone(),
                        face[before].clone(),
                    ])));
                }
            }
            let e = Obj::Expr(finite_set(out));
            i.set("_edges", e.clone());
            e
        }
        _ => return None,
    })
}

type Faces = Vec<Vec<usize>>;

/// `_pgroup_calcs()`.
/// `tetrahedron`, `cube`, ... of `sympy.combinatorics.polyhedron`.
pub(in crate::parsing) fn solid(target: &str) -> Option<Obj> {
    const NAMES: [&str; 5] = [
        "tetrahedron",
        "cube",
        "octahedron",
        "dodecahedron",
        "icosahedron",
    ];
    thread_local! {
        static SOLIDS: Vec<Obj> = items(&pgroup_calcs());
    }
    let name = target.strip_prefix("sympy.combinatorics.polyhedron.")?;
    let at = NAMES.iter().position(|n| *n == name)?;
    SOLIDS.with(|s| s.get(at).cloned())
}

fn pgroup_calcs() -> Obj {
    let faces_obj = |f: &Faces| -> Obj {
        Obj::list(
            f.iter()
                .map(|f| Obj::tuple(f.iter().map(|&i| point_obj(i)).collect()))
                .collect(),
        )
    };
    let solid = |n: usize, faces: &Faces, group: &[P]| -> Obj {
        new_polyhedron(
            &points(&pm::identity(n)),
            Some(faces_obj(faces)),
            Some(ps_obj(group)),
        )
    };
    // the face each face of the double goes to
    let double = |faces: &Faces, group: &[P]| -> Vec<P> {
        (group.iter())
            .map(|p| {
                Rc::new(
                    (faces.iter())
                        .map(|f| {
                            let turned: Vec<Obj> = f.iter().map(|&j| point_obj(p[j])).collect();
                            let f = usizes(&Obj::list(minlex(&turned, false)));
                            faces.iter().position(|g| *g == f).unwrap_or_else(|| {
                                raise(ErrorKind::KeyError, format!("{f:?}"));
                            })
                        })
                        .collect(),
                )
            })
            .collect()
    };
    let cycles = |n: usize, c: &[&[usize]]| -> P {
        let c: Vec<Vec<usize>> = c.iter().map(|c| c.to_vec()).collect();
        Rc::new(pm::from_cycles(&c, Some(n)))
    };
    let faces = |f: &[&[usize]]| -> Faces { f.iter().map(|f| f.to_vec()).collect() };
    let tetra_faces = faces(&[&[0, 1, 2], &[0, 2, 3], &[0, 3, 1], &[1, 2, 3]]);
    let tetra_group = [
        cycles(4, &[&[1, 2, 3]]),
        cycles(4, &[&[0, 1, 2]]),
        cycles(4, &[&[0, 3, 2]]),
        cycles(4, &[&[0, 3, 1]]),
        cycles(4, &[&[0, 1], &[2, 3]]),
        cycles(4, &[&[0, 2], &[1, 3]]),
        cycles(4, &[&[0, 3], &[1, 2]]),
    ];
    let cube_faces = faces(&[
        &[0, 1, 2, 3],
        &[0, 1, 5, 4],
        &[1, 2, 6, 5],
        &[2, 3, 7, 6],
        &[0, 3, 7, 4],
        &[4, 5, 6, 7],
    ]);
    let cube_group: Vec<P> = [
        [1, 2, 3, 0, 5, 6, 7, 4],
        [4, 0, 3, 7, 5, 1, 2, 6],
        [4, 5, 1, 0, 7, 6, 2, 3],
        [1, 0, 4, 5, 2, 3, 7, 6],
        [6, 2, 1, 5, 7, 3, 0, 4],
        [6, 7, 3, 2, 5, 4, 0, 1],
        [3, 7, 4, 0, 2, 6, 5, 1],
        [4, 7, 6, 5, 0, 3, 2, 1],
        [6, 5, 4, 7, 2, 1, 0, 3],
        [0, 3, 7, 4, 1, 2, 6, 5],
        [5, 1, 0, 4, 6, 2, 3, 7],
        [5, 6, 2, 1, 4, 7, 3, 0],
        [7, 4, 0, 3, 6, 5, 1, 2],
    ]
    .iter()
    .map(|a| Rc::new(a.to_vec()))
    .collect();
    let octa_faces = faces(&[
        &[0, 1, 2],
        &[0, 2, 3],
        &[0, 3, 4],
        &[0, 1, 4],
        &[1, 2, 5],
        &[2, 3, 5],
        &[3, 4, 5],
        &[1, 4, 5],
    ]);
    let dodeca_faces = faces(&[
        &[0, 1, 2, 3, 4],
        &[0, 1, 6, 10, 5],
        &[1, 2, 7, 11, 6],
        &[2, 3, 8, 12, 7],
        &[3, 4, 9, 13, 8],
        &[0, 4, 9, 14, 5],
        &[5, 10, 16, 15, 14],
        &[6, 10, 16, 17, 11],
        &[7, 11, 17, 18, 12],
        &[8, 12, 18, 19, 13],
        &[9, 13, 19, 15, 14],
        &[15, 16, 17, 18, 19],
    ]);
    let f0: P = Rc::new(vec![
        1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15,
    ]);
    let f1: P = Rc::new(vec![
        5, 0, 4, 9, 14, 10, 1, 3, 13, 15, 6, 2, 8, 19, 16, 17, 11, 7, 12, 18,
    ]);
    const WORDS: &str = "0104 140 014 0410 010 1403 03104 04103 102 120 1304 01303 021302 03130 \
         0412041 041204103 04120410 041204104 041204102 10 01 1402 0140 04102 0412 1204 1302 \
         0130 03120";
    let mut dodeca_group = vec![f0.clone(), f1.clone()];
    dodeca_group.extend(WORDS.split_whitespace().map(|word| {
        let mut rv = pm::identity(20);
        let mut p = &f0;
        for c in word.chars() {
            let times = match c {
                '0' => {
                    p = &f0;
                    1
                }
                '1' => {
                    p = &f1;
                    1
                }
                c => c.to_digit(10).expect("a digit") - 1,
            };
            for _ in 0..times {
                rv = pm::mul(p, &rv);
            }
        }
        Rc::new(rv)
    }));
    let icosa_faces = faces(&[
        &[0, 1, 2],
        &[0, 2, 3],
        &[0, 3, 4],
        &[0, 4, 5],
        &[0, 1, 5],
        &[1, 6, 7],
        &[1, 2, 7],
        &[2, 7, 8],
        &[2, 3, 8],
        &[3, 8, 9],
        &[3, 4, 9],
        &[4, 9, 10],
        &[4, 5, 10],
        &[5, 6, 10],
        &[1, 5, 6],
        &[6, 7, 11],
        &[7, 8, 11],
        &[8, 9, 11],
        &[9, 10, 11],
        &[6, 10, 11],
    ]);
    Obj::tuple(vec![
        solid(4, &tetra_faces, &tetra_group),
        solid(8, &cube_faces, &cube_group),
        solid(6, &octa_faces, &double(&cube_faces, &cube_group)),
        solid(20, &dodeca_faces, &dodeca_group),
        solid(12, &icosa_faces, &double(&dodeca_faces, &dodeca_group)),
        faces_obj(&tetra_faces),
        faces_obj(&cube_faces),
        faces_obj(&octa_faces),
        faces_obj(&dodeca_faces),
        faces_obj(&icosa_faces),
    ])
}

// ---------------------------------------------------------------------------
// tensor_can

fn sym(o: &Obj) -> tc::Sym {
    match o {
        Obj::None => None,
        o => Some(small(o)),
    }
}

fn dummies(d: &Obj, m: &Obj) -> tc::Dummies {
    if matches!(m, Obj::List(_)) {
        return tc::Dummies::Many(
            items(d).iter().map(usizes).collect(),
            items(m).iter().map(sym).collect(),
        );
    }
    tc::Dummies::One(usizes(d), sym(m))
}

fn counted(v: &[Obj]) -> Vec<tc::Counted> {
    (v.iter())
        .map(|t| match &items(t)[..] {
            [b, g, n, s] => (usizes(b), ps(g), point(n), sym(s)),
            _ => value_error("not enough values to unpack (expected 4)"),
        })
        .collect()
}

fn tensors(v: &[Obj]) -> Vec<tc::Tensors> {
    (v.iter())
        .map(|t| {
            let t = items(t);
            if t.len() < 3 {
                type_error("tensor_gens() missing required positional arguments");
            }
            (
                usizes(&t[0]),
                ps(&t[1]),
                items(&t[2]).iter().map(usizes).collect(),
                t.get(3).map_or(Some(0), sym),
            )
        })
        .collect()
}

fn canonical(r: Option<Vec<usize>>) -> Obj {
    r.map_or(int(0), |a| points(&a))
}

fn bsgs_obj((b, g): (Vec<usize>, Vec<P>)) -> Obj {
    Obj::tuple(vec![points(&b), ps_obj(&g)])
}

fn sized((n, b, g): (usize, Vec<usize>, Vec<P>)) -> Obj {
    Obj::tuple(vec![point_obj(n), points(&b), ps_obj(&g)])
}

fn tensor_can(f: &str, a: &mut Args) -> Obj {
    match f {
        "canonicalize" | "canonicalize_naive" => {
            if a.pos.len() < 3 {
                type_error(format!("{f}() missing required positional arguments"));
            }
            let g = af(&a.pos[0]);
            let d = dummies(&a.pos[1], &a.pos[2]);
            let v = counted(&a.pos[3..]);
            canonical(if f == "canonicalize" {
                tc::canonicalize(&g, &d, &v)
            } else {
                tc::canonicalize_naive(&g, &d, &v)
            })
        }
        "_min_dummies" => {
            let [d, m, indices] = a.bind(["dummies", "sym", "indices"], 3).map(required);
            let d: Vec<Vec<usize>> = items(&d).iter().map(usizes).collect();
            let types = items(&m).len();
            if types > d.len() {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            points(&tc::min_dummies(&d[..types], &usizes(&indices)))
        }
        "graph_certificate" => {
            let [g] = a.bind(["gr"], 1);
            let Some(Obj::Dict(d)) = g else {
                not_ported("a graph that is no dict");
            };
            let g: Vec<(usize, Vec<usize>)> = (d.borrow().iter())
                .map(|(k, v)| (point(k), usizes(v)))
                .collect();
            canonical(tc::graph_certificate(&g))
        }
        "dummy_sgs" => {
            let [d, m, n] = a.bind(["dummies", "sym", "n"], 3);
            let v = tc::dummy_sgs(
                &usizes(&required(d)),
                sym(&required(m)),
                point(&required(n)),
            );
            Obj::list(v.iter().map(|a| points(a)).collect())
        }
        "transversal2coset" => {
            let [size, base, tr] = a.bind(["size", "base", "transversal"], 3);
            let tr: Vec<Vec<pm::Af>> = (items(&required(tr)).iter())
                .map(|t| match t {
                    Obj::Dict(d) => d.borrow().iter().map(|(_, v)| usizes(v)).collect(),
                    _ => not_ported("a transversal that is no dict"),
                })
                .collect();
            let v = tc::transversal2coset(point(&required(size)), &usizes(&required(base)), &tr);
            Obj::list(
                v.iter()
                    .map(|a| Obj::list(a.iter().map(|x| points(x)).collect()))
                    .collect(),
            )
        }
        "perm_af_direct_product" => {
            let [x, y, signed] = a.bind(["gens1", "gens2", "signed"], 2);
            let forms = |o: Obj| -> Vec<pm::Af> { items(&o).iter().map(usizes).collect() };
            let v = tc::perm_af_direct_product(
                &forms(required(x)),
                &forms(required(y)),
                flag(signed, true),
            );
            Obj::list(v.iter().map(|a| points(a)).collect())
        }
        "bsgs_direct_product" => {
            let [b1, g1, b2, g2, signed] =
                a.bind(["base1", "gens1", "base2", "gens2", "signed"], 4);
            bsgs_obj(tc::bsgs_direct_product(
                &usizes(&required(b1)),
                &ps(&required(g1)),
                &usizes(&required(b2)),
                &ps(&required(g2)),
                flag(signed, true),
            ))
        }
        "get_symmetric_group_sgs" => {
            let [n, anti] = a.bind(["n", "antisym"], 1);
            let anti = given(anti).is_some_and(|o| o.truthy());
            bsgs_obj(tc::symmetric_group_sgs(point(&required(n)), anti))
        }
        "get_transversals" => {
            let [b, g] = a.bind(["base", "gens"], 2);
            if b.as_ref().is_some_and(|b| !b.truthy()) {
                return Obj::list(vec![]);
            }
            let t = tc::get_transversals(&usizes(&required(b)), &ps(&required(g)));
            let one = |t: &crate::combinatorics::group::Transversal| {
                dict(t.items().map(|(x, p)| (point_obj(x), points(p))).collect())
            };
            Obj::list(t.iter().map(one).collect())
        }
        "_is_minimal_bsgs" => {
            let [b, g] = a.bind(["base", "gens"], 2);
            Obj::Bool(tc::is_minimal_bsgs(
                &usizes(&required(b)),
                &ps(&required(g)),
            ))
        }
        "get_minimal_bsgs" => {
            let [_b, g] = a.bind(["base", "gens"], 2);
            tc::get_minimal_bsgs(&ps(&required(g))).map_or(Obj::None, bsgs_obj)
        }
        "tensor_gens" => {
            let t = Obj::tuple(std::mem::take(&mut a.pos));
            a.no_more_keywords();
            sized(tc::tensor_gens(&tensors(&[t])[0]))
        }
        "gens_products" => sized(tc::gens_products(&tensors(&a.pos))),
        "double_coset_can_rep" => {
            let names = ["dummies", "sym", "b_S", "sgens", "S_transversals", "g"];
            let [dummies, sym, b, sgens, transversals, g] = a.bind(names, 6).map(required);
            let dummies: Vec<Vec<usize>> = dispatch::iterate(&dummies).iter().map(usizes).collect();
            let sym: Vec<tc::Sym> = dispatch::iterate(&sym)
                .iter()
                .map(|s| match s {
                    Obj::None => None,
                    s => Some(point(s) as i64),
                })
                .collect();
            let coset = |t: &Obj| match t {
                // (array forms, as `get_transversals` makes them)
                Obj::Dict(d) => (d.borrow().iter())
                    .map(|(_, p)| match p {
                        Obj::Expr(_) => af(p),
                        p => usizes(p),
                    })
                    .collect(),
                o => not_ported(format!("a transversal that is a {}", type_name(o))),
            };
            let transversals: Vec<_> = dispatch::iterate(&transversals).iter().map(coset).collect();
            tc::double_coset_can_rep(
                &dummies,
                &sym,
                &usizes(&b),
                &ps(&sgens),
                &transversals,
                &af(&g),
            )
            .map_or(int(0), |a| points(&a))
        }
        "canonical_free" => {
            let [b, gens, g, n] = a.bind(["base", "gens", "g", "num_free"], 4);
            points(&tc::canonical_free(
                &usizes(&required(b)),
                &ps(&required(gens)),
                &af(&required(g)),
                point(&required(n)),
            ))
        }
        _ => not_ported(format!("the function {f}")),
    }
}

// ---------------------------------------------------------------------------
// dispatch

pub(super) fn attribute(i: &Rc<Instance>, name: &str) -> Option<Obj> {
    if name == "args" && i.path() != SUBSET {
        return Some(Obj::tuple(i.args()));
    }
    match i.path() {
        INTEGER_PARTITION => Some(match name {
            "partition" => int_list(parts(i)),
            "integer" => int(parts(i).iter().sum::<i64>()),
            "conjugate" => conjugate(&parts(i)),
            _ => return None,
        }),
        PARTITION => Some(match name {
            "partition" => Obj::list(partition_lists(i)),
            "members" => Obj::tuple(members(i)),
            "size" => point_obj(members(i).len()),
            "rank" => partition_rank(i),
            "RGS" => Obj::tuple(rgs(i).iter().map(|&k| point_obj(k)).collect()),
            _ => return None,
        }),
        PRUFER => Some(match name {
            "nodes" => node_obj(&prufer_nodes(i)),
            "prufer_repr" => Obj::list(prufer_code(i).iter().map(node_obj).collect()),
            "tree_repr" => tree_obj(&prufer_data(i).map_or_else(|t| t, |c| to_tree(&c))),
            "rank" => prufer_rank(i),
            "size" => {
                let last = prufer_unrank(&-&Int::ONE, &Int::from(prufer_nodes(i).0));
                let Obj::Inst(last) = last else {
                    not_ported("Prufer.size");
                };
                arith("+", &prufer_rank(&last), &int(1))
            }
            _ => return None,
        }),
        SUBSET => subset_attribute(i, name),
        GRAY => Some(match name {
            "n" => i.args()[0].clone(),
            "selections" => integer(Int::from(2).pow(gray_n(i) as u64)),
            "rank" => gray_rank(i),
            "current" => Obj::str(&gray_current(i)),
            _ => return None,
        }),
        POLYHEDRON => polyhedron_attribute(i, name),
        _ => None,
    }
}

pub(super) fn method(i: &Rc<Instance>, name: &str, mut args: Args) -> Option<Obj> {
    let args = &mut args;
    let step = |args: &mut Args| {
        let [d] = args.bind(["delta"], 0);
        given(d).map_or(Int::ONE, |d| as_int(&d))
    };
    match (i.path(), name) {
        (INTEGER_PARTITION, "next_lex" | "prev_lex") => {
            Some(integer_partition_step(&parts(i), name == "next_lex"))
        }
        (INTEGER_PARTITION, "as_dict") => {
            let mut out: Vec<(i64, i64)> = Vec::new();
            for k in parts(i) {
                match out.last_mut() {
                    Some(l) if l.0 == k => l.1 += 1,
                    _ => out.push((k, 1)),
                }
            }
            Some(dict(
                out.into_iter().map(|(k, v)| (int(k), int(v))).collect(),
            ))
        }
        (INTEGER_PARTITION, "as_ferrers") => {
            let [c] = args.bind(["char"], 0);
            let c = given(c).map_or("#".to_string(), |c| text(&c));
            let rows: Vec<String> = parts(i).iter().map(|&n| c.repeat(n as usize)).collect();
            Some(Obj::str(&rows.join("\n")))
        }
        (PARTITION, "sort_key") => {
            let [order] = args.bind(["order"], 0);
            let order = given(order).map(|o| text(&o));
            Some(partition_sort_key(i, order.as_deref()))
        }
        (PRUFER, "next") => Some(prufer_step(i, &step(args))),
        (PRUFER, "prev") => Some(prufer_step(i, &-&step(args))),
        (PRUFER, "prufer_rank") => Some(prufer_rank(i)),
        (PRUFER | PARTITION, _) => static_method(i.path(), name, args),
        (SUBSET, _) => subset_method(i, name, args),
        (SCHUR, "lower_bound") => match &i.args()[0] {
            Obj::Expr(k) => Some(Obj::Expr(schur_bound(k))),
            _ => None,
        },
        (GRAY, "next") => {
            let r = &as_int(&gray_rank(i)) + &step(args);
            let r = r
                .py_mod(&Int::from(2).pow(gray_n(i) as u64))
                .expect("not zero");
            Some(new_gray(&i.args()[0], None, Some(Obj::Int(r))))
        }
        (GRAY, "skip") => {
            i.set("_skip", Obj::Bool(true));
            Some(Obj::None)
        }
        (GRAY, "generate_gray") => {
            let (start, rank) = (args.take("start"), args.take("rank"));
            Some(generate_gray(i, start, rank))
        }
        (GRAY, "unrank") => static_method(GRAY, name, args),
        (POLYHEDRON, "copy") => {
            let a = i.args();
            Some(new_polyhedron(
                &a[0],
                Some(a[1].clone()),
                Some(a[2].clone()),
            ))
        }
        (POLYHEDRON, "rotate") => {
            let [p] = args.bind(["perm"], 1);
            let p = required(p);
            let n = items(&i.get("_corners")).len();
            let a = match array_form(&p) {
                Some(a) if a.len() != n => value_error("Polyhedron and Permutation sizes differ."),
                Some(a) => a.to_vec(),
                None => af(&subscript(&i.get("_pgroup"), &p)),
            };
            i.set("_corners", Obj::tuple(rotated(i, &a)));
            Some(Obj::None)
        }
        (POLYHEDRON, "reset") => {
            i.set("_corners", i.args()[0].clone());
            Some(Obj::None)
        }
        _ => None,
    }
}

fn static_method(class: &str, name: &str, a: &mut Args) -> Option<Obj> {
    Some(match (class, name) {
        (PARTITION, "from_rgs") => {
            let [rgs, elements] = a.bind(["rgs", "elements"], 2);
            let rgs: Vec<i64> = items(&required(rgs)).iter().map(small).collect();
            from_rgs(&rgs, &items(&required(elements)))
        }
        (PRUFER, "edges") => edges(&a.pos),
        (PRUFER, "unrank") => {
            let [rank, n] = a.bind(["rank", "n"], 2);
            prufer_unrank(&as_int(&required(rank)), &as_int(&required(n)))
        }
        (PRUFER, "to_prufer") => {
            let [tree, n] = a.bind(["tree", "n"], 2);
            let tree: Vec<[Node; 2]> = items(&required(tree)).iter().map(edge).collect();
            let code = to_prufer(&tree, small(&required(n)));
            Obj::list(code.iter().map(node_obj).collect())
        }
        (PRUFER, "to_tree") => {
            let [code] = a.bind(["prufer"], 1);
            let code: Vec<Node> = items(&required(code)).iter().map(node).collect();
            tree_obj(&to_tree(&code))
        }
        (GRAY, "unrank") => {
            let [n, rank] = a.bind(["n", "rank"], 2);
            Obj::str(&gray_unrank(point(&required(n)), &as_int(&required(rank))))
        }
        (SUBSET, _) => return subset_static(name, a),
        _ => return None,
    })
}

/// A function or class of `sympy.combinatorics.<name>`.
pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    let a = &mut args;
    let (module, f) = name.split_once('.').unwrap_or(("", name));
    Ok(match (module, f) {
        ("partitions", "IntegerPartition") => {
            let [p, n] = a.bind(["partition", "integer"], 1);
            let p = required(p);
            match given(n) {
                None => new_integer_partition(summands(&p), None),
                Some(q) => new_integer_partition(summands(&q), Some(as_int(&p))),
            }
        }
        ("partitions", "Partition") => new_partition(&a.pos),
        ("subsets", "ksubsets") => {
            let [v, k] = a.bind(["superset", "k"], 2);
            // (`itertools.combinations`)
            let k = point(&required(k));
            let v = items(&required(v));
            let v = crate::parsing::utilities::iterables::combinations(&v, k, false);
            Obj::iter(v.into_iter().map(Obj::tuple))
        }
        ("partitions", "random_integer_partition") => {
            let [n, seed] = a.bind(["n", "seed"], 1);
            let mut n = as_int(&required(n));
            if n < Int::ONE {
                value_error("n must be a positive integer");
            }
            let mut random = Random::new(given(seed).as_ref());
            let mut parts: Vec<(Int, Int)> = Vec::new();
            while n.is_positive() {
                let k = random.randint(&Int::ONE, &n);
                let m = random.randint(&Int::ONE, &n.floor_div(&k).expect("not zero"));
                n = &n - &(&k * &m);
                parts.push((k, m));
            }
            parts.in_order_by(|a, b| b.cmp(a));
            Obj::list(ints(parts.into_iter().flat_map(|(k, m)| {
                rsympy_num::limit::repeated(
                    k,
                    m.as_usize().unwrap_or_else(|| not_ported("so many parts")),
                )
            })))
        }
        ("partitions", "RGS_enum") => {
            let [m] = a.bind(["m"], 1);
            let m = small(&required(m));
            let n = rgs_enum(m);
            if m <= 1 { Obj::Int(n) } else { integer(n) }
        }
        ("partitions", "RGS_unrank") => {
            let [r, m] = a.bind(["rank", "m"], 2);
            int_list(rgs_unrank(&as_int(&required(r)), small(&required(m))))
        }
        ("partitions", "RGS_rank") => {
            let [r] = a.bind(["rgs"], 1);
            let r: Vec<i64> = items(&required(r)).iter().map(small).collect();
            rgs_rank(&r)
        }
        ("prufer", "Prufer") => new_prufer(&a.pos),
        ("subsets", "Subset") => {
            let [x, y] = a.bind(["subset", "superset"], 2);
            new_subset(required(x), required(y))
        }
        ("graycode", "GrayCode") => {
            let (start, rank) = (a.take("start"), a.take("rank"));
            let [n] = a.bind(["n"], 1);
            new_gray(&required(n), start, rank)
        }
        ("graycode", "gray_to_bin" | "bin_to_gray") => {
            let [t] = a.bind(["bin_list"], 1);
            let t = text(&required(t));
            Obj::str(&if f == "gray_to_bin" {
                gray_to_bin(&t)
            } else {
                bin_to_gray(&t)
            })
        }
        ("graycode", "random_bitstring") => {
            let [n] = a.bind(["n"], 1);
            let t: String = (0..small(&required(n)))
                .map(|_| {
                    let one = with_py_random(|r| r.randbelow(&Int::from(2))) == 1;
                    if one { '1' } else { '0' }
                })
                .collect();
            Obj::str(&t)
        }
        ("graycode", "get_subset_from_bitstring") => {
            let [s, t] = a.bind(["super_set", "bitstring"], 2);
            Obj::list(subset_of_bits(&required(s), &items(&required(t))))
        }
        ("graycode", "graycode_subsets") => {
            let [v] = a.bind(["gray_code_set"], 1);
            let v = required(v);
            let Obj::Inst(g) = new_gray(&int(items(&v).len() as i64), None, None) else {
                not_ported("a GrayCode");
            };
            let codes = items(&generate_gray(&g, None, None));
            Obj::list(
                codes
                    .iter()
                    .map(|t| Obj::list(subset_of_bits(&v, &items(t))))
                    .collect(),
            )
        }
        ("schur_number", "SchurNumber.eval") => {
            let [k] = a.bind(["k"], 1);
            match new_schur(&sympify_strict(&required(k))) {
                Obj::Inst(_) => Obj::None,
                v => v,
            }
        }
        ("schur_number", "SchurNumber") => {
            let [k] = a.bind(["k"], 1);
            new_schur(&sympify_strict(&required(k)))
        }
        ("schur_number", "schur_partition") => {
            let [n] = a.bind(["n"], 1);
            schur_partition(&required(n))
        }
        ("polyhedron", "Polyhedron") => {
            let [c, faces, pgroup] = a.bind(["corners", "faces", "pgroup"], 1);
            new_polyhedron(&required(c), faces, pgroup)
        }
        ("polyhedron", "_pgroup_calcs") => pgroup_calcs(),
        ("tensor_can", _) => tensor_can(f, a),
        ("testutil", "canonicalize_naive" | "graph_certificate") => tensor_can(f, a),
        _ => {
            let path = format!("sympy.combinatorics.{module}");
            let (class, m) = f.split_once('.').unwrap_or((f, ""));
            match static_method(&format!("{path}.{class}"), m, a) {
                Some(v) => v,
                None => return Err(args),
            }
        }
    })
}

pub(super) fn eq(a: &Rc<Instance>, b: &Rc<Instance>) -> bool {
    if a.path() != b.path() {
        return false;
    }
    if a.is(SUBSET) {
        return ["_subset", "_superset"]
            .iter()
            .all(|k| py_eq(&a.get(k), &b.get(k)));
    }
    py_eq(&a.base(), &b.base())
}

/// `a < b` and the like.
pub(super) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    let (Obj::Inst(x), Obj::Inst(y)) = (a, b) else {
        return None;
    };
    if x.is(INTEGER_PARTITION) && y.is(INTEGER_PARTITION) {
        let key = |i: &Instance| {
            let mut p = parts(i);
            p.reverse();
            p
        };
        let (p, q) = (key(x), key(y));
        return Some(Obj::Bool(match op {
            CmpOp::Lt => p < q,
            CmpOp::Le => p <= q,
            CmpOp::Gt => p > q,
            CmpOp::Ge => p >= q,
        }));
    }
    if x.is(PARTITION) && y.is(PARTITION) {
        let sets = |i: &Instance| finite_set(blocks(i).into_iter().map(finite_set).collect());
        return match op {
            CmpOp::Lt | CmpOp::Le => Some(super::super::eval::order(
                op,
                &partition_sort_key(x, None),
                &partition_sort_key(y, None),
            )),
            // (Set.__gt__ and Set.__ge__)
            CmpOp::Gt => crate::sets::is_proper_superset(&sets(x), &sets(y)).map(Obj::Bool),
            CmpOp::Ge => crate::sets::is_superset(&sets(x), &sets(y)).map(Obj::Bool),
        };
    }
    None
}

pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if let Obj::Inst(i) = a
        && i.is(PARTITION)
        && matches!(op, Kind::Add | Kind::Sub)
        && index(b).is_some()
    {
        let n = as_int(b);
        let n = if op == Kind::Add { n } else { -&n };
        return Some(partition_add(i, &n));
    }
    None
}

pub(super) fn py_str(i: &Rc<Instance>) -> Option<String> {
    if i.is(PARTITION) {
        // StrPrinter._print_Partition
        let mut sets: Vec<Expr> = (i.args().iter())
            .map(|b| match b {
                Obj::Expr(e) => e.clone(),
                _ => not_ported("a Partition of this shape"),
            })
            .collect();
        compare::sorted_default(&mut sets);
        let sets: Vec<String> = sets.iter().map(crate::printing::str_of).collect();
        return Some(format!("Partition({})", sets.join(", ")));
    }
    i.is(INTEGER_PARTITION).then(|| format!("{:?}", parts(i)))
}

// ---------------------------------------------------------------------------
// KindDispatcher

const KIND_DISPATCHER: &str = "sympy.core.kind.KindDispatcher";

/// `Mul._kind_dispatcher` once `sympy.vector` is imported.
static MUL_KINDS: &str = "New_(1, 'sympy.core.kind.KindDispatcher', None, {'name': 'Mul_kind_dispatcher', 'doc': None, 'commutative': True, \
    '_dispatcher': New_(2, 'sympy.multipledispatch.dispatcher.Dispatcher', None, {'__name__': 'Mul_kind_dispatcher', 'name': 'Mul_kind_dispatcher', \
    'funcs': {(sympy.core.kind._NumberKind, sympy.matrices.kind.MatrixKind, ): Closure_(3, 'sympy.matrices.kind', 'num_mat_mul', 0, {}), \
    (sympy.matrices.kind.MatrixKind, sympy.core.kind._NumberKind, ): Ref_(3), \
    (sympy.matrices.kind.MatrixKind, sympy.matrices.kind.MatrixKind, ): Closure_(4, 'sympy.matrices.kind', 'mat_mat_mul', 0, {}), \
    (sympy.core.kind._NumberKind, sympy.vector.kind.VectorKind, ): Closure_(5, 'sympy.vector.kind', 'num_vec_mul', 0, {}), \
    (sympy.vector.kind.VectorKind, sympy.core.kind._NumberKind, ): Ref_(5)}, \
    'ordering': [(sympy.vector.kind.VectorKind, sympy.core.kind._NumberKind, ), \
    (sympy.core.kind._NumberKind, sympy.vector.kind.VectorKind, ), \
    (sympy.matrices.kind.MatrixKind, sympy.matrices.kind.MatrixKind, ), \
    (sympy.matrices.kind.MatrixKind, sympy.core.kind._NumberKind, ), \
    (sympy.core.kind._NumberKind, sympy.matrices.kind.MatrixKind, )], \
    '_cache': {}, 'doc': None})})";

/// `Mul._kind_dispatcher`.
pub fn kind_dispatcher(target: &str, name: &str) -> Option<Obj> {
    ((target, name) == ("sympy.core.mul.Mul", "_kind_dispatcher"))
        .then(|| crate::testing::parse_object(MUL_KINDS))
}

/// `dispatcher(*kinds)` of a `KindDispatcher`: that of `Mul`, the only one.
pub fn call_dispatcher(i: &Instance, args: &Args) -> Option<Obj> {
    if !i.is(KIND_DISPATCHER) {
        return None;
    }
    args.no_more_keywords();
    let kinds: Vec<_> = (args.pos.iter())
        .map(|k| {
            crate::kind::Kind::from_obj(k).unwrap_or_else(|| {
                let k = crate::parsing::objects::py_str(k, false);
                raise(ErrorKind::RuntimeError, format!("{k} is not a kind."))
            })
        })
        .collect();
    Some(crate::kind::product(kinds).to_obj())
}
