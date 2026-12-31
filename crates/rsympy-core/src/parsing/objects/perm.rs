//! `sympy.combinatorics.permutations`: `Permutation`, `Cycle` and
//! `AppliedPermutation`.

use rsympy_num::HashMap;
use rsympy_num::InOrder;
use std::cell::RefCell;

use rsympy_num::Int;

use crate::combinatorics::perm::{self as pm, Af, permutation};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers;

use super::super::calls;
use super::super::dispatch;
use super::super::eval::{Args, index, sympify_strict, type_error};
use super::super::routes::{as_int, expr, given};
use super::*;

/// `Permutation._af_new(af)`.
pub(super) fn af_obj(af: Af) -> Obj {
    Obj::Expr(permutation(af))
}

/// The array form of a `Permutation`.
pub(super) fn array_form(o: &Obj) -> Option<&[usize]> {
    match o {
        Obj::Expr(e) => e.permutation(),
        _ => None,
    }
}

/// The same for what must be one: `other.array_form`.
pub(super) fn af(o: &Obj) -> Af {
    match array_form(o) {
        Some(a) => a.to_vec(),
        None => attribute_error(o, "array_form"),
    }
}

pub(super) fn usizes(o: &Obj) -> Vec<usize> {
    items(o).iter().map(point).collect()
}

/// A point of a permutation, or another number that is not negative.
pub(super) fn point(o: &Obj) -> usize {
    match index(o).and_then(|i| i.as_usize()) {
        Some(i) => i,
        None => not_ported(format!("a {} as a point", type_name(o))),
    }
}

pub(super) fn points(v: &[usize]) -> Obj {
    Obj::list(v.iter().map(|&i| int(i as i64)).collect())
}

pub(super) fn point_obj(i: usize) -> Obj {
    int(i as i64)
}

fn big(o: Option<Obj>) -> Int {
    let o = required(o);
    index(&o).unwrap_or_else(|| not_ported(format!("a permutation by a {}", type_name(&o))))
}

fn whole(o: Option<Obj>) -> usize {
    point(&required(o))
}

// ---------------------------------------------------------------------------
// Cycle

/// The dict a `Cycle` is, in its order.
#[derive(Clone, Default)]
pub(super) struct Cycle(pub Vec<(usize, usize)>);

impl Cycle {
    pub(super) fn read(i: &Instance) -> Cycle {
        let Obj::Dict(d) = i.base() else {
            not_ported("a Cycle without its dict")
        };
        let d = d.borrow();
        Cycle(d.iter().map(|(k, v)| (point(k), point(v))).collect())
    }

    pub(super) fn object(&self) -> Obj {
        let d = (self.0.iter())
            .map(|&(k, v)| (point_obj(k), point_obj(v)))
            .collect();
        Obj::Inst(Instance::new(CYCLE, dict(d), vec![]))
    }

    pub(super) fn get(&self, k: usize) -> usize {
        self.0.iter().find(|p| p.0 == k).map_or(k, |p| p.1)
    }

    fn set(&mut self, k: usize, v: usize) {
        match self.0.iter_mut().find(|p| p.0 == k) {
            Some(p) => p.1 = v,
            None => self.0.push((k, v)),
        }
    }

    /// `Cycle(*args)` for one cycle.
    pub(super) fn one(args: &[Int]) -> Cycle {
        if args.iter().any(Int::is_negative) {
            value_error("negative integers are not allowed in a cycle.");
        }
        let args: Vec<usize> = (args.iter())
            .map(|i| i.as_usize().unwrap_or_else(|| not_ported("a huge point")))
            .collect();
        let mut sorted = args.clone();
        sorted.sort_unstable();
        if sorted.windows(2).any(|w| w[0] == w[1]) {
            value_error("All elements must be unique in a cycle.");
        }
        Cycle(
            (0..args.len())
                .map(|i| (args[i], args[(i + 1) % args.len()]))
                .collect(),
        )
    }

    /// `self(*other)`: `self`, then `other`.
    pub(super) fn then(&self, other: Cycle) -> Cycle {
        let mut rv = other;
        let images: Vec<usize> = self.0.iter().map(|&(_, v)| rv.get(v)).collect();
        for (&(k, _), v) in self.0.iter().zip(images) {
            rv.set(k, v);
        }
        rv
    }

    /// `Cycle(permutation)`.
    pub(super) fn of(a: &[usize]) -> Cycle {
        let mut out = Cycle::default();
        for c in pm::cyclic_form(a) {
            let c: Vec<Int> = c.iter().map(|&i| Int::from(i as i64)).collect();
            for (k, v) in out.then(Cycle::one(&c)).0 {
                out.set(k, v);
            }
        }
        out
    }

    pub(super) fn new(args: &[Obj]) -> Cycle {
        match args {
            [] => Cycle::default(),
            [o] if array_form(o).is_some() => Cycle::of(&af(o)),
            [Obj::Inst(i)] if i.is(CYCLE) => Cycle::read(i),
            _ => Cycle::one(&args.iter().map(as_int).collect::<Vec<_>>()),
        }
    }

    pub(super) fn size(&self) -> usize {
        self.0.iter().map(|p| p.0 + 1).max().unwrap_or(0)
    }

    /// `Cycle.list(size)`.
    pub(super) fn list(&self, size: Option<&Int>) -> Af {
        let size = match size {
            None if self.0.is_empty() => value_error("must give size for empty Cycle"),
            None => self.size(),
            Some(size) => {
                let moved = self.0.iter().filter(|p| p.0 != p.1).map(|p| p.0);
                let least = moved.max().unwrap_or(0) + 1;
                if size.is_negative() {
                    least
                } else {
                    least.max(size.as_usize().unwrap_or_else(|| not_ported("a huge size")))
                }
            }
        };
        rsympy_num::limit::room_of::<usize>(size);
        (0..size)
            .inspect(|_| rsympy_num::limit::tick())
            .map(|i| self.get(i))
            .collect()
    }

    fn text(&self) -> String {
        if self.0.is_empty() {
            return "()".to_string();
        }
        pm::cycles_text(&self.list(None))
    }
}

/// The array form of what a `Cycle` is, empty for `Cycle()`; `None` for
/// other objects.
pub(crate) fn cycle_array(o: &Obj) -> Option<Af> {
    match o {
        Obj::Inst(i) if i.is(CYCLE) => {
            let c = Cycle::read(i);
            Some(match c.0.is_empty() {
                true => Vec::new(),
                false => c.list(None),
            })
        }
        _ => None,
    }
}

/// `repr(o)` of a `Cycle` without the name.
pub(crate) fn cycle_text(o: &Obj) -> Option<String> {
    match o {
        Obj::Inst(i) if i.is(CYCLE) => Some(Cycle::read(i).text()),
        _ => None,
    }
}

pub(super) fn cycle_str(i: &Instance) -> String {
    Cycle::read(i).text().replace(',', "")
}

pub(super) fn cycle_repr(i: &Instance) -> String {
    format!("Cycle{}", Cycle::read(i).text())
}

pub(super) fn cycle_call(i: &Instance, args: &Args) -> Obj {
    Cycle::read(i).then(Cycle::new(&args.pos)).object()
}

pub(super) fn cycle_item(i: &Instance, k: &Obj) -> Obj {
    if let Some(k) = index(k).and_then(|k| k.as_usize()) {
        return point_obj(Cycle::read(i).get(k));
    }
    Obj::Int(as_int(k))
}

fn cycle_method(i: &Rc<Instance>, name: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "list" => {
            let [size] = args.bind(["size"], 0);
            let size = given(size).map(|s| as_int(&s));
            points(&Cycle::read(i).list(size.as_ref()))
        }
        "copy" => Cycle::read(i).object(),
        "keys" => points(&Cycle::read(i).0.iter().map(|p| p.0).collect::<Vec<_>>()),
        "items" => {
            let pair = |p: &(usize, usize)| Obj::tuple(vec![point_obj(p.0), point_obj(p.1)]);
            Obj::list(Cycle::read(i).0.iter().map(pair).collect())
        }
        "values" => points(&Cycle::read(i).0.iter().map(|p| p.1).collect::<Vec<_>>()),
        _ => return None,
    })
}

pub(super) fn method(i: &Rc<Instance>, name: &str, mut args: Args) -> Option<Obj> {
    cycle_method(i, name, &mut args)
}

// ---------------------------------------------------------------------------
// Permutation

/// `is_sequence(o)`.
fn is_sequence(o: &Obj) -> bool {
    match o {
        Obj::List(_) | Obj::Tuple(_) | Obj::PyRange(..) => true,
        Obj::Expr(e) => e.is_cls(C::Tuple),
        _ => false,
    }
}

/// `int(i)`.
pub(super) fn to_int(o: &Obj) -> Int {
    index(o).unwrap_or_else(|| match o {
        Obj::Float(x) => Int::from(*x as i64),
        o => not_ported(format!("int() of a {} in a permutation", type_name(o))),
    })
}

/// `Permutation(*args, size=size)`.
pub(super) fn new(args: &[Obj], size: Option<Obj>) -> Af {
    let size = given(size).map(|s| to_int(&s));
    let fits = |n: usize| (size.as_ref()).is_none_or(|s| *s >= n as i64);
    let a = match args {
        [] => {
            let n = size.unwrap_or(Int::ZERO);
            return pm::identity(crate::py::repeats(&n));
        }
        [a] => a,
        _ => return Cycle::new(args).list(size.as_ref()),
    };
    if let Some(a) = array_form(a) {
        if size.is_none() || size == Some(Int::from(a.len() as i64)) {
            return a.to_vec();
        }
        return new(&[points(a)], size.map(Obj::Int));
    }
    if let Obj::Inst(i) = a
        && i.is(CYCLE)
    {
        return Cycle::read(i).list(size.as_ref());
    }
    if !is_sequence(a) {
        let Some(i) = index(a) else {
            if matches!(a, Obj::Set(_) | Obj::Str(_) | Obj::Dict(_) | Obj::None) {
                type_error("unsupported operand type(s) for +");
            }
            not_ported(format!("Permutation of a {}", type_name(a)));
        };
        let n = &i + &Int::ONE;
        if size.as_ref().is_some_and(|s| n > *s) {
            value_error(format!("size is too small when max is {i}"));
        }
        return pm::identity(crate::py::repeats(&n));
    }
    let args = items(a);
    let nested = args.iter().filter(|x| is_sequence(x)).count();
    if nested != 0 && nested != args.len() {
        value_error(
            "Permutation argument must be a list of ints, a list of lists, Permutation or Cycle.",
        );
    }
    let mut form = if nested > 0 {
        let mut c = Cycle::default();
        for ci in &args {
            let ci: Vec<Int> = items(ci).iter().map(to_int).collect();
            c = c.then(Cycle::one(&ci));
        }
        c.list(None)
    } else {
        let args: Vec<Int> = args.iter().map(to_int).collect();
        let mut sorted = args.clone();
        sorted.in_order();
        if sorted.windows(2).any(|w| w[0] == w[1]) {
            value_error("there were repeated elements.");
        }
        if !(sorted.iter().enumerate()).all(|(i, x)| *x == i as i64) {
            value_error(format!(
                "Integers 0 through {} must be present.",
                sorted[sorted.len() - 1]
            ));
        }
        if !args.is_empty() && !fits(args.len()) {
            value_error("max element should not exceed the size");
        }
        args.iter().map(|i| i.as_usize().expect("small")).collect()
    };
    if let Some(size) = size.and_then(|s| s.as_usize()) {
        form.extend(form.len()..size);
    }
    form
}

/// `perm.apply(x)`.
fn apply(e: &Expr, i: &Obj) -> Obj {
    expr(pm::apply(e, &sympify_strict(i)))
}

/// `AppliedPermutation(perm, x)`.
fn new_applied(args: &mut Args) -> Obj {
    let [p, x, evaluate] = args.bind(["perm", "x", "evaluate"], 2);
    let evaluate = given(evaluate).map_or_else(crate::ctx::evaluate, |e| e.truthy());
    let (p, x) = (sympify_strict(&required(p)), sympify_strict(&required(x)));
    expr(pm::applied(&p, &x, evaluate))
}

/// `p(*i)`.
pub(super) fn call_perm(e: &Expr, args: &Args) -> Obj {
    let a = e.permutation().expect("a Permutation");
    match args.pos.as_slice() {
        [i] => {
            let list = matches!(
                i,
                Obj::List(_) | Obj::Tuple(_) | Obj::Str(_) | Obj::Set(_) | Obj::Dict(_)
            ) || matches!(i, Obj::Expr(e) if e.is_cls(C::Tuple));
            if !list {
                let i = as_int(i);
                let k = i.as_usize().filter(|k| *k <= a.len());
                return match k {
                    None => type_error(format!(
                        "{i} should be an integer between 0 and {}",
                        a.len() as i64 - 1
                    )),
                    Some(k) if k == a.len() => {
                        raise(ErrorKind::IndexError, "list index out of range")
                    }
                    Some(k) => point_obj(a[k]),
                };
            }
            if !matches!(i, Obj::List(_) | Obj::Tuple(_) | Obj::Str(_) | Obj::Expr(_)) {
                not_ported(format!("a permutation of a {}", type_name(i)));
            }
            let i = items(i);
            if i.len() != a.len() {
                type_error(format!("the argument should have the length {}.", a.len()));
            }
            Obj::list(a.iter().map(|&j| i[j].clone()).collect())
        }
        [] => {
            // Permutation(Cycle(), size=self.size)
            let b = Cycle::default().list(Some(&Int::from(a.len() as i64)));
            af_obj(pm::mul(a, &b))
        }
        pos => {
            let c = Cycle::new(pos).list(Some(&Int::from(a.len() as i64)));
            af_obj(pm::mul(a, &c))
        }
    }
}

fn lists(v: Vec<Vec<usize>>) -> Obj {
    Obj::list(v.iter().map(|c| points(c)).collect())
}

fn maybe_perm(a: Option<Af>) -> Obj {
    a.map_or(Obj::None, af_obj)
}

fn max_moved(a: &[usize], name: &str) -> usize {
    let moved = pm::support(a);
    let empty = || value_error(format!("{name}() iterable argument is empty"));
    match name {
        _ if a.is_empty() => 0,
        "max" => moved.last().copied().unwrap_or_else(empty),
        _ => moved.first().copied().unwrap_or_else(empty),
    }
}

/// `runs(seq)`.
fn runs(a: &[usize]) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    for &x in a {
        match out.last_mut() {
            Some(run) if *run.last().expect("not empty") < x => run.push(x),
            _ => out.push(vec![x]),
        }
    }
    out
}

thread_local! {
    /// The permutations whose `_rank` is set, by their address.
    static RANKED: RefCell<HashMap<usize, (Expr, Int)>> = RefCell::default();
    /// Those whose `_cyclic_form` is set.
    static CYCLIC: RefCell<HashMap<usize, Expr>> = RefCell::default();
}

/// `e._rank = rank`.
fn ranked(e: &Expr, rank: Int) {
    RANKED.with_borrow_mut(|r| r.insert(e.address(), (e.clone(), rank)));
}

/// `Permutation.print_cyclic`.
pub(super) fn print_cyclic() -> Obj {
    crate::ctx::print_cyclic().map_or(Obj::None, Obj::Bool)
}

/// An attribute of a `Permutation` that is no attribute of every `Basic`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let a = e.permutation()?;
    let odd = || pm::parity(a) == 1;
    Some(match name {
        "array_form" | "_array_form" => points(a),
        "size" | "_size" => point_obj(a.len()),
        "cyclic_form" => {
            CYCLIC.with_borrow_mut(|c| c.insert(e.address(), e.clone()));
            lists(pm::cyclic_form(a))
        }
        "full_cyclic_form" => lists(pm::full_cyclic_form(a)),
        "_rank" => RANKED.with_borrow(|r| match r.get(&e.address()) {
            Some((_, r)) => Obj::Int(r.clone()),
            None => Obj::None,
        }),
        "_cyclic_form" if CYCLIC.with_borrow(|c| c.contains_key(&e.address())) => {
            lists(pm::cyclic_form(a))
        }
        "_cyclic_form" | "_cycle_structure" => Obj::None,
        "print_cyclic" => print_cyclic(),
        "_hashable_content" | "copy" => {
            Obj::Method(Rc::new((Obj::Expr(e.clone()), name.to_string())))
        }
        "is_Permutation" => Obj::Bool(true),
        "is_even" => Obj::Bool(!odd()),
        "is_odd" => Obj::Bool(odd()),
        "is_Singleton" => Obj::Bool(a.len() == 1),
        "is_Empty" => Obj::Bool(a.is_empty()),
        "is_identity" | "is_Identity" => Obj::Bool(pm::is_identity(a)),
        "cardinality" => Obj::Int(pm::factorial(a.len())),
        "cycles" => point_obj(pm::full_cyclic_form(a).len()),
        "cycle_structure" => dict(
            (pm::cycle_structure(a).iter())
                .map(|&(k, v)| (point_obj(k), point_obj(v)))
                .collect(),
        ),
        _ => return None,
    })
}

pub(super) const STATIC: &[&str] = &[
    "rmul",
    "rmul_with_af",
    "from_sequence",
    "unrank_nonlex",
    "unrank_trotterjohnson",
    "unrank_lex",
    "josephus",
    "from_inversion_vector",
    "random",
    "_af_new",
];

/// A static or class method of `Permutation`.
fn static_method(name: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "rmul" => {
            let mut rv = match args.pos.first() {
                Some(first) => first.clone(),
                None => raise(ErrorKind::IndexError, "tuple index out of range"),
            };
            for x in &args.pos[1..] {
                rv = super::super::eval::binop(Kind::Mult, x, &rv);
            }
            rv
        }
        "rmul_with_af" => {
            let forms: Vec<Af> = args.pos.iter().map(af).collect();
            let forms: Vec<&[usize]> = forms.iter().map(|a| &a[..]).collect();
            af_obj(pm::rmuln(&forms))
        }
        "_af_new" => {
            let [a] = args.bind(["perm"], 1);
            let a = usizes(&required(a));
            // (no check in SymPy: the first use of it runs past the list)
            if a.iter().any(|&i| i >= a.len()) {
                raise(ErrorKind::IndexError, "list index out of range")
            }
            af_obj(a)
        }
        "from_sequence" => {
            let [i, key] = args.bind(["i", "key"], 1);
            let key = given(key);
            let i = required(i);
            // (`zip(i, range(len(i)))`: the points of a Cycle against the
            // length of its dict)
            let len = match &i {
                Obj::Inst(c) if c.is(CYCLE) => Cycle::read(c).0.len(),
                _ => usize::MAX,
            };
            let i: Vec<Obj> = items(&i).into_iter().take(len).collect();
            let keys: Vec<Obj> = (i.iter())
                .map(|x| match &key {
                    None => x.clone(),
                    Some(f) => super::super::eval::call(f, vec![x.clone()], vec![]),
                })
                .collect();
            let mut order: Vec<usize> = (0..i.len()).collect();
            // (equal items go by their places, which are in order)
            crate::compare::py_sort_by(&mut order, |&a, &b| {
                dispatch::binary("<", &keys[a], &keys[b]).truthy()
            });
            af_obj(pm::invert(&order))
        }
        "unrank_nonlex" => {
            let [n, r] = args.bind(["n", "r"], 2);
            af_obj(pm::unrank_nonlex(whole(n), &big(r)))
        }
        "unrank_trotterjohnson" => {
            let [n, r] = args.bind(["size", "rank"], 2);
            af_obj(pm::unrank_trotterjohnson(whole(n), &big(r)))
        }
        "unrank_lex" => {
            let [n, r] = args.bind(["size", "rank"], 2);
            af_obj(pm::unrank_lex(whole(n), &big(r)))
        }
        "josephus" => {
            let [m, n, s] = args.bind(["m", "n", "s"], 2);
            let (m, n) = (small(&required(m)) - 1, whole(n));
            let s = s.map_or(1, |s| small(&s));
            let mut q: std::collections::VecDeque<usize> = (0..n).collect();
            let mut perm = Vec::new();
            while q.len() as i64 > s.max(1) {
                let by = (m.max(0) as usize) % q.len();
                q.rotate_left(by);
                perm.extend(q.pop_front());
            }
            perm.extend(q);
            af_obj(perm)
        }
        "from_inversion_vector" => {
            let [v] = args.bind(["inversion"], 1);
            let v: Vec<i64> = items(&required(v)).iter().map(small).collect();
            af_obj(pm::from_inversion_vector(&v))
        }
        "random" => {
            let [n] = args.bind(["n"], 1);
            let mut a = pm::identity(point(&required(n)));
            // random.shuffle
            for i in (1..a.len()).rev() {
                let j = crate::ctx::with_py_random(|r| r.randbelow(&Int::from(i as i64 + 1)));
                a.swap(i, j.as_usize().expect("an index"));
            }
            af_obj(a)
        }
        _ => return None,
    })
}

/// A method of the `Permutation` `e`.
pub(super) fn perm_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if STATIC.contains(&name) {
        return static_method(name, &mut args).expect("a static method");
    }
    let a = e.permutation().expect("a Permutation");
    let args = &mut args;
    let other = |args: &mut Args| {
        let [x] = args.bind(["other"], 1);
        af(&required(x))
    };
    match name {
        "copy" => af_obj(a.to_vec()),
        "list" => {
            let [size] = args.bind(["size"], 0);
            let mut rv = a.to_vec();
            if let Some(size) = given(size) {
                let size = small(&size);
                if size > a.len() as i64 {
                    rv.extend(a.len()..size as usize);
                } else {
                    while rv.last().is_some_and(|&x| x == rv.len() - 1) {
                        rv.pop();
                    }
                }
            }
            points(&rv)
        }
        "support" => points(&pm::support(a)),
        "mul_inv" => af_obj(pm::rmul(&pm::invert(a), &other(args))),
        "commutes_with" => Obj::Bool(pm::commutes(a, &other(args))),
        "transpositions" => Obj::list(
            (pm::transpositions(a).iter())
                .map(|&(x, y)| Obj::tuple(vec![point_obj(x), point_obj(y)]))
                .collect(),
        ),
        "atoms" => {
            let [] = args.bind([], 0);
            Obj::set(ints(a.iter().map(|&i| i as i64)))
        }
        "apply" => {
            let [i] = args.bind(["i"], 1);
            apply(e, &required(i))
        }
        "_hashable_content" => {
            args.bind([], 0);
            Obj::tuple(ints(a.iter().map(|&i| i as i64)))
        }
        "next_lex" => maybe_perm(pm::next_lex(a)),
        "rank_nonlex" => {
            let [inv] = args.bind(["inv_perm"], 0);
            Obj::Int(pm::rank_nonlex(a, given(inv).map(|v| usizes(&v))))
        }
        "next_nonlex" => maybe_perm(pm::next_nonlex(a)),
        "rank" => {
            let [] = args.bind([], 0);
            let rank = pm::rank(a);
            ranked(e, rank.clone());
            Obj::Int(rank)
        }
        "parity" => point_obj(pm::parity(a)),
        "ascents" => points(
            &(0..a.len().saturating_sub(1))
                .filter(|&i| a[i] < a[i + 1])
                .collect::<Vec<_>>(),
        ),
        "descents" => points(&descents(a)),
        "max" | "min" => point_obj(max_moved(a, name)),
        "inversions" => point_obj(pm::inversions(a)),
        "commutator" => af_obj(pm::commutator(a, &other(args))),
        "signature" => int(1 - 2 * pm::parity(a) as i64),
        "order" => {
            let o = pm::order(a);
            if pm::is_identity(a) {
                return Obj::Int(o);
            }
            expr(Expr::integer(o))
        }
        "length" => point_obj(pm::support(a).len()),
        "index" => point_obj(descents(a).iter().sum()),
        "runs" => lists(runs(a)),
        "inversion_vector" => {
            if a.is_empty() {
                // [0]*(-1) is empty, and so is range(-1)
                return points(&[]);
            }
            points(
                &(0..a.len() - 1)
                    .map(|i| a[i + 1..].iter().filter(|&&x| x < a[i]).count())
                    .collect::<Vec<_>>(),
            )
        }
        "rank_trotterjohnson" => Obj::Int(pm::rank_trotterjohnson(a)),
        "next_trotterjohnson" => maybe_perm(pm::next_trotterjohnson(a)),
        "get_precedence_distance" => int(pm::precedence_distance(a, &other(args))),
        "get_adjacency_distance" => int(pm::adjacency_distance(a, &other(args))),
        "get_positional_distance" => point_obj(pm::positional_distance(a, &other(args))),
        "resize" => {
            let [n] = args.bind(["n"], 1);
            af_obj(pm::resize(a, whole(n)))
        }
        "get_precedence_matrix" | "get_adjacency_matrix" => {
            // zeros(self.size), then a one for each pair in order
            let mut m = vec![vec![Obj::Int(Int::ZERO); a.len()]; a.len()];
            for i in 0..a.len() {
                let last = if name == "get_adjacency_matrix" {
                    i + 1
                } else {
                    a.len() - 1
                };
                for j in (i + 1)..=last.min(a.len() - 1) {
                    m[a[i]][a[j]] = Obj::Int(Int::ONE);
                }
            }
            let rows = Obj::list(m.into_iter().map(Obj::list).collect());
            let class = "sympy.matrices.dense.MutableDenseMatrix";
            dispatch::call(&dispatch::object(class, true), vec![rows], vec![])
        }
        _ => {
            if !calls::has_method(name) {
                calls::check_attribute(e, name);
                not_ported(format!("the method Permutation.{name}"));
            }
            let args = std::mem::replace(
                args,
                Args {
                    name: String::new(),
                    pos: vec![],
                    kw: vec![],
                },
            );
            calls::call_method(&Obj::Expr(e.clone()), name, args)
        }
    }
}

fn descents(a: &[usize]) -> Vec<usize> {
    (0..a.len().saturating_sub(1))
        .filter(|&i| a[i] > a[i + 1])
        .collect()
}

/// An operator with a `Permutation`; `None` if it has none for the other.
pub(super) fn binop(op: Kind, x: &Obj, y: &Obj) -> Option<Obj> {
    if let Some(a) = array_form(x) {
        match op {
            Kind::Mult => {
                if let Some(b) = array_form(y) {
                    return Some(af_obj(pm::mul(a, b)));
                }
                attribute_error(y, "array_form")
            }
            Kind::Pow => {
                if array_form(y).is_some() {
                    raise(
                        ErrorKind::NotImplementedError,
                        "p**p is not defined; do you mean p^p (conjugate)?",
                    );
                }
                return Some(af_obj(pm::pow(a, &to_int(y))));
            }
            Kind::BitXor => match array_form(y) {
                Some(h) => return Some(af_obj(pm::conjugate(a, h))),
                None => attribute_error(y, "size"),
            },
            Kind::Add | Kind::Sub => {
                let n = index(y)?;
                let n = if op == Kind::Add { n } else { -&n };
                let r = &pm::rank(a) + &n;
                let r = r.py_mod(&pm::factorial(a.len())).expect("not zero");
                let p = af_obj(pm::unrank_lex(a.len(), &r));
                if let Obj::Expr(e) = &p {
                    ranked(e, r);
                }
                return Some(p);
            }
            _ => return None,
        }
    }
    let b = array_form(y)?;
    match op {
        Kind::Mult => {
            let a = new(std::slice::from_ref(x), None);
            Some(af_obj(pm::mul(&a, b)))
        }
        Kind::BitXor => {
            if index(x).is_none() {
                raise(
                    ErrorKind::NotImplementedError,
                    "i^p = p(i) when i is an integer",
                );
            }
            let args = Args {
                name: String::new(),
                pos: vec![x.clone()],
                kw: vec![],
            };
            match y {
                Obj::Expr(e) => Some(call_perm(e, &args)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn unary(op: Kind, e: &Expr) -> Obj {
    match op {
        Kind::Invert => af_obj(pm::invert(e.permutation().expect("a Permutation"))),
        _ => type_error("bad operand type for unary operator: 'Permutation'"),
    }
}

pub(super) fn eq(a: &Obj, b: &Obj) -> bool {
    match (a, b) {
        (Obj::Expr(a), Obj::Expr(b)) => numbers::py_eq(a, b),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// functions

/// A function or class of the module, by its name there.
pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(method) = name.strip_prefix("Permutation.") {
        if let Some(v) = static_method(method, &mut args) {
            return Ok(v);
        }
        if !args.pos.is_empty()
            && let Obj::Expr(e) = args.pos.remove(0)
            && e.permutation().is_some()
        {
            return Ok(perm_method(&e, method, args));
        }
        not_ported(format!("the function Permutation.{method}"));
    }
    let args = &mut args;
    Ok(match name {
        "Permutation" => {
            let size = args.take("size");
            if let ([p], Obj::None) = (&args.pos[..], given(size.clone()).unwrap_or(Obj::None))
                && array_form(p).is_some()
            {
                return Ok(p.clone());
            }
            af_obj(new(&args.pos, size))
        }
        "Cycle" => {
            args.no_more_keywords();
            Cycle::new(&args.pos).object()
        }
        "AppliedPermutation" => new_applied(args),
        "_af_new" => return Ok(static_method("_af_new", args).expect("known")),
        "_af_rmul" => {
            let [a, b] = args.bind(["a", "b"], 2);
            points(&pm::rmul(&usizes(&required(a)), &usizes(&required(b))))
        }
        "_af_rmuln" => {
            let forms: Vec<Af> = args.pos.iter().map(usizes).collect();
            let forms: Vec<&[usize]> = forms.iter().map(|a| &a[..]).collect();
            points(&pm::rmuln(&forms))
        }
        "_af_parity" => {
            let [a] = args.bind(["pi"], 1);
            let a = usizes(&required(a));
            if a.iter().any(|&i| i >= a.len()) {
                raise(ErrorKind::IndexError, "list index out of range")
            }
            point_obj(pm::parity(&a))
        }
        "_af_invert" => {
            let [a] = args.bind(["a"], 1);
            points(&pm::invert(&usizes(&required(a))))
        }
        "_af_pow" => {
            let [a, n] = args.bind(["a", "n"], 2);
            points(&pm::pow(&usizes(&required(a)), &big(n)))
        }
        "_af_commutes_with" => {
            let [a, b] = args.bind(["a", "b"], 2);
            Obj::Bool(pm::commutes(&usizes(&required(a)), &usizes(&required(b))))
        }
        _ => not_ported(format!("the function {name}")),
    })
}
