//! The objects of `combinatorics.free_groups`.

use std::cell::RefCell;
use std::collections::HashMap;

use rsympy_num::Int;

use crate::combinatorics::fp;
use crate::combinatorics::free::{self, Free, FreeGroup, W};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers;

use super::super::dispatch;
use super::super::eval::{Args, py_eq};
use super::super::instance::{MadeClass, class_path};
use super::super::routes::{as_int, expr, flag, given};
use super::perm::point_obj;
use super::*;

pub(super) const GROUP: &str = "sympy.combinatorics.free_groups.FreeGroup";
pub(super) const ELEMENT: &str = "sympy.combinatorics.free_groups.FreeGroupElement";

thread_local! {
    /// `_free_group_cache`: the group for each tuple of symbols.
    static GROUPS: RefCell<Vec<Rc<Instance>>> = RefCell::default();
}

/// Empties the cache.
pub(in super::super) fn forget() {
    GROUPS.with(|g| g.borrow_mut().clear());
}

/// What is kept with a `FreeGroup` object: the group of the port, and the
/// objects of the words that were met.
pub(super) struct Space {
    pub free: Free,
    /// `generators`.
    pub gens: Vec<W>,
    words: RefCell<HashMap<*const free::Word, (W, Obj)>>,
}

/// Whether the object is a `FreeGroup` or a word.
pub(super) fn ours(i: &Instance) -> bool {
    i.is(GROUP) || is_word(i)
}

pub(super) fn is_word(i: &Instance) -> bool {
    matches!(i.class(), Obj::MadeClass(c) if c.bases[0] == ELEMENT)
}

/// The space of a `FreeGroup` object.
pub(super) fn space(i: &Rc<Instance>) -> Rc<Space> {
    i.cached(|| {
        let symbols: Vec<Expr> = (items(&i.get("symbols")).into_iter())
            .map(|s| match s {
                Obj::Expr(e) if e.is_a(Tag::Symbol) => e,
                o => not_ported(format!("a free group on a {}", type_name(&o))),
            })
            .collect();
        GROUPS.with(|g| {
            let mut g = g.borrow_mut();
            if !g.iter().any(|x| Rc::ptr_eq(x, i)) {
                g.push(i.clone());
            }
        });
        let free = Rc::new(FreeGroup { symbols });
        let space = Space {
            gens: fp::generators(&free),
            free,
            words: RefCell::default(),
        };
        for (w, o) in space.gens.iter().zip(items(&i.get("generators"))) {
            space.keep(w, o);
        }
        space
    })
}

/// The object for a group.
pub(super) fn group_for(free: &Free) -> Rc<Instance> {
    let known = GROUPS.with(|g| {
        (g.borrow().iter())
            .find(|i| {
                let symbols = items(&i.get("symbols"));
                symbols.len() == free.rank()
                    && (symbols.iter().zip(&free.symbols))
                        .all(|(a, b)| matches!(a, Obj::Expr(a) if a == b))
            })
            .cloned()
    });
    known.unwrap_or_else(|| new_group(&free.symbols))
}

fn new_group(symbols: &[Expr]) -> Rc<Instance> {
    if (symbols.iter()).any(|s| s.name().is_some_and(|n| ATTRIBUTES.contains(&n))) {
        not_ported("a free group on a symbol with the name of an attribute");
    }
    let class = Rc::new(MadeClass {
        name: "FreeGroupElement".to_string(),
        bases: vec![ELEMENT.to_string()],
        attributes: RefCell::default(),
    });
    let dtype = Obj::MadeClass(class.clone());
    let i = Instance::new(
        GROUP,
        Obj::None,
        vec![
            ("_rank", point_obj(symbols.len())),
            ("dtype", dtype.clone()),
        ],
    );
    (class.attributes.borrow_mut()).push(("group".to_string(), Obj::Inst(i.clone())));
    let gens: Vec<Obj> = (symbols.iter())
        .map(|s| new_word(&dtype, vec![(expr(s.clone()), Int::ONE)]))
        .collect();
    let symbols = symbols.iter().cloned().map(Obj::Expr).collect();
    i.set("symbols", Obj::tuple(symbols));
    i.set("generators", Obj::tuple(gens.clone()));
    i.set("_gens_set", Obj::Set(Rc::new(gens)));
    space(&i);
    i
}

fn new_word(dtype: &Obj, v: Vec<(Obj, Int)>) -> Obj {
    let base = v
        .into_iter()
        .map(|(s, e)| Obj::tuple(vec![s, Obj::Int(e)]))
        .collect();
    Obj::Inst(Instance::of(dtype.clone(), Obj::tuple(base), vec![]))
}

/// The group object of a word.
pub(super) fn group_of(i: &Instance) -> Rc<Instance> {
    let Obj::MadeClass(c) = i.class() else {
        not_ported("a word without a group");
    };
    let attributes = c.attributes.borrow();
    match attributes.iter().find(|a| a.0 == "group") {
        Some((_, Obj::Inst(g))) if g.is(GROUP) => g.clone(),
        _ => not_ported("a word of this group"),
    }
}

impl Space {
    fn keep(&self, w: &W, o: Obj) {
        (self.words.borrow_mut()).insert(Rc::as_ptr(w), (w.clone(), o));
    }

    /// The word of an object.
    pub fn word(&self, i: &Rc<Instance>) -> W {
        let w = i.cached(|| {
            let v = (i.args().iter())
                .map(|s| match &items(s)[..] {
                    [Obj::Expr(s), e] => {
                        let k = self.free.symbols.iter().position(|x| x == s);
                        let k = k.unwrap_or_else(|| not_ported("a word with a foreign symbol"));
                        (k, small(e))
                    }
                    _ => not_ported("a word of this shape"),
                })
                .collect();
            free::word(v)
        });
        let w = (*w).clone();
        let known = self.words.borrow().contains_key(&Rc::as_ptr(&w));
        if !known {
            self.keep(&w, Obj::Inst(i.clone()));
        }
        w
    }
}

/// The object of a word of the group `g`: the one it came from, if it did.
pub(super) fn word_obj(g: &Rc<Instance>, w: &W) -> Obj {
    let space = space(g);
    let known = (space.words.borrow().get(&Rc::as_ptr(w))).map(|p| p.1.clone());
    known.unwrap_or_else(|| {
        let v = (w.0.iter())
            .map(|&(k, e)| (expr(space.free.symbols[k].clone()), Int::from(e)))
            .collect();
        let o = new_word(&g.get("dtype"), v);
        if let Obj::Inst(i) = &o {
            i.cached(|| w.clone());
        }
        space.keep(w, o.clone());
        o
    })
}

/// The generators `v` of the group `g` are the objects it has for them.
pub(super) fn bind_generators(g: &Rc<Instance>, v: &[W]) {
    let s = space(g);
    for (w, o) in v.iter().zip(items(&g.get("generators"))) {
        if s.gens.contains(w) {
            s.keep(w, o);
        }
    }
}

/// The word of the object `o`, and its group; `None` if it is no word.
pub(super) fn word(o: &Obj) -> Option<(Rc<Instance>, W)> {
    match o {
        Obj::Inst(i) if is_word(i) => {
            let g = group_of(i);
            let w = space(&g).word(i);
            Some((g, w))
        }
        _ => None,
    }
}

/// The word of `o`, an element of `g`.
pub(super) fn word_in(g: &Rc<Instance>, o: &Obj) -> Option<W> {
    word(o).filter(|(h, _)| Rc::ptr_eq(g, h)).map(|p| p.1)
}

/// The names of what a `FreeGroup` has apart from its symbols.
const ATTRIBUTES: &[&str] = &[
    "center",
    "clone",
    "contains",
    "dtype",
    "elements",
    "generators",
    "identity",
    "index",
    "is_FreeGroup",
    "is_PermutationGroup",
    "is_abelian",
    "is_associative",
    "is_group",
    "order",
    "rank",
    "relators",
    "symbols",
];

/// `_parse_symbols(symbols)`.
fn parse_symbols(o: &Obj) -> Vec<Expr> {
    let exprs = |v: Vec<Obj>| -> Vec<Expr> {
        v.into_iter()
            .map(|s| match s {
                Obj::Expr(e) => e,
                _ => not_ported("symbols() of nested names"),
            })
            .collect()
    };
    let symbols = |o: Obj| {
        let f = dispatch::object("sympy.core.symbol.symbols", false);
        let seq = ("seq".to_string(), Obj::Bool(true));
        items(&dispatch::call(&f, vec![o], vec![seq]))
    };
    if !matches!(o, Obj::Expr(_) | Obj::Inst(_)) && !o.truthy() {
        return vec![];
    }
    match o {
        Obj::Str(_) => exprs(symbols(o.clone())),
        Obj::Expr(e) if e.is_a(Tag::Expr) => vec![e.clone()],
        Obj::List(_) | Obj::Tuple(_) => {
            let v = items(o);
            if v.iter().all(|x| matches!(x, Obj::Str(_))) {
                let f = dispatch::object("sympy.core.symbol.symbols", false);
                return exprs(items(&dispatch::call(&f, vec![o.clone()], vec![])));
            }
            if v.iter()
                .all(|x| matches!(x, Obj::Expr(e) if e.is_a(Tag::Expr)))
            {
                return exprs(v);
            }
            value_error("The type of `symbols` must be one of the following")
        }
        Obj::Expr(e) if e.is_cls(C::Tuple) => not_ported("a free group on a Tuple"),
        Obj::Inst(_) | Obj::Set(_) | Obj::Dict(_) => {
            not_ported(format!("a free group on a {}", type_name(o)))
        }
        _ => value_error("The type of `symbols` must be one of the following"),
    }
}

fn group_on(o: &Obj) -> Rc<Instance> {
    let symbols = parse_symbols(o);
    group_for(&Rc::new(FreeGroup { symbols }))
}

fn sympy_int(i: i64) -> Obj {
    expr(Expr::integer(Int::from(i)))
}

fn infinite_or_one(one: bool) -> Obj {
    if one {
        sympy_int(1)
    } else {
        expr(numbers::s::infinity())
    }
}

fn letter_expr(g: &FreeGroup, c: usize) -> Obj {
    let s = &g.symbols[c / 2];
    expr(if c.is_multiple_of(2) {
        s.clone()
    } else {
        crate::ops::neg(s)
    })
}

/// A list of words.
pub(super) fn words_obj(g: &Rc<Instance>, v: &[W]) -> Obj {
    Obj::list(v.iter().map(|w| word_obj(g, w)).collect())
}

fn set(v: Vec<Obj>) -> Obj {
    Obj::Set(Rc::new(v))
}

pub(super) fn attribute(i: &Rc<Instance>, name: &str) -> Option<Obj> {
    if i.is(GROUP) {
        let s = space(i);
        let rank = s.free.rank();
        return Some(match name {
            "rank" => point_obj(rank),
            "is_abelian" => Obj::Bool(rank < 2),
            "is_associative" | "is_group" | "is_FreeGroup" => Obj::Bool(true),
            "is_PermutationGroup" => Obj::Bool(false),
            "relators" => Obj::list(vec![]),
            "identity" => word_obj(i, &free::identity()),
            "elements" if rank == 0 => set(vec![word_obj(i, &free::identity())]),
            "elements" => {
                value_error("Group contains infinitely many elements, hence cannot be represented")
            }
            _ => return None,
        });
    }
    let (g, w) = word(&Obj::Inst(i.clone()))?;
    let s = space(&g);
    Some(match name {
        "group" => Obj::Inst(g),
        "is_assoc_word" => Obj::Bool(true),
        "is_identity" => Obj::Bool(w.is_identity()),
        "array_form" => i.base(),
        "letter_form" => Obj::tuple(
            w.letters()
                .iter()
                .map(|&c| letter_expr(&s.free, c))
                .collect(),
        ),
        "letter_form_elm" => Obj::list(
            (w.letters().iter())
                .map(|&c| word_obj(&g, &free::letter(c)))
                .collect(),
        ),
        "ext_rep" => Obj::tuple(items(&i.base()).iter().flat_map(items).collect()),
        _ => return None,
    })
}

pub(super) fn method(i: &Rc<Instance>, name: &str, mut args: Args) -> Option<Obj> {
    let args = &mut args;
    if i.is(GROUP) {
        let s = space(i);
        return Some(match name {
            "order" => infinite_or_one(s.free.rank() == 0),
            "center" => set(vec![word_obj(i, &free::identity())]),
            "contains" => {
                let [g] = args.bind(["g"], 1);
                Obj::Bool(word_in(i, &required(g)).is_some())
            }
            "clone" => {
                let [v] = args.bind(["symbols"], 0);
                let v = v.filter(|v| v.truthy()).unwrap_or_else(|| i.get("symbols"));
                Obj::Inst(group_on(&v))
            }
            "index" => {
                let [g] = args.bind(["gen"], 1);
                match word_in(i, &required(g)) {
                    None => value_error("expected a generator of the Free Group"),
                    Some(w) => match s.gens.iter().position(|g| *g == w) {
                        Some(k) => point_obj(k),
                        None => value_error("tuple.index(x): x not in tuple"),
                    },
                }
            }
            "__getnewargs__" => Obj::tuple(vec![i.get("symbols")]),
            "__getstate__" => Obj::None,
            _ => return None,
        });
    }
    let (g, w) = word(&Obj::Inst(i.clone()))?;
    let s = space(&g);
    let new = |w: W| word_obj(&g, &w);
    let count = |n: i64| int(n);
    // a word of the same group, or an error of its own
    let other = |o: Option<Obj>| -> W {
        let o = required(o);
        word_in(&g, &o).unwrap_or_else(|| not_ported("a word of another group"))
    };
    let two = |args: &mut Args, names: [&str; 2]| {
        let [a, b] = args.bind(names, 2);
        (small(&required(a)), small(&required(b)))
    };
    Some(match name {
        // (FreeGroupElement.new(init): a word of the group from what makes a tuple)
        "new" => {
            let [init] = args.bind(["init"], 1);
            new(match required(init) {
                o @ Obj::Inst(_) => other(Some(o)),
                _ => not_ported("FreeGroupElement.new of what is no word"),
            })
        }
        "copy" => new(Rc::new((*w).clone())),
        "inverse" => new(free::inverse(&w)),
        "order" => infinite_or_one(w.is_identity()),
        "commutator" => {
            let [o] = args.bind(["other"], 1);
            let Some(o) = word_in(&g, &required(o)) else {
                value_error("commutator of only FreeGroupElement of the same FreeGroup exists");
            };
            new(free::product(&[
                &free::inverse(&w),
                &free::inverse(&o),
                &w,
                &o,
            ]))
        }
        "index" => {
            let [o] = args.bind(["gen"], 1);
            point_obj(w.index(&other(o)))
        }
        "exponent_sum" | "generator_count" => {
            let [o] = args.bind(["gen"], 1);
            let o = other(o);
            count(if name == "exponent_sum" {
                w.exponent_sum(&o)
            } else {
                w.generator_count(&o)
            })
        }
        "eliminate_word" => {
            let [o, by, all, inverse] = args.bind(["gen", "by", "_all", "inverse"], 1);
            let by = given(by).map_or_else(free::identity, |b| other(Some(b)));
            new(free::eliminate_word(
                &w,
                &other(o),
                &by,
                flag(all, false),
                flag(inverse, true),
            ))
        }
        "eliminate_words" => {
            let [v, all, inverse] = args.bind(["words", "_all", "inverse"], 1);
            let v: Vec<(W, W)> = match required(v) {
                Obj::Dict(d) => (d.borrow().iter())
                    .map(|(a, b)| (other(Some(a.clone())), other(Some(b.clone()))))
                    .collect(),
                o => (items(&o).into_iter())
                    .map(|a| (other(Some(a)), free::identity()))
                    .collect(),
            };
            new(free::eliminate_words(
                &w,
                &v,
                flag(all, false),
                flag(inverse, true),
            ))
        }
        "subword" => {
            let [a, b, strict] = args.bind(["from_i", "to_j", "strict"], 2);
            let (a, b) = (small(&required(a)), small(&required(b)));
            new(w.subword(a, b, flag(strict, true)))
        }
        "subword_index" => {
            let [o, start] = args.bind(["word", "start"], 1);
            let start = given(start).map_or(0, |s| small(&s));
            if start < 0 {
                not_ported("subword_index from a negative place");
            }
            match w.find(&other(o), start as usize) {
                Some(k) => point_obj(k),
                None => value_error("The given word is not a subword of self"),
            }
        }
        "is_dependent" | "is_independent" => {
            let [o] = args.bind(["word"], 1);
            Obj::Bool(free::is_dependent(&w, &other(o)) == (name == "is_dependent"))
        }
        "contains_generators" => set(w.contains_generators().into_iter().map(new).collect()),
        "cyclic_subword" => {
            let (a, b) = two(args, ["from_i", "to_j"]);
            new(w.cyclic_subword(a, b))
        }
        "cyclic_conjugates" => set(w.cyclic_conjugates().into_iter().map(new).collect()),
        "is_cyclic_conjugate" => {
            let [o] = args.bind(["w"], 1);
            Obj::Bool(free::is_cyclic_conjugate(&s.free, &w, &other(o)))
        }
        "number_syllables" => point_obj(w.0.len()),
        "exponent_syllable" | "generator_syllable" => {
            let [k] = args.bind(["i"], 1);
            let s = dispatch::subscript(&i.base(), &required(k));
            items(&s)[usize::from(name == "exponent_syllable")].clone()
        }
        "sub_syllables" => {
            let [a, b] = args.bind(["from_i", "to_j"], 2);
            let (Some(Obj::Int(a)), Some(Obj::Int(b))) = (a, b) else {
                value_error("both arguments should be integers");
            };
            let n = w.0.len() as i64;
            let (a, b) = (small(&Obj::Int(a)), small(&Obj::Int(b)));
            let at = |i: i64| (if i < 0 { i + n } else { i }).clamp(0, n) as usize;
            if b <= a || at(b) <= at(a) {
                new(free::identity())
            } else {
                new(free::word(w.0[at(a)..at(b)].to_vec()))
            }
        }
        "substituted_word" => {
            let [a, b, by] = args.bind(["from_i", "to_j", "by"], 3);
            let (a, b) = (small(&required(a)), small(&required(b)));
            new(free::substituted_word(&w, a, b, &other(by)))
        }
        "is_cyclically_reduced" => Obj::Bool(w.is_cyclically_reduced()),
        "identity_cyclic_reduction" => new(free::identity_cyclic_reduction(&w)),
        "cyclic_reduction" => {
            let [removed] = args.bind(["removed"], 0);
            let (a, b) = free::cyclic_reduction(&w);
            if flag(removed, false) {
                Obj::tuple(vec![new(a), new(b)])
            } else {
                new(a)
            }
        }
        "power_of" => {
            let [o] = args.bind(["other"], 1);
            Obj::Bool(free::power_of(&w, &other(o)))
        }
        _ => return None,
    })
}

/// `dtype(init)`.
pub(super) fn make(class: &Obj, mut args: Args) -> Obj {
    if class_path(class) != ELEMENT {
        not_ported("an object of this class");
    }
    let [v] = args.bind(["iterable"], 0);
    let v = v.map(|v| items(&v)).unwrap_or_default();
    Obj::Inst(Instance::of(class.clone(), Obj::tuple(v), vec![]))
}

const FOREIGN: &str = "only FreeGroup elements of same FreeGroup can be multiplied";

pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let Some((g, x)) = word(a) else {
        word(b)?;
        match op {
            Kind::Div => type_error(FOREIGN),
            Kind::Mult => not_ported("repeating a word"),
            _ => type_error("unsupported operand type(s)"),
        }
    };
    let y = || word_in(&g, b).unwrap_or_else(|| type_error(FOREIGN));
    let w = match op {
        Kind::Mult => free::mul(&x, &y()),
        Kind::Div => free::mul(&x, &free::inverse(&y())),
        Kind::Pow => {
            let n = as_int(b);
            free::pow(&x, small(&Obj::Int(n)))
        }
        _ => type_error("unsupported operand type(s)"),
    };
    Some(word_obj(&g, &w))
}

pub(super) fn eq(a: &Rc<Instance>, b: &Obj) -> bool {
    if !is_word(a) {
        return matches!(b, Obj::Inst(b) if Rc::ptr_eq(a, b));
    }
    let (g, w) = word(&Obj::Inst(a.clone())).expect("a word");
    word_in(&g, b).is_some_and(|v| v == w)
}

pub(super) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    let (g, x) = word(a)?;
    let Some(y) = word_in(&g, b) else {
        type_error("only FreeGroup elements of same FreeGroup can be compared");
    };
    let o = free::cmp(&x, &y);
    // (the orders look at the letters, == at the syllables)
    let less = o.is_lt();
    let at_most = x == y || less;
    Some(Obj::Bool(match op {
        CmpOp::Lt => less,
        CmpOp::Le => at_most,
        CmpOp::Gt => !at_most,
        CmpOp::Ge => !less,
    }))
}

pub(super) fn item(i: &Rc<Instance>, k: &Obj) -> Obj {
    if i.is(GROUP) {
        let v = dispatch::subscript(&i.get("symbols"), k);
        return Obj::Inst(group_on(&if v.truthy() { v } else { i.get("symbols") }));
    }
    if matches!(k, Obj::Slice(_)) {
        attribute_error(&Obj::tuple(vec![]), "is_Symbol");
    }
    let (g, w) = word(&Obj::Inst(i.clone())).expect("a word");
    word_obj(&g, &w.item(small(k)))
}

pub(super) fn contains(i: &Rc<Instance>, x: &Obj) -> bool {
    if i.is(GROUP) {
        return word_in(i, x).is_some();
    }
    let Obj::Inst(x) = x else {
        attribute_error(x, "array_form");
    };
    let first = items(&dispatch::subscript(&x.base(), &int(0)))[0].clone();
    i.args().iter().any(|s| py_eq(&items(s)[0], &first))
}

pub(super) fn iterate(i: &Rc<Instance>) -> Vec<Obj> {
    if i.is(GROUP) {
        not_ported("iterating over a FreeGroup");
    }
    i.args()
}

pub(super) fn len(i: &Rc<Instance>) -> usize {
    if i.is(GROUP) {
        return space(i).free.rank();
    }
    word(&Obj::Inst(i.clone())).expect("a word").1.len()
}

pub(super) fn py_str(i: &Rc<Instance>) -> String {
    if let Some((g, w)) = word(&Obj::Inst(i.clone())) {
        return free::text(&space(&g).free, &w);
    }
    let s = space(i);
    if s.free.rank() > 30 {
        return format!("<free group with {} generators>", s.free.rank());
    }
    let gens = free::tuple_text(&s.free, &s.gens);
    format!("<free group on the generators {gens}>")
}

/// A function or class of `free_groups`.
pub(super) fn call(f: &str, a: &mut Args) -> Option<Obj> {
    Some(match f {
        "FreeGroup" | "free_group" | "xfree_group" | "vfree_group" => {
            let [v] = a.bind(["symbols"], 1);
            let g = group_on(&required(v));
            let gens = g.get("generators");
            let g = Obj::Inst(g);
            match f {
                "FreeGroup" => g,
                "vfree_group" => {
                    // pollute([sym.name for sym in _free_group.symbols], generators)
                    let names = items(&dispatch::attribute(&g, "symbols"));
                    for (name, x) in names.iter().zip(items(&gens)) {
                        let name = name.as_expr().and_then(|e| e.name()).expect("a symbol");
                        crate::parsing::pyrun::inject_as(name, x);
                    }
                    g
                }
                "free_group" => {
                    let mut v = vec![g];
                    v.extend(items(&gens));
                    Obj::tuple(v)
                }
                _ => Obj::tuple(vec![g, gens]),
            }
        }
        // Used to combine two reduced words: the list is changed
        "zero_mul_simp" => {
            let [l, index] = a.bind(["l", "index"], 2).map(required);
            let Obj::List(l) = &l else {
                not_ported("zero_mul_simp of what is no list");
            };
            let mut index = as_int(&index).as_i64().expect("small");
            let half = |o: &Obj, i: usize| items(o).swap_remove(i);
            let mut l = l.borrow_mut();
            while let Ok(i) = usize::try_from(index)
                && i + 1 < l.len()
                && py_eq(&half(&l[i], 0), &half(&l[i + 1], 0))
            {
                let exp = crate::parsing::eval::binop(
                    crate::parsing::ast::Kind::Add,
                    &half(&l[i], 1),
                    &half(&l[i + 1], 1),
                );
                l[i] = Obj::tuple(vec![half(&l[i], 0), exp.clone()]);
                l.remove(i + 1);
                if !exp.truthy() {
                    l.remove(i);
                    index -= 1;
                }
            }
            Obj::None
        }
        "letter_form_to_array_form" => {
            let [form, group] = a.bind(["array_form", "group"], 2).map(required);
            let symbols = items(&dispatch::attribute(&group, "symbols"));
            let letters = items(&form);
            let neg = |x: &Obj| crate::parsing::eval::unary(crate::parsing::ast::Kind::USub, x);
            let mut out: Vec<Obj> = Vec::new();
            let mut n = 0;
            for (i, x) in letters.iter().enumerate() {
                n += 1;
                if letters.get(i + 1).is_some_and(|y| py_eq(x, y)) {
                    continue;
                }
                // (a list of one letter compares it with itself: `a[-1]`)
                let minus = neg(x);
                out.push(match symbols.iter().any(|s| py_eq(s, &minus)) {
                    true => Obj::tuple(vec![minus, int(-n)]),
                    false => Obj::tuple(vec![x.clone(), int(n)]),
                });
                n = 0;
            }
            // (an empty list falls off the end of the function's loop)
            match out.is_empty() {
                true => Obj::None,
                false => Obj::list(out),
            }
        }
        _ => return None,
    })
}
