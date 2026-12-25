//! The objects of `sympy.logic.inference` and `sympy.assumptions`:
//! `PropKB`, `Literal`, `CNF`, `EncodedCNF` and `AssumptionsContext`.

use std::rc::Rc;

use super::{dict, int, items, required};
use crate::assumptions::cnf::{Clause, Cnf, EncodedCnf, Literal, Nnf, distribute_and_over_or};
use crate::assumptions::satask;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::logic::{boolalg, inference};
use crate::parsing::eval::{Args, py_eq, sympify_expr, type_error, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::relational::CmpOp;

pub(super) const PROP_KB: &str = "sympy.logic.inference.PropKB";
pub(super) const LITERAL: &str = "sympy.assumptions.cnf.Literal";
pub(super) const OR: &str = "sympy.assumptions.cnf.OR";
pub(super) const AND: &str = "sympy.assumptions.cnf.AND";
pub(super) const CNF: &str = "sympy.assumptions.cnf.CNF";
pub(super) const ENCODED_CNF: &str = "sympy.assumptions.cnf.EncodedCNF";
pub(super) const CLASS_FACT_REGISTRY: &str = "sympy.assumptions.sathandlers.ClassFactRegistry";
pub(super) const CONTEXT: &str = "sympy.assumptions.assume.AssumptionsContext";

/// Whether the class functions of `path` are known here.
pub(super) fn has_static(path: &str, name: &str) -> bool {
    path == CNF
        && matches!(
            name,
            "from_prop" | "to_CNF" | "CNF_to_cnf" | "all_or" | "all_and"
        )
}

fn set(v: Vec<Obj>) -> Obj {
    Obj::Set(Rc::new(v))
}

/// `s.add(x)` for the items of a set.
fn add(v: &mut Vec<Obj>, x: Obj) {
    if !v.iter().any(|y| py_eq(y, &x)) {
        v.push(x);
    }
}

fn exprs(v: &[Obj]) -> Vec<Expr> {
    v.iter().map(sympify_expr).collect()
}

// ---------------------------------------------------------------------------
// conversions

/// `ClassFactRegistry.__getitem__(key)`: the functions registered for the
/// class and for those it derives from.
pub(super) fn facts_of_class(registry: &Instance, key: &Obj) -> Obj {
    let both = ["singlefacts", "multifacts"].map(|name| {
        let Obj::Inst(table) = registry.get(name) else {
            not_ported("a ClassFactRegistry without its tables");
        };
        let mut found = items(&super::facts::item(&table, key));
        for (class, functions) in super::facts::pairs_of(&table.base()).unwrap_or_default() {
            if crate::parsing::pyrun::issubclass(key, &class) {
                for f in items(&functions) {
                    add(&mut found, f);
                }
            }
        }
        Obj::FrozenSet(Rc::new(found))
    });
    Obj::tuple(both.into())
}

fn literal(o: &Obj) -> Literal {
    match o {
        Obj::Inst(i) if i.is(LITERAL) => Literal {
            lit: sympify_expr(&i.get("lit")),
            is_not: i.get("is_Not").truthy(),
        },
        o => not_ported(format!("a {} as a Literal", type_name(o))),
    }
}

fn from_literal(l: &Literal) -> Obj {
    let attributes = vec![
        ("lit", Obj::Expr(l.lit.clone())),
        ("is_Not", Obj::Bool(l.is_not)),
    ];
    Obj::Inst(Instance::new(LITERAL, Obj::None, attributes))
}

/// The `Literal`, `OR` or `AND` of what `to_NNF` gives.
pub(in crate::parsing) fn from_nnf(n: &Nnf) -> Obj {
    match n {
        Nnf::Lit(l) => from_literal(l),
        Nnf::Or(v) => connective(OR, v.iter().map(from_nnf).collect()),
        Nnf::And(v) => connective(AND, v.iter().map(from_nnf).collect()),
    }
}

/// `OR(*args)` and `AND(*args)`.
fn connective(class: &str, args: Vec<Obj>) -> Obj {
    Obj::Inst(Instance::new(
        class,
        Obj::None,
        vec![("_args", Obj::tuple(args))],
    ))
}

/// `~o` of a `Literal`, an `OR` or an `AND`.
fn invert(o: &Obj) -> Obj {
    match o {
        Obj::Inst(i) if i.is(OR) || i.is(AND) => {
            let class = if i.is(OR) { AND } else { OR };
            connective(class, items(&i.get("_args")).iter().map(invert).collect())
        }
        o => from_literal(&literal(o).invert()),
    }
}

/// `sorted(o._args, key=str)`.
fn sorted_args(i: &Instance) -> Vec<Obj> {
    let mut args = items(&i.get("_args"));
    args.sort_by_cached_key(str_of);
    args
}

pub(in crate::parsing) fn cnf(o: &Obj) -> Cnf {
    match o {
        Obj::Inst(i) if i.is(CNF) => Cnf::from_clauses(
            items(&i.get("clauses"))
                .iter()
                .map(|c| Clause::new(items(c).iter().map(literal).collect())),
        ),
        o => not_ported(format!("a {} as a CNF", type_name(o))),
    }
}

pub(in crate::parsing) fn from_cnf(c: &Cnf) -> Obj {
    let attributes = vec![("clauses", clauses(c.clauses()))];
    Obj::Inst(Instance::new(CNF, Obj::None, attributes))
}

/// A set of clauses, each a `frozenset` of `Literal`s.
pub(in crate::parsing) fn clauses(v: &[Clause]) -> Obj {
    let clause =
        |c: &Clause| Obj::FrozenSet(Rc::new(c.literals().iter().map(from_literal).collect()));
    set(v.iter().map(clause).collect())
}

/// The `EncodedCnf` of an `EncodedCNF`; `None` for another object.
pub(in crate::parsing) fn to_encoded(o: &Obj) -> Option<EncodedCnf> {
    let Obj::Inst(i) = o else { return None };
    if !i.is(ENCODED_CNF) {
        return None;
    }
    let clause = |c: &Obj| {
        let c = items(c);
        (c.iter().map(|l| match l {
            Obj::Int(n) => n.as_i64().and_then(|n| i32::try_from(n).ok()),
            _ => None,
        }))
        .map(|n| n.unwrap_or_else(|| not_ported("a clause of other than small ints")))
        .collect()
    };
    let data = items(&i.get("data")).iter().map(clause).collect();
    Some(EncodedCnf::new(data, exprs(&items(&i.get("_symbols")))))
}

/// The `EncodedCNF` object.
pub(in crate::parsing) fn from_encoded(e: &EncodedCnf) -> Obj {
    let attributes = encoded(e).into_iter().collect();
    Obj::Inst(Instance::new(ENCODED_CNF, Obj::None, attributes))
}

/// The attributes `data`, `encoding` and `_symbols`.
fn encoded(e: &EncodedCnf) -> [(&'static str, Obj); 3] {
    let clause = |c: &Vec<i32>| set(c.iter().map(|l| int(i64::from(*l))).collect());
    let symbols: Vec<Obj> = e.symbols.iter().cloned().map(Obj::Expr).collect();
    let numbers = (1i64..).map(int);
    [
        ("data", Obj::list(e.data.iter().map(clause).collect())),
        (
            "encoding",
            dict(symbols.iter().cloned().zip(numbers).collect()),
        ),
        ("_symbols", Obj::list(symbols)),
    ]
}

// ---------------------------------------------------------------------------
// functions, methods and operators

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        PROP_KB => {
            let [sentence] = args.bind(["sentence"], 0);
            let kb = Instance::new(PROP_KB, Obj::None, vec![("clauses_", set(vec![]))]);
            if let Some(s) = sentence.filter(Obj::truthy) {
                tell(&kb, &s);
            }
            Obj::Inst(kb)
        }
        LITERAL => {
            let [lit, is_not] = args.bind(["lit", "is_Not"], 1);
            let is_not = is_not.unwrap_or(Obj::Bool(false));
            match required(lit) {
                Obj::Expr(e) if e.is_cls(C::Not) => from_literal(&Literal {
                    lit: e.arg(0).clone(),
                    is_not: true,
                }),
                o @ Obj::Inst(_) => match is_not.truthy() {
                    true => invert(&o),
                    false => o,
                },
                lit => {
                    let attributes = vec![("lit", lit), ("is_Not", is_not)];
                    Obj::Inst(Instance::new(LITERAL, Obj::None, attributes))
                }
            }
        }
        OR | AND => {
            args.no_more_keywords();
            connective(target, args.pos)
        }
        CNF => {
            let [clauses] = args.bind(["clauses"], 0);
            let clauses = clauses
                .filter(Obj::truthy)
                .unwrap_or_else(|| set(Vec::new()));
            Obj::Inst(Instance::new(CNF, Obj::None, vec![("clauses", clauses)]))
        }
        ENCODED_CNF => {
            let [data, encoding] = args.bind(["data", "encoding"], 0);
            let given = |o: &Option<Obj>| o.as_ref().is_some_and(Obj::truthy);
            let (data, encoding) = if !given(&data) && !given(&encoding) {
                (Obj::list(vec![]), dict(vec![]))
            } else {
                (data.unwrap_or(Obj::None), encoding.unwrap_or(Obj::None))
            };
            let Obj::Dict(d) = &encoding else {
                super::attribute_error(&encoding, "keys");
            };
            let symbols = Obj::list(d.borrow().iter().map(|(k, _)| k.clone()).collect());
            let attributes = vec![
                ("data", data),
                ("encoding", encoding),
                ("_symbols", symbols),
            ];
            Obj::Inst(Instance::new(ENCODED_CNF, Obj::None, attributes))
        }
        CONTEXT => {
            let [facts] = args.bind(["iterable"], 0);
            let mut v = Vec::new();
            for f in facts.iter().flat_map(items) {
                add(&mut v, f);
            }
            Obj::Inst(Instance::new(CONTEXT, set(v), vec![]))
        }
        // (what is registered are Python functions: see `satask::class_facts`
        // for those of SymPy)
        CLASS_FACT_REGISTRY => {
            args.bind([], 0);
            let empty = || {
                let factory = crate::parsing::dispatch::object("builtins.frozenset", true);
                let attributes = vec![("default_factory", factory)];
                Obj::Inst(Instance::new(
                    "collections.defaultdict",
                    dict(vec![]),
                    attributes,
                ))
            };
            let attributes = vec![("singlefacts", empty()), ("multifacts", empty())];
            Obj::Inst(Instance::new(CLASS_FACT_REGISTRY, Obj::None, attributes))
        }
        "sympy.assumptions.cnf.distribute_AND_over_OR" => {
            let [e] = args.bind(["expr"], 1).map(required);
            distribute(&e)
        }
        "sympy.assumptions.satask.extract_predargs" => {
            let [p, a, c] = args.bind(["proposition", "assumptions", "context"], 1);
            let or_empty = |o: Option<Obj>| match o.filter(Obj::truthy) {
                Some(o) => cnf(&o),
                None => Cnf::from_clauses([]),
            };
            let keys = satask::extract_predargs(&cnf(&required(p)), &or_empty(a), &or_empty(c));
            set(keys.into_iter().map(Obj::Expr).collect())
        }
        _ => return Err(args),
    })
}

/// The conjuncts of `to_cnf(sentence)`.
fn conjuncts(sentence: &Obj) -> Vec<Obj> {
    let e = boolalg::to_cnf(&sympify_expr(sentence), false, false);
    boolalg::conjuncts(&e).into_iter().map(Obj::Expr).collect()
}

/// `CNF.to_CNF(o)`. What is no expression becomes a `Literal`.
fn to_cnf(o: &Obj) -> Obj {
    match o {
        Obj::Expr(e) => from_cnf(&Cnf::to_cnf(e)),
        Obj::Inst(_) => distribute(o),
        o if o.as_expr().is_some() => from_cnf(&Cnf::to_cnf(&sympify_expr(o))),
        o => {
            let attributes = vec![("lit", o.clone()), ("is_Not", Obj::Bool(false))];
            distribute(&Obj::Inst(Instance::new(LITERAL, Obj::None, attributes)))
        }
    }
}

/// `distribute_AND_over_OR(o)`: what is neither an `AND` nor an `OR` is a
/// clause of its own.
fn distribute(o: &Obj) -> Obj {
    match nnf(o) {
        Some(n) => from_cnf(&distribute_and_over_or(&n)),
        None => {
            let mut o = o.clone();
            while let Obj::Inst(i) = &o
                && (i.is(OR) || i.is(AND))
            {
                match items(&i.get("_args")).as_slice() {
                    [one] => o = one.clone(),
                    _ => not_ported("a CNF of literals that hold no expressions"),
                }
            }
            let clause = Obj::FrozenSet(Rc::new(vec![o]));
            Obj::Inst(Instance::new(
                CNF,
                Obj::None,
                vec![("clauses", set(vec![clause]))],
            ))
        }
    }
}

/// The `Literal`, `OR` or `AND`, if there are only expressions in it.
fn nnf(o: &Obj) -> Option<Nnf> {
    let Obj::Inst(i) = o else { return None };
    let all =
        |i: &Instance| -> Option<Vec<Nnf>> { items(&i.get("_args")).iter().map(nnf).collect() };
    Some(match i.path() {
        LITERAL if matches!(i.get("lit"), Obj::Expr(_)) => Nnf::Lit(literal(o)),
        OR => Nnf::Or(all(i)?),
        AND => Nnf::And(all(i)?),
        _ => return None,
    })
}

/// `o.rcall(expr)` of a `Literal`, an `OR` or an `AND`.
fn rcall(o: &Obj, e: &Obj) -> Obj {
    match o {
        Obj::Inst(i) if i.is(OR) || i.is(AND) => {
            let args = items(&i.get("_args"));
            connective(i.path(), args.iter().map(|a| rcall(a, e)).collect())
        }
        Obj::Inst(i) if i.is(LITERAL) => {
            let lit = i.get("lit");
            if !lit.callable() {
                super::attribute_error(&lit, "apply");
            }
            let lit = crate::parsing::eval::call(&lit, vec![e.clone()], vec![]);
            let class = crate::parsing::dispatch::object(LITERAL, true);
            crate::parsing::eval::call(&class, vec![lit, i.get("is_Not")], vec![])
        }
        o => super::attribute_error(o, "rcall"),
    }
}

/// `encoded.encode(clause)` for the clauses of a `CNF`, which are added to
/// the data.
fn add_clauses(i: &Instance, cnf: &Instance) {
    let mut symbols = items(&i.get("_symbols"));
    let Obj::Dict(encoding) = i.get("encoding") else {
        super::attribute_error(&i.get("encoding"), "get");
    };
    let mut data = items(&i.get("data"));
    for clause in items(&cnf.get("clauses")) {
        let mut numbers = Vec::new();
        for l in items(&clause) {
            let Obj::Inst(l) = &l else {
                super::attribute_error(&l, "lit");
            };
            let lit = l.get("lit");
            if matches!(&lit, Obj::Expr(e) if e.is_cls(C::BooleanFalse)) {
                add(&mut numbers, int(0));
                continue;
            }
            let known = (encoding.borrow().iter())
                .find(|(k, _)| py_eq(k, &lit))
                .map(|(_, v)| v.clone());
            let value = known.unwrap_or_else(|| {
                symbols.push(lit.clone());
                let n = int(symbols.len() as i64);
                encoding.borrow_mut().push((lit, n.clone()));
                n
            });
            let value = match l.get("is_Not").truthy() {
                true => crate::parsing::eval::unary(crate::parsing::ast::Kind::USub, &value),
                false => value,
            };
            add(&mut numbers, value);
        }
        data.push(set(numbers));
    }
    i.set("data", Obj::list(data));
    i.set("_symbols", Obj::list(symbols));
}

fn tell(kb: &Instance, sentence: &Obj) {
    let mut clauses = items(&kb.get("clauses_"));
    for c in conjuncts(sentence) {
        add(&mut clauses, c);
    }
    kb.set("clauses_", set(clauses));
}

/// `cls.name(*args)` for a class that [`has_static`] is true for.
pub(super) fn static_method(name: &str, mut args: Args) -> Obj {
    match name {
        "from_prop" => {
            let [prop] = args.bind(["prop"], 1).map(required);
            to_cnf(&prop)
        }
        "to_CNF" => {
            let [expr] = args.bind(["expr"], 1).map(required);
            to_cnf(&expr)
        }
        "all_or" | "all_and" => {
            args.no_more_keywords();
            let Some((first, rest)) = args.pos.split_first() else {
                raise(ErrorKind::IndexError, "tuple index out of range");
            };
            // cnfs[0].copy()
            let Obj::Inst(i) = first else {
                let copy = crate::parsing::dispatch::method(first, "copy", vec![], vec![]);
                if rest.is_empty() {
                    return copy;
                }
                super::attribute_error(&copy, &name.replace("all", ""));
            };
            let mut all = cnf_of(i);
            for c in rest.iter().map(cnf) {
                all = if name == "all_or" {
                    all.or(&c)
                } else {
                    all.and(&c)
                };
            }
            from_cnf(&all)
        }
        _ => {
            let [c] = args.bind(["cnf"], 1).map(required);
            Obj::Expr(cnf(&c).to_expr())
        }
    }
}

pub(super) fn method(i: &Rc<Instance>, name: &str, mut args: Args) -> Option<Obj> {
    Some(match (i.path(), name) {
        (path, _) if has_static(path, name) => static_method(name, args),
        (LITERAL | OR | AND, "__invert__") => {
            args.bind([], 0);
            invert(&Obj::Inst(i.clone()))
        }
        (PROP_KB, "tell") => {
            let [s] = args.bind(["sentence"], 1).map(required);
            tell(i, &s);
            Obj::None
        }
        (PROP_KB, "retract") => {
            let [s] = args.bind(["sentence"], 1).map(required);
            let gone = conjuncts(&s);
            let mut clauses = items(&i.get("clauses_"));
            clauses.retain(|c| !gone.iter().any(|g| py_eq(g, c)));
            i.set("clauses_", set(clauses));
            Obj::None
        }
        (PROP_KB, "ask") => {
            let [q] = args.bind(["query"], 1).map(required);
            let clauses = exprs(&items(&i.get("clauses_")));
            Obj::Bool(inference::entails(&sympify_expr(&q), &clauses))
        }
        (CNF, "add") => {
            let [prop] = args.bind(["prop"], 1).map(required);
            let Obj::Inst(new) = to_cnf(&prop) else {
                unreachable!("a CNF")
            };
            let mut clauses = items(&i.get("clauses"));
            for c in items(&new.get("clauses")) {
                add(&mut clauses, c);
            }
            i.set("clauses", set(clauses));
            Obj::None
        }
        (CNF, "extend") => {
            let [props] = args.bind(["props"], 1).map(required);
            let mut c = cnf_of(i);
            c.extend(&exprs(&items(&props)));
            i.set("clauses", clauses_of(&c));
            Obj::Inst(i.clone())
        }
        (CNF, "all_predicates") => {
            args.bind([], 0);
            set(cnf_of(i)
                .all_predicates()
                .into_iter()
                .map(Obj::Expr)
                .collect())
        }
        (CNF, "copy") => {
            args.bind([], 0);
            let clauses = set(items(&i.get("clauses")));
            Obj::Inst(Instance::new(CNF, Obj::None, vec![("clauses", clauses)]))
        }
        (CNF, "rcall") => {
            let [e] = args.bind(["expr"], 1).map(required);
            let clause = |c: &Obj| connective(OR, items(c).iter().map(|l| rcall(l, &e)).collect());
            let clauses = items(&i.get("clauses")).iter().map(clause).collect();
            distribute(&connective(AND, clauses))
        }
        (LITERAL | OR | AND, "rcall") => {
            let [e] = args.bind(["expr"], 1).map(required);
            rcall(&Obj::Inst(i.clone()), &e)
        }
        (ENCODED_CNF, "from_cnf") => {
            let [c] = args.bind(["cnf"], 1).map(required);
            let Obj::Inst(c) = &c else {
                super::attribute_error(&c, "all_predicates");
            };
            for (k, v) in encoded(&EncodedCnf::default()) {
                i.set(k, v);
            }
            add_clauses(i, c);
            Obj::None
        }
        (ENCODED_CNF, "add_from_cnf" | "add_prop") => {
            let c = match name {
                "add_prop" => {
                    let [prop] = args.bind(["prop"], 1).map(required);
                    to_cnf(&prop)
                }
                _ => {
                    let [c] = args.bind(["cnf"], 1).map(required);
                    c
                }
            };
            let Obj::Inst(c) = &c else {
                super::attribute_error(&c, "clauses");
            };
            add_clauses(i, c);
            Obj::None
        }
        (CONTEXT, "add") => {
            args.no_more_keywords();
            let mut v = items(&i.base());
            for a in args.pos {
                add(&mut v, a);
            }
            i.set_base(set(v));
            publish(i);
            Obj::None
        }
        (CONTEXT, "remove" | "discard") => {
            let [x] = args.bind(["elem"], 1).map(required);
            let mut v = items(&i.base());
            match v.iter().position(|y| py_eq(y, &x)) {
                Some(at) => drop(v.remove(at)),
                None if name == "remove" => raise(ErrorKind::KeyError, format!("{x:?}")),
                None => {}
            }
            i.set_base(set(v));
            publish(i);
            Obj::None
        }
        // (`set.update`)
        (CONTEXT, "update") => {
            args.no_more_keywords();
            let mut v = items(&i.base());
            for a in args.pos.iter().flat_map(super::super::dispatch::iterate) {
                add(&mut v, a);
            }
            i.set_base(set(v));
            publish(i);
            Obj::None
        }
        (CONTEXT, "copy") => {
            args.bind([], 0);
            Obj::Inst(Instance::new(CONTEXT, i.base(), vec![]))
        }
        (CONTEXT, "clear") => {
            args.bind([], 0);
            i.set_base(set(vec![]));
            publish(i);
            Obj::None
        }
        // (decorators)
        (CLASS_FACT_REGISTRY, "register" | "multiregister") => {
            let given = match name {
                "register" => {
                    let [class] = args.bind(["cls"], 1).map(required);
                    ("cls", class)
                }
                _ => ("classes", Obj::tuple(std::mem::take(&mut args.pos))),
            };
            args.bind([], 0);
            let captured = [given, ("self", Obj::Inst(i.clone()))];
            crate::parsing::pyrun::inner(
                "sympy.assumptions.sathandlers",
                &format!("ClassFactRegistry.{name}.<locals>._"),
                0,
                captured.map(|(k, v)| (k.to_string(), v)).into(),
            )
            .expect("one of them")
        }
        _ => return None,
    })
}

fn cnf_of(i: &Instance) -> Cnf {
    Cnf::from_clauses(
        items(&i.get("clauses"))
            .iter()
            .map(|c| Clause::new(items(c).iter().map(literal).collect())),
    )
}

fn clauses_of(c: &Cnf) -> Obj {
    match from_cnf(c) {
        Obj::Inst(i) => i.get("clauses"),
        _ => unreachable!("a CNF"),
    }
}

/// `i.name` where it is a property.
pub(super) fn property(i: &Instance, name: &str) -> Option<Obj> {
    Some(match (i.path(), name) {
        (LITERAL, "arg") => i.get("lit"),
        (OR | AND, "args") => Obj::list(sorted_args(i)),
        (ENCODED_CNF, "symbols") => i.get("_symbols"),
        (ENCODED_CNF, "variables") => {
            Obj::PyRange(1, items(&i.get("_symbols")).len() as i64 + 1, 1)
        }
        (PROP_KB, "clauses") => {
            // list(ordered(self.clauses_))
            let sorted = crate::parsing::dispatch::object("sympy.core.sorting.ordered", false);
            let v = crate::parsing::dispatch::call(&sorted, vec![i.get("clauses_")], vec![]);
            Obj::list(items(&v))
        }
        _ => return None,
    })
}

/// `str(o)`.
fn str_of(o: &Obj) -> String {
    let f = crate::parsing::dispatch::object("builtins.str", true);
    match crate::parsing::dispatch::call(&f, vec![o.clone()], vec![]) {
        Obj::Str(s) => s.to_string(),
        _ => type_error("__str__ returned non-string"),
    }
}

thread_local! {
    /// `sympy.assumptions.assume.global_assumptions`.
    static GLOBAL: Rc<Instance> = Instance::new(CONTEXT, set(vec![]), vec![]);
}

/// The one context that `ask` looks at, as it is now.
pub(in crate::parsing) fn global_context() -> Obj {
    let facts = crate::assumptions::global_assumptions();
    let facts = facts.into_iter().map(Obj::Expr).collect();
    let i = GLOBAL.with(Rc::clone);
    i.set_base(set(facts));
    Obj::Inst(i)
}

/// Lets `ask` see what a method did to `i`.
fn publish(i: &Rc<Instance>) {
    if GLOBAL.with(|g| Rc::ptr_eq(g, i)) {
        crate::assumptions::set_global_assumptions(exprs(&items(&i.base())));
    }
}

/// `str(i)`.
pub(super) fn text(i: &Instance) -> Option<String> {
    match i.path() {
        LITERAL => Some(format!(
            "Literal({}, {})",
            str_of(&i.get("lit")),
            str_of(&i.get("is_Not"))
        )),
        OR | AND => {
            let args: Vec<String> = sorted_args(i).iter().map(str_of).collect();
            let sign = if i.is(OR) { " | " } else { " & " };
            Some(format!("({})", args.join(sign)))
        }
        // (only its __str__ is a set's: `AssumptionsContext()` when empty)
        CONTEXT if items(&i.base()).is_empty() => Some("AssumptionsContext()".to_string()),
        // (`printer._print_set(self)`)
        CONTEXT => {
            let mut v = exprs(&items(&i.base()));
            crate::compare::sorted_default(&mut v);
            let v: Vec<String> = v.iter().map(ToString::to_string).collect();
            Some(format!("AssumptionsContext({{{}}})", v.join(", ")))
        }
        // (a set of sets: with more than one the order is that of the hashes)
        CNF => {
            let clauses: Vec<Vec<Obj>> = items(&i.get("clauses")).iter().map(items).collect();
            if clauses.len() > 1 || clauses.iter().any(|c| c.len() > 1) {
                not_ported("str of a CNF with several clauses or literals: the order of a set");
            }
            let texts = clauses.iter().flatten().map(str_of);
            Some(texts.map(|t| format!("({t})")).collect())
        }
        _ => None,
    }
}

/// `a == b` for two objects of the same class, if it has an `__eq__`.
pub(super) fn eq(a: &Instance, b: &Instance) -> Option<bool> {
    match a.path() {
        LITERAL => {
            Some(py_eq(&a.get("lit"), &b.get("lit")) && py_eq(&a.get("is_Not"), &b.get("is_Not")))
        }
        OR | AND => {
            let args = |i: &Instance| Obj::list(sorted_args(i));
            Some(py_eq(&args(a), &args(b)))
        }
        CONTEXT => Some(py_eq(&a.base(), &b.base())),
        _ => None,
    }
}

/// `a < b` and `a > b` of the objects of `sympy.core.logic`
/// (`Logic.__cmp__`); there are no other orderings.
pub(super) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    let ours = |o: &Obj| match o {
        Obj::Inst(i) if i.path().starts_with("sympy.core.logic.") => Some(i.clone()),
        _ => None,
    };
    // `a > b` is `b < a`, which Python asks when `a` has no `__gt__`
    let (x, y) = match op {
        CmpOp::Lt => (a, b),
        CmpOp::Gt => (b, a),
        _ => return None,
    };
    let left = ours(x)?;
    let less = match ours(y) {
        Some(right) if left.path() == right.path() => {
            let (v, w) = (items(&left.get("args")), items(&right.get("args")));
            let other = v.iter().zip(&w).find(|(p, q)| !py_eq(p, q));
            match other {
                Some((p, q)) => crate::parsing::eval::order(CmpOp::Lt, p, q).truthy(),
                None => v.len() < w.len(),
            }
        }
        // str(type(self)) and str(type(other))
        Some(right) => left.path() < right.path(),
        None if matches!(y, Obj::Expr(_) | Obj::Inst(_)) => return None,
        None => left.path() < type_name(y).as_str(),
    };
    Some(Obj::Bool(less))
}
