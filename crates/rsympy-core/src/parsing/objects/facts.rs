//! The objects of `sympy.core.logic` (`And`, `Or`, `Not` of names) and
//! `sympy.core.facts` (`FactRules`, `FactKB`).
//!
//! SymPy sorts the args of an `And` or `Or` by their hashes, which differ
//! from run to run, and its dicts of implications follow the order of sets.
//! Here all of that is as in a Python with `PYTHONHASHSEED=0`; what shows
//! the order of an `And` directly (`str`, `<`) is not ported.

use rsympy_num::InOrder;
use std::collections::BTreeSet;

use super::{dict, int, items, required, small, value_error};
use crate::combinatorics::pyset::{PyHash, PySet};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, py_eq, type_error, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;

pub(super) const AND: &str = "sympy.core.logic.And";
pub(super) const OR: &str = "sympy.core.logic.Or";
pub(super) const NOT: &str = "sympy.core.logic.Not";
pub(super) const RULES: &str = "sympy.core.facts.FactRules";
pub(super) const KB: &str = "sympy.core.facts.FactKB";
pub(super) const DEFAULT_DICT: &str = "collections.defaultdict";

fn set(v: Vec<Obj>) -> Obj {
    Obj::set(v)
}

/// `defaultdict(factory, pairs)` for a builtin class `factory`.
pub(in crate::parsing) fn default_dict(factory: &str, pairs: Vec<(Obj, Obj)>) -> Obj {
    let factory = dispatch::object(&format!("builtins.{factory}"), true);
    Obj::Inst(Instance::new(
        DEFAULT_DICT,
        dict(pairs),
        vec![("default_factory", factory)],
    ))
}

pub(super) const ORDERED_DICT: &str = "collections.OrderedDict";
pub(super) const CHAIN_MAP: &str = "collections.ChainMap";

/// The pairs of a dict, `defaultdict`, `OrderedDict`, `ChainMap` or `FactKB`.
pub(in crate::parsing) fn pairs_of(o: &Obj) -> Option<Vec<(Obj, Obj)>> {
    match o {
        Obj::Dict(d) => Some(d.borrow().to_vec()),
        Obj::Inst(i) if [DEFAULT_DICT, ORDERED_DICT, KB].iter().any(|c| i.is(c)) => {
            pairs_of(&i.base())
        }
        // (the keys of the last map come first, the value of the first map counts)
        Obj::Inst(i) if i.is(CHAIN_MAP) => {
            let mut out: Vec<(Obj, Obj)> = Vec::new();
            for map in items(&i.get("maps")).iter().rev() {
                for (k, v) in pairs_of(map)? {
                    match out.iter_mut().find(|(x, _)| py_eq(x, &k)) {
                        Some((_, old)) => *old = v,
                        None => out.push((k, v)),
                    }
                }
            }
            Some(out)
        }
        _ => None,
    }
}

/// `d[k]`, with what a `defaultdict` inserts for a missing `k`.
pub(super) fn item(i: &Instance, k: &Obj) -> Obj {
    let Obj::Dict(d) = i.base() else {
        not_ported("indexing this dict");
    };
    if let Some((_, v)) = d.borrow().iter().find(|(x, _)| py_eq(x, k)) {
        return v.clone();
    }
    let v = match i.find("default_factory") {
        Some(Obj::Entry(e)) if e.target == "builtins.int" => int(0),
        Some(Obj::Entry(e)) if e.target == "builtins.set" => set(vec![]),
        Some(Obj::Entry(e)) if e.target == "builtins.list" => Obj::list(vec![]),
        Some(Obj::Entry(e)) if e.target == "builtins.frozenset" => Obj::frozenset(vec![]),
        Some(_) => not_ported("a defaultdict with this factory"),
        None => raise(ErrorKind::KeyError, format!("{k:?}")),
    };
    d.borrow_mut().push((k.clone(), v.clone()));
    v
}

// ---------------------------------------------------------------------------
// logic

/// `hash(s)` of a string in CPython 3.13 with `PYTHONHASHSEED=0`:
/// SipHash-1-3 of its bytes with a key of zeros.
fn hash_str(s: &str) -> i64 {
    if s.is_empty() {
        return 0;
    }
    if !s.is_ascii() {
        not_ported("the hash of a name that is not ASCII");
    }
    fn round(v: &mut [u64; 4]) {
        v[0] = v[0].wrapping_add(v[1]);
        v[2] = v[2].wrapping_add(v[3]);
        v[1] = v[1].rotate_left(13) ^ v[0];
        v[3] = v[3].rotate_left(16) ^ v[2];
        v[0] = v[0].rotate_left(32);
        v[2] = v[2].wrapping_add(v[1]);
        v[0] = v[0].wrapping_add(v[3]);
        v[1] = v[1].rotate_left(17) ^ v[2];
        v[3] = v[3].rotate_left(21) ^ v[0];
        v[2] = v[2].rotate_left(32);
    }
    let mut v: [u64; 4] = [
        0x736f_6d65_7073_6575,
        0x646f_7261_6e64_6f6d,
        0x6c79_6765_6e65_7261,
        0x7465_6462_7974_6573,
    ];
    let word = |b: &[u8]| {
        (b.iter().enumerate()).fold(0u64, |w, (i, x)| w | u64::from(*x) << (8 * i as u32))
    };
    let chunks = s.as_bytes().chunks_exact(8);
    let last = word(chunks.remainder()) | (s.len() as u64) << 56;
    for m in chunks.map(word).chain([last]) {
        v[3] ^= m;
        round(&mut v);
        v[0] ^= m;
    }
    v[2] ^= 0xff;
    for _ in 0..3 {
        round(&mut v);
    }
    let h = (v[0] ^ v[1] ^ v[2] ^ v[3]) as i64;
    if h == -1 { -2 } else { h }
}

/// `hash(t)` of a tuple whose items have these hashes.
fn hash_tuple(items: Vec<i64>) -> i64 {
    struct Item(i64);
    impl PyHash for Item {
        fn py_hash(&self) -> u64 {
            self.0 as u64
        }
    }
    items.into_iter().map(Item).collect::<Vec<_>>().py_hash() as i64
}

/// An item of a set, with its hash.
#[derive(Clone)]
struct Key(i64, Obj);

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        py_eq(&self.1, &other.1)
    }
}

impl Eq for Key {}

impl PyHash for Key {
    fn py_hash(&self) -> u64 {
        self.0 as u64
    }
}

/// `hash(o)` of what the sets here hold.
fn hash_obj(o: &Obj) -> i64 {
    match o {
        Obj::Tuple(v) => hash_tuple(v.iter().map(hash_obj).collect()),
        o => Logic::read(o).py_hash(),
    }
}

/// `list(set(v))`.
fn set_order(v: Vec<Obj>) -> Vec<Obj> {
    let v: PySet<Key> = v.into_iter().map(|o| Key(hash_obj(&o), o)).collect();
    v.iter().map(|k| k.1.clone()).collect()
}

/// The args of an `And` or `Or`, sorted by their hashes.
type Joined = Vec<Logic>;

/// A `Logic`, a name or a bool.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Logic {
    Bool(bool),
    Atom(String),
    Not(String),
    And(Joined),
    Or(Joined),
}

impl PyHash for Logic {
    fn py_hash(&self) -> u64 {
        Logic::py_hash(self) as u64
    }
}

/// An implication `a -> b`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Rule(Logic, Logic);

impl PyHash for Rule {
    fn py_hash(&self) -> u64 {
        hash_tuple(vec![self.0.py_hash(), self.1.py_hash()]) as u64
    }
}

/// `sorted(set(args), key=hash)`.
fn joined(args: BTreeSet<Logic>) -> Joined {
    let mut v: Vec<Logic> = args.into_iter().collect();
    v.in_order_by_key(Logic::py_hash);
    v
}

impl Logic {
    /// `hash(self)`.
    fn py_hash(&self) -> i64 {
        let named = |name: &str, args: &[Logic]| {
            let args = args.iter().map(Logic::py_hash);
            hash_tuple([hash_str(name)].into_iter().chain(args).collect())
        };
        match self {
            Logic::Bool(b) => i64::from(*b),
            Logic::Atom(s) => hash_str(s),
            Logic::Not(s) => hash_tuple(vec![hash_str("Not"), hash_str(s)]),
            Logic::And(v) => named("And", v),
            Logic::Or(v) => named("Or", v),
        }
    }

    fn read(o: &Obj) -> Logic {
        match o {
            Obj::Bool(b) => Logic::Bool(*b),
            Obj::Str(s) => Logic::Atom(s.to_string()),
            Obj::Inst(i) => {
                let args = items(&i.get("args"));
                match i.path() {
                    NOT => match args.as_slice() {
                        [Obj::Str(s)] => Logic::Not(s.to_string()),
                        _ => not_ported("a Not of this object"),
                    },
                    AND => Logic::And(joined(args.iter().map(Logic::read).collect())),
                    OR => Logic::Or(joined(args.iter().map(Logic::read).collect())),
                    _ => not_ported(format!("a {} in a Logic", type_name(o))),
                }
            }
            _ => not_ported(format!("a {} in a Logic", type_name(o))),
        }
    }

    fn write(&self) -> Obj {
        let (path, args) = match self {
            Logic::Bool(b) => return Obj::Bool(*b),
            Logic::Atom(s) => return Obj::str(s),
            Logic::Not(s) => (NOT, vec![Obj::str(s)]),
            Logic::And(v) => (AND, v.iter().map(Logic::write).collect()),
            Logic::Or(v) => (OR, v.iter().map(Logic::write).collect()),
        };
        let args = vec![("args", Obj::tuple(args))];
        Obj::Inst(Instance::new(path, Obj::None, args))
    }

    /// `And(*args)` or, with `or`, `Or(*args)`.
    fn join(args: impl IntoIterator<Item = Logic>, or: bool) -> Logic {
        let mut v = BTreeSet::new();
        for a in args {
            match a {
                Logic::Bool(b) if b == or => return a,
                Logic::Bool(_) => {}
                Logic::And(x) if !or => v.extend(x),
                Logic::Or(x) if or => v.extend(x),
                a => {
                    v.insert(a);
                }
            }
        }
        if v.iter().any(|a| v.contains(&a.not())) {
            return Logic::Bool(or);
        }
        match v.len() {
            0 => Logic::Bool(!or),
            1 => v.pop_first().expect("one arg"),
            _ if or => Logic::Or(joined(v)),
            _ => Logic::And(joined(v)),
        }
    }

    fn and(args: impl IntoIterator<Item = Logic>) -> Logic {
        Logic::join(args, false)
    }

    fn or(args: impl IntoIterator<Item = Logic>) -> Logic {
        Logic::join(args, true)
    }

    /// `Not(self)`.
    fn not(&self) -> Logic {
        match self {
            Logic::Bool(b) => Logic::Bool(!b),
            Logic::Atom(s) => Logic::Not(s.clone()),
            Logic::Not(s) => Logic::Atom(s.clone()),
            Logic::And(v) => Logic::or(v.iter().map(Logic::not)),
            Logic::Or(v) => Logic::and(v.iter().map(Logic::not)),
        }
    }

    /// `And.expand()`; what else is a `Logic` has none.
    fn expand(&self) -> Logic {
        let Logic::And(args) = self else {
            raise(ErrorKind::AttributeError, "no attribute 'expand'");
        };
        // first locate Or
        let Some(Logic::Or(alternatives)) = args.iter().find(|a| matches!(a, Logic::Or(_))) else {
            return self.clone();
        };
        let rest = |a: &&Logic| !matches!(a, Logic::Or(v) if v == alternatives);
        let rest: Vec<Logic> = args.iter().filter(rest).cloned().collect();
        Logic::or(
            alternatives
                .iter()
                .map(|a| match Logic::and(rest.iter().chain([a]).cloned()) {
                    t @ (Logic::Bool(_) | Logic::Atom(_)) => t,
                    t => t.expand(),
                }),
        )
    }

    /// `Logic.fromstring(text)`.
    fn parse(text: &str) -> Logic {
        let mut e: Option<Logic> = None;
        let mut op: Option<&str> = None;
        for term in text.split_whitespace() {
            if matches!(term, "&" | "|" | "&|") {
                if op.is_some() {
                    value_error("double op forbidden");
                }
                if e.is_none() {
                    value_error(format!("{term} cannot be in the beginning of expression"));
                }
                op = Some(term);
                continue;
            }
            if term.contains(['&', '|']) {
                value_error("& and | must have space around them");
            }
            let term = match term.strip_prefix('!') {
                Some("") => value_error("do not include space after \"!\""),
                Some(t) => Logic::Not(t.to_string()),
                None => Logic::Atom(term.to_string()),
            };
            e = Some(match (op.take(), e) {
                (Some("&"), Some(e)) => Logic::and([e, term]),
                (Some("|"), Some(e)) => Logic::or([e, term]),
                (Some(op), _) => raise(ErrorKind::KeyError, format!("'{op}'")),
                (None, Some(_)) => value_error("missing op"),
                (None, None) => term,
            });
        }
        if op.is_some() {
            value_error(format!("premature end-of-expression in \"{text}\""));
        }
        e.unwrap_or_else(|| value_error(format!("\"{text}\" is empty")))
    }

    fn is_logic(&self) -> bool {
        !matches!(self, Logic::Bool(_) | Logic::Atom(_))
    }

    /// `_as_pair(self)`.
    fn pair(&self) -> Obj {
        match self {
            Logic::Not(s) => Obj::tuple(vec![Obj::str(s), Obj::Bool(false)]),
            a => Obj::tuple(vec![a.write(), Obj::Bool(true)]),
        }
    }

    /// `_base_fact(self)`.
    fn base(&self) -> Obj {
        match self {
            Logic::Not(s) => Obj::str(s),
            a => a.write(),
        }
    }

    /// `str(self)`, for a sort that needs some order.
    fn text(&self) -> String {
        let join = |name: &str, v: &[Logic]| {
            let v: Vec<String> = v.iter().map(Logic::text).collect();
            format!("{name}({})", v.join(", "))
        };
        match self {
            Logic::Bool(b) => if *b { "True" } else { "False" }.to_string(),
            Logic::Atom(s) => s.clone(),
            Logic::Not(s) => format!("Not({s})"),
            Logic::And(v) => join("And", v),
            Logic::Or(v) => join("Or", v),
        }
    }
}

// ---------------------------------------------------------------------------
// facts

type Implications = PyDict<Logic, PySet<Logic>>;
/// `{x: (implications of x, indices of beta rules)}`.
type Routes = PyDict<Logic, (PySet<Logic>, Vec<usize>)>;

/// `deduce_alpha_implications(implications)`.
fn deduce_alpha_implications(implications: &[Rule]) -> Implications {
    let reversed = implications.iter().map(|r| Rule(r.1.not(), r.0.not()));
    let mut full: PySet<Rule> = implications.iter().cloned().chain(reversed).collect();
    // transitive_closure
    let mut literals: PySet<Logic> = PySet::new();
    for Rule(a, b) in full.iter() {
        literals.update(&[a.clone(), b.clone()].into_iter().collect());
    }
    for k in literals.iter() {
        for i in literals.iter() {
            if full.contains(&Rule(i.clone(), k.clone())) {
                for j in literals.iter() {
                    if full.contains(&Rule(k.clone(), j.clone())) {
                        full.add(Rule(i.clone(), j.clone()));
                    }
                }
            }
        }
    }
    let mut res = Implications::new();
    for Rule(a, b) in full.iter() {
        if a != b {
            res.setdefault_with(a.clone(), PySet::new).add(b.clone());
        }
    }
    for (a, implied) in res.iter() {
        if implied.contains(&a.not()) {
            value_error("implications are inconsistent");
        }
    }
    res
}

/// `apply_beta_to_alpha_route(alpha_implications, beta_rules)`.
fn apply_beta_to_alpha_route(alpha: &Implications, beta: &[Rule]) -> Routes {
    let mut routes: Routes = (alpha.iter())
        .map(|(x, v)| (x.clone(), (v.copy(), vec![])))
        .collect();
    let conditions: Vec<&Joined> = (beta.iter())
        .map(|Rule(cond, _)| match cond {
            Logic::And(v) => v,
            c if c.is_logic() => type_error("Cond is not And"),
            _ => raise(ErrorKind::AttributeError, "no attribute 'args'"),
        })
        .collect();
    for k in conditions.iter().copied().flatten() {
        routes.setdefault_with(k.clone(), Default::default);
    }
    let keys: Vec<Logic> = routes.keys().cloned().collect();

    // static extensions to alpha rules:
    // A: x -> a,b   B: &(a,b) -> c  ==>  A: x -> a,b,c
    let mut seen_static_extension = true;
    while seen_static_extension {
        seen_static_extension = false;
        for (cond, Rule(_, implied)) in conditions.iter().zip(beta) {
            for x in &keys {
                let mut all = routes.get(x).expect("a key").0.clone();
                all.add(x.clone());
                if !all.contains(implied) && cond.iter().all(|c| all.contains(c)) {
                    let more = routes.get(implied).map(|r| r.0.clone());
                    let ximpls = &mut routes.get_mut(x).expect("a key").0;
                    ximpls.add(implied.clone());
                    if let Some(more) = more {
                        ximpls.update(&more);
                    }
                    seen_static_extension = true;
                }
            }
        }
    }

    // attach beta-nodes which can be possibly triggered by an alpha-chain
    for (index, (cond, Rule(_, implied))) in conditions.iter().zip(beta).enumerate() {
        for x in &keys {
            let (ximpls, triggers) = routes.get_mut(x).expect("a key");
            let mut all = ximpls.clone();
            all.add(x.clone());
            let never = |y: &Logic| cond.contains(&y.not()) || y.not() == *implied;
            if all.contains(implied) || all.iter().any(never) {
                continue;
            }
            if cond.iter().any(|c| all.contains(c)) {
                triggers.push(index);
            }
        }
    }
    routes
}

/// `rules_2prereq(rules)`, for `{(a, value): {(b, value), ...}}`.
fn rules_2prereq(rules: &[(Obj, Obj)]) -> Vec<(Obj, Obj)> {
    let base = |pair: &Obj| match items(pair).as_slice() {
        [a, _] => Logic::read(a).base(),
        _ => value_error("not a pair"),
    };
    let mut prereq: Vec<(Obj, Vec<Obj>)> = Vec::new();
    for (k, implied) in rules {
        let a = base(k);
        for i in set_order(items(implied)) {
            let i = base(&i);
            let at = prereq.iter().position(|(x, _)| py_eq(x, &i));
            let at = at.unwrap_or_else(|| {
                prereq.push((i, vec![]));
                prereq.len() - 1
            });
            if !prereq[at].1.iter().any(|x| py_eq(x, &a)) {
                prereq[at].1.push(a.clone());
            }
        }
    }
    prereq.into_iter().map(|(k, v)| (k, set(v))).collect()
}

/// `Prover`: the rules that follow from the given ones.
#[derive(Default)]
struct Prover {
    proved: Vec<Rule>,
    seen: BTreeSet<Rule>,
}

impl Prover {
    /// `self.process_rule(a, b)`: `a -> b`. (A `TautologyDetected` ends the
    /// work on this rule.)
    fn process(&mut self, a: &Logic, b: &Logic) {
        if matches!(a, Logic::Bool(_)) || matches!(b, Logic::Bool(_)) {
            return;
        }
        if !self.seen.insert(Rule(a.clone(), b.clone())) {
            return;
        }
        let sorted = |v: &[Logic]| {
            let mut v = v.to_vec();
            v.in_order_by_key(Logic::text);
            v
        };
        match (a, b) {
            // a -> b & c    -->  a -> b  ;  a -> c
            (a, Logic::And(args)) => {
                for arg in sorted(args) {
                    self.process(a, &arg);
                }
            }
            // a -> b | c    -->  !b & !c -> !a
            //               -->   a & !b -> c
            //               -->   a & !c -> b
            (a, Logic::Or(args)) => {
                if !a.is_logic() && args.contains(a) {
                    return; // tautology:  a -> a|c|...
                }
                self.process(&Logic::and(args.iter().map(Logic::not)), &a.not());
                for arg in sorted(args) {
                    let rest = args.iter().filter(|x| **x != arg).cloned();
                    self.process(&Logic::and([a.clone(), arg.not()]), &Logic::or(rest));
                }
            }
            // a & b -> c    -->  irreducible: the basis of the beta-network
            (Logic::And(args), b) => {
                if !args.contains(b) {
                    self.proved.push(Rule(a.clone(), b.clone()));
                }
            }
            (Logic::Or(args), b) => {
                if !args.contains(b) {
                    for arg in sorted(args) {
                        self.process(&arg, b);
                    }
                }
            }
            // both a and b are atoms
            (a, b) => {
                self.proved.push(Rule(a.clone(), b.clone()));
                self.proved.push(Rule(b.not(), a.not()));
            }
        }
    }
}

/// `FactRules(rules)`.
fn fact_rules(rules: &Obj) -> Obj {
    let rules: Vec<String> = match rules {
        Obj::Str(s) => s.lines().map(str::to_string).collect(),
        o => (items(o).iter())
            .map(|r| match r {
                Obj::Str(r) => r.to_string(),
                _ => not_ported("a rule that is no string"),
            })
            .collect(),
    };
    let mut prover = Prover::default();
    for rule in &rules {
        // a, op, b = rule.split(None, 2)
        let mut parts = rule.trim_start().splitn(2, char::is_whitespace);
        let a = parts.next().unwrap_or("");
        let rest = parts.next().unwrap_or("").trim_start();
        let mut parts = rest.splitn(2, char::is_whitespace);
        let op = parts.next().unwrap_or("");
        let b = parts.next().unwrap_or("").trim_start();
        if b.is_empty() {
            value_error("not enough values to unpack");
        }
        let (a, b) = (Logic::parse(a), Logic::parse(b));
        match op {
            "->" => prover.process(&a, &b),
            "==" => {
                prover.process(&a, &b);
                prover.process(&b, &a);
            }
            _ => value_error(format!("unknown op '{op}'")),
        }
    }
    let (beta, alpha): (Vec<_>, Vec<_>) =
        (prover.proved.into_iter()).partition(|Rule(a, _)| matches!(a, Logic::And(_)));
    let beta_rules = beta.iter().map(|Rule(cond, implied)| match cond {
        Logic::And(v) => {
            let cond = set(v.iter().map(Logic::pair).collect());
            Obj::tuple(vec![cond, implied.pair()])
        }
        _ => unreachable!("a beta rule has an And"),
    });
    let beta_rules = Obj::list(beta_rules.collect());
    let routes = apply_beta_to_alpha_route(&deduce_alpha_implications(&alpha), &beta);
    let mut defined: Vec<Obj> = Vec::new();
    for k in routes.keys().map(Logic::base) {
        if !defined.iter().any(|x| py_eq(x, &k)) {
            defined.push(k);
        }
    }
    let full: Vec<(Obj, Obj)> = (routes.iter())
        .map(|(k, (v, _))| (k.pair(), set(v.iter().map(Logic::pair).collect())))
        .collect();
    let triggers = |v: &[usize]| Obj::list(v.iter().map(|i| int(*i as i64)).collect());
    let triggers = routes.iter().map(|(k, (_, v))| (k.pair(), triggers(v)));
    let triggers = default_dict("set", triggers.collect());
    let prereq = default_dict("set", rules_2prereq(&full));
    let attributes = vec![
        ("beta_rules", beta_rules),
        ("defined_facts", set(defined)),
        ("full_implications", default_dict("set", full)),
        ("beta_triggers", triggers),
        ("prereq", prereq),
    ];
    Obj::Inst(Instance::new(RULES, Obj::None, attributes))
}

/// The rules of `_generate_assumption_rules()`.
static ASSUMPTIONS: &str = "\
integer        ->  rational
rational       ->  real
rational       ->  algebraic
algebraic      ->  complex
transcendental ==  complex & !algebraic
real           ->  hermitian
imaginary      ->  complex
imaginary      ->  antihermitian
extended_real  ->  commutative
complex        ->  commutative
complex        ->  finite
odd            ==  integer & !even
even           ==  integer & !odd
real           ->  complex
extended_real  ->  real | infinite
real           ==  extended_real & finite
extended_real        ==  extended_negative | zero | extended_positive
extended_negative    ==  extended_nonpositive & extended_nonzero
extended_positive    ==  extended_nonnegative & extended_nonzero
extended_nonpositive ==  extended_real & !extended_positive
extended_nonnegative ==  extended_real & !extended_negative
real           ==  negative | zero | positive
negative       ==  nonpositive & nonzero
positive       ==  nonnegative & nonzero
nonpositive    ==  real & !positive
nonnegative    ==  real & !negative
positive       ==  extended_positive & finite
negative       ==  extended_negative & finite
nonpositive    ==  extended_nonpositive & finite
nonnegative    ==  extended_nonnegative & finite
nonzero        ==  extended_nonzero & finite
zero           ->  even & finite
zero           ==  extended_nonnegative & extended_nonpositive
zero           ==  nonnegative & nonpositive
nonzero        ->  real
prime          ->  integer & positive
composite      ->  integer & positive & !prime
!composite     ->  !positive | !even | prime
irrational     ==  real & !rational
imaginary      ->  !extended_real
infinite       ==  !finite
noninteger     ==  extended_real & !integer
extended_nonzero == extended_real & !zero";

/// `(name, value)`.
type Literal = (String, bool);

fn literal(o: &Obj) -> Literal {
    match pair(o) {
        (Obj::Str(k), Obj::Bool(v)) => (k.to_string(), v),
        _ => not_ported("a fact that is no name and bool"),
    }
}

fn literal_obj((k, v): &Literal) -> Obj {
    Obj::tuple(vec![Obj::str(k), Obj::Bool(*v)])
}

fn literal_repr((k, v): &Literal) -> String {
    format!("('{k}', {})", if *v { "True" } else { "False" })
}

fn sorted_literals(o: &Obj) -> Vec<Literal> {
    let mut v: Vec<Literal> = items(o).iter().map(literal).collect();
    v.in_order();
    v
}

fn sorted_names(v: impl Iterator<Item = Obj>) -> Vec<String> {
    let mut v: Vec<String> = v
        .map(|o| match o {
            Obj::Str(s) => s.to_string(),
            _ => not_ported("a fact that is no name"),
        })
        .collect();
    v.in_order();
    v
}

/// The beta rules in the order of `_beta_rules_lines`, by the literal that
/// they imply, each with its place in `self.beta_rules`.
fn grouped_beta_rules(rules: &Instance) -> Vec<(Literal, Vec<Literal>, usize)> {
    let rules = items(&rules.get("beta_rules"));
    let mut v: Vec<_> = (rules.iter().map(pair).enumerate())
        .map(|(n, (cond, implied))| (literal(&implied), sorted_literals(&cond), n))
        .collect();
    v.in_order_by(|a, b| a.0.cmp(&b.0));
    v
}

/// The pairs of `self.beta_triggers`, sorted, with the places that the rules
/// have in [`grouped_beta_rules`].
fn grouped_triggers(rules: &Instance) -> Vec<(Literal, Vec<usize>)> {
    let grouped = grouped_beta_rules(rules);
    let place = |n: &Obj| {
        (grouped.iter())
            .position(|(_, _, m)| matches!(n, Obj::Int(n) if n.as_usize() == Some(*m)))
            .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("{n:?}")))
    };
    let triggers = pairs_of(&rules.get("beta_triggers")).expect("a defaultdict");
    let mut v: Vec<_> = (triggers.iter())
        .map(|(k, v)| (literal(k), items(v).iter().map(place).collect()))
        .collect();
    v.in_order();
    v
}

/// `self._to_python()`.
fn to_python(rules: &Instance) -> String {
    let mut out: Vec<String> = Vec::new();
    let facts = sorted_names(items(&rules.get("defined_facts")).into_iter());
    out.push("defined_facts = [".into());
    out.extend(facts.iter().map(|f| format!("    '{f}',")));
    out.extend(["] # defined_facts", "", "", "full_implications = dict( ["].map(String::from));
    let Obj::Inst(full) = rules.get("full_implications") else {
        not_ported("full_implications that are no defaultdict");
    };
    for f in &facts {
        for value in [true, false] {
            let key = (f.clone(), value);
            let shown = if value { "True" } else { "False" };
            out.push(format!("    # Implications of {f} = {shown}:"));
            out.push(format!("    ({}, set( (", literal_repr(&key)));
            let implied = sorted_literals(&item(&full, &literal_obj(&key)));
            out.extend(
                implied
                    .iter()
                    .map(|l| format!("        {},", literal_repr(l))),
            );
            out.extend(["       ) ),", "     ),"].map(String::from));
        }
    }
    out.extend([" ] ) # full_implications", "", "", "prereq = {", ""].map(String::from));
    let prereq = pairs_of(&rules.get("prereq")).expect("a defaultdict");
    for f in sorted_names(prereq.iter().map(|(k, _)| k.clone())) {
        let (_, from) = &prereq[position(&prereq, &Obj::str(&f)).expect("a key")];
        out.push(format!("    # facts that could determine the value of {f}"));
        out.push(format!("    '{f}': {{"));
        let from = sorted_names(items(from).into_iter());
        out.extend(from.iter().map(|p| format!("        '{p}',")));
        out.extend(["    },", ""].map(String::from));
    }
    out.extend(["} # prereq", "", ""].map(String::from));
    out.push("# Note: the order of the beta rules is used in the beta_triggers".into());
    out.extend(["beta_rules = [", ""].map(String::from));
    let mut last = None;
    for (implied, cond, _) in grouped_beta_rules(rules) {
        if last.as_ref() != Some(&implied) {
            if last.is_some() {
                out.push(String::new());
            }
            let value = if implied.1 { "True" } else { "False" };
            out.push(format!("    # Rules implying {} = {value}", implied.0));
        }
        let cond: Vec<String> = cond.iter().map(literal_repr).collect();
        out.push(format!("    ({{{}}},", cond.join(", ")));
        out.push(format!("        {}),", literal_repr(&implied)));
        last = Some(implied);
    }
    if last.is_some() {
        out.push(String::new());
    }
    out.extend(["] # beta_rules", "beta_triggers = {"].map(String::from));
    for (k, v) in grouped_triggers(rules) {
        out.push(format!("    {}: {v:?},", literal_repr(&k)));
    }
    out.extend(["} # beta_triggers", "", ""].map(String::from));
    out.push(
        "generated_assumptions = {'defined_facts': defined_facts, 'full_implications': \
         full_implications,"
            .into(),
    );
    out.push(
        "               'prereq': prereq, 'beta_rules': beta_rules, 'beta_triggers': \
         beta_triggers}"
            .into(),
    );
    out.join("\n")
}

/// `_load_pre_generated_assumption_rules()`: SymPy reads them from the file
/// that `_to_python` wrote, which holds the beta rules in its own order.
fn load_rules() -> Obj {
    let made = fact_rules(&Obj::str(ASSUMPTIONS));
    let Obj::Inst(rules) = &made else {
        unreachable!("a FactRules is an object")
    };
    to_python(rules); // (gives full_implications the keys that imply nothing)
    let literals = |v: &[Literal]| set(v.iter().map(literal_obj).collect());
    let beta = (grouped_beta_rules(rules).iter())
        .map(|(implied, cond, _)| Obj::tuple(vec![literals(cond), literal_obj(implied)]))
        .collect();
    let places = |v: &[usize]| Obj::list(v.iter().map(|i| int(*i as i64)).collect());
    let triggers = (grouped_triggers(rules).iter())
        .map(|(k, v)| (literal_obj(k), places(v)))
        .collect();
    // (the file has them sorted: by name, and True before False)
    let in_order = |name: &str| {
        let mut v = pairs_of(&rules.get(name)).expect("a defaultdict");
        v.sort_by_cached_key(|(k, _)| match k {
            Obj::Tuple(t) => (format!("{:?}", t[0]), matches!(t[1], Obj::Bool(false))),
            k => (format!("{k:?}"), false),
        });
        default_dict("set", v)
    };
    let attributes = vec![
        ("beta_rules", Obj::list(beta)),
        ("defined_facts", rules.get("defined_facts")),
        ("full_implications", in_order("full_implications")),
        ("beta_triggers", default_dict("set", triggers)),
        ("prereq", in_order("prereq")),
    ];
    Obj::Inst(Instance::new(RULES, Obj::None, attributes))
}

/// `d.get(k)` of a dict, as an index.
fn position(d: &[(Obj, Obj)], k: &Obj) -> Option<usize> {
    d.iter().position(|(x, _)| py_eq(x, k))
}

/// `self._tell(k, v)`.
fn tell(kb: &Instance, k: &Obj, v: &Obj) -> bool {
    let Obj::Dict(d) = kb.base() else {
        not_ported("this FactKB");
    };
    let mut d = d.borrow_mut();
    match position(&d, k) {
        Some(i) if !matches!(d[i].1, Obj::None) => {
            if !py_eq(&d[i].1, v) {
                raise(ErrorKind::InconsistentAssumptions, format!("{k:?}={v:?}"));
            }
            return false;
        }
        Some(i) => d[i].1 = v.clone(),
        None => d.push((k.clone(), v.clone())),
    }
    true
}

fn pair(o: &Obj) -> (Obj, Obj) {
    match items(o).as_slice() {
        [a, b] => (a.clone(), b.clone()),
        _ => value_error("not a pair"),
    }
}

/// `self.deduce_all_facts(facts)`.
fn deduce_all_facts(kb: &Instance, facts: &Obj) {
    let Obj::Inst(rules) = kb.get("rules") else {
        not_ported("a FactKB with these rules");
    };
    let table = |name: &str| match rules.get(name) {
        Obj::Inst(i) => i,
        _ => not_ported("a table that is no defaultdict"),
    };
    let (implications, triggers) = (table("full_implications"), table("beta_triggers"));
    let beta_rules = items(&rules.get("beta_rules"));
    let mut facts = pairs_of(facts).unwrap_or_else(|| items(facts).iter().map(pair).collect());
    while !facts.is_empty() {
        let mut may_trigger: PySet<usize> = PySet::new();
        // --- alpha chains ---
        for (k, v) in &facts {
            if !tell(kb, k, v) || matches!(v, Obj::None) {
                continue;
            }
            let key = Obj::tuple(vec![k.clone(), v.clone()]);
            for p in set_order(items(&item(&implications, &key))) {
                let (k, v) = pair(&p);
                tell(kb, &k, &v);
            }
            for i in items(&item(&triggers, &key)) {
                may_trigger.add(small(&i) as usize);
            }
        }
        // --- beta chains ---
        let known = pairs_of(&kb.base()).unwrap_or_default();
        let holds = |p: &Obj| {
            let (k, v) = pair(p);
            match (position(&known, &k).map(|i| &known[i].1), &v) {
                (Some(Obj::Bool(a)), Obj::Bool(b)) => a == b,
                (None | Some(Obj::None), Obj::None) => true,
                (_, Obj::Bool(_) | Obj::None) => false,
                _ => not_ported("a fact that is no bool"),
            }
        };
        facts = Vec::new();
        for &index in may_trigger.iter() {
            let (cond, implied) = pair(&beta_rules[index]);
            if items(&cond).iter().all(holds) {
                facts.push(pair(&implied));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// functions, methods and operators

/// `str(o)` and `hash(o)` of an object of `sympy.core.logic`.
pub(in crate::parsing) fn text_and_hash(o: &Obj) -> Option<(String, i64)> {
    let Obj::Inst(i) = o else { return None };
    [AND, OR, NOT].contains(&i.path()).then(|| {
        let logic = Logic::read(o);
        (logic.text(), logic.py_hash())
    })
}

/// Calls the function or class `name` of `sympy.core`.
pub(super) fn call(name: &str, args: &mut Args) -> Option<Obj> {
    let rules = |o: &Obj| -> Vec<Rule> {
        (items(o).iter().map(pair))
            .map(|(a, b)| Rule(Logic::read(&a), Logic::read(&b)))
            .collect()
    };
    let write = |v: &PySet<Logic>| set(v.iter().map(Logic::write).collect());
    Some(match name {
        "logic.And" | "logic.Or" => {
            let v: Vec<Logic> = args.pos.iter().map(Logic::read).collect();
            args.pos.clear();
            Logic::join(v, name == "logic.Or").write()
        }
        "logic.Not" => {
            let [a] = args.bind(["arg"], 1);
            match required(a) {
                Obj::Int(_) | Obj::None => value_error("Not: unknown argument"),
                a => Logic::read(&a).not().write(),
            }
        }
        "logic.Logic" => {
            args.no_more_keywords();
            let v = vec![("args", Obj::tuple(std::mem::take(&mut args.pos)))];
            Obj::Inst(Instance::new("sympy.core.logic.Logic", Obj::None, v))
        }
        "logic.And.flatten" | "logic.Or.flatten" | "logic.AndOr_Base.flatten" => {
            let [v] = args.bind(["args"], 1);
            let mut queue = items(&required(v));
            let (class, mut at, mut out) = (name.trim_end_matches(".flatten"), 0, vec![]);
            while at < queue.len() {
                let a = queue[at].clone();
                at += 1;
                match &a {
                    Obj::Inst(i)
                        if i.path() == format!("sympy.core.{class}")
                            || class == "logic.AndOr_Base" && (i.is(AND) || i.is(OR)) =>
                    {
                        queue.extend(items(&i.get("args")));
                    }
                    _ => out.push(a),
                }
            }
            Obj::tuple(out)
        }
        "logic.Logic.fromstring" => {
            let [t] = args.bind(["text"], 1);
            match required(t) {
                Obj::Str(t) => Logic::parse(&t).write(),
                _ => not_ported("Logic.fromstring of an object that is no string"),
            }
        }
        "facts.deduce_alpha_implications" => {
            let [v] = args.bind(["implications"], 1);
            let v = deduce_alpha_implications(&rules(&required(v)));
            default_dict(
                "set",
                v.iter().map(|(k, v)| (k.write(), write(v))).collect(),
            )
        }
        "facts.apply_beta_to_alpha_route" => {
            let [alpha, beta] = args.bind(["alpha_implications", "beta_rules"], 2);
            let alpha = pairs_of(&required(alpha))
                .unwrap_or_else(|| not_ported("implications that are no dict"));
            let alpha = (alpha.iter())
                .map(|(k, v)| (Logic::read(k), items(v).iter().map(Logic::read).collect()))
                .collect();
            let routes = apply_beta_to_alpha_route(&alpha, &rules(&required(beta)));
            let route = |(v, i): &(PySet<Logic>, Vec<usize>)| {
                let i = i.iter().map(|i| int(*i as i64)).collect();
                Obj::tuple(vec![write(v), Obj::list(i)])
            };
            dict(routes.iter().map(|(k, r)| (k.write(), route(r))).collect())
        }
        "facts.rules_2prereq" => {
            let [r] = args.bind(["rules"], 1);
            let r = pairs_of(&required(r)).unwrap_or_else(|| not_ported("rules that are no dict"));
            default_dict("set", rules_2prereq(&r))
        }
        "facts.FactRules" => {
            let [r] = args.bind(["rules"], 1);
            fact_rules(&required(r))
        }
        "assumptions._generate_assumption_rules" => {
            args.bind::<0>([], 0);
            fact_rules(&Obj::str(ASSUMPTIONS))
        }
        "assumptions._load_pre_generated_assumption_rules" => {
            args.bind::<0>([], 0);
            load_rules()
        }
        "facts.FactKB" => {
            let [r] = args.bind(["rules"], 1);
            let attributes = vec![("rules", required(r))];
            Obj::Inst(Instance::new(KB, dict(vec![]), attributes))
        }
        _ => return None,
    })
}

pub(super) fn method(i: &Instance, name: &str, args: &mut Args) -> Option<Obj> {
    Some(match (i.path(), name) {
        (AND | OR | NOT, "expand") => {
            args.bind::<0>([], 0);
            let a = Logic::read(&Obj::Inst(Instance::new(
                i.path(),
                Obj::None,
                vec![("args", i.get("args"))],
            )));
            a.expand().write()
        }
        (RULES, "print_rules") => {
            args.bind::<0>([], 0);
            Obj::list(to_python(i).split('\n').map(Obj::str).collect())
        }
        (RULES, "_to_python") => {
            args.bind::<0>([], 0);
            Obj::str(&to_python(i))
        }
        (KB, "deduce_all_facts") => {
            let [facts] = args.bind(["facts"], 1);
            deduce_all_facts(i, &required(facts));
            Obj::None
        }
        (KB, "_tell") => {
            let [k, v] = args.bind(["k", "v"], 2);
            Obj::Bool(tell(i, &required(k), &required(v)))
        }
        (DEFAULT_DICT | KB, _) => {
            let args = std::mem::replace(args, Args::new(vec![], vec![]));
            return Some(dispatch::method(&i.base(), name, args.pos, args.kw));
        }
        _ => return None,
    })
}

/// `x == y` if one of them is an object of this module.
pub(super) fn eq(x: &Obj, y: &Obj) -> Option<bool> {
    let ours = |o: &Obj, paths: &[&str]| matches!(o, Obj::Inst(i) if paths.contains(&i.path()));
    let dicts = [DEFAULT_DICT, KB];
    if ours(x, &dicts) || ours(y, &dicts) {
        return Some(match (pairs_of(x), pairs_of(y)) {
            (Some(a), Some(b)) => py_eq(&dict(a), &dict(b)),
            _ => false,
        });
    }
    let logic = [AND, OR, NOT];
    match (ours(x, &logic), ours(y, &logic)) {
        (true, true) => Some(Logic::read(x) == Logic::read(y)),
        (false, false) => None,
        _ => Some(false),
    }
}
