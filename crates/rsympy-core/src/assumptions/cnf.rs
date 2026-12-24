//! `sympy.assumptions.cnf`: propositions as sets of clauses.
//!
//! SymPy keeps clauses in sets; here they stay in the order they are made,
//! each once.

use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::construct::raw;
use crate::expr::{Expr, FxHasher};
use crate::generated::{ClassId as C, Tag};
use crate::generated_assumptions::{COMPOSITE, Clause as TableClause};
use crate::logic::boolalg::{and, combinations, not, or};
use crate::py::PyIntSet;

use super::{apply, arguments, function, is_applied, predicate, relation, relation_class};

/// `Literal(lit, is_Not)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Literal {
    pub lit: Expr,
    pub is_not: bool,
}

impl Literal {
    fn hash64(&self) -> u64 {
        let mut h = FxHasher::default();
        self.hash(&mut h);
        h.finish()
    }

    /// `~self`.
    pub fn invert(&self) -> Literal {
        Literal {
            lit: self.lit.clone(),
            is_not: !self.is_not,
        }
    }
}

/// A `frozenset` of literals.
#[derive(Clone, Debug)]
pub struct Clause {
    literals: Rc<[Literal]>,
    hash: u64,
}

impl Clause {
    pub fn new(items: Vec<Literal>) -> Clause {
        let mut literals: Vec<Literal> = Vec::with_capacity(items.len());
        for l in items {
            if !literals.contains(&l) {
                literals.push(l);
            }
        }
        let hash = literals
            .iter()
            .fold(0u64, |h, l| h.wrapping_add(l.hash64()));
        Clause {
            literals: literals.into(),
            hash,
        }
    }

    pub fn literals(&self) -> &[Literal] {
        &self.literals
    }

    fn union(&self, other: &Clause) -> Clause {
        Clause::new(
            self.literals
                .iter()
                .chain(&*other.literals)
                .cloned()
                .collect(),
        )
    }
}

impl PartialEq for Clause {
    fn eq(&self, other: &Clause) -> bool {
        self.hash == other.hash
            && self.literals.len() == other.literals.len()
            && self.literals.iter().all(|l| other.literals.contains(l))
    }
}

impl Eq for Clause {}

impl Hash for Clause {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

/// The negation normal form `to_NNF` makes.
#[derive(Clone, Debug)]
pub enum Nnf {
    Lit(Literal),
    And(Vec<Nnf>),
    Or(Vec<Nnf>),
}

impl Nnf {
    /// `~self`.
    pub fn invert(&self) -> Nnf {
        let all = |v: &[Nnf]| v.iter().map(Nnf::invert).collect();
        match self {
            Nnf::Lit(l) => Nnf::Lit(l.invert()),
            Nnf::And(v) => Nnf::Or(all(v)),
            Nnf::Or(v) => Nnf::And(all(v)),
        }
    }
}

/// `get_composite_predicates().get(pred)`: the predicates it is the Or of.
fn composite(p: &Expr) -> Option<&'static [C]> {
    COMPOSITE
        .iter()
        .find(|(c, _)| p.is_cls(*c))
        .map(|(_, v)| *v)
}

/// `get_composite_predicates()`.
pub fn composites() -> Vec<(Expr, Expr)> {
    let parts = |v: &[C]| or(v.iter().map(|c| predicate(*c)).collect());
    let pair = |(c, v): &(C, &[C])| (predicate(*c), parts(v));
    COMPOSITE.iter().map(pair).collect()
}

/// The `composite_map` of `to_NNF`.
#[derive(Clone, Copy)]
pub enum Composites<'a> {
    /// `get_composite_predicates()`
    All,
    Map(&'a [(Expr, Expr)]),
}

/// `e.rcall(*args)` of predicates and what `Or`, `And`, ... make of them.
fn rcall(e: &Expr, args: &[Expr]) -> Expr {
    if e.is_a(Tag::Predicate) {
        return apply(e, args.to_vec());
    }
    match e.args() {
        [] => e.clone(),
        v => e.func(v.iter().map(|a| rcall(a, args)).collect()),
    }
}

/// `to_NNF(expr, composite_map)`.
pub fn to_nnf(expr: &Expr, composites: Composites) -> Nnf {
    let rec = |e: &Expr| to_nnf(e, composites);
    let all = |v: &[Expr]| -> Vec<Nnf> { v.iter().map(rec).collect() };
    let converted;
    let expr = match relation_class(expr.cls()) {
        Some(p) => {
            converted = relation(p, expr.arg(0), expr.arg(1));
            &converted
        }
        None => expr,
    };
    let args = expr.args();
    match expr.cls() {
        C::Not => rec(&args[0]).invert(),
        C::Or => Nnf::Or(all(args)),
        C::And => Nnf::And(all(args)),
        C::Nand => Nnf::And(all(args)).invert(),
        C::Nor => Nnf::Or(all(args)).invert(),
        C::Xor | C::Xnor => {
            let mut cnfs = Vec::new();
            for i in (0..=args.len()).step_by(2) {
                for neg in combinations(args.len(), i) {
                    // `s in neg`: by value
                    let clause = args
                        .iter()
                        .map(|a| {
                            let x = rec(a);
                            if neg.iter().any(|n| args[*n] == *a) {
                                x.invert()
                            } else {
                                x
                            }
                        })
                        .collect();
                    cnfs.push(Nnf::Or(clause));
                }
            }
            if expr.is_cls(C::Xor) {
                Nnf::And(cnfs)
            } else {
                Nnf::And(cnfs).invert()
            }
        }
        C::Implies => Nnf::Or(vec![rec(&args[0]).invert(), rec(&args[1])]),
        C::Equivalent => Nnf::And(
            (0..args.len())
                .map(|i| {
                    let next = args.get(i + 1).unwrap_or(&args[0]);
                    Nnf::Or(vec![rec(&args[i]).invert(), rec(next)])
                })
                .collect(),
        ),
        C::ITE => {
            let [l, m, r] = [0, 1, 2].map(|i| rec(&args[i]));
            Nnf::And(vec![Nnf::Or(vec![l.invert(), m]), Nnf::Or(vec![l, r])])
        }
        _ => {
            let applied = is_applied(expr);
            let pred = if applied { function(expr) } else { expr };
            let of = |p: Expr| match applied {
                true => rec(&rcall(&p, arguments(expr))),
                false => rec(&p),
            };
            if pred.is_a(Tag::Predicate) {
                match composites {
                    Composites::All => {
                        if let Some(parts) = composite(pred) {
                            return Nnf::Or(parts.iter().map(|c| of(predicate(*c))).collect());
                        }
                    }
                    Composites::Map(map) => {
                        if let Some((_, p)) = map.iter().find(|(k, _)| k == pred) {
                            return of(p.clone());
                        }
                    }
                }
            }
            Nnf::Lit(Literal {
                lit: expr.clone(),
                is_not: false,
            })
        }
    }
}

/// `CNF`: a set of clauses.
#[derive(Clone, Debug, Default)]
pub struct Cnf {
    clauses: Vec<Clause>,
    index: HashSet<Clause>,
}

impl Cnf {
    pub fn clauses(&self) -> &[Clause] {
        &self.clauses
    }

    pub fn from_clauses(clauses: impl IntoIterator<Item = Clause>) -> Cnf {
        let mut c = Cnf::default();
        for x in clauses {
            c.add_clause(x);
        }
        c
    }

    pub fn add_clause(&mut self, c: Clause) {
        if self.index.insert(c.clone()) {
            self.clauses.push(c);
        }
    }

    /// `self.add_clauses(other.clauses)`.
    pub fn add_clauses(&mut self, other: &Cnf) {
        for c in &other.clauses {
            self.add_clause(c.clone());
        }
    }

    /// `CNF.to_CNF(expr)`.
    pub fn to_cnf(expr: &Expr) -> Cnf {
        distribute_and_over_or(&to_nnf(expr, Composites::All))
    }

    /// `CNF.from_prop(prop)`.
    pub fn from_prop(prop: &Expr) -> Cnf {
        Cnf::to_cnf(prop)
    }

    /// `self.add(prop)`.
    pub fn add(&mut self, prop: &Expr) {
        self.add_clauses(&Cnf::to_cnf(prop));
    }

    /// `self.extend(props)`.
    pub fn extend(&mut self, props: &[Expr]) {
        for p in props {
            self.add(p);
        }
    }

    /// `self.all_predicates()`.
    pub fn all_predicates(&self) -> Vec<Expr> {
        let mut seen = HashSet::new();
        self.clauses
            .iter()
            .flat_map(|c| c.literals.iter())
            .filter(|l| seen.insert(&l.lit))
            .map(|l| l.lit.clone())
            .collect()
    }

    /// `self._or(cnf)`.
    pub fn or(&self, other: &Cnf) -> Cnf {
        Cnf::from_clauses(
            self.clauses
                .iter()
                .flat_map(|a| other.clauses.iter().map(|b| a.union(b))),
        )
    }

    /// `self._and(cnf)`.
    pub fn and(&self, other: &Cnf) -> Cnf {
        let mut c = self.clone();
        c.add_clauses(other);
        c
    }

    /// `self._not()`.
    pub fn invert(&self) -> Cnf {
        let negated = |c: &Clause| {
            Cnf::from_clauses(c.literals.iter().map(|l| Clause::new(vec![l.invert()])))
        };
        let Some((last, rest)) = self.clauses.split_last() else {
            crate::error::raise(
                crate::error::ErrorKind::IndexError,
                "list index out of range",
            )
        };
        rest.iter().fold(negated(last), |ll, c| ll.or(&negated(c)))
    }

    /// `CNF.CNF_to_cnf(self)`.
    pub fn to_expr(&self) -> Expr {
        and(self
            .clauses
            .iter()
            .map(|c| {
                or(c.literals
                    .iter()
                    .map(|l| if l.is_not { not(&l.lit) } else { l.lit.clone() })
                    .collect())
            })
            .collect())
    }
}

/// `distribute_AND_over_OR(expr)`.
pub fn distribute_and_over_or(e: &Nnf) -> Cnf {
    match e {
        Nnf::Lit(l) => Cnf::from_clauses([Clause::new(vec![l.clone()])]),
        Nnf::Or(v) => fold(v, |a, b| a.or(&b)),
        Nnf::And(v) => fold(v, |mut a, b| {
            a.add_clauses(&b);
            a
        }),
    }
}

/// `CNF.all_or(*cnfs)` or `CNF.all_and(*cnfs)`.
fn fold(v: &[Nnf], f: impl Fn(Cnf, Cnf) -> Cnf) -> Cnf {
    v.iter()
        .map(distribute_and_over_or)
        .reduce(f)
        .unwrap_or_else(|| {
            crate::error::raise(
                crate::error::ErrorKind::IndexError,
                "tuple index out of range",
            )
        })
}

/// `EncodedCNF`: clauses of numbered literals.
#[derive(Clone, Debug, Default)]
pub struct EncodedCnf {
    pub data: Vec<Vec<i32>>,
    pub encoding: HashMap<Expr, i32>,
    pub symbols: Vec<Expr>,
}

impl EncodedCnf {
    /// `EncodedCNF(data, dict(zip(symbols, range(1, len(symbols) + 1))))`.
    pub fn new(data: Vec<Vec<i32>>, symbols: Vec<Expr>) -> EncodedCnf {
        let encoding = symbols
            .iter()
            .enumerate()
            .map(|(i, x)| (x.clone(), i as i32 + 1))
            .collect();
        EncodedCnf {
            data,
            encoding,
            symbols,
        }
    }

    /// The generated facts about predicates that are not applied.
    pub fn of_table(facts: &[TableClause]) -> EncodedCnf {
        let mut e = EncodedCnf::default();
        for clause in facts {
            let c = clause
                .iter()
                .map(|(c, n)| {
                    e.encode_arg(&Literal {
                        lit: raw(*c, Vec::new()),
                        is_not: *n,
                    })
                })
                .collect();
            e.data.push(c);
        }
        e
    }

    /// `EncodedCNF().from_cnf(cnf)`.
    pub fn from_cnf(cnf: &Cnf) -> EncodedCnf {
        let mut e = EncodedCnf::new(Vec::new(), cnf.all_predicates());
        e.add_from_cnf(cnf);
        e
    }

    /// `self.add_prop(prop)`.
    pub fn add_prop(&mut self, prop: &Expr) {
        self.add_from_cnf(&Cnf::from_prop(prop));
    }

    /// `self.add_from_cnf(cnf)`.
    pub fn add_from_cnf(&mut self, cnf: &Cnf) {
        for c in cnf.clauses() {
            let c = self.encode(c);
            self.data.push(c);
        }
    }

    /// `self.encode_arg(arg)`.
    pub fn encode_arg(&mut self, arg: &Literal) -> i32 {
        let value = match self.encoding.get(&arg.lit) {
            Some(v) => *v,
            None => {
                self.symbols.push(arg.lit.clone());
                let v = self.symbols.len() as i32;
                self.encoding.insert(arg.lit.clone(), v);
                v
            }
        };
        if arg.is_not { -value } else { value }
    }

    /// `self.encode(clause)`.
    pub fn encode(&mut self, clause: &Clause) -> Vec<i32> {
        // a set of ints; the solver watches its first and last literal
        let mut out = PyIntSet::new();
        for l in clause.literals() {
            let v = if l.lit.is_cls(C::BooleanFalse) {
                0
            } else {
                self.encode_arg(l)
            };
            out.add(v.into());
        }
        out.iter()
            .map(|v| v.as_i64().expect("a literal") as i32)
            .collect()
    }
}
