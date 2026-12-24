//! `sympy.unify.core`: unification of expression trees.
//!
//! The trees are [`Term`]s over leaves of any type that has Python's `==`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::strategies::Rule;
use std::fmt;
use std::iter;
use std::rc::Rc;

/// What a [`Term::CondVariable`] requires of its match. Two are equal when
/// they are the same function.
pub struct Valid<L>(Rule<Term<L>, bool>);

impl<L> Valid<L> {
    pub fn new(f: impl Fn(&Term<L>) -> bool + 'static) -> Valid<L> {
        Valid(Rc::new(f))
    }

    pub fn call(&self, x: &Term<L>) -> bool {
        (self.0)(x)
    }
}

impl<L> Clone for Valid<L> {
    fn clone(&self) -> Valid<L> {
        Valid(self.0.clone())
    }
}

impl<L> PartialEq for Valid<L> {
    fn eq(&self, other: &Valid<L>) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl<L> fmt::Debug for Valid<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("<valid>")
    }
}

/// The type of a sequence: a list never equals a tuple.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seq {
    List,
    Tuple,
}

/// A node of an expression tree.
#[derive(Clone, Debug, PartialEq)]
pub enum Term<L> {
    /// Any other object.
    Leaf(L),
    /// `Compound(op, args)`: an inner node. The args are a list or tuple.
    Compound(Rc<Compound<L>>),
    /// `Variable(arg)`: a wild token.
    Variable(L),
    /// `CondVariable(arg, valid)`: a wild token that matches what `valid`
    /// accepts.
    CondVariable(L, Valid<L>),
    /// A list or tuple.
    Args(Seq, Rc<[Term<L>]>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Compound<L> {
    pub op: Term<L>,
    pub seq: Seq,
    pub args: Rc<[Term<L>]>,
}

impl<L> Term<L> {
    /// `Compound(op, args)` with a tuple of args.
    pub fn compound(op: L, args: Vec<Term<L>>) -> Term<L> {
        Term::new_compound(Term::Leaf(op), Seq::Tuple, args.into())
    }

    pub fn new_compound(op: Term<L>, seq: Seq, args: Rc<[Term<L>]>) -> Term<L> {
        Term::Compound(Rc::new(Compound { op, seq, args }))
    }
}

/// `", ".join(map(str, args))`.
fn joined<L: fmt::Display>(args: &[Term<L>], f: &mut fmt::Formatter<'_>) -> fmt::Result {
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            f.write_str(", ")?;
        }
        write!(f, "{a}")?;
    }
    Ok(())
}

/// `str(term)`. (Python writes the items of a list or tuple with `repr`,
/// which is not known of a leaf here.)
impl<L: fmt::Display> fmt::Display for Term<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Leaf(l) => write!(f, "{l}"),
            Term::Compound(c) => {
                write!(f, "{}[", c.op)?;
                joined(&c.args, f)?;
                f.write_str("]")
            }
            Term::Variable(v) => write!(f, "Variable({v})"),
            Term::CondVariable(v, _) => write!(f, "CondVariable({v})"),
            Term::Args(Seq::List, a) if a.is_empty() => f.write_str("[]"),
            Term::Args(Seq::Tuple, a) if a.is_empty() => f.write_str("()"),
            Term::Args(..) => not_ported("str of a list or tuple in a unify term"),
        }
    }
}

/// The mapping `{variable: subtree}` in the order of its insertions.
#[derive(Clone, Debug)]
pub struct Subst<L>(Vec<(Term<L>, Term<L>)>);

impl<L> Default for Subst<L> {
    fn default() -> Subst<L> {
        Subst(Vec::new())
    }
}

impl<L: Clone + PartialEq> Subst<L> {
    pub fn new() -> Subst<L> {
        Subst::default()
    }

    pub fn get(&self, var: &Term<L>) -> Option<&Term<L>> {
        self.0.iter().find(|(k, _)| k == var).map(|(_, v)| v)
    }

    /// `s[var] = val`: a key that is there keeps its place.
    pub fn insert(&mut self, var: Term<L>, val: Term<L>) {
        match self.0.iter_mut().find(|(k, _)| *k == var) {
            Some((_, v)) => *v = val,
            None => self.0.push((var, val)),
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = &(Term<L>, Term<L>)> {
        self.0.iter()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// `dict == dict`: the order does not count.
impl<L: Clone + PartialEq> PartialEq for Subst<L> {
    fn eq(&self, other: &Subst<L>) -> bool {
        self.len() == other.len() && self.iter().all(|(k, v)| other.get(k) == Some(v))
    }
}

impl<L: Clone + PartialEq> FromIterator<(Term<L>, Term<L>)> for Subst<L> {
    fn from_iter<I: IntoIterator<Item = (Term<L>, Term<L>)>>(items: I) -> Subst<L> {
        let mut s = Subst::new();
        for (k, v) in items {
            s.insert(k, v);
        }
        s
    }
}

/// The keyword arguments `is_associative` and `is_commutative`. They are
/// asked about [`Term::Compound`]s only.
pub trait Rules<L> {
    fn is_associative(&self, x: &Term<L>) -> bool;
    fn is_commutative(&self, x: &Term<L>) -> bool;
}

/// No node is associative or commutative: the default.
pub struct NoRules;

impl<L> Rules<L> for NoRules {
    fn is_associative(&self, _: &Term<L>) -> bool {
        false
    }

    fn is_commutative(&self, _: &Term<L>) -> bool {
        false
    }
}

/// The mappings found, each when it is asked for.
pub type Matches<L> = Box<dyn Iterator<Item = Subst<L>>>;

fn no_match<L: 'static>() -> Matches<L> {
    Box::new(iter::empty())
}

fn lazy<L: 'static>(f: impl FnOnce() -> Matches<L> + 'static) -> Matches<L> {
    Box::new(iter::once_with(f).flatten())
}

/// `unify(x, y, s, **fns)`: all ways to give the variables in `x` and `y`
/// values that make them equal, starting from `s`.
pub fn unify<L: Clone + PartialEq + 'static>(
    x: Term<L>,
    y: Term<L>,
    s: Subst<L>,
    fns: Rc<dyn Rules<L>>,
) -> Matches<L> {
    lazy(move || unify_now(x, y, s, fns))
}

fn unify_now<L: Clone + PartialEq + 'static>(
    x: Term<L>,
    y: Term<L>,
    s: Subst<L>,
    fns: Rc<dyn Rules<L>>,
) -> Matches<L> {
    if x == y {
        return Box::new(iter::once(s));
    }
    match (&x, &y) {
        (Term::Variable(_) | Term::CondVariable(..), _) => unify_var(x, y, s, fns),
        (_, Term::Variable(_) | Term::CondVariable(..)) => unify_var(y, x, s, fns),
        (Term::Compound(cx), Term::Compound(cy)) => {
            let (cx, cy) = (cx.clone(), cy.clone());
            let ops = unify(cx.op.clone(), cy.op.clone(), s, fns.clone());
            Box::new(ops.flat_map(move |sop| {
                if fns.is_associative(&x) && fns.is_associative(&y) {
                    let (a, b) = if cx.args.len() < cy.args.len() {
                        (cx.clone(), cy.clone())
                    } else {
                        (cy.clone(), cx.clone())
                    };
                    let commutative = fns.is_commutative(&x) && fns.is_commutative(&y);
                    let fns = fns.clone();
                    let combs = allcombinations(&a.args, &b.args, a.seq == b.seq, commutative);
                    let matches: Matches<L> = Box::new(combs.flat_map(move |(aaargs, bbargs)| {
                        let pack = |c: &Compound<L>, args: Vec<Vec<Term<L>>>| {
                            args.into_iter()
                                .map(|arg| {
                                    unpack(Term::new_compound(c.op.clone(), c.seq, arg.into()))
                                })
                                .collect::<Rc<[_]>>()
                        };
                        let aa = pack(&a, aaargs);
                        let bb = pack(&b, bbargs);
                        unify_args(aa, bb, 0, true, sop.clone(), fns.clone())
                    }));
                    matches
                } else if cx.args.len() == cy.args.len() {
                    let same = cx.seq == cy.seq;
                    unify_args(cx.args.clone(), cy.args.clone(), 0, same, sop, fns.clone())
                } else {
                    no_match()
                }
            }))
        }
        (Term::Args(p, a), Term::Args(q, b)) if a.len() == b.len() => {
            unify_args(a.clone(), b.clone(), 0, p == q, s, fns)
        }
        _ => no_match(),
    }
}

/// `unify(x[i:], y[i:], s, **fns)` for two lists or tuples of one length;
/// `same` says that they are of one type, so that they can be equal.
fn unify_args<L: Clone + PartialEq + 'static>(
    x: Rc<[Term<L>]>,
    y: Rc<[Term<L>]>,
    i: usize,
    same: bool,
    s: Subst<L>,
    fns: Rc<dyn Rules<L>>,
) -> Matches<L> {
    lazy(move || {
        if i == x.len() || (same && x[i..] == y[i..]) {
            return Box::new(iter::once(s));
        }
        let heads = unify(x[i].clone(), y[i].clone(), s, fns.clone());
        Box::new(heads.flat_map(move |shead| {
            unify_args(x.clone(), y.clone(), i + 1, same, shead, fns.clone())
        }))
    })
}

/// `unify_var(var, x, s, **fns)`.
fn unify_var<L: Clone + PartialEq + 'static>(
    var: Term<L>,
    x: Term<L>,
    mut s: Subst<L>,
    fns: Rc<dyn Rules<L>>,
) -> Matches<L> {
    if let Some(value) = s.get(&var) {
        return unify(value.clone(), x, s, fns);
    }
    if occur_check(&var, &x) {
        return no_match();
    }
    if let Term::CondVariable(_, valid) = &var
        && !valid.call(&x)
    {
        return no_match();
    }
    s.insert(var, x);
    Box::new(iter::once(s))
}

/// `occur_check(var, x)`: whether `var` occurs in `x`.
pub fn occur_check<L: PartialEq>(var: &Term<L>, x: &Term<L>) -> bool {
    var == x
        || match x {
            // occur_check(var, x.args)
            Term::Compound(c) => {
                matches!(var, Term::Args(seq, a) if *seq == c.seq && *a == c.args)
                    || c.args.iter().any(|a| occur_check(var, a))
            }
            Term::Args(_, a) => a.iter().any(|a| occur_check(var, a)),
            _ => false,
        }
}

/// `unpack(x)`: the arg of a [`Term::Compound`] that has just one.
pub fn unpack<L: Clone>(x: Term<L>) -> Term<L> {
    match &x {
        Term::Compound(c) if c.args.len() == 1 => c.args[0].clone(),
        _ => x,
    }
}

type Parts<T> = Vec<Vec<T>>;

/// `allcombinations(A, B, 'commutative' or 'associative')`: the ways to put
/// the items of the longer of the two in as many groups as the shorter one
/// has items. `same_type` is `type(A) == type(B)`.
pub fn allcombinations<T: Clone + PartialEq + 'static>(
    a: &[T],
    b: &[T],
    same_type: bool,
    commutative: bool,
) -> Box<dyn Iterator<Item = (Parts<T>, Parts<T>)>> {
    let (a, b) = (a.to_vec(), b.to_vec());
    let (sm, bg) = if a.len() < b.len() {
        (&a, &b)
    } else {
        (&b, &a)
    };
    // `if bg == B` compares the items: with A == B it is B that is regrouped
    let regroup_b = a.len() < b.len() || (same_type && *bg == b);
    let singles = |v: &[T]| v.iter().map(|x| vec![x.clone()]).collect::<Parts<T>>();
    Box::new(kbins(bg.len(), sm.len(), commutative).map(move |part| {
        if regroup_b {
            (singles(&a), partition(&b, &part))
        } else {
            (partition(&a, &part), singles(&b))
        }
    }))
}

/// `partition(it, part)`: the items at these places.
pub fn partition<T: Clone>(it: &[T], part: &[Vec<usize>]) -> Parts<T> {
    let item = |i: &usize| match it.get(*i) {
        Some(x) => x.clone(),
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    };
    part.iter()
        .map(|ind| ind.iter().map(item).collect())
        .collect()
}

/// `kbins(range(n), k, ordered)` for `ordered=None`, or 11 (every order).
fn kbins(n: usize, k: usize, ordered: bool) -> Box<dyn Iterator<Item = Parts<usize>>> {
    let items: Vec<usize> = (0..n).collect();
    if !ordered {
        return Box::new(sequence_partitions(&items, k as i64).into_iter());
    }
    // multiset_permutations(range(n)): in lexicographic order
    let mut next = Some(items);
    let permutations = iter::from_fn(move || {
        let current = next.take()?;
        next = next_permutation(current.clone());
        Some(current)
    });
    Box::new(permutations.flat_map(move |p| sequence_partitions(&p, k as i64)))
}

fn next_permutation(mut v: Vec<usize>) -> Option<Vec<usize>> {
    let i = v.windows(2).rposition(|w| w[0] < w[1])?;
    let j = v.iter().rposition(|x| *x > v[i])?;
    v.swap(i, j);
    v[i + 1..].reverse();
    Some(v)
}

/// `sequence_partitions(l, n)`: `l` cut into `n` pieces, none empty.
fn sequence_partitions(l: &[usize], n: i64) -> Vec<Parts<usize>> {
    if n == 1 && !l.is_empty() {
        return vec![vec![l.to_vec()]];
    }
    if n < 1 || (l.len() as i64) < n {
        return Vec::new();
    }
    let mut out = Vec::new();
    for i in 1..l.len() {
        for part in sequence_partitions(&l[i..], n - 1) {
            let mut whole = vec![l[..i].to_vec()];
            whole.extend(part);
            out.push(whole);
        }
    }
    out
}
