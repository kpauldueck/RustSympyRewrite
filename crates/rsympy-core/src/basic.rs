//! `sympy.core.basic`: the `Basic` methods that search and rebuild a tree.
//!
//! Ported from `sympy/core/basic.py`: `has` (with `_has` and
//! `AssocOp._has_matcher`), `has_free`, `has_xfree`, `atoms`, `is_same`
//! (`_aresame`), `subs` (with `_subs`, its `fallback` and the
//! `_eval_subs` dispatch), `xreplace` and `_xreplace`. `free_symbols`
//! lives in `methods.rs`; the tree walks are in [`crate::traversal`].
//!
//! SymPy returns sets from `atoms` and `free_symbols`; rsympy returns them
//! as vectors in first-seen order, because the iteration order of a Python
//! set of expressions depends on the hash seed.

use rsympy_num::{HashMap, HashSet};
use std::sync::Arc;

use crate::compare::{SortKey, default_sort_key, nodes, ordered_with};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AnyOf, Expr, UndefData};
use crate::facts::Fact;
use crate::generated::{ClassId as C, Method, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::traversal::{Keys, iterfreeargs, postorder_traversal};

// ---------------------------------------------------------------------------
// patterns and types

/// An argument of `has` or `atoms`: an expression, or a class (the Python
/// `type` objects SymPy also accepts there).
#[derive(Clone)]
pub enum Pattern {
    /// A SymPy object.
    Expr(Expr),
    /// An abstract class, tested with `isinstance` (`Symbol`, `Number`,
    /// `Function`, ...).
    Tag(Tag),
    /// A class in the class table, tested with `isinstance`.
    Class(C),
    /// An undefined function `Function('f')`, used as a class.
    Undef(Arc<UndefData>),
    /// A class of which no expression is an instance (`str`, or the type of
    /// a Python function).
    Never,
    /// A class of Python code.
    Python(PythonClass),
}

/// A class of Python code: a number of its own, and `isinstance` with it.
#[derive(Clone, Copy)]
pub struct PythonClass {
    pub id: u64,
    pub isinstance: fn(u64, &Expr) -> bool,
}

impl std::fmt::Debug for Pattern {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Pattern::Expr(e) => write!(f, "Expr({e:?})"),
            Pattern::Tag(t) => write!(f, "Tag({t:?})"),
            Pattern::Class(c) => write!(f, "Class({c:?})"),
            Pattern::Undef(u) => write!(f, "Undef({})", u.name),
            Pattern::Never => write!(f, "Never"),
            Pattern::Python(c) => write!(f, "Python({})", c.id),
        }
    }
}

impl PartialEq for Pattern {
    fn eq(&self, other: &Pattern) -> bool {
        match (self, other) {
            (Pattern::Expr(a), Pattern::Expr(b)) => a == b,
            (Pattern::Tag(a), Pattern::Tag(b)) => a == b,
            (Pattern::Class(a), Pattern::Class(b)) => a == b,
            (Pattern::Undef(a), Pattern::Undef(b)) => a == b,
            (Pattern::Never, Pattern::Never) => true,
            (Pattern::Python(a), Pattern::Python(b)) => a.id == b.id,
            _ => false,
        }
    }
}

impl Eq for Pattern {}

impl std::hash::Hash for Pattern {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Pattern::Expr(e) => e.hash(state),
            Pattern::Tag(t) => (*t as u8).hash(state),
            Pattern::Class(c) => c.hash(state),
            Pattern::Undef(u) => u.hash(state),
            Pattern::Never | Pattern::Python(_) => {}
        }
    }
}

impl Pattern {
    /// `type(e)`.
    pub fn type_of(e: &Expr) -> Pattern {
        match e.undef_data() {
            Some(u) if e.is_cls(C::AppliedUndef) => Pattern::Undef(u.clone()),
            _ => Pattern::Class(e.cls()),
        }
    }

    /// Whether this is a class (`isinstance(p, type)`).
    pub fn is_type(&self) -> bool {
        !matches!(self, Pattern::Expr(_))
    }

    /// `isinstance(e, cls)` for a class pattern (false for an expression
    /// pattern, which is not a class).
    pub fn isinstance(&self, e: &Expr) -> bool {
        match self {
            Pattern::Expr(_) | Pattern::Never => false,
            Pattern::Tag(t) => e.is_a(*t),
            Pattern::Undef(u) => e.is_cls(C::AppliedUndef) && e.undef_data() == Some(u),
            Pattern::Class(c) => isinstance_class(e, *c),
            Pattern::Python(c) => (c.isinstance)(c.id, e),
        }
    }
}

/// `isinstance(e, cls)` for a class of the class table (`issubclass` is
/// answered by the table the oracle generates).
fn isinstance_class(e: &Expr, c: C) -> bool {
    if c == C::Exp {
        // ExpMeta.__instancecheck__
        return crate::functions::exponential::is_exp(e);
    }
    crate::generated_function::FUNCTION_INFO[e.cls() as usize].derives(c)
}

// ---------------------------------------------------------------------------
// has

/// `expr.has(*patterns)`: whether any subexpression matches any of the
/// patterns (equal to an expression, an instance of a class, or, for a
/// pattern that is an `AssocOp` like `x + 1`, contained in a node of the
/// same class, as in `(x + y + 1).has(x + 1)`).
pub fn has(expr: &Expr, patterns: &[Pattern]) -> bool {
    has_with(expr, patterns, false)
}

/// `expr.has_free(*patterns)`: like [`has`], but only looking at free
/// subexpressions (`iterfreeargs`).
pub fn has_free(expr: &Expr, patterns: &[Pattern]) -> bool {
    if patterns.is_empty() {
        return false;
    }
    // (a single non-Basic iterable raises TypeError: patterns are always
    // Basic objects or classes here)
    // try quick test first
    let s: Vec<&Pattern> = patterns.iter().collect();
    if has_xfree_patterns(expr, &s) {
        return true;
    }
    // now try matching through slower _has
    has_with(expr, patterns, true)
}

/// `expr.has_xfree(s)`: whether a free subexpression is in the set `s`.
pub fn has_xfree(expr: &Expr, s: &[Expr]) -> bool {
    let set: HashSet<&Expr> = s.iter().collect();
    iterfreeargs(expr).any(|a| set.contains(&a))
}

/// `has_xfree(set(patterns))`: `a in s` is `a == p` for an expression `p`
/// (a class is never equal to an expression).
fn has_xfree_patterns(expr: &Expr, s: &[&Pattern]) -> bool {
    let set: HashSet<&Expr> = s
        .iter()
        .filter_map(|p| match p {
            Pattern::Expr(e) => Some(e),
            _ => None,
        })
        .collect();
    iterfreeargs(expr).any(|a| set.contains(&a))
}

/// `self._has(iterargs, *patterns)` (`iterfreeargs` when `free`).
fn has_with(expr: &Expr, patterns: &[Pattern], free: bool) -> bool {
    if let [Pattern::Expr(p)] = patterns
        && expr.cannot_hold(p)
    {
        return false;
    }
    let any = |hit: &dyn Fn(&Expr) -> bool| {
        any_part(expr, free, hit).unwrap_or_else(|| iterfreeargs(expr).any(|e| hit(&e)))
    };
    let hit = |i: &Expr| {
        patterns.iter().any(|p| match p {
            Pattern::Expr(e) => e.hash_value() == i.hash_value() && e == i,
            class => class.isinstance(i),
        })
    };
    if any(&hit) {
        return true;
    }

    // use matcher if defined, e.g. operations defines
    // matcher that checks for exact subset containment,
    // (x + y + 1).has(x + 1) -> True
    patterns.iter().any(|p| match p {
        // types don't have matchers; only AssocOp defines _has_matcher
        Pattern::Expr(i) if i.is_a(Tag::AssocOp) => {
            let class = Pattern::type_of(i);
            any(&|arg| class.isinstance(arg) && has_matcher(i, arg))
        }
        _ => false,
    })
}

/// Whether `hit` holds for `e` or one of its subexpressions. `None` if `free`
/// and one of them has bound symbols: [`iterfreeargs`] walks those.
fn any_part(e: &Expr, free: bool, hit: &dyn Fn(&Expr) -> bool) -> Option<bool> {
    if hit(e) {
        return Some(true);
    }
    if e.args().is_empty() {
        return Some(false);
    }
    if free && crate::binding::has_bound_symbols(e) {
        return None;
    }
    for a in e.args() {
        if any_part(a, free, hit)? {
            return Some(true);
        }
    }
    Some(false)
}

/// `_ncsplit(expr)` in `AssocOp._has_matcher`: the commutative args (a
/// set) and the others, in order.
fn ncsplit(expr: &Expr) -> (HashSet<Expr>, Vec<Expr>) {
    let mut c = HashSet::default();
    let mut nc = Vec::new();
    for arg in expr.args() {
        if arg.is_commutative() == Some(true) {
            c.insert(arg.clone());
        } else {
            nc.push(arg.clone());
        }
    }
    (c, nc)
}

/// `pattern._has_matcher()(expr)` for an `AssocOp` pattern and a node of the
/// same class: whether the commutative args of `expr` include the pattern's
/// and its non-commutative args contain the pattern's as a contiguous run.
fn has_matcher(pattern: &Expr, expr: &Expr) -> bool {
    if expr == pattern {
        return true;
    }
    let (c, nc) = ncsplit(pattern);
    let (c2, nc2) = ncsplit(expr);
    c.is_subset(&c2) && (nc.is_empty() || nc2.windows(nc.len()).any(|part| part == nc))
}

// ---------------------------------------------------------------------------
// atoms

/// `expr.atoms(*types)`: the subexpressions that are instances of any of
/// `types` (an expression stands for its class, `type(e)`), or, with no
/// types, those without args. A set in SymPy; here in preorder, each once.
pub fn atoms(expr: &Expr, types: &[Pattern]) -> Vec<Expr> {
    let types2: Vec<Pattern> = types
        .iter()
        .map(|t| match t {
            Pattern::Expr(e) => Pattern::type_of(e),
            t => t.clone(),
        })
        .collect();
    let asked = |node: &Expr| {
        if types.is_empty() {
            node.args().is_empty()
        } else {
            types2.iter().any(|t| t.isinstance(node))
        }
    };
    let mut seen = HashSet::default();
    let mut out = Vec::new();
    let mut walked = HashSet::default();
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        if asked(node) && seen.insert(node.clone()) {
            out.push(node.clone());
        }
        // (a node in several places is walked through once)
        let args = node.args();
        if !args.is_empty() && (node.holders() < 2 || walked.insert(node.address())) {
            stack.extend(args.iter().rev());
        }
    }
    out
}

// ---------------------------------------------------------------------------
// is_same

/// `Basic.is_same(a, b)` (`_aresame`) without `approx`: whether `a` and
/// `b` are the same tree, node by node, including each node's class (so
/// `S.Half` and `Float(0.5)` differ).
pub fn is_same(a: &Expr, b: &Expr) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    // the last pair is the trees themselves
    if !node_same(a, b) {
        return false;
    }
    // (args in pairs, as long as both have as many)
    fn same_args(a: &Expr, b: &Expr) -> Option<bool> {
        let (x, y) = (a.args(), b.args());
        if x.len() != y.len() {
            return None;
        }
        for (x, y) in x.iter().zip(y) {
            if !x.ptr_eq(y) && !(node_same(x, y) && same_args(x, y)?) {
                return Some(false);
            }
        }
        Some(true)
    }
    if let Some(same) = same_args(a, b) {
        return same;
    }
    let pa = postorder_traversal(a, Keys::None);
    let pb = postorder_traversal(b, Keys::None);
    // zip_longest: a missing node (`None in t`) means the trees differ
    pa.len() == pb.len() && pa.iter().zip(&pb).all(|(x, y)| node_same(x, y))
}

/// One pair of `is_same`'s loop: `a == b and a.__class__ == b.__class__`
/// (a Number is never the same as a non-Number).
fn node_same(a: &Expr, b: &Expr) -> bool {
    if a.is_a(Tag::Number) && !b.is_a(Tag::Number) {
        return false;
    }
    a == b && a.cls() == b.cls()
}

// ---------------------------------------------------------------------------
// subs

/// The arguments of `Basic.subs`, once Python has unpacked them.
#[derive(Clone, Debug)]
pub enum SubsArgs {
    /// `subs(old, new)`.
    Pair(Expr, Expr),
    /// `subs(iterable)`: `(old, new)` pairs, substituted in the order
    /// given.
    Sequence(Vec<(Expr, Expr)>),
    /// `subs(dict)` (in the dict's order) or `subs(set)`: SymPy sorts the
    /// pairs, most complex `old` first.
    Unordered(Vec<(Expr, Expr)>),
}

/// `sympify_old(old)` in `Basic.subs` for a Python string: `Symbol(old)`.
pub fn sympify_old_str(old: &str) -> Expr {
    crate::symbol::symbol(old)
}

/// `sympify_new(new)` in `Basic.subs` for a Python string:
/// `sympify(new, strict=False)`, which parses it.
pub fn sympify_new_str(new: &str) -> Expr {
    crate::sympify::sympify_str(new, true)
}

/// `expr.subs(arg)` for a single SymPy object `arg`: an iterable one
/// (`Tuple`, `FiniteSet`, ...) holds the `(old, new)` pairs; anything else
/// raises `ValueError`.
pub fn subs_single(expr: &Expr, arg: &Expr, simultaneous: bool) -> Expr {
    let items = match py_iter(arg) {
        Some(items) => items,
        None => raise(
            ErrorKind::ValueError,
            "When a single argument is passed to subs it should be a dictionary of old: new \
             pairs or an iterable of (old, new) tuples.",
        ),
    };
    let mut pairs = Vec::new();
    for item in items {
        // for s1, s2 in items: unpack each item
        let Some(parts) = py_iter(&item) else {
            raise(
                ErrorKind::TypeError,
                format!("cannot unpack non-iterable {} object", item.class_name()),
            )
        };
        match <[Expr; 2]>::try_from(parts) {
            Ok([s1, s2]) => pairs.push((s1, s2)),
            Err(parts) if parts.len() > 2 => raise(
                ErrorKind::ValueError,
                "too many values to unpack (expected 2)",
            ),
            Err(parts) => raise(
                ErrorKind::ValueError,
                format!(
                    "not enough values to unpack (expected 2, got {})",
                    parts.len()
                ),
            ),
        }
    }
    subs(expr, SubsArgs::Sequence(pairs), simultaneous)
}

/// `list(iter(e))` for an iterable SymPy object, `None` when
/// `iterable(e)` is false.
fn py_iter(e: &Expr) -> Option<Vec<Expr>> {
    match e.cls() {
        // Tuple.__iter__, FiniteSet.__iter__ and ExprCondPair.__iter__
        // iterate over args; EmptySet.__iter__ over nothing.
        C::Tuple | C::FiniteSet | C::ExprCondPair | C::EmptySet => Some(e.args().to_vec()),
        C::Union | C::Intersection | C::Complement | C::Range => {
            not_ported(format!("iterating over a {}", e.class_name()))
        }
        _ => None,
    }
}

/// `x in _illegal`: nan, oo, -oo or zoo.
pub(crate) fn is_illegal(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::NaN | C::Infinity | C::NegativeInfinity | C::ComplexInfinity
    )
}

/// `expr.subs(...)`: substitutes `new` for `old` (see [`SubsArgs`]),
/// letting each class decide how (`_eval_subs`), then re-evaluating. With
/// `simultaneous`, nothing is evaluated until every substitution is made.
pub fn subs(expr: &Expr, args: SubsArgs, simultaneous: bool) -> Expr {
    subs_with_hints(expr, args, simultaneous, false)
}

/// `expr.subs(..., simultaneous=simultaneous, hack2=hack2)`: `hack2` is
/// passed on to `_subs` (simultaneous substitution always sets it).
pub fn subs_with_hints(expr: &Expr, args: SubsArgs, simultaneous: bool, hack2: bool) -> Expr {
    let (items, unordered) = match args {
        SubsArgs::Pair(old, new) => (vec![(old, new)], false),
        SubsArgs::Sequence(v) => (v, false),
        SubsArgs::Unordered(v) => (v, true),
    };
    // (sympify_old and sympify_new leave SymPy objects alone)

    // skip if there is no change
    let mut sequence: Vec<(Expr, Expr)> = items
        .into_iter()
        .filter(|(s1, s2)| !is_same(s1, s2))
        .collect();

    if unordered {
        let sequence_dict: PyDict<Expr, Expr> = sequence.into_iter().collect();
        // order so more complex items are first and items
        // of identical complexity are ordered so
        // f(x) < f(y) < x < y
        // \___ 2 __/    \_1_/  <- number of nodes
        //
        // For more complex ordering use an unordered sequence.
        let neg_nodes = |x: &Expr| SortKey::Float(-nodes(x));
        let dsk = |x: &Expr| default_sort_key(x, None);
        let k = ordered_with(
            sequence_dict.keys().cloned().collect(),
            &[&neg_nodes, &dsk],
            false,
        );
        sequence = k
            .into_iter()
            .map(|k| {
                let v = sequence_dict.get(&k).expect("a key of the dict").clone();
                (k, v)
            })
            .collect();
        // do infinities first
        if !simultaneous {
            let redo: Vec<usize> = sequence
                .iter()
                .enumerate()
                .filter(|(_, seq)| is_illegal(&seq.1))
                .map(|(i, _)| i)
                .collect();
            // (indices shift as items move: SymPy's loop, as written)
            for i in redo.into_iter().rev() {
                let item = sequence.remove(i);
                sequence.insert(0, item);
            }
        }
    }

    if simultaneous {
        // XXX should this be the default for dict subs?
        let mut reps: PyDict<Expr, Expr> = PyDict::new();
        let mut rv = expr.clone();
        let m = crate::symbol::dummy(Some("subs_m"), &[]);
        for (old, new) in &sequence {
            let com = new.is_commutative().unwrap_or(true);
            let d = crate::symbol::dummy(Some("subs_d"), &[(Fact::Commutative, com)]);
            // using d*m so Subs will be used on dummy variables
            // in things like Derivative(f(x, y), x) in which x
            // is both free and bound
            rv = subs_hint(&rv, old, &ops::mul(&d, &m), true);
            reps.insert(d, new.clone());
        }
        reps.insert(m, s::one()); // get rid of m
        xreplace(&rv, &reps)
    } else {
        let mut rv = expr.clone();
        for (old, new) in &sequence {
            rv = subs_hint(&rv, old, new, hack2);
        }
        rv
    }
}

#[doc(hidden)]
impl Expr {
    /// `self.subs(old, new)`.
    pub fn subs(&self, old: &Expr, new: &Expr) -> Expr {
        subs(self, SubsArgs::Pair(old.clone(), new.clone()), false)
    }

    /// `self.xreplace(rule)`.
    pub fn xreplace(&self, rule: &PyDict<Expr, Expr>) -> Expr {
        xreplace(self, rule)
    }
}

/// `self._subs(old, new)`: `new` if `self` is `old`, else what the class's
/// `_eval_subs` makes of it, else the substitution in each arg.
pub fn _subs(e: &Expr, old: &Expr, new: &Expr) -> Expr {
    subs_hint(e, old, new, false)
}

/// `self._subs(old, new, hack2=hack2)`. `hack2` (set by simultaneous
/// `subs`) reaches the fallback of every node below, but not the `_subs`
/// calls an `_eval_subs` makes itself.
pub fn subs_hint(e: &Expr, old: &Expr, new: &Expr, hack2: bool) -> Expr {
    if e.untouched(old) {
        return e.clone();
    }
    // `_subs` is cached. That shows only where what it makes has a Dummy of
    // its own: the `xi` of `Derivative._eval_subs`. The same substitution
    // gives the same Dummy again, also in a Subs that is equal but has
    // another `xi`, and a later `subs` finds what it gave.
    if !e.is_cls(C::Subs) && !e.is_cls(C::Derivative) {
        return subs_uncached(e, old, new, hack2);
    }
    let key = (e.clone(), old.clone(), new.clone(), hack2);
    if let Some(known) = SUBS_CACHE.with(|c| c.borrow().get(&key).cloned()) {
        return known;
    }
    let rv = subs_uncached(e, old, new, hack2);
    SUBS_CACHE.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() >= 1000 {
            *c = PyDict::new();
        }
        c.insert(key, rv.clone());
    });
    rv
}

thread_local! {
    /// What [`subs_hint`] gave for a Subs or a Derivative.
    static SUBS_CACHE: std::cell::RefCell<PyDict<(Expr, Expr, Expr, bool), Expr>> =
        std::cell::RefCell::new(PyDict::new());
}

/// Forgets what [`subs_hint`] gave, as `clear_cache()` does.
pub(crate) fn clear_subs_cache() {
    SUBS_CACHE.with(|c| *c.borrow_mut() = PyDict::new());
}

fn subs_uncached(e: &Expr, old: &Expr, new: &Expr, hack2: bool) -> Expr {
    if is_same(e, old) {
        return new.clone();
    }
    match eval_subs(e, old, new) {
        Some(rv) => rv,
        None => fallback(e, old, new, hack2),
    }
}

/// `fallback(self, old, new)` in `Basic._subs`: try to replace `old` with
/// `new` in any of `self`'s arguments.
fn fallback(e: &Expr, old: &Expr, new: &Expr, hack2: bool) -> Expr {
    let sub = |a: &Expr| (!a.untouched(old)).then(|| subs_hint(a, old, new, hack2));
    fallback_some(e, &sub, hack2)
}

/// [`fallback`] with `arg._subs(old, new, **hints)` given as `sub`.
pub(crate) fn fallback_with(e: &Expr, sub: &dyn Fn(&Expr) -> Expr, hack2: bool) -> Expr {
    fallback_some(e, &|a| Some(sub(a)), hack2)
}

/// [`fallback_with`], where `None` leaves an arg as it is.
fn fallback_some(e: &Expr, sub: &dyn Fn(&Expr) -> Option<Expr>, hack2: bool) -> Expr {
    let mut args = Vec::new();
    for (i, a) in e.args().iter().enumerate() {
        // (every arg is a Basic, which has _eval_subs)
        if let Some(arg) = sub(a)
            && !is_same(&arg, a)
        {
            if args.is_empty() {
                args = e.args().to_vec();
            }
            args[i] = arg;
        }
    }
    if !args.is_empty() {
        let rv = e.func(args.clone());
        if hack2 && e.is_Mul() && !rv.is_Mul() {
            // 2-arg hack
            let mut coeff = s::one();
            let mut nonnumber = Vec::new();
            for i in args {
                if i.is_Number() {
                    coeff = ops::mul(&coeff, &i);
                } else {
                    nonnumber.push(i);
                }
            }
            let nonnumber = e.func(nonnumber);
            if coeff.is_cls(C::One) {
                return nonnumber;
            } else {
                return crate::mul::mul_with(vec![coeff, nonnumber], false);
            }
        }
        return rv;
    }
    e.clone()
}

/// `self._eval_subs(old, new)`, dispatched on the class that defines it
/// (`None`: no special replacement, so `_subs` falls back to the args).
pub fn eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    match e.method_owner(Method::EvalSubs) {
        "Basic" => None,
        "Number" => Some(crate::numbers::number_eval_subs(e, old, new)),
        "Infinity" | "NegativeInfinity" => crate::numbers::infinity_eval_subs(e, old, new),
        "Symbol" => crate::symbol::eval_subs(e, old, new),
        "Add" => crate::add::eval_subs(e, old, new),
        "Mul" => crate::mul::eval_subs(e, old, new),
        "Pow" => crate::power::eval_subs(e, old, new),
        // Application._eval_subs only acts when `old` is the function class
        // itself and `new` a callable (`f(x).subs(f, g)`, which
        // `crate::subs_class` handles): `old == self.func` is false for
        // every SymPy object `old`, so here it is always None.
        "Application" => None,
        "And" | "Or" | "Xor" => crate::logic::subs::eval_subs(e, old, new),
        "Derivative" => crate::derivative::eval_subs(e, old, new),
        "Subs" => Some(crate::subs_node::eval_subs(e, old, new)),
        "ExprWithLimits" => Some(crate::concrete::eval_subs(e, old, new)),
        "Order" => crate::order::eval_subs(e, old, new),
        "Quaternion" => Some(crate::algebras::quaternion::eval_subs(e, old, new)),
        "TensMul" => crate::tensor::tensor::eval_subs(e, old, new),
        // if old.has(self.x): return self
        "FourierSeries" => has(old, &[Pattern::Expr(e.arg(1).arg(0).clone())]).then(|| e.clone()),
        "FormalPowerSeries" => has(old, &[Pattern::Expr(e.arg(1).clone())]).then(|| e.clone()),
        "Poly" => {
            let p = crate::polys::poly::Poly::of(e).expect("a Poly");
            Some(crate::polys::poly::eval_subs(p, old, new))
        }
        // don't allow subs to change anything
        "ComplexRootOf" => Some(e.clone()),
        "ConditionSet" => Some(crate::sets::conditionset::eval_subs(e, old, new)),
        "Quantity" => crate::physics::units::quantities::eval_subs(e, old, new),
        _ if e.is_a(Tag::GeometryEntity) => {
            crate::geometry::entity::class(e).eval_subs(e, old, new)
        }
        _ if e.is_a(Tag::Application) || e.info().area => {
            crate::functions::eval_subs_of(e, old, new)
        }
        o => not_ported(format!("{o}._eval_subs")),
    }
}

// ---------------------------------------------------------------------------
// xreplace

/// A rule for [`xreplace_with`]: `obj in rule`, `rule[obj]` and
/// `bool(rule)`.
pub trait XreplaceRule {
    /// `rule[e]` if `e in rule`.
    fn lookup(&self, e: &Expr) -> Option<Expr>;
    /// `bool(rule)`.
    fn truthy(&self) -> bool;
}

impl XreplaceRule for PyDict<Expr, Expr> {
    fn lookup(&self, e: &Expr) -> Option<Expr> {
        self.get(e).cloned()
    }

    fn truthy(&self) -> bool {
        !self.is_empty()
    }
}

/// `sympy.core.rules.Transform(transform, filter)`: a rule that maps each
/// object passing `filter` to `transform(obj)`. It is always true.
pub struct Transform<'a> {
    pub transform: &'a dyn Fn(&Expr) -> Expr,
    pub filter: &'a dyn Fn(&Expr) -> bool,
}

impl XreplaceRule for Transform<'_> {
    fn lookup(&self, e: &Expr) -> Option<Expr> {
        if (self.filter)(e) {
            Some((self.transform)(e))
        } else {
            None
        }
    }

    fn truthy(&self) -> bool {
        true
    }
}

/// `expr.xreplace(rule)`: replaces each whole node found in `rule`, top
/// down, rebuilding (and so re-evaluating) the nodes above a replacement.
pub fn xreplace(expr: &Expr, rule: &PyDict<Expr, Expr>) -> Expr {
    if !crate::memo::is_deep(expr) || expr.is_a(Tag::Atom) || crate::memo::paused() {
        return xreplace_with(expr, rule);
    }
    if rule.is_empty() {
        return expr.clone();
    }
    let any = AnyOf::of(rule.keys());
    let new = xreplace_shared(expr, rule, any, &mut HashMap::default());
    new.unwrap_or_else(|| expr.clone())
}

/// What `rule` makes of `e`, if it changes something. A node that stands in
/// several places of the expression is made again once: `known` has them by
/// their addresses.
fn xreplace_shared(
    e: &Expr,
    rule: &PyDict<Expr, Expr>,
    any: AnyOf,
    known: &mut HashMap<usize, Option<Expr>>,
) -> Option<Expr> {
    if e.cannot_hold_any(any) {
        return None;
    }
    if let Some(v) = rule.get(e) {
        return Some(v.clone());
    }
    let all = e.args();
    if all.is_empty() {
        return None;
    }
    let shared = e.holders() > 1 && crate::memo::is_deep(e);
    if shared && let Some(new) = known.get(&e.address()) {
        return new.clone();
    }
    let dummies = crate::ctx::dummy_count();
    let mut args: Option<Vec<Expr>> = None;
    for (i, a) in all.iter().enumerate() {
        if let Some(new) = xreplace_shared(a, rule, any, known) {
            args.get_or_insert_with(|| all.to_vec())[i] = new;
        }
    }
    let new = args.map(|args| e.func(args));
    if shared && dummies == crate::ctx::dummy_count() {
        known.insert(e.address(), new.clone());
    }
    new
}

/// [`xreplace`] for any [`XreplaceRule`].
pub fn xreplace_with(expr: &Expr, rule: &dyn XreplaceRule) -> Expr {
    // (an Indexed has is_Atom = True, but it is no Atom)
    if expr.is_a(Tag::Atom) {
        // Atom.xreplace: rule.get(self, self)
        return rule.lookup(expr).unwrap_or_else(|| expr.clone());
    }
    _xreplace(expr, rule).0
}

/// `self._xreplace(rule)`: the result and whether a replacement occurred.
pub fn _xreplace(e: &Expr, rule: &dyn XreplaceRule) -> (Expr, bool) {
    if let Some(v) = rule.lookup(e) {
        return (v, true);
    } else if rule.truthy() {
        // (most expressions stay as they are: only then a new list)
        let all = e.args();
        let mut first = all.iter().enumerate().filter_map(|(i, a)| {
            let (new, changed) = _xreplace(a, rule);
            changed.then_some((i, new))
        });
        if let Some((i, new)) = first.next() {
            let mut args = Vec::with_capacity(all.len());
            args.extend_from_slice(&all[..i]);
            args.push(new);
            args.extend(all[i + 1..].iter().map(|a| _xreplace(a, rule).0));
            return (e.func(args), true);
        }
    }
    (e.clone(), false)
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::derivative::derivative;
    use crate::functions::{call_undefined, undefined_function};
    use crate::ops;
    use crate::symbol::symbol;

    /// What the marks of [`Expr::cannot_hold`] leave out is not there.
    pub(crate) fn marks_leave_nothing_out() {
        let t = symbol("t");
        let q: Vec<Expr> = (0..90)
            .map(|i| call_undefined(&undefined_function(&format!("q{i}"), &[]), vec![t.clone()]))
            .collect();
        let speed = |i: usize| derivative(&q[i], std::slice::from_ref(&t));
        let term = |i: usize| ops::mul(&Expr::integer(i as i64 + 2), &ops::mul(&q[i], &speed(i)));
        let sum = crate::add::add((0..80).map(term).collect());
        for (i, of) in q.iter().enumerate() {
            let there = i < 80;
            assert_eq!(has(&sum, &[Pattern::Expr(of.clone())]), there);
            assert_eq!(has(&sum, &[Pattern::Expr(speed(i))]), there);
            assert!(!there || !sum.cannot_hold(of) && !sum.cannot_hold(&speed(i)));
            let rule: PyDict<Expr, Expr> = [(speed(i), s::zero())].into_iter().collect();
            assert_eq!(xreplace(&sum, &rule) != sum, there);
            assert_eq!(sum.subs(&speed(i), &s::zero()) != sum, there);
        }
        assert!(term(3).cannot_hold(&speed(4)) || term(5).cannot_hold(&speed(4)));
        assert!(q[0].lacks_derivatives() && !sum.lacks_derivatives());
        // a number has no mark: as a key it may be anywhere
        let root = ops::pow(&Expr::integer(3), &s::half());
        let rule: PyDict<Expr, Expr> = [(root.clone(), q[0].clone())].into_iter().collect();
        let deep = ops::pow(
            &ops::add(&s::one(), &ops::mul(&Expr::integer(5), &root)),
            &s::half(),
        );
        assert!(xreplace(&deep, &rule) != deep);
    }
}
