//! `sympy.series.sequences`: sequences given by a period, a formula or a
//! recurrence, and their sums and products.
//!
//! A sequence is a node of one of the classes below, with SymPy's args:
//!
//! | class | args |
//! |---|---|
//! | `EmptySequence` | none (a singleton) |
//! | `SeqPer` | the periodical `Tuple`, `Tuple(x, start, stop)` |
//! | `SeqFormula` | the formula, `Tuple(x, start, stop)` |
//! | `RecursiveSeq` | recurrence, `y(n)`, `n`, `Tuple(*initial)`, start |
//! | `SeqAdd`, `SeqMul` | the sequences, by start |
//! | `SeqExpr`, `SeqExprOp` | the base classes, which can be instantiated |

use std::sync::{Arc, LazyLock};

use rsympy_num::Int;

use crate::basic::Pattern;
use crate::compare;
use crate::ctx;
use crate::error::{ErrorKind, SympyError, catch, not_ported, raise, reraise};
use crate::expr::{Data, Expr, UndefData};
use crate::exprtools::{py_gt, py_lt};
use crate::functions::{self, Hints};
use crate::generated::{ClassId as C, Flag, Tag};
use crate::matching::ReplaceQuery;
use crate::matrices::{Mat, MatClass};
use crate::numbers::{self, s};
use crate::ops;
use crate::polyhooks::{factor, simplify};
use crate::py::PyDict;
use crate::sets;
use crate::symbol;

/// `isinstance(e, SeqBase)`.
pub fn is_sequence(e: &Expr) -> bool {
    e.is_a(Tag::SeqBase)
}

/// `isinstance(e, SeqExpr)`.
fn is_seq_expr(e: &Expr) -> bool {
    matches!(e.cls(), C::SeqExpr | C::SeqPer | C::SeqFormula)
}

/// `isinstance(e, SeqExprOp)`.
fn is_operation(e: &Expr) -> bool {
    matches!(e.cls(), C::SeqExprOp | C::SeqAdd | C::SeqMul)
}

/// `S.EmptySequence`.
pub fn empty_sequence() -> Expr {
    static IT: LazyLock<Expr> = LazyLock::new(|| Expr::make(C::EmptySequence, Data::None, vec![]));
    IT.clone()
}

// ---------------------------------------------------------------------------
// constructors

/// The `limits` argument of [`seq_per`] and [`seq_formula`].
#[derive(Clone, Debug)]
pub enum Limits {
    /// Not given: the only free symbol from 0 to oo.
    Default,
    /// `(x, start, stop)`.
    Full(Expr, Expr, Expr),
    /// `(start, stop)`.
    Bounds(Expr, Expr),
    /// Anything else, which is a `ValueError`.
    Invalid,
}

impl Limits {
    /// The limits that the items of a tuple are.
    pub fn from_items(items: &[Expr]) -> Limits {
        match items {
            [x, a, b] => Limits::Full(x.clone(), a.clone(), b.clone()),
            [a, b] => Limits::Bounds(a.clone(), b.clone()),
            _ => Limits::Invalid,
        }
    }

    /// `(x, start, stop)`, checked; `find_x` is the class's `_find_x`.
    fn resolve(self, find_x: impl FnOnce() -> Expr) -> [Expr; 3] {
        let (x, start, stop) = match self {
            Limits::Default => (find_x(), s::zero(), s::infinity()),
            Limits::Bounds(a, b) => (find_x(), a, b),
            Limits::Full(x, a, b) => (x, a, b),
            Limits::Invalid => raise(ErrorKind::ValueError, "Invalid limits given"),
        };
        if !(x.is_a(Tag::Symbol) || x.is_cls(C::Idx)) {
            raise(ErrorKind::ValueError, "Invalid limits given");
        }
        if start.is_cls(C::NegativeInfinity) && stop.is_cls(C::Infinity) {
            raise(
                ErrorKind::ValueError,
                "Both the start and end value cannot be unbounded",
            );
        }
        [x, start, stop]
    }
}

/// The node of `cls`, or `EmptySequence` if its interval is empty.
fn seq_expr(cls: C, gen_: Expr, [x, start, stop]: [Expr; 3]) -> Expr {
    if sets::interval_with(&start, &stop, false, false).is_cls(C::EmptySet) {
        return empty_sequence();
    }
    let limits = Expr::make(C::Tuple, Data::None, vec![x, start, stop]);
    Expr::make(cls, Data::None, vec![gen_, limits])
}

/// `SeqPer(periodical, limits)`: the terms of `periodical` over and over.
pub fn seq_per(periodical: &Expr, limits: Limits) -> Expr {
    let limits = limits.resolve(|| {
        let mut free = periodical.free_symbols();
        match free.len() {
            1 => free.remove(0),
            _ => symbol::dummy(Some("k"), &[]),
        }
    });
    if !periodical.is_cls(C::Tuple) {
        raise(
            ErrorKind::ValueError,
            format!("invalid period {periodical} should be something like e.g (1, 2) "),
        );
    }
    let mut items = Vec::new();
    flatten(periodical, &mut items);
    let periodical = Expr::make(C::Tuple, Data::None, items);
    seq_expr(C::SeqPer, periodical, limits)
}

/// `flatten(t)` of a `Tuple`.
fn flatten(t: &Expr, out: &mut Vec<Expr>) {
    for x in t.args() {
        if x.is_cls(C::Tuple) {
            flatten(x, out);
        } else if is_sequence(x) || x.flag(Flag::Matrix) {
            // (they have `__getitem__`, so flatten() iterates over them)
            not_ported("flatten() of a sequence or matrix in a period");
        } else {
            out.push(x.clone());
        }
    }
}

/// `SeqFormula(formula, limits)`: `formula` at each point.
pub fn seq_formula(formula: &Expr, limits: Limits) -> Expr {
    let limits = limits.resolve(|| {
        let mut free = formula.free_symbols();
        match free.len() {
            0 => symbol::dummy(Some("k"), &[]),
            1 => free.remove(0),
            _ => raise(
                ErrorKind::ValueError,
                format!(
                    " specify dummy variables for {formula}. If the formula contains more than \
                     one free symbol, a dummy variable should be supplied explicitly e.g., \
                     SeqFormula(m*n**2, (n, 0, 5))"
                ),
            ),
        }
    });
    seq_expr(C::SeqFormula, formula.clone(), limits)
}

/// `sequence(seq, limits)`.
pub fn sequence(seq: &Expr, limits: Limits) -> Expr {
    if seq.is_cls(C::Tuple) {
        seq_per(seq, limits)
    } else {
        seq_formula(seq, limits)
    }
}

/// `RecursiveSeq(recurrence, yn, n, initial, start)`; no `initial` means
/// arbitrary symbols.
pub fn recursive_seq(
    recurrence: &Expr,
    yn: &Expr,
    n: &Expr,
    initial: &[Expr],
    start: &Expr,
) -> Expr {
    let fail = |msg: String| -> ! { raise(ErrorKind::TypeError, msg) };
    if !yn.is_cls(C::AppliedUndef) {
        fail(format!(
            "recurrence sequence must be an applied undefined function, found `{yn}`"
        ));
    }
    if !n.info().is_symbol {
        fail(format!("recurrence variable must be a symbol, found `{n}`"));
    }
    if yn.args() != [n.clone()] {
        fail("recurrence sequence does not match symbol".into());
    }
    let y = yn.undef_data().expect("AppliedUndef has its function");
    let k = symbol::wild_with("k", vec![Pattern::Expr(n.clone())], vec![], &[]);
    // Find all applications of y in the recurrence and check that:
    //   1. The function y is only being used with a single argument; and
    //   2. All arguments are n + k for constant negative integers k.
    let mut degree = Int::ZERO;
    for prev_y in recurrence.find(&ReplaceQuery::Type(Pattern::Undef(y.clone()))) {
        let [arg] = prev_y.args() else {
            fail("Recurrence should be in a single variable".into())
        };
        let shift = arg
            .match_(&ops::add(n, &k))
            .and_then(|m| m.get(&k).cloned())
            .unwrap_or_else(|| fail("'NoneType' object is not subscriptable".into()));
        if !is_negative_integer_constant(&shift) {
            fail(format!(
                "Recurrence should have constant, negative, integer shifts (found {prev_y})"
            ));
        }
        let shift = ops::neg(&shift);
        let Some(shift) = shift.as_int() else {
            not_ported("a RecursiveSeq whose shift is no Integer")
        };
        if *shift > degree {
            degree = shift.clone();
        }
    }
    let degree = degree
        .as_usize()
        .unwrap_or_else(|| not_ported("a RecursiveSeq of a very high degree"));
    let initial: Vec<Expr> = if initial.is_empty() {
        (0..degree)
            .map(|k| symbol::dummy(Some(&format!("c_{k}")), &[]))
            .collect()
    } else {
        initial.to_vec()
    };
    if initial.len() != degree {
        raise(
            ErrorKind::ValueError,
            "Number of initial terms must equal degree",
        );
    }
    let args = vec![
        recurrence.clone(),
        yn.clone(),
        n.clone(),
        Expr::make(C::Tuple, Data::None, initial),
        start.clone(),
    ];
    Expr::make(C::RecursiveSeq, Data::None, args)
}

/// `shift.is_constant() and shift.is_integer and shift < 0`.
fn is_negative_integer_constant(shift: &Expr) -> bool {
    if shift.is_integer() != Some(true) || !relational_true(shift, &s::zero()) {
        return false;
    }
    if shift.is_symbol() {
        return false;
    }
    if !shift.free_symbols().is_empty() {
        not_ported("Expr.is_constant of a RecursiveSeq's shift");
    }
    true
}

/// `bool(a < b)`, with False for the undecidable (which the caller turns
/// into a `TypeError` either way).
fn relational_true(a: &Expr, b: &Expr) -> bool {
    crate::relational::lt(a, b).is_cls(C::BooleanTrue)
}

/// `func(*args)` of a sequence class.
pub fn rebuild(cls: C, args: &[Expr]) -> Expr {
    let limits = |l: &Expr| {
        if l.is_cls(C::Tuple) {
            Limits::from_items(l.args())
        } else {
            Limits::Invalid
        }
    };
    match (cls, args) {
        (C::EmptySequence, []) => empty_sequence(),
        (C::SeqPer, [p, l]) => seq_per(p, limits(l)),
        (C::SeqPer, [p]) => seq_per(p, Limits::Default),
        (C::SeqFormula, [f, l]) => seq_formula(f, limits(l)),
        (C::SeqFormula, [f]) => seq_formula(f, Limits::Default),
        (C::RecursiveSeq, [r, yn, n, initial, start]) => {
            recursive_seq(r, yn, n, initial.args(), start)
        }
        (C::SeqAdd, _) => seq_add(args),
        (C::SeqMul, _) => seq_mul(args),
        (C::SeqExpr | C::SeqExprOp, _) => Expr::make(cls, Data::None, args.to_vec()),
        _ => raise(
            ErrorKind::TypeError,
            "a sequence class called with another number of arguments",
        ),
    }
}

// ---------------------------------------------------------------------------
// properties

/// The error of a property that `SeqBase` leaves to its subclasses.
fn undefined(e: &Expr, name: &str) -> ! {
    raise(ErrorKind::NotImplementedError, format!("({e}).{name}"))
}

/// `args[1][i]` of a `SeqExpr`.
fn limit(e: &Expr, i: usize) -> &Expr {
    let missing = || -> ! { raise(ErrorKind::IndexError, "tuple index out of range") };
    let limits = e.args().get(1).unwrap_or_else(|| missing());
    if !limits.is_cls(C::Tuple) {
        raise(
            ErrorKind::TypeError,
            format!("'{}' object is not subscriptable", limits.class_name()),
        );
    }
    limits.args().get(i).unwrap_or_else(|| missing())
}

/// `seq.gen` of a `SeqExpr`: the periodical or the formula. The `gen` of a
/// `SeqExprOp` is the tuple of its args' ones.
pub fn generator(e: &Expr) -> Expr {
    if !is_seq_expr(e) {
        undefined(e, "gen");
    }
    match e.args().first() {
        Some(g) => g.clone(),
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

/// `seq.interval`. A `RecursiveSeq` has a Python tuple there instead of a
/// set: see [`start`].
pub fn interval(e: &Expr) -> Expr {
    if e.is_cls(C::EmptySequence) {
        s::empty_set()
    } else if is_seq_expr(e) {
        sets::interval_with(limit(e, 1), limit(e, 2), false, false)
    } else if is_operation(e) {
        intersect(e.args())
    } else {
        // Intersection((start, oo), ...)
        raise(ErrorKind::TypeError, "Input args to Union must be Sets")
    }
}

/// `Intersection(*(a.interval for a in args))`.
fn intersect(args: &[Expr]) -> Expr {
    sets::intersection(args.iter().map(interval).collect())
}

/// `seq.start`.
pub fn start(e: &Expr) -> Expr {
    match e.cls() {
        C::EmptySequence => undefined(e, "start"),
        C::RecursiveSeq => e.arg(4).clone(),
        _ => sets::inf(&interval(e)),
    }
}

/// `seq.stop`.
pub fn stop(e: &Expr) -> Expr {
    match e.cls() {
        C::EmptySequence => undefined(e, "stop"),
        C::RecursiveSeq => s::infinity(),
        _ => sets::sup(&interval(e)),
    }
}

/// `seq.length`.
pub fn length(e: &Expr) -> Expr {
    match e.cls() {
        C::EmptySequence => s::zero(),
        C::RecursiveSeq => undefined(e, "length"),
        _ => ops::add(&ops::sub(&stop(e), &start(e)), &s::one()),
    }
}

/// `seq.variables`: the bound symbols.
pub fn variables(e: &Expr) -> Vec<Expr> {
    if is_seq_expr(e) {
        vec![limit(e, 0).clone()]
    } else if is_operation(e) {
        e.args().iter().flat_map(variables).collect()
    } else {
        vec![]
    }
}

/// `seq.free_symbols`.
pub(crate) fn free_symbols(e: &Expr) -> Vec<Expr> {
    let bound = variables(e);
    let mut out: Vec<Expr> = e.args().iter().flat_map(Expr::free_symbols).collect();
    out.retain(|x| !bound.contains(x));
    out
}

/// `RecursiveSeq.recurrence`: `y(n) = ...`.
pub fn recurrence(e: &Expr) -> Expr {
    crate::relational::new_rel_args(C::Equality, &[e.arg(1).clone(), e.arg(0).clone()], None)
}

// ---------------------------------------------------------------------------
// terms

/// `seq._ith_point(i)`: where the i-th term is.
pub fn ith_point(e: &Expr, i: &Expr) -> Expr {
    let first = start(e);
    if first.is_cls(C::NegativeInfinity) {
        ops::add(&stop(e), &ops::mul(i, &s::negative_one()))
    } else {
        ops::add(&first, &ops::mul(i, &s::one()))
    }
}

/// What Python's `@cacheit` makes of a `TypeError`: its wrapper looks at
/// `e.args[0].startswith(...)`, which a Relational's `LazyExceptionMessage`
/// does not have.
pub(super) fn cacheit<T>(f: impl FnOnce() -> T) -> T {
    match catch(f) {
        Ok(v) => v,
        Err(e) if is_undecided_relational(&e) => raise(
            ErrorKind::AttributeError,
            "'LazyExceptionMessage' object has no attribute 'startswith'",
        ),
        Err(e) => reraise(e),
    }
}

fn is_undecided_relational(e: &SympyError) -> bool {
    e.kind == ErrorKind::TypeError
        && e.message
            .starts_with("cannot determine truth value of Relational")
}

/// The terms of a sequence. A `RecursiveSeq` extends its cache of known
/// terms with each one, and SymPy's answers depend on it.
pub struct Terms<'a> {
    seq: &'a Expr,
    known: PyDict<Expr, Expr>,
}

impl<'a> Terms<'a> {
    pub fn new(seq: &'a Expr) -> Terms<'a> {
        let mut known = PyDict::new();
        if seq.is_cls(C::RecursiveSeq) {
            for (k, init) in seq.arg(3).args().iter().enumerate() {
                let at = ops::add(seq.arg(4), &Expr::integer(k as i64));
                known.insert(apply(function(seq), at), init.clone());
            }
        }
        Terms { seq, known }
    }

    /// `seq.coeff(pt)`.
    pub fn coeff(&mut self, pt: &Expr) -> Expr {
        cacheit(|| {
            let seq = self.seq;
            if py_lt(pt, &start(seq)) || py_gt(pt, &stop(seq)) {
                raise(ErrorKind::IndexError, format!("Index {pt} out of bounds"));
            }
            self.eval_coeff(pt)
        })
    }

    /// `seq._eval_coeff(pt)`.
    pub fn eval_coeff(&mut self, pt: &Expr) -> Expr {
        let seq = self.seq;
        match seq.cls() {
            C::SeqPer => {
                let items = seq.arg(0).args();
                let first = start(seq);
                let distance = if first.is_cls(C::NegativeInfinity) {
                    ops::sub(&stop(seq), pt)
                } else {
                    ops::sub(pt, &first)
                };
                if items.is_empty() {
                    raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
                }
                let i = ops::rem(&distance, &Expr::integer(items.len() as i64));
                let Some(i) = i.as_int().and_then(Int::as_usize) else {
                    raise(
                        ErrorKind::TypeError,
                        format!(
                            "tuple indices must be integers or slices, not {}",
                            i.class_name()
                        ),
                    )
                };
                items[i].subs(limit(seq, 0), pt)
            }
            C::SeqFormula => seq.arg(0).subs(limit(seq, 0), pt),
            C::RecursiveSeq => self.recursive_coeff(pt),
            C::SeqAdd => seq
                .args()
                .iter()
                .fold(s::zero(), |sum, a| ops::add(&sum, &coeff(a, pt))),
            C::SeqMul => seq
                .args()
                .iter()
                .fold(s::one(), |val, a| ops::mul(&val, &coeff(a, pt))),
            _ => raise(
                ErrorKind::NotImplementedError,
                format!(
                    "The _eval_coeff method should be added to {} to return coefficient so it \
                     is available when coeff calls it.",
                    seq.class_name()
                ),
            ),
        }
    }

    /// `RecursiveSeq._eval_coeff(index)`. (It counts up to `index`, not to
    /// `index - start`, so that with another start than 0 it computes other
    /// terms than the one asked for.)
    fn recursive_coeff(&mut self, index: &Expr) -> Expr {
        let seq = self.seq;
        let (n, first) = (seq.arg(2), seq.arg(4));
        let known = self.known.len();
        if py_lt(&ops::sub(index, first), &Expr::integer(known as i64)) {
            return self.lookup(index.clone());
        }
        let Some(last) = index.as_int() else {
            raise(
                ErrorKind::TypeError,
                format!(
                    "'{}' object cannot be interpreted as an integer",
                    index.class_name()
                ),
            )
        };
        let mut current = Int::from(known as i64);
        if current > *last {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'current' where it is not associated with a value",
            );
        }
        loop {
            let at = ops::add(first, &Expr::integer(current.clone()));
            let mut here = PyDict::new();
            here.insert(n.clone(), at.clone());
            let term = seq.arg(0).xreplace(&here).xreplace(&self.known);
            self.known.insert(apply(function(seq), at.clone()), term);
            if current == *last {
                return self.lookup(at);
            }
            current = &current + &Int::ONE;
        }
    }

    /// `self.cache[self.y(at)]`.
    fn lookup(&self, at: Expr) -> Expr {
        let key = apply(function(self.seq), at);
        match self.known.get(&key) {
            Some(v) => v.clone(),
            None => raise(ErrorKind::KeyError, format!("{key}")),
        }
    }
}

/// `RecursiveSeq.y`: the undefined function.
pub fn function(e: &Expr) -> &Arc<UndefData> {
    e.arg(1).undef_data().expect("yn is an AppliedUndef")
}

fn apply(f: &Arc<UndefData>, at: Expr) -> Expr {
    functions::call_undefined(f, vec![at])
}

/// `seq.coeff(pt)`: the term at `pt`.
pub fn coeff(e: &Expr, pt: &Expr) -> Expr {
    Terms::new(e).coeff(pt)
}

/// The integer `e` as the argument of `range()`.
pub(super) fn range_index(e: &Expr) -> Int {
    match e.as_int() {
        Some(i) => i.clone(),
        None => raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                e.class_name()
            ),
        ),
    }
}

/// `list(seq)`: every term of a finite sequence.
pub fn terms(e: &Expr) -> Vec<Expr> {
    match e.cls() {
        C::EmptySequence => vec![],
        C::RecursiveSeq => not_ported("iterating over a RecursiveSeq, which never ends"),
        _ => slice(e, None, None, None),
    }
}

/// `seq[start:stop:step]`, whose bounds count the terms.
pub fn slice(e: &Expr, from: Option<&Expr>, to: Option<&Expr>, step: Option<&Expr>) -> Vec<Expr> {
    let to = to.cloned().unwrap_or_else(|| length(e));
    let mut values = Terms::new(e);
    indices(from, &to, step)
        .map(|i| values.coeff(&ith_point(e, &Expr::integer(i))))
        .collect()
}

/// `seq.find_linear_recurrence(n, d, gfvar)`: the shortest linear recurrence
/// that the first `n` terms satisfy, of order at most `d`, as its
/// coefficients (none if there is none), and with `gfvar` the generating
/// function in this variable.
pub fn find_linear_recurrence(
    e: &Expr,
    n: &Expr,
    d: Option<usize>,
    gfvar: Option<&Expr>,
) -> (Vec<Expr>, Option<Expr>) {
    let x: Vec<Expr> = slice(e, None, Some(n), None)
        .iter()
        .map(|t| simplify(&t.expand(true, &Hints::default())))
        .collect();
    let lx = x.len();
    let coeffs = recurrence_coefficients(&x, d.map_or(lx / 2, |d| d.min(lx / 2)));

    let l = coeffs.len();
    let Some(gfvar) = gfvar.filter(|_| l > 0) else {
        return (coeffs, None);
    };
    let power = |i: usize| ops::pow(gfvar, &Expr::integer(i as i64));
    let mut n = ops::mul(&x[l - 1], &power(l - 1));
    let mut d = ops::sub(&s::one(), &ops::mul(&coeffs[l - 1], &power(l)));
    for i in 0..l - 1 {
        n = ops::add(&n, &ops::mul(&x[i], &power(i)));
        for (j, xj) in x.iter().enumerate().take(l - i - 1) {
            let product = ops::mul(&coeffs[i], xj);
            n = ops::sub(&n, &ops::mul(&product, &power(i + j + 1)));
        }
        d = ops::sub(&d, &ops::mul(&coeffs[i], &power(i + 1)));
    }
    let gf = simplify(&ops::div(&factor(&n), &factor(&d)));
    (coeffs, Some(gf))
}

/// The coefficients of a linear recurrence of the terms `x`, of order at
/// most `r`.
fn recurrence_coefficients(x: &[Expr], r: usize) -> Vec<Expr> {
    let lx = x.len();
    // Matrix([x[k:k+l] for k in rows])
    let window = |rows: std::ops::Range<usize>, l: usize| {
        let first = rows.start;
        Mat::from_fn(MatClass::Dense, rows.len(), l, |i, j| {
            x[first + i + j].clone()
        })
    };
    let column = |v: &[Expr]| Mat::new(MatClass::Dense, v.len(), 1, v.to_vec());
    for l in 1..=r {
        let l2 = 2 * l;
        let m = window(0..l, l);
        if m.det("bareiss").is_cls(C::Zero) {
            continue;
        }
        let y = m.lu_solve(&column(&x[l..l2])).applyfunc(&mut simplify);
        if lx == l2 || window(l..lx - l, l).matmul(&y) == column(&x[l2..]) {
            return y.flat().into_iter().rev().collect();
        }
    }
    vec![]
}

/// `range(from or 0, to, step or 1)`, for the slices of sequences and series.
pub(super) fn indices(
    from: Option<&Expr>,
    to: &Expr,
    step: Option<&Expr>,
) -> impl Iterator<Item = Int> {
    let from = from.map_or(Int::ZERO, range_index);
    let to = range_index(to);
    let step = step.map_or(Int::ONE, range_index);
    let step = if step.is_zero() { Int::ONE } else { step };
    let down = step.is_negative();
    std::iter::successors(Some(from), move |i| Some(i + &step))
        .take_while(move |i| if down { *i > to } else { *i < to })
}

// ---------------------------------------------------------------------------
// operations

/// `seq.coeff_mul(c)`: each term times `c`.
pub fn coeff_mul(e: &Expr, c: &Expr) -> Expr {
    let limits = || Limits::from_items(e.arg(1).args());
    match e.cls() {
        C::EmptySequence => e.clone(),
        C::SeqPer => {
            let items = e.arg(0).args().iter().map(|x| ops::mul(x, c)).collect();
            seq_per(&Expr::make(C::Tuple, Data::None, items), limits())
        }
        C::SeqFormula => seq_formula(&ops::mul(e.arg(0), c), limits()),
        // Mul(self, other), and a sequence is no Expr
        _ if !ctx::evaluate() => not_ported("a Mul with a sequence"),
        _ if c.is_cls(C::One) => e.clone(),
        _ => raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute '{}'",
                e.class_name(),
                if c.is_Rational() {
                    "as_coeff_Mul"
                } else {
                    "as_base_exp"
                }
            ),
        ),
    }
}

/// `-seq`.
pub fn neg(e: &Expr) -> Expr {
    coeff_mul(e, &s::negative_one())
}

/// `a <op> b` where one of them is a sequence, for `check_operands` of
/// [`crate::ops`]: `None` for `NotImplemented` or an error of a type.
pub(crate) fn binary(op: &str, a: &Expr, b: &Expr) -> Option<Expr> {
    match (op, is_sequence(a), is_sequence(b)) {
        ("add", true, true) => Some(seq_add(&[a.clone(), b.clone()])),
        ("sub", true, true) => Some(seq_add(&[a.clone(), neg(b)])),
        ("mul", true, true) => Some(seq_mul(&[a.clone(), b.clone()])),
        // __rsub__: (-self) + other, where -self may raise first
        ("sub", false, true) if !a.is_a(Tag::BooleanAtom) => {
            neg(b);
            None
        }
        _ => None,
    }
}

/// `SeqAdd(*args)`: the termwise sum.
pub fn seq_add(args: &[Expr]) -> Expr {
    seq_op(C::SeqAdd, args, ctx::evaluate())
}

/// `SeqMul(*args)`: the termwise product.
pub fn seq_mul(args: &[Expr]) -> Expr {
    seq_op(C::SeqMul, args, ctx::evaluate())
}

/// `SeqAdd(*args, evaluate=evaluate)` and the same of `SeqMul`.
pub fn seq_op(cls: C, args: &[Expr], evaluate: bool) -> Expr {
    let mut flat = Vec::new();
    for a in args {
        flatten_op(cls, a, &mut flat);
    }
    if cls == C::SeqAdd {
        flat.retain(|a| !a.is_cls(C::EmptySequence));
    }
    // Addition and multiplication of no sequences is EmptySequence
    if flat.is_empty() || intersect(&flat).is_cls(C::EmptySet) {
        return empty_sequence();
    }
    if evaluate {
        return reduce(cls, flat);
    }
    let start_key = |a: &Expr| {
        if a.is_cls(C::EmptySequence) {
            s::infinity()
        } else {
            start(a)
        }
    };
    let args = compare::ordered_by(flat, start_key, numbers::py_eq, py_lt);
    Expr::make(cls, Data::None, args)
}

/// `_flatten(arg)` in both constructors.
fn flatten_op(cls: C, a: &Expr, out: &mut Vec<Expr>) {
    if a.is_cls(cls) || a.is_cls(C::Tuple) {
        for x in a.args() {
            flatten_op(cls, x, out);
        }
    } else if is_sequence(a) {
        out.push(a.clone());
    } else if a.is_a(Tag::Set) || a.flag(Flag::Matrix) {
        not_ported("a sequence operation on the items of a set or matrix");
    } else {
        raise(
            ErrorKind::TypeError,
            "Input must be Sequences or  iterables of Sequences",
        );
    }
}

/// `SeqAdd.reduce(args)` and `SeqMul.reduce(args)`: combines two sequences
/// at a time while some pair can be.
fn reduce(cls: C, mut args: Vec<Expr>) -> Expr {
    while let Some(next) = combine_a_pair(cls, &args) {
        args = next;
    }
    if args.len() == 1 {
        args.remove(0)
    } else {
        seq_op(cls, &args, false)
    }
}

fn combine_a_pair(cls: C, args: &[Expr]) -> Option<Vec<Expr>> {
    for (i, a) in args.iter().enumerate() {
        for (j, b) in args.iter().enumerate() {
            if i == j {
                continue;
            }
            if let Some(new) = combine(cls, a, b) {
                let mut rest: Vec<Expr> = args
                    .iter()
                    .filter(|x| *x != a && *x != b)
                    .cloned()
                    .collect();
                rest.push(new);
                return Some(rest);
            }
        }
    }
    None
}

/// `a._add(b)` or `a._mul(b)`: two periodic sequences are one of the least
/// common period, two formulas are one formula.
fn combine(cls: C, a: &Expr, b: &Expr) -> Option<Expr> {
    let op = if cls == C::SeqAdd { ops::add } else { ops::mul };
    let limits = || {
        let common = intersect(&[a.clone(), b.clone()]);
        Limits::Full(limit(a, 0).clone(), sets::inf(&common), sets::sup(&common))
    };
    match (a.cls(), b.cls()) {
        (C::SeqPer, C::SeqPer) => {
            let (p, q) = (a.arg(0).args(), b.arg(0).args());
            let n = if p.is_empty() || q.is_empty() {
                0
            } else {
                let lcm = Int::from(p.len() as i64).lcm(&Int::from(q.len() as i64));
                lcm.as_usize().expect("two short lists")
            };
            let items = (0..n)
                .map(|x| op(&p[x % p.len()], &q[x % q.len()]))
                .collect();
            Some(seq_per(&Expr::make(C::Tuple, Data::None, items), limits()))
        }
        (C::SeqFormula, C::SeqFormula) => {
            let other = b.arg(0).subs(limit(b, 0), limit(a, 0));
            Some(seq_formula(&op(a.arg(0), &other), limits()))
        }
        _ => None,
    }
}
