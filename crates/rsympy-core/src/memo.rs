//! What the constructors made lately, so that the same sum, product, power
//! or function value is not evaluated twice.
//!
//! SymPy puts `@cacheit` on these constructors. Leaving that out changes no
//! answer (`docs/PORTING.md`), but simplification asks for the same objects
//! over and over, and an object that is found again also keeps the facts
//! deduced about it.
//!
//! The table is small and has a fixed limit: each call has two places, by its
//! hash, and a new call takes the place of the older one there. A call is only
//! found again with args that are [`same`], which is stricter than SymPy's
//! `==`: no answer can take over the attributes, assumptions or order of
//! another object that only compares equal.

use std::cell::{Cell, RefCell};

use crate::expr::{Data, Expr, SymbolExtra, WildData};
use crate::generated::{ClassId, Tag};
use crate::matching::Repl;

/// The most calls that are kept.
const LIMIT: usize = 1 << 13;
/// How many are kept at first; the table doubles when it is half full.
const START: usize = 1 << 8;
/// A call with more args than this is not kept.
const MOST_ARGS: usize = 32;

enum Args {
    One([Expr; 1]),
    Two([Expr; 2]),
    Many(Box<[Expr]>),
}

impl Args {
    fn new(args: &[Expr]) -> Args {
        match args {
            [a] => Args::One([a.clone()]),
            [a, b] => Args::Two([a.clone(), b.clone()]),
            args => Args::Many(args.into()),
        }
    }

    fn get(&self) -> &[Expr] {
        match self {
            Args::One(a) => a,
            Args::Two(a) => a,
            Args::Many(a) => a,
        }
    }
}

struct Entry {
    hash: u64,
    call: u32,
    args: Args,
    value: Expr,
}

#[derive(Default)]
struct Table {
    /// A power of two of places, or none.
    places: Vec<Option<Entry>>,
    filled: usize,
}

thread_local! {
    static TABLE: RefCell<Table> = RefCell::default();
    /// By the hash of pattern and expression, each a power of two of places.
    static MATCHES: RefCell<Vec<Option<Match>>> = RefCell::default();
    /// Objects of Python classes exist, whose methods can do anything.
    static PAUSED: Cell<bool> = const { Cell::new(false) };
}

/// `expr.match(pattern, old=old)`, and what it was.
struct Match {
    hash: u64,
    old: bool,
    flags: u32,
    pattern: Expr,
    expr: Expr,
    found: Option<Repl>,
    /// How many Dummies the search made.
    dummies: u64,
}

/// How many matches are kept.
const MATCHES_KEPT: usize = 1 << 10;

/// Forgets everything, as `clear_cache()` does.
pub(crate) fn clear() {
    forget();
    PAUSED.set(false);
}

/// [`clear`], but Python code that was noted still runs.
pub(crate) fn forget() {
    let old = (TABLE.take(), MATCHES.take());
    drop(old);
    crate::evalf::clear();
    crate::long_sum::forget();
    crate::integrals::meijerint::forget();
    rsympy_poly::factor_memo::clear();
}

/// Keeps nothing until the next [`clear`] if a node with this payload can
/// run Python code: evaluating it again may do or give something else.
pub(crate) fn note(data: &Data) {
    let python = match data {
        Data::Python(_) | Data::Class(_) => true,
        Data::Sym(s) => matches!(s.extra.as_deref(), Some(SymbolExtra::Python(_))),
        Data::Undef(u) => u.imp.is_some() || !u.methods.is_empty() || u.args.is_some(),
        _ => false,
    };
    if python && !PAUSED.replace(true) {
        TABLE.take();
        MATCHES.take();
        crate::evalf::clear();
    }
}

/// Whether `a` and `b` cannot be told apart: the same node, or nodes of the
/// same class, payload and args.
pub(crate) fn same(a: &Expr, b: &Expr) -> bool {
    a.ptr_eq(b)
        || a.hash_value() == b.hash_value()
            && a.cls() == b.cls()
            && match (a.data(), b.data()) {
                (Data::None, Data::None) => {
                    a.0.commutative_slot == b.0.commutative_slot
                        && !a.args().is_empty()
                        && !matches!(a.cls(), ClassId::Indexed | ClassId::IndexedBase)
                }
                (Data::Int(a), Data::Int(b)) => a == b,
                (Data::Rat(a), Data::Rat(b)) => a == b,
                (Data::Float(a), Data::Float(b)) => a == b,
                (Data::Sym(a), Data::Sym(b)) => {
                    a.extra.is_none()
                        && b.extra.is_none()
                        && a.assumptions_orig == b.assumptions_orig
                        && a == b
                }
                _ => false,
            }
            && a.args().len() == b.args().len()
            && a.args().iter().zip(b.args()).all(|(a, b)| same(a, b))
}

/// Which constructor is called: of a class, evaluating. Or one of the
/// functions of one expression that polynomials and simplification call over
/// and over with the same one.
#[derive(Clone, Copy)]
pub(crate) enum Call {
    New(ClassId),
    /// `cancel(e)`.
    Cancel,
    /// `signsimp(e)`.
    Signsimp,
    /// `factor(e)`.
    Factor,
    /// `factor_terms(e, ...)`, with the four flags as bits.
    FactorTerms(u8),
    /// The two parts of `e.as_content_primitive(...)`, with its two flags.
    Content(u8),
    Primitive(u8),
    /// `EX.simplify(e)`.
    ExSimplify,
    /// `e.expand()`.
    Expand,
    /// `expand_mul(e)`.
    ExpandMul,
    /// `e.evalf(15)` in `complex(e)`, which sorting terms asks for each time.
    /// (The coefficient can be an integral.)
    Complex,
    /// The rules of `_futrig` on an expression.
    Futrig,
    /// `TR8` at one node.
    Tr8,
    /// The function `do` in `TR9` and in `TR10i`.
    Tr9Do,
    Tr10iDo,
}

impl Call {
    /// With the global parameters that the answer can depend on.
    fn code(self) -> u32 {
        let what = match self {
            Call::New(cls) => u32::from(cls as u16),
            Call::Cancel => 1 << 16,
            Call::ExSimplify => 2 << 16,
            Call::Expand => 3 << 16,
            Call::ExpandMul => 4 << 16,
            Call::Complex => 5 << 16,
            Call::Factor => 6 << 16,
            Call::FactorTerms(flags) => 7 << 16 | u32::from(flags),
            Call::Content(flags) => 8 << 16 | u32::from(flags),
            Call::Primitive(flags) => 9 << 16 | u32::from(flags),
            Call::Futrig => 10 << 16,
            Call::Tr8 => 11 << 16,
            Call::Tr9Do => 12 << 16,
            Call::Tr10iDo => 13 << 16,
            Call::Signsimp => 14 << 16,
        };
        what << 5 | flags()
    }
}

/// The global parameters that an answer can depend on.
pub(crate) fn flags() -> u32 {
    let flags = [
        crate::ctx::evaluate(),
        crate::ctx::distribute(),
        crate::ctx::exp_is_pow(),
        crate::ctx::divide_error(),
        crate::ctx::adjoint_is_dagger(),
    ];
    flags.iter().fold(0, |n, f| n << 1 | u32::from(*f))
}

/// Whether nothing may be kept, because of objects of Python classes.
pub(crate) fn paused() -> bool {
    PAUSED.get()
}

/// The value of `make(e)`, which is that of this call.
pub(crate) fn of_one(what: Call, e: &Expr, make: impl FnOnce(&Expr) -> Expr) -> Expr {
    if e.args().is_empty() {
        return make(e);
    }
    of_these(what, std::slice::from_ref(e), || make(e))
}

/// Whether something is below the args of the args of e, so that walking
/// through it again would cost more than looking it up.
pub(crate) fn is_deep(e: &Expr) -> bool {
    let inner = |e: &Expr| e.args().iter().any(|a| !a.args().is_empty());
    e.args().iter().any(inner)
}

/// The nodes with several holders that a walk through an expression has
/// passed: what is below them need not be looked at again.
#[derive(Default)]
pub(crate) struct Passed(rsympy_num::HashSet<usize>);

impl Passed {
    /// Whether the walk was at `e` before. (`e` must live as long as the
    /// walk.) Small nodes are not noted.
    pub(crate) fn again(&mut self, e: &Expr) -> bool {
        e.holders() > 1 && is_deep(e) && !self.0.insert(e.address())
    }
}

/// The two parts of the value of `make(e)`, kept as the two calls `what`.
pub(crate) fn pair_of_one(
    what: (Call, Call),
    e: &Expr,
    make: impl FnOnce(&Expr) -> (Expr, Expr),
) -> (Expr, Expr) {
    let (first, second) = match find(what.0, std::slice::from_ref(e)) {
        Found::Uncached => return make(e),
        Found::Value(a) => match find(what.1, std::slice::from_ref(e)) {
            Found::Value(b) => return (a, b),
            Found::Uncached => return make(e),
            Found::Missing(second) => (None, second),
        },
        Found::Missing(first) => match find(what.1, std::slice::from_ref(e)) {
            Found::Missing(second) => (Some(first), second),
            _ => return make(e),
        },
    };
    let mut a = None;
    let b = keep(second, || {
        let parts = make(e);
        a = Some(parts.0);
        parts.1
    });
    let a = a.expect("made");
    if let Some(first) = first {
        keep(first, || a.clone());
    }
    (a, b)
}

/// [`of_one`], kept only if `may` says so after `make`.
pub(crate) fn of_one_if(
    what: Call,
    e: &Expr,
    make: impl FnOnce(&Expr) -> Expr,
    may: impl FnOnce() -> bool,
) -> Expr {
    if e.args().is_empty() {
        return make(e);
    }
    match find(what, std::slice::from_ref(e)) {
        Found::Value(value) => value,
        Found::Uncached => make(e),
        Found::Missing(key) => keep_if(key, || make(e), may),
    }
}

/// `expr.match(pattern, old=old)`. The rules of integration and of equations
/// try the same patterns on the same expression from several places, and
/// most of these tries fail after much work.
pub(crate) fn matched(
    pattern: &Expr,
    expr: &Expr,
    old: bool,
    make: impl FnOnce() -> Option<Repl>,
) -> Option<Repl> {
    let plain = |e: &Expr| e.is_a(Tag::Expr) && !e.info().area && !e.args().is_empty();
    if PAUSED.get() || !plain(pattern) || !plain(expr) {
        return make();
    }
    let hash = (pattern.hash_value().rotate_left(5) ^ expr.hash_value())
        .wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    let at = (hash >> 32) as usize & (MATCHES_KEPT - 1);
    let flags = flags();
    let known = MATCHES.with_borrow(|t| {
        let m = t.get(at)?.as_ref()?;
        let found = m.hash == hash
            && (m.old, m.flags) == (old, flags)
            && same(&m.pattern, pattern)
            && same(&m.expr, expr);
        found.then(|| (m.found.clone(), m.dummies))
    });
    if let Some((found, dummies)) = known {
        crate::ctx::skip_dummies(dummies);
        return found;
    }
    let first = crate::ctx::dummy_count();
    let found = make();
    // (Dummies that only the search used count, but any others will do)
    let dummies = crate::ctx::dummy_count() - first;
    let plain = dummies == 0 || found.is_none();
    if !PAUSED.get() && plain && !asks_functions(pattern) {
        let new = Match {
            hash,
            old,
            flags,
            pattern: pattern.clone(),
            expr: expr.clone(),
            found: found.clone(),
            dummies,
        };
        let before = MATCHES.with_borrow_mut(|t| {
            if t.is_empty() {
                t.resize_with(MATCHES_KEPT, || None);
            }
            t[at].replace(new)
        });
        drop(before);
    }
    found
}

/// Whether a `Wild` in the pattern has properties, which are functions that
/// can do anything.
fn asks_functions(pattern: &Expr) -> bool {
    let asks = |w: &WildData| !w.properties.is_empty();
    pattern.wild_data().is_some_and(asks) || pattern.args().iter().any(asks_functions)
}

/// The value of `make(args)`, which is that of this call.
pub(crate) fn call(what: Call, args: Vec<Expr>, make: impl FnOnce(Vec<Expr>) -> Expr) -> Expr {
    match find(what, &args) {
        Found::Value(value) => value,
        Found::Uncached => make(args),
        Found::Missing(entry) => keep(entry, || make(args)),
    }
}

/// [`call`], where `make` needs no list of the args.
pub(crate) fn of_these(what: Call, args: &[Expr], make: impl FnOnce() -> Expr) -> Expr {
    match find(what, args) {
        Found::Value(value) => value,
        Found::Uncached => make(),
        Found::Missing(entry) => keep(entry, make),
    }
}

enum Found {
    Value(Expr),
    /// This call is never kept.
    Uncached,
    Missing(Key),
}

struct Key {
    hash: u64,
    call: u32,
    args: Args,
}

fn find(what: Call, args: &[Expr]) -> Found {
    if PAUSED.get()
        || args.is_empty()
        || args.len() > MOST_ARGS
        || !args.iter().all(|a| a.is_a(Tag::Expr) && !a.info().area)
    {
        return Found::Uncached;
    }
    let code = what.code();
    let hash = args.iter().fold(u64::from(code), |h, a| {
        (h.rotate_left(5) ^ a.hash_value()).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95)
    });
    let hash = hash ^ (hash >> 32);
    let known = TABLE.with_borrow(|t| {
        if t.places.is_empty() {
            return None;
        }
        let at = hash as usize & (t.places.len() - 1);
        [at, at ^ 1].iter().find_map(|&i| {
            let e = t.places[i].as_ref()?;
            let found = e.hash == hash
                && e.call == code
                && e.args.get().len() == args.len()
                && e.args.get().iter().zip(args).all(|(a, b)| same(a, b));
            found.then(|| e.value.clone())
        })
    });
    match known {
        Some(value) => Found::Value(value),
        None => Found::Missing(Key {
            hash,
            call: code,
            args: Args::new(args),
        }),
    }
}

fn keep(key: Key, make: impl FnOnce() -> Expr) -> Expr {
    keep_if(key, make, || true)
}

fn keep_if(
    Key { hash, call, args }: Key,
    make: impl FnOnce() -> Expr,
    may: impl FnOnce() -> bool,
) -> Expr {
    let dummies = crate::ctx::dummy_count();
    let value = make();
    // (one that has Dummies of its own gets new ones each time)
    if dummies != crate::ctx::dummy_count() || PAUSED.get() || !may() {
        return value;
    }
    let entry = Entry {
        hash,
        call,
        args,
        value: value.clone(),
    };
    let old = TABLE.with_borrow_mut(|t| t.put(entry));
    drop(old);
    value
}

impl Table {
    /// Puts it in one of its two places, and gives what was there.
    fn put(&mut self, entry: Entry) -> Option<Entry> {
        if self.places.is_empty() {
            self.places.resize_with(START, || None);
        } else if self.filled * 2 > self.places.len() && self.places.len() < LIMIT {
            let size = self.places.len() * 2;
            let old = std::mem::take(&mut self.places);
            self.places.resize_with(size, || None);
            self.filled = 0;
            for e in old.into_iter().flatten() {
                self.place(e);
            }
        }
        self.place(entry)
    }

    fn place(&mut self, entry: Entry) -> Option<Entry> {
        let at = entry.hash as usize & (self.places.len() - 1);
        if self.places[at].is_none() {
            self.places[at] = Some(entry);
            self.filled += 1;
            return None;
        }
        // the older one of the two moves to the second place or goes
        let first = self.places[at].replace(entry);
        let second = std::mem::replace(&mut self.places[at ^ 1], first);
        self.filled += usize::from(second.is_none());
        second
    }
}
