//! Python's numbers as SymPy's Diophantine code mixes them: an `int` stays
//! an `int` until it meets an `Integer`, and the type shows in the answers.

use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::numbers;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::dispatch;
use rsympy_core::parsing::eval::{self, sympify_expr};
use rsympy_ntheory::{NtError, NtResult};
use rsympy_num::Int;

/// A Python object, with Python's operators.
#[derive(Clone)]
pub struct V(pub Obj);

impl fmt::Debug for V {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl From<i64> for V {
    fn from(i: i64) -> V {
        V(Obj::Int(Int::from(i)))
    }
}

impl From<Int> for V {
    fn from(i: Int) -> V {
        V(Obj::Int(i))
    }
}

impl From<Expr> for V {
    fn from(e: Expr) -> V {
        V(Obj::Expr(e))
    }
}

impl From<&Expr> for V {
    fn from(e: &Expr) -> V {
        V(Obj::Expr(e.clone()))
    }
}

/// The value of a number-theory function, or its Python exception.
pub fn nt<T>(r: NtResult<T>) -> T {
    r.unwrap_or_else(|e| match e {
        NtError::Value(m) => raise(ErrorKind::ValueError, m),
        NtError::ZeroDivision(m) => raise(ErrorKind::ZeroDivisionError, m),
    })
}

fn zero_division<T>(r: Result<T, rsympy_num::ZeroDivision>) -> T {
    r.unwrap_or_else(|_| {
        raise(
            ErrorKind::ZeroDivisionError,
            "integer division or modulo by zero",
        )
    })
}

pub fn type_error(m: &str) -> ! {
    raise(ErrorKind::TypeError, m)
}

impl V {
    pub const NONE: V = V(Obj::None);

    fn bin(sign: &str, a: &V, b: &V) -> V {
        V(dispatch::binary(sign, &a.0, &b.0))
    }

    /// `a // b`
    pub fn fdiv(&self, b: impl Into<V>) -> V {
        let b = b.into();
        match (&self.0, &b.0) {
            (Obj::Int(x), Obj::Int(y)) => zero_division(x.floor_div(y)).into(),
            _ => V::bin("//", self, &b),
        }
    }

    /// `divmod(a, b)`
    pub fn divmod(&self, b: &V) -> (V, V) {
        (self.fdiv(b.clone()), self % b)
    }

    /// `a ** n`
    pub fn pow(&self, n: impl Into<V>) -> V {
        V::bin("**", self, &n.into())
    }

    /// `abs(a)`
    pub fn abs(&self) -> V {
        match &self.0 {
            Obj::Int(i) => i.abs().into(),
            Obj::Expr(e) => rsympy_core::ops::abs(e).into(),
            _ => type_error("bad operand type for abs()"),
        }
    }

    /// `sign(a)`
    pub fn sign(&self) -> V {
        match self.int() {
            Some(i) => Expr::integer(i.signum() as i64).into(),
            None => V(eval::call_global("sign", vec![self.0.clone()], vec![])),
        }
    }

    pub fn is_none(&self) -> bool {
        matches!(self.0, Obj::None)
    }

    /// The value of an `int` or `Integer`.
    pub fn int(&self) -> Option<&Int> {
        match &self.0 {
            Obj::Int(i) => Some(i),
            Obj::Expr(e) => e.as_int(),
            _ => None,
        }
    }

    /// `as_int(a)`
    pub fn as_int(&self) -> Int {
        match self.int() {
            Some(i) => i.clone(),
            None => raise(ErrorKind::ValueError, format!("{self:?} is not an integer")),
        }
    }

    /// `int(a)`
    pub fn to_int(&self) -> Int {
        match &self.0 {
            Obj::Int(i) => i.clone(),
            Obj::Float(x) => Int::from_f64_trunc(*x).unwrap_or_else(|| {
                raise(
                    ErrorKind::OverflowError,
                    "cannot convert float to an integer",
                )
            }),
            Obj::Expr(_) => match eval::new_integer(&self.0).as_int() {
                Some(i) => i.clone(),
                None => not_ported("int() of this expression"),
            },
            _ => type_error("int() argument must be a number"),
        }
    }

    /// `S(a)`
    pub fn s(&self) -> Expr {
        sympify_expr(&self.0)
    }

    pub fn expr(&self) -> Option<&Expr> {
        self.0.as_expr()
    }

    /// `int_valued(a)`
    pub fn int_valued(&self) -> bool {
        match &self.0 {
            Obj::Int(_) => true,
            Obj::Expr(e) => numbers::int_valued(e),
            _ => not_ported("int_valued of this object"),
        }
    }

    pub fn truthy(&self) -> bool {
        self.0.truthy()
    }

    fn compare(&self, sign: &str, b: &V) -> bool {
        match (self.int(), b.int()) {
            (Some(x), Some(y)) => {
                let o = x.cmp(y);
                match sign {
                    "<" => o == Ordering::Less,
                    "<=" => o != Ordering::Greater,
                    ">" => o == Ordering::Greater,
                    _ => o != Ordering::Less,
                }
            }
            _ => dispatch::binary(sign, &self.0, &b.0).truthy(),
        }
    }

    /// `if a < b`
    pub fn lt(&self, b: impl Into<V>) -> bool {
        self.compare("<", &b.into())
    }

    pub fn le(&self, b: impl Into<V>) -> bool {
        self.compare("<=", &b.into())
    }

    pub fn gt(&self, b: impl Into<V>) -> bool {
        self.compare(">", &b.into())
    }

    /// `a == b`
    pub fn equals(&self, b: impl Into<V>) -> bool {
        let b = b.into();
        match (&self.0, &b.0) {
            (Obj::None, Obj::None) => true,
            (Obj::None, _) | (_, Obj::None) => false,
            (x, y) => match (self.int(), b.int()) {
                (Some(i), Some(j)) => i == j,
                _ => eval::py_eq(x, y),
            },
        }
    }
}

macro_rules! operator {
    ($trait:ident, $method:ident, $sign:literal, |$x:ident, $y:ident| $int:expr) => {
        impl std::ops::$trait<&V> for &V {
            type Output = V;
            fn $method(self, b: &V) -> V {
                match (&self.0, &b.0) {
                    (Obj::Int($x), Obj::Int($y)) => $int.into(),
                    _ => V::bin($sign, self, b),
                }
            }
        }
        operator!(@ $trait $method V, V);
        operator!(@ $trait $method V, &V);
        operator!(@ $trait $method &V, V);
        impl std::ops::$trait<i64> for V {
            type Output = V;
            fn $method(self, b: i64) -> V {
                std::ops::$trait::$method(&self, &V::from(b))
            }
        }
        impl std::ops::$trait<i64> for &V {
            type Output = V;
            fn $method(self, b: i64) -> V {
                std::ops::$trait::$method(self, &V::from(b))
            }
        }
        impl std::ops::$trait<&V> for i64 {
            type Output = V;
            fn $method(self, b: &V) -> V {
                std::ops::$trait::$method(&V::from(self), b)
            }
        }
        impl std::ops::$trait<V> for i64 {
            type Output = V;
            fn $method(self, b: V) -> V {
                std::ops::$trait::$method(&V::from(self), &b)
            }
        }
    };
    (@ $trait:ident $method:ident $a:ty, $b:ty) => {
        impl std::ops::$trait<$b> for $a {
            type Output = V;
            fn $method(self, b: $b) -> V {
                #[allow(clippy::needless_borrow)]
                std::ops::$trait::$method(self.borrowed(), b.borrowed())
            }
        }
    };
}

trait Borrowed {
    fn borrowed(&self) -> &V;
}

impl Borrowed for V {
    fn borrowed(&self) -> &V {
        self
    }
}

operator!(Add, add, "+", |x, y| x + y);
operator!(Sub, sub, "-", |x, y| x - y);
operator!(Mul, mul, "*", |x, y| x * y);
operator!(Rem, rem, "%", |x, y| zero_division(x.py_mod(y)));

/// `a / b`, true division
impl std::ops::Div<&V> for &V {
    type Output = V;
    fn div(self, b: &V) -> V {
        V::bin("/", self, b)
    }
}

impl std::ops::Neg for &V {
    type Output = V;
    fn neg(self) -> V {
        match &self.0 {
            Obj::Int(i) => (-i).into(),
            o => V(dispatch::unary("-", o)),
        }
    }
}

impl std::ops::Neg for V {
    type Output = V;
    fn neg(self) -> V {
        -&self
    }
}

/// `(a, b, ...)`
pub fn tuple(v: &[V]) -> Obj {
    Obj::tuple(v.iter().map(|x| x.0.clone()).collect())
}

/// The items of a `tuple`, `list` or `Tuple`.
pub fn items(o: &Obj) -> Vec<V> {
    dispatch::iterate(o).into_iter().map(V).collect()
}

/// `igcd(*args)`, an `int`.
pub fn igcd(args: &[&V]) -> Int {
    if args.len() < 2 {
        type_error("igcd() takes at least 2 arguments");
    }
    let v: Vec<Int> = args.iter().map(|a| a.as_int()).collect();
    v[1..].iter().fold(v[0].abs(), |a, b| a.gcd(b))
}

/// `ilcm(*args)`, an `int`.
pub fn ilcm(args: &[&V]) -> Int {
    if args.len() < 2 {
        type_error("ilcm() takes at least 2 arguments");
    }
    let v: Vec<Int> = args.iter().map(|a| a.as_int()).collect();
    v[1..].iter().fold(v[0].clone(), |a, b| a.lcm(b))
}

/// `integer_nthroot(y, 2)`
pub fn sqrt_exact(y: &V) -> (Int, bool) {
    let y = y.as_int();
    if y.is_negative() {
        raise(ErrorKind::ValueError, "y must be nonnegative");
    }
    nt(rsympy_ntheory::integer_nthroot(&y, 2))
}

/// `isqrt(n)`
pub fn isqrt(n: &V) -> Int {
    if n.lt(0) {
        raise(ErrorKind::ValueError, "n must be nonnegative");
    }
    n.to_int().isqrt().expect("not negative")
}

/// `range(a, b)` over values; `b` must be an integer.
pub fn range(a: i64, b: &V) -> impl Iterator<Item = V> {
    let end = b.int().cloned().unwrap_or_else(|| {
        type_error("'float' object cannot be interpreted as an integer");
    });
    let mut x = Int::from(a);
    std::iter::from_fn(move || {
        (x < end).then(|| {
            let next = &x + &Int::ONE;
            V::from(std::mem::replace(&mut x, next))
        })
    })
}

// ---------------------------------------------------------------------------
// sets

/// A Python `set` of tuples, in CPython's order: `min` over solutions with
/// equal keys and `diop_DN` both depend on it. The hash of a tuple of
/// integers is fixed; with anything else in it, it depends on the hash
/// seed, and then [`TupleSet::ordered`] is false.
#[derive(Clone)]
pub struct TupleSet {
    /// In insertion order.
    items: Vec<Obj>,
    index: std::collections::HashMap<Vec<Expr>, usize>,
    /// `so->table`: positions in `items`, with their hashes.
    table: Vec<Option<(usize, u64)>>,
    /// Whether every tuple has a hash that does not depend on the seed.
    pub ordered: bool,
}

const LINEAR_PROBES: usize = 9;

/// `hash(i)` of an `int` or `Integer`.
fn int_hash(i: &Int) -> i64 {
    let m = Int::from((1i64 << 61) - 1);
    let h = i
        .abs()
        .py_mod(&m)
        .expect("nonzero")
        .as_i64()
        .expect("small");
    match if i.is_negative() { -h } else { h } {
        -1 => -2,
        h => h,
    }
}

/// `hash((a, b, ...))`
fn tuple_hash(items: &[Expr]) -> Option<u64> {
    const P1: u64 = 11400714785074694791;
    const P2: u64 = 14029467366897019727;
    const P5: u64 = 2870177450012600261;
    let mut acc = P5;
    for e in items {
        let lane = int_hash(e.as_int()?) as u64;
        acc = acc.wrapping_add(lane.wrapping_mul(P2));
        acc = acc.rotate_left(31).wrapping_mul(P1);
    }
    acc = acc.wrapping_add(items.len() as u64 ^ (P5 ^ 3527539));
    Some(if acc == u64::MAX { 1546275796 } else { acc })
}

impl Default for TupleSet {
    fn default() -> Self {
        TupleSet {
            items: vec![],
            index: Default::default(),
            table: vec![None; 8],
            ordered: true,
        }
    }
}

impl TupleSet {
    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    fn key(o: &Obj) -> Vec<Expr> {
        items(o).iter().map(V::s).collect()
    }

    pub fn contains(&self, o: &Obj) -> bool {
        self.index.contains_key(&TupleSet::key(o))
    }

    /// The first free slot of the probe sequence of `hash`.
    fn free_slot(table: &[Option<(usize, u64)>], hash: u64) -> usize {
        let mask = table.len() - 1;
        let mut i = hash as usize & mask;
        let mut perturb = hash;
        loop {
            let probes = if i + LINEAR_PROBES <= mask {
                LINEAR_PROBES
            } else {
                0
            };
            if let Some(j) = (i..=i + probes).find(|j| table[*j].is_none()) {
                return j;
            }
            perturb >>= 5;
            i = i
                .wrapping_mul(5)
                .wrapping_add(1)
                .wrapping_add(perturb as usize)
                & mask;
        }
    }

    /// `set_table_resize(so, minused)`
    fn resize(&mut self, minused: usize) {
        let mut size = 8;
        while size <= minused {
            size <<= 1;
        }
        let mut table = vec![None; size];
        for (i, h) in self.table.iter().flatten() {
            let slot = TupleSet::free_slot(&table, *h);
            table[slot] = Some((*i, *h));
        }
        self.table = table;
    }

    /// `s.add(o)`
    pub fn add(&mut self, o: Obj) {
        let key = TupleSet::key(&o);
        let hash = tuple_hash(&key);
        let n = self.items.len();
        if self.index.contains_key(&key) {
            return;
        }
        self.index.insert(key, n);
        self.items.push(o);
        let Some(hash) = hash.filter(|_| self.ordered) else {
            self.ordered = false;
            return;
        };
        let slot = TupleSet::free_slot(&self.table, hash);
        self.table[slot] = Some((n, hash));
        let used = self.items.len();
        if used * 5 >= (self.table.len() - 1) * 3 {
            self.resize(if used > 50000 { used * 2 } else { used * 4 });
        }
    }

    /// `set(s)` for a set `s`: `set_merge` into an empty set.
    pub fn copied(&self) -> TupleSet {
        let mut new = self.clone();
        if !self.ordered || self.is_empty() {
            new.table = vec![None; 8];
            return new;
        }
        let used = self.len();
        let mut size = 8;
        if used * 5 >= 7 * 3 {
            while size <= used * 2 {
                size <<= 1;
            }
        }
        if size != self.table.len() {
            let mut table = vec![None; size];
            for (i, h) in self.table.iter().flatten() {
                let slot = TupleSet::free_slot(&table, *h);
                table[slot] = Some((*i, *h));
            }
            new.table = table;
        }
        new
    }

    /// The items: in CPython's order if `ordered`, else in insertion order.
    pub fn iter(&self) -> Box<dyn Iterator<Item = &Obj> + '_> {
        if self.ordered {
            Box::new(self.table.iter().flatten().map(|(i, _)| &self.items[*i]))
        } else {
            Box::new(self.items.iter())
        }
    }

    /// The `set` object.
    pub fn obj(&self) -> Obj {
        Obj::Set(Rc::new(self.iter().cloned().collect()))
    }
}

impl FromIterator<Obj> for TupleSet {
    fn from_iter<T: IntoIterator<Item = Obj>>(v: T) -> TupleSet {
        let mut s = TupleSet::default();
        for o in v {
            s.add(o);
        }
        s
    }
}
