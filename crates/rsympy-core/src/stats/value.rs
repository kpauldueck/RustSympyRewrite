//! Python values in the formulas of SymPy's distributions.
//!
//! A distribution's `pdf(x)` gets `x` as the caller wrote it, a Python
//! `int` or `float` as well as a SymPy object: `ChiDistribution(k).pdf(3)`
//! computes `-3**2/2` as the `float` -4.5. So the formulas work on [`V`],
//! any Python object, whose operators are Python's. Rust's `i64` stands for
//! an `int` literal, and `x.pow(y)` for `x**y`.

use crate::assume::fuzzy_and;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::ClassId as C;
use crate::numbers::s as consts;
use crate::parsing::ast::Kind;
use crate::parsing::eval;
use crate::parsing::pyobj::Obj;
use crate::sets;
use crate::symbol;

/// A Python object with Python's operators.
#[derive(Clone, Debug)]
pub(crate) struct V(pub(crate) Obj);

impl V {
    /// `self**other`.
    pub(crate) fn pow(&self, other: impl Into<V>) -> V {
        binop(Kind::Pow, self, &other.into())
    }

    /// `sympify(self)`.
    pub(crate) fn expr(&self) -> Expr {
        eval::sympify_expr(&self.0)
    }

    /// `self.doit()`.
    pub(crate) fn doit(&self) -> V {
        super::deps::doit(&self.expr()).into()
    }
}

/// The value itself, for a tuple or a struct field.
pub(crate) fn v(x: impl Into<V>) -> V {
    x.into()
}

impl From<&V> for V {
    fn from(x: &V) -> V {
        x.clone()
    }
}

impl From<i64> for V {
    fn from(x: i64) -> V {
        V(Obj::Int(x.into()))
    }
}

impl From<bool> for V {
    fn from(x: bool) -> V {
        V(Obj::Bool(x))
    }
}

impl From<Expr> for V {
    fn from(x: Expr) -> V {
        V(Obj::Expr(x))
    }
}

impl From<&Expr> for V {
    fn from(x: &Expr) -> V {
        V(Obj::Expr(x.clone()))
    }
}

fn binop(op: Kind, a: &V, b: &V) -> V {
    V(eval::binop(op, &a.0, &b.0))
}

macro_rules! operator {
    ($trait:ident, $method:ident, $kind:expr) => {
        operator!(@ $trait, $method, $kind, V, V);
        operator!(@ $trait, $method, $kind, V, &V);
        operator!(@ $trait, $method, $kind, &V, V);
        operator!(@ $trait, $method, $kind, &V, &V);
        operator!(@ $trait, $method, $kind, V, i64);
        operator!(@ $trait, $method, $kind, &V, i64);
        operator!(@ $trait, $method, $kind, i64, V);
        operator!(@ $trait, $method, $kind, i64, &V);
    };
    (@ $trait:ident, $method:ident, $kind:expr, $a:ty, $b:ty) => {
        impl std::ops::$trait<$b> for $a {
            type Output = V;
            fn $method(self, other: $b) -> V {
                binop($kind, &self.into(), &other.into())
            }
        }
    };
}

operator!(Add, add, Kind::Add);
operator!(Sub, sub, Kind::Sub);
operator!(Mul, mul, Kind::Mult);
operator!(Div, div, Kind::Div);

impl std::ops::Neg for &V {
    type Output = V;
    fn neg(self) -> V {
        V(eval::unary(Kind::USub, &self.0))
    }
}

impl std::ops::Neg for V {
    type Output = V;
    fn neg(self) -> V {
        -&self
    }
}

/// `a**b`.
pub(crate) fn pow(a: impl Into<V>, b: impl Into<V>) -> V {
    a.into().pow(b)
}

/// `a//b`.
pub(crate) fn floordiv(a: impl Into<V>, b: impl Into<V>) -> V {
    binop(Kind::FloorDiv, &a.into(), &b.into())
}

/// `not a`.
pub(crate) fn not(a: impl Into<V>) -> V {
    v(!a.into().0.truthy())
}

macro_rules! comparison {
    ($($name:ident $kind:ident $sign:literal)*) => {$(
        #[doc = concat!("`a ", $sign, " b`.")]
        pub(crate) fn $name(a: impl Into<V>, b: impl Into<V>) -> V {
            V(eval::compare_op(Kind::$kind, &a.into().0, &b.into().0))
        }
    )*};
}

comparison! { lt Lt "<" le LtE "<=" gt Gt ">" ge GtE ">=" }

fn call(name: &str, args: Vec<V>) -> V {
    let args = args.into_iter().map(|a| a.0).collect();
    V(eval::call_global(name, args, vec![]))
}

fn tuple(items: Vec<V>) -> V {
    V(Obj::tuple(items.into_iter().map(|a| a.0).collect()))
}

macro_rules! function {
    ($($name:ident $py:literal ($($arg:ident),*))*) => {$(
        #[doc = concat!("`", $py, "`.")]
        pub(crate) fn $name($($arg: impl Into<V>),*) -> V {
            call($py, vec![$($arg.into()),*])
        }
    )*};
}

function! {
    exp "exp" (x)
    log "log" (x)
    sqrt "sqrt" (x)
    sin "sin" (x)
    cos "cos" (x)
    tan "tan" (x)
    asin "asin" (x)
    atan "atan" (x)
    sinh "sinh" (x)
    abs "Abs" (x)
    sign "sign" (x)
    floor "floor" (x)
    factorial "factorial" (x)
    binomial "binomial" (n, k)
    gamma "gamma" (x)
    lowergamma "lowergamma" (a, x)
    uppergamma "uppergamma" (a, x)
    beta_fn "beta" (x, y)
    besseli "besseli" (nu, z)
    besselj "besselj" (nu, z)
    besselk "besselk" (nu, z)
    erf "erf" (x)
    erfc "erfc" (x)
    erfi "erfi" (x)
    erfinv "erfinv" (x)
    expint "expint" (nu, z)
    zeta "zeta" (s)
    polylog "polylog" (s, z)
    rational "Rational" (p, q)
    interval "Interval" (a, b)
    and "And" (a, b)
    equality "Eq" (a, b)
    unequality "Ne" (a, b)
}

/// `Interval.open(a, b)`.
pub(crate) fn interval_open(a: impl Into<V>, b: impl Into<V>) -> V {
    sets::interval_with(&a.into().expr(), &b.into().expr(), true, true).into()
}

/// `hyper(ap, bq, z)`.
pub(crate) fn hyper(ap: Vec<V>, bq: Vec<V>, z: impl Into<V>) -> V {
    call("hyper", vec![tuple(ap), tuple(bq), z.into()])
}

/// `Piecewise(*pairs)`.
pub(crate) fn piecewise(pairs: Vec<(V, V)>) -> V {
    call(
        "Piecewise",
        pairs.into_iter().map(|(e, c)| tuple(vec![e, c])).collect(),
    )
}

/// `Sum(function, (k, a, b))`.
pub(crate) fn sum(
    function: impl Into<V>,
    (k, a, b): (impl Into<V>, impl Into<V>, impl Into<V>),
) -> V {
    let limit = tuple(vec![k.into(), a.into(), b.into()]);
    call("Sum", vec![function.into(), limit])
}

/// `S(x)`.
pub(crate) fn s(x: impl Into<V>) -> V {
    x.into().expr().into()
}

/// `Dummy(name)`.
pub(crate) fn dummy(name: &str) -> V {
    symbol::dummy(Some(name), &[]).into()
}

/// `Dummy(name, integer=True)`.
pub(crate) fn integer_dummy(name: &str) -> V {
    symbol::dummy(Some(name), &[(Fact::Integer, true)]).into()
}

macro_rules! constant {
    ($($name:ident $value:expr;)*) => {$(
        pub(crate) fn $name() -> V {
            $value.into()
        }
    )*};
}

constant! {
    i consts::imaginary_unit();
    pi consts::pi();
    oo consts::infinity();
    nan consts::nan();
    zero consts::zero();
    one consts::one();
    half consts::half();
    integers sets::singleton(C::Integers).expect("a singleton");
    naturals sets::singleton(C::Naturals).expect("a singleton");
    naturals0 sets::singleton(C::Naturals0).expect("a singleton");
}

/// `x.is_<fact>` of a sympified parameter: every Basic has it.
pub(crate) fn is(x: &V, fact: Fact) -> Option<bool> {
    x.expr().is(fact)
}

/// `fuzzy_bool(x)`: `None` for an undecided relational.
pub(crate) fn truth(x: V) -> Option<bool> {
    match &x.0 {
        Obj::Bool(b) => Some(*b),
        Obj::Expr(e) => sets::fuzzy_bool(e),
        _ => None,
    }
}

/// `_value_check(conditions, message)`.
pub(crate) fn value_check(conditions: &[Option<bool>], message: &str) -> bool {
    match fuzzy_and(conditions.iter().copied()) {
        Some(false) => raise(ErrorKind::ValueError, message),
        t => t == Some(true),
    }
}
