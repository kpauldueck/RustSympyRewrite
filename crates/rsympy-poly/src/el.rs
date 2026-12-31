//! Elements of domains, and the dense polynomials made of them.
//!
//! SymPy's elements are Python objects of many types that share operators.
//! Here they are one enum, [`El`]; the operators are methods of the domain
//! ([`crate::Dom`]), which an element does not know by itself.
//!
//! A dense polynomial is what it is in SymPy: a list of coefficients, or a
//! list of such lists. [`El::List`] is the nested list, so the functions of
//! `densebasic`, `densearith`, ... work on `[El]` at every level.

use std::any::Any;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use rsympy_mpf::{Mpc, Mpf, mpf_eq};
use rsympy_num::{Int, Rational};

use crate::error::{Kind, raise};
use crate::fields::FracElem;
use crate::rings::PolyElem;

/// A dense polynomial: coefficients from the leading one down.
pub type Dup = Vec<El>;
/// A dense polynomial in several variables: the same at the lowest level,
/// lists of lists above it.
pub type Dmp = Vec<El>;

/// An object of the expression core (a SymPy `Expr`), as this crate sees
/// it: a generator's symbol or an element of the domain EX.
pub trait Outer: Send + Sync + fmt::Debug + fmt::Display {
    fn as_any(&self) -> &dyn Any;
    /// `self == other`.
    fn same(&self, other: &dyn Outer) -> bool;
    fn hash_value(&self) -> u64;
    /// `not self.is_zero`, the truth of an element of EX.
    fn is_nonzero(&self) -> bool;
    /// What computes with the expressions of its crate.
    fn ops(&self) -> Option<&'static dyn crate::domain::ExOps> {
        None
    }
}

/// A shared [`Outer`] object.
#[derive(Clone)]
pub struct Obj(pub Arc<dyn Outer>);

impl Obj {
    pub fn new(o: impl Outer + 'static) -> Obj {
        Obj(Arc::new(o))
    }
}

impl PartialEq for Obj {
    fn eq(&self, other: &Obj) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.0.same(&*other.0)
    }
}
impl Eq for Obj {}
impl Hash for Obj {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.hash_value());
    }
}
impl fmt::Debug for Obj {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}
impl fmt::Display for Obj {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// A plain name as a generator, for use without the expression core.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Name(pub String);

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Outer for Name {
    fn as_any(&self) -> &dyn Any {
        self
    }
    fn same(&self, other: &dyn Outer) -> bool {
        other.as_any().downcast_ref() == Some(self)
    }
    fn hash_value(&self) -> u64 {
        self.0.bytes().fold(7, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95)
        })
    }
    fn is_nonzero(&self) -> bool {
        true
    }
}

/// An element of a domain, or a list of them (one level of a [`Dmp`]).
#[derive(Clone)]
pub enum El {
    /// ZZ: a Python `int`.
    Int(Int),
    /// QQ: a `PythonMPQ`.
    Rat(Rational),
    /// GF(p): `ModularInteger.val`, from 0 to p - 1.
    Ff(Int),
    /// ZZ_I: `GaussianInteger(x, y)`.
    GaussZ(Box<(Int, Int)>),
    /// QQ_I: `GaussianRational(x, y)`.
    GaussQ(Box<(Rational, Rational)>),
    /// RR: `_mpf_`.
    Real(Box<Mpf>),
    /// CC: `_mpc_`.
    Cplx(Box<Mpc>),
    /// An algebraic field: `ANP.to_list()`, a dense polynomial over QQ.
    Alg(Dup),
    /// A finite extension: `ExtensionElement.rep`, a dense polynomial over
    /// its ground domain.
    Ext(Dup),
    /// A polynomial ring.
    Poly(Box<PolyElem>),
    /// A field of fractions.
    Frac(Box<FracElem>),
    /// EX or EXRAW: an expression.
    Ex(Obj),
    /// A coefficient that is itself a dense polynomial.
    List(Dmp),
}

/// Every coefficient of every polynomial is one of these: its size is worth
/// watching.
const _: () = assert!(size_of::<El>() <= 56);

/// A dense polynomial of a lower level than expected.
fn lower_level() -> ! {
    raise(Kind::TypeError, "this object is not subscriptable")
}

impl El {
    /// An element of RR.
    pub fn real(x: Mpf) -> El {
        El::Real(Box::new(x))
    }

    pub fn int(n: i64) -> El {
        El::Int(Int::from(n))
    }

    /// `bool(c)`: false for zero and for the empty list.
    pub fn truthy(&self) -> bool {
        match self {
            El::Int(n) | El::Ff(n) => !n.is_zero(),
            El::Rat(q) => !q.is_zero(),
            El::GaussZ(z) => !(z.0.is_zero() && z.1.is_zero()),
            El::GaussQ(z) => !(z.0.is_zero() && z.1.is_zero()),
            El::Real(x) => **x != rsympy_mpf::FZERO,
            El::Cplx(z) => rsympy_mpf::mpc_is_nonzero(z),
            El::Alg(v) | El::Ext(v) | El::List(v) => !v.is_empty(),
            El::Poly(p) => !p.d.is_empty(),
            El::Frac(f) => !f.numer.d.is_empty(),
            El::Ex(e) => e.0.is_nonzero(),
        }
    }

    /// The list this coefficient is, in a [`Dmp`] of level 1 or more.
    pub fn list(&self) -> &Dmp {
        match self {
            El::List(v) => v,
            _ => lower_level(),
        }
    }

    pub fn into_list(self) -> Dmp {
        match self {
            El::List(v) => v,
            _ => lower_level(),
        }
    }

    pub fn as_int(&self) -> &Int {
        match self {
            El::Int(n) => n,
            e => panic!("no element of ZZ: {e:?}"),
        }
    }

    pub fn as_poly(&self) -> &PolyElem {
        match self {
            El::Poly(p) => p,
            e => panic!("no polynomial: {e:?}"),
        }
    }
}

impl PartialEq for El {
    /// `a == b` for elements of one domain.
    fn eq(&self, other: &El) -> bool {
        match (self, other) {
            (El::Int(a), El::Int(b)) | (El::Ff(a), El::Ff(b)) => a == b,
            (El::Rat(a), El::Rat(b)) => a == b,
            (El::Rat(q), El::Int(n)) | (El::Int(n), El::Rat(q)) => q.is_integer() && q.numer() == n,
            (El::GaussZ(a), El::GaussZ(b)) => a == b,
            (El::GaussQ(a), El::GaussQ(b)) => a == b,
            (El::Real(a), El::Real(b)) => mpf_eq(a, b),
            (El::Cplx(a), El::Cplx(b)) => mpf_eq(&a.0, &b.0) && mpf_eq(&a.1, &b.1),
            (El::Alg(a), El::Alg(b)) | (El::Ext(a), El::Ext(b)) | (El::List(a), El::List(b)) => {
                a == b
            }
            (El::Poly(a), El::Poly(b)) => a == b,
            (El::Frac(a), El::Frac(b)) => a == b,
            (El::Ex(a), El::Ex(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for El {}

impl Hash for El {
    fn hash<H: Hasher>(&self, h: &mut H) {
        match self {
            El::Int(a) | El::Ff(a) => a.hash(h),
            // (as the `int` it is equal to)
            El::Rat(a) if a.is_integer() => a.numer().hash(h),
            El::Rat(a) => a.hash(h),
            El::GaussZ(a) => a.hash(h),
            El::GaussQ(a) => a.hash(h),
            El::Real(a) => a.hash(h),
            El::Cplx(a) => a.hash(h),
            El::Alg(a) | El::Ext(a) | El::List(a) => a.hash(h),
            El::Poly(a) => a.hash(h),
            El::Frac(a) => {
                a.numer.hash(h);
                a.denom.hash(h);
            }
            El::Ex(a) => a.hash(h),
        }
    }
}

impl fmt::Debug for El {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            El::Int(a) => write!(f, "{a}"),
            El::Rat(a) => write!(f, "{a}"),
            El::Ff(a) => write!(f, "{a} mod p"),
            El::GaussZ(a) => write!(f, "({} + {}*I)", a.0, a.1),
            El::GaussQ(a) => write!(f, "({} + {}*I)", a.0, a.1),
            El::Real(a) => write!(f, "{a:?}"),
            El::Cplx(a) => write!(f, "{a:?}"),
            El::Alg(a) => write!(f, "ANP({a:?})"),
            El::Ext(a) => write!(f, "ExtElem({a:?})"),
            El::List(a) => f.debug_list().entries(a).finish(),
            El::Poly(a) => write!(f, "{:?}", a.d),
            El::Frac(a) => write!(f, "{:?}/{:?}", a.numer.d, a.denom.d),
            El::Ex(a) => write!(f, "EX({a})"),
        }
    }
}
