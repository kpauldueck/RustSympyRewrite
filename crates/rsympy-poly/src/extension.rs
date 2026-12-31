//! `sympy.polys.agca.extensions.MonogenicFiniteExtension`: univariate
//! polynomials modulo a monic one, as a domain ([`Dom::Ext`]).
//!
//! Its elements hold the polynomial `rep` ([`El::Ext`]) of the
//! `GlobalPolynomialRing` over the ground domain (`K.ring` in SymPy).

use std::cmp::Ordering;
use std::fmt;
use std::sync::Arc;

use crate::densearith::{dup_add, dup_div, dup_mul, dup_neg, dup_rem, dup_sub};
use crate::densebasic::{dup_convert, dup_strip};
use crate::densetools::dup_monic;
use crate::domain::{Dom, ExOps};
use crate::el::{Dup, El, Obj};
use crate::error::{Kind, catch, raise, zero_division};
use crate::euclidtools::dup_invert;

/// `FiniteExtension(mod)`.
pub struct ExtField {
    pub ops: &'static dyn ExOps,
    /// `mod.to_list()`: the monic modulus over `domain`.
    pub modulus: Dup,
    pub domain: Dom,
    /// The generator of the modulus.
    pub symbol: Obj,
}

impl fmt::Debug for ExtField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}[{}]/({:?})", self.domain, self.symbol, self.modulus)
    }
}

impl PartialEq for ExtField {
    fn eq(&self, other: &ExtField) -> bool {
        self.symbol == other.symbol && self.domain == other.domain && self.modulus == other.modulus
    }
}

impl Eq for ExtField {}

/// `Poly.set_domain` and `Poly(..., domain=K)` refuse this.
fn check_symbol(symbol: &Obj, domain: &Dom) {
    if domain.symbols().contains(symbol) {
        raise(
            Kind::GeneratorsError,
            "ground domain and generators interfere together",
        );
    }
}

/// `R.exquo(a, b)` for `R = K[x]` (`Ring.exquo`).
fn ring_exquo(a: &[El], b: &[El], k: &Dom) -> Dup {
    if !dup_rem(a, b, k).is_empty() {
        raise(
            Kind::ExactQuotientFailed,
            format!("{b:?} does not divide {a:?}"),
        );
    }
    dup_div(a, b, k).0
}

impl ExtField {
    /// `FiniteExtension(Poly(modulus, symbol, domain=domain))`.
    pub fn build(ops: &'static dyn ExOps, modulus: &[El], domain: &Dom, symbol: &Obj) -> Dom {
        let modulus = dup_monic(modulus, domain);
        if modulus.is_empty() {
            zero_division();
        }
        Dom::Ext(Arc::new(ExtField {
            ops,
            modulus,
            domain: domain.clone(),
            symbol: symbol.clone(),
        }))
    }

    /// `K.is_Field`.
    pub fn is_field(&self) -> bool {
        self.domain.is_field()
    }

    /// `ExtElem(rep % K.mod, K)`.
    pub fn reduce(&self, rep: &[El]) -> El {
        El::Ext(dup_rem(rep, &self.modulus, &self.domain))
    }

    /// `K.set_domain(domain)`.
    pub fn set_domain(&self, domain: &Dom) -> Dom {
        check_symbol(&self.symbol, domain);
        let modulus = dup_convert(&self.modulus, &self.domain, domain);
        ExtField::build(self.ops, &modulus, domain, &self.symbol)
    }

    /// `K.drop(*symbols)`.
    pub fn drop_symbols(&self, symbols: &[Obj]) -> Dom {
        if symbols.contains(&self.symbol) {
            raise(
                Kind::GeneratorsError,
                "Can not drop generator from FiniteExtension",
            );
        }
        self.set_domain(&self.domain.drop(symbols))
    }

    /// `K0.unify(K1)` with `self` as the extension `K0`.
    pub fn unify(self: &Arc<ExtField>, own: &Dom, other: &Dom) -> Dom {
        if let Dom::Ext(e) = other {
            // the extension with the greater modulus gets the other one as its
            // ground domain
            return if self.ops.modulus_cmp(e, self) == Ordering::Greater {
                e.set_domain(own)
            } else {
                self.set_domain(other)
            };
        }
        let other = other.drop(std::slice::from_ref(&self.symbol));
        self.set_domain(&self.domain.unify(&other))
    }

    pub fn add(&self, a: &[El], b: &[El]) -> El {
        El::Ext(dup_add(a, b, &self.domain))
    }

    pub fn sub(&self, a: &[El], b: &[El]) -> El {
        El::Ext(dup_sub(a, b, &self.domain))
    }

    pub fn neg(&self, a: &[El]) -> El {
        El::Ext(dup_neg(a, &self.domain))
    }

    pub fn mul(&self, a: &[El], b: &[El]) -> El {
        self.reduce(&dup_mul(a, b, &self.domain))
    }

    /// `f._divcheck()`.
    pub fn divcheck(&self, a: &[El]) {
        if a.is_empty() {
            raise(Kind::NotInvertible, "Zero divisor");
        }
        if !self.is_field() && !(a.len() == 1 && self.domain.is_unit(&a[0])) {
            raise(
                Kind::NotImplementedError,
                format!(
                    "Can not invert {a:?} in {self:?}. Only division by invertible \
                     constants is implemented."
                ),
            );
        }
    }

    /// `f.inverse()`.
    pub fn inverse(&self, a: &[El]) -> Dup {
        self.divcheck(a);
        if self.is_field() {
            dup_invert(a, &self.modulus, &self.domain)
        } else {
            ring_exquo(&[self.domain.one()], a, &self.domain)
        }
    }

    /// `a / b` (and `a // b`).
    pub fn truediv(&self, a: &[El], b: &[El]) -> El {
        match catch(&[Kind::NotInvertible], || self.inverse(b)) {
            Ok(inv) => self.mul(a, &inv),
            Err(_) => raise(Kind::ZeroDivisionError, format!("{a:?} / {b:?}")),
        }
    }

    /// `a % b`, which is zero where it is defined.
    pub fn rem(&self, a: &[El], b: &[El]) -> El {
        match catch(&[Kind::NotInvertible], || self.divcheck(b)) {
            Ok(()) => El::Ext(vec![]),
            Err(_) => raise(Kind::ZeroDivisionError, format!("{a:?} % {b:?}")),
        }
    }

    /// `K.exquo(a, b)`.
    pub fn exquo(&self, a: &[El], b: &[El]) -> El {
        self.reduce(&ring_exquo(a, b, &self.domain))
    }

    /// `a**n`.
    pub fn pow(&self, a: &[El], n: i64) -> El {
        let mut b = if n < 0 {
            match catch(&[Kind::NotImplementedError], || self.inverse(a)) {
                Ok(b) => b,
                Err(_) => raise(Kind::ValueError, "negative powers are not defined"),
            }
        } else {
            a.to_vec()
        };
        let times =
            |a: &Dup, b: &Dup| dup_rem(&dup_mul(a, b, &self.domain), &self.modulus, &self.domain);
        let mut n = n.unsigned_abs();
        let El::Ext(mut r) = self.reduce(&[self.domain.one()]) else {
            unreachable!("an element")
        };
        while n > 0 {
            if n % 2 == 1 {
                r = times(&r, &b);
            }
            b = times(&b, &b);
            n /= 2;
        }
        El::Ext(r)
    }

    /// `K.is_unit(a)`; `None` where SymPy gives `None`.
    pub fn is_unit(&self, a: &[El]) -> Option<bool> {
        if self.is_field() {
            return Some(!a.is_empty());
        }
        match a {
            [] => raise(
                Kind::ValueError,
                "not enough values to unpack (expected 1, got 0)",
            ),
            [c] => Some(self.domain.is_unit(c)),
            _ => None,
        }
    }

    /// `K.convert_from(a, k0)`: into `K.ring`, and reduced there.
    pub fn convert_from(&self, a: &El, k0: &Dom) -> El {
        match self.ring_from(a, k0) {
            Some(rep) => self.reduce(&rep),
            None => raise(
                Kind::CoercionFailed,
                format!("Cannot convert {a:?} from {k0:?} to {self:?}"),
            ),
        }
    }

    /// The `from_<K0>` methods of `GlobalPolynomialRing`.
    fn ring_from(&self, a: &El, k0: &Dom) -> Option<Dup> {
        let k = &self.domain;
        let ground = |c: El| Some(dup_strip(vec![c]));
        match (k0, a) {
            (Dom::ZZ | Dom::QQ | Dom::RR(_), _) => ground(k.convert_from(a, k0)),
            (Dom::Alg(_), _) => (k == k0).then(|| vec![a.clone()]).map(dup_strip),
            (Dom::FF(_) | Dom::CC(_), _) => None,
            (Dom::ZZI | Dom::QQI, _) => raise(
                Kind::AttributeError,
                format!("a polynomial ring has no conversion from {k0:?}"),
            ),
            (Dom::Poly(r), El::Poly(p)) => {
                let terms = p.d.iter().map(|(m, c)| (m.clone(), c.clone()));
                Some(self.reorder(terms.collect(), &r.symbols, &r.domain))
            }
            // a.denom() calls a PolyElement without a value
            (Dom::Frac(_), _) => raise(
                Kind::ValueError,
                "expected at least 1 and at most 1 values, got 0",
            ),
            (Dom::Ext(e), El::Ext(v)) => {
                let n = v.len();
                let terms = v.iter().enumerate();
                let terms = terms.map(|(i, c)| (vec![(n - 1 - i) as i64], c.clone()));
                let terms = terms.filter(|(_, c)| c.truthy()).collect();
                Some(self.reorder(terms, std::slice::from_ref(&e.symbol), &e.domain))
            }
            (Dom::EX(_) | Dom::EXRAW(_), El::Ex(e)) => {
                match self.ops.from_sympy(&Dom::Ext(Arc::new(self.copy())), e) {
                    El::Ext(v) => Some(v),
                    _ => unreachable!("an element of the extension"),
                }
            }
            _ => panic!("{a:?} is not in {k0:?}"),
        }
    }

    fn copy(&self) -> ExtField {
        ExtField {
            ops: self.ops,
            modulus: self.modulus.clone(),
            domain: self.domain.clone(),
            symbol: self.symbol.clone(),
        }
    }

    /// The polynomial with these terms in `gens`, in the one generator here
    /// (`_dict_reorder`).
    fn reorder(&self, terms: Vec<(Vec<i64>, El)>, gens: &[Obj], dom: &Dom) -> Dup {
        let j = gens.iter().position(|g| *g == self.symbol);
        for (m, _) in &terms {
            if m.iter().enumerate().any(|(i, e)| Some(i) != j && *e != 0) {
                raise(Kind::GeneratorsError, "unable to drop generators");
            }
        }
        let degree = |m: &[i64]| j.map_or(0, |j| m[j]);
        let top = terms.iter().map(|(m, _)| degree(m)).max();
        let size = top.map_or(0, |t| (t as usize).saturating_add(1));
        crate::densebasic::room(size);
        let mut out = vec![self.domain.zero(); size];
        let n = out.len();
        for (m, c) in &terms {
            let c = if *dom == self.domain {
                c.clone()
            } else {
                self.domain.convert_from(c, dom)
            };
            out[n - 1 - degree(m) as usize] = c;
        }
        dup_strip(out)
    }

    /// `K1.from_MonogenicFiniteExtension(a, K0)` for another domain `k1`:
    /// `K1.from_GlobalPolynomialRing(a.rep, K0.ring)`.
    pub fn convert_to(&self, a: &[El], k1: &Dom) -> Option<El> {
        if let Dom::Poly(r) = k1 {
            if r.symbols[..] == [self.symbol.clone()] {
                let n = a.len();
                let mut p = r.zero();
                for (i, c) in a.iter().enumerate().rev() {
                    let c = r.domain.convert_from(c, &self.domain);
                    if c.truthy() {
                        p.d.insert(vec![(n - 1 - i) as i64], c);
                    }
                }
                return Some(El::Poly(Box::new(p)));
            }
            if a.len() <= 1 && self.domain == *k1 {
                return match a.first() {
                    Some(c) => Some(k1.convert_from(c, &self.domain)),
                    None => raise(Kind::IndexError, "list index out of range"),
                };
            }
            return None;
        }
        let zero = self.domain.zero();
        (a.len() <= 1).then(|| k1.convert_from(a.first().unwrap_or(&zero), &self.domain))
    }
}
