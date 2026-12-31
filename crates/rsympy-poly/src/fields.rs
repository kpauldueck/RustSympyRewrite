//! `sympy.polys.fields`: fractions of sparse polynomials.

use std::sync::Arc;

use crate::domain::Dom;
use crate::el::El;
use crate::error::{Kind, catch, raise, zero_division};
use crate::rings::{PolyElem, PolyRing, Value};

/// `FracElement`. Its field is known by the ring of its parts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FracElem {
    pub ring: Arc<PolyRing>,
    pub numer: PolyElem,
    pub denom: PolyElem,
}

impl FracElem {
    /// `raw_new(numer, denom)`.
    pub fn new_raw(ring: &Arc<PolyRing>, numer: PolyElem, denom: PolyElem) -> FracElem {
        if denom.is_zero() {
            raise(Kind::ZeroDivisionError, "zero denominator");
        }
        FracElem {
            ring: ring.clone(),
            numer,
            denom,
        }
    }

    /// `new(numer, denom)`: in lowest terms.
    pub fn new(numer: &PolyElem, denom: &PolyElem) -> FracElem {
        let (p, q) = numer.cancel(denom);
        FracElem::new_raw(&numer.ring, p, q)
    }

    /// `f.denom == 1`, which compares the coefficient with an `int`: the one
    /// of a Gaussian domain, of a number field or of an extension is not 1.
    pub fn denom_is_one(&self) -> bool {
        fn has_int_one(k: &Dom) -> bool {
            match k {
                Dom::ZZI | Dom::QQI | Dom::Alg(_) | Dom::Ext(_) => false,
                Dom::Poly(r) | Dom::Frac(r) => has_int_one(&r.domain),
                _ => true,
            }
        }
        self.denom.is_one() && has_int_one(&self.ring.domain)
    }

    pub fn is_zero(&self) -> bool {
        self.numer.is_zero()
    }

    pub fn add(&self, g: &FracElem) -> FracElem {
        if g.is_zero() {
            return self.clone();
        }
        if self.is_zero() {
            return g.clone();
        }
        if self.denom == g.denom {
            return FracElem::new(&self.numer.add(&g.numer), &self.denom);
        }
        let n = self.numer.mul(&g.denom).add(&self.denom.mul(&g.numer));
        FracElem::new(&n, &self.denom.mul(&g.denom))
    }

    pub fn sub(&self, g: &FracElem) -> FracElem {
        if g.is_zero() {
            return self.clone();
        }
        if self.is_zero() {
            return g.neg();
        }
        if self.denom == g.denom {
            return FracElem::new(&self.numer.sub(&g.numer), &self.denom);
        }
        let n = self.numer.mul(&g.denom).sub(&self.denom.mul(&g.numer));
        FracElem::new(&n, &self.denom.mul(&g.denom))
    }

    pub fn neg(&self) -> FracElem {
        FracElem::new_raw(&self.ring, self.numer.neg(), self.denom.clone())
    }

    pub fn mul(&self, g: &FracElem) -> FracElem {
        if self.is_zero() || g.is_zero() {
            return FracElem::new_raw(&self.ring, self.ring.zero(), self.ring.one());
        }
        FracElem::new(&self.numer.mul(&g.numer), &self.denom.mul(&g.denom))
    }

    pub fn div(&self, g: &FracElem) -> FracElem {
        if g.is_zero() {
            zero_division();
        }
        FracElem::new(&self.numer.mul(&g.denom), &self.denom.mul(&g.numer))
    }

    pub fn pow(&self, n: i64) -> FracElem {
        if n >= 0 {
            FracElem::new_raw(&self.ring, self.numer.pow(n), self.denom.pow(n))
        } else if self.is_zero() {
            zero_division()
        } else {
            FracElem::new_raw(&self.ring, self.denom.pow(-n), self.numer.pow(-n))
        }
    }

    /// `set_field(new_field)`.
    pub fn set_field(&self, ring: &Arc<PolyRing>) -> FracElem {
        if self.ring == *ring {
            return self.clone();
        }
        FracElem::new(&self.numer.set_ring(ring), &self.denom.set_ring(ring))
    }

    /// `x.to_poly()` of a generator x: its denominator must equal the int
    /// 1, which the 1 of some domains does not.
    fn check_generator(&self) {
        let k = &self.ring.domain;
        if k.is_gaussian() || k.is_alg() {
            raise(Kind::ValueError, "f.denom should be 1");
        }
    }

    /// `diff(x)` for the generator i.
    pub fn diff(&self, i: usize) -> FracElem {
        self.check_generator();
        let (n, d) = (&self.numer, &self.denom);
        let top = n.diff(i).mul(d).sub(&n.mul(&d.diff(i)));
        FracElem::new(&top, &d.pow(2))
    }

    /// `evaluate(x, a)` for the generator i of two or more.
    pub fn evaluate(&self, i: usize, a: &El) -> FracElem {
        self.check_generator();
        match (self.numer.evaluate(i, a), self.denom.evaluate(i, a)) {
            (Value::Poly(n), Value::Poly(d)) => {
                if d.is_zero() {
                    // f.cancel(0) and the like end so
                    raise(Kind::ZeroDivisionError, "zero denominator");
                }
                FracElem::new(&n, &d)
            }
            _ => raise(Kind::AttributeError, "no attribute 'ring'"),
        }
    }

    /// `subs(x, a)` for the generator i.
    pub fn subs(&self, i: usize, a: &El) -> FracElem {
        self.check_generator();
        FracElem::new(&self.numer.subs(i, a), &self.denom.subs(i, a))
    }
}

/// `field.ground_new(element)` for an element of `k0`.
pub fn ground_new(r: &Arc<PolyRing>, a: &El, k0: &Dom) -> El {
    let k = &r.domain;
    let direct = catch(&[Kind::CoercionFailed], || k.convert_from(a, k0));
    let frac = match direct {
        Ok(c) => FracElem::new(&r.ground_new(c), &r.one()),
        Err(e) => {
            if k.is_field() || !k.has_assoc_field() {
                raise(e.kind, e.message);
            }
            let field = k.get_field();
            let c = field.convert_from(a, k0);
            FracElem::new_raw(
                r,
                r.ground_new(field.numer(&c)),
                r.ground_new(field.denom(&c)),
            )
        }
    };
    El::Frac(Box::new(frac))
}

/// `field.field_new(p)` for a polynomial.
pub fn from_poly(r: &Arc<PolyRing>, p: &PolyElem) -> FracElem {
    let (denom, numer) = p.clear_denoms();
    let k = &p.ring.domain;
    let k1 = if k.is_field() && k.has_assoc_ring() {
        k.get_ring()
    } else {
        k.clone()
    };
    let ground = match &r.domain {
        Dom::Poly(g) | Dom::Frac(g) => *g == numer.ring,
        _ => false,
    };
    let numer = if ground {
        let c = El::Poly(Box::new(numer.clone()));
        r.ground_new(r.domain.convert_from(&c, &Dom::Poly(numer.ring.clone())))
    } else {
        numer.set_ring(r)
    };
    let denom = r.ground_new(r.domain.convert_from(&denom, &k1));
    FracElem::new_raw(r, numer, denom)
}
