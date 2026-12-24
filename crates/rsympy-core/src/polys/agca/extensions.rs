//! `sympy.polys.agca.extensions`: what [`ExtField`] needs of expressions.

use rsympy_poly::{Dom, ExtField};

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::polys::DMP;
use crate::polys::domains::{self, OPS, unwrap, wrap};
use crate::polys::old_rings::{OldEl, OldRing};
use crate::polys::poly::Poly;

/// `FiniteExtension(modulus)`.
pub fn finite_extension(modulus: &Poly) -> Dom {
    if !modulus.is_univariate() {
        raise(ErrorKind::TypeError, "modulus must be a univariate Poly");
    }
    let gen_ = wrap(&modulus.gens[0]);
    ExtField::new(&OPS, &modulus.rep.rep, modulus.dom(), &gen_)
}

/// `K.modulus`.
pub fn modulus(k: &ExtField) -> Poly {
    let rep = DMP::new(k.modulus.clone(), &k.domain, 0);
    Poly::new(rep, vec![unwrap(&k.symbol)])
}

/// `K.ring`.
pub fn ring(k: &ExtField) -> OldRing {
    OldRing::poly_ring(&k.domain, &[unwrap(&k.symbol)], None)
}

/// `str(K)`.
pub fn name(k: &ExtField) -> String {
    format!("{}/({})", ring(k).name(), modulus(k).as_expr())
}

/// `K.to_sympy(a)`.
pub fn to_sympy(k: &ExtField, a: &[rsympy_poly::El]) -> Expr {
    let rep = DMP::new(a.to_vec(), &k.domain, 0);
    ring(k).to_sympy(&OldEl::Dmp(rep))
}

/// `K.ring.from_sympy(e)`, reduced.
pub fn from_sympy(k: &ExtField, e: &Expr) -> rsympy_poly::El {
    k.reduce(&ring(k).from_sympy(e).dmp().rep)
}

/// `str(a)`.
pub fn elem_name(k: &Dom, a: &rsympy_poly::El) -> String {
    domains::to_sympy(k, a).to_string()
}
