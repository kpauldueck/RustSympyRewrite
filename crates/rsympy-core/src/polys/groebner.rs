//! `GroebnerBasis` and `groebner` of `sympy.polys.polytools`.

use rsympy_num::InOrder;
use std::sync::Arc;

use rsympy_poly::fglmtools::matrix_fglm;
use rsympy_poly::{Order, PolyElem, PolyRing, groebnertools};

use super::domains::wrap_all;
use super::options::Options;
use super::poly::Poly;
use super::polytools::parallel_poly_from_expr;
use crate::error::{ErrorKind, catch_any, raise};
use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;
use crate::parsing::Obj;
use std::hash::{Hash, Hasher};

/// A reduced Groebner basis.
#[derive(Clone, Debug)]
pub struct GroebnerBasis {
    pub basis: Vec<Poly>,
    pub opt: Options,
}

impl PartialEq for GroebnerBasis {
    /// `__eq__` looks at the basis alone.
    fn eq(&self, other: &GroebnerBasis) -> bool {
        self.basis == other.basis
    }
}

impl Eq for GroebnerBasis {}

impl Hash for GroebnerBasis {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.basis.hash(state);
    }
}

/// `[Poly._from_dict(g, opt) for g in basis]`.
fn to_polys(basis: &[PolyElem], opt: &Options) -> Vec<Poly> {
    let one = |g: &PolyElem| Poly::from_terms(g.d.clone(), &g.ring.domain, &opt.gens);
    basis.iter().map(one).collect()
}

/// The polynomials as elements of a ring over `opt.domain`.
fn to_ring(polys: &[Poly], ring: &Arc<PolyRing>) -> Vec<PolyElem> {
    let one = |p: &Poly| ring.from_dict(&p.rep.to_dict(false), p.dom());
    polys.iter().map(one).collect()
}

fn ring_of(opt: &Options) -> Arc<PolyRing> {
    PolyRing::new(wrap_all(&opt.gens), opt.dom().clone(), opt.order())
}

/// `groebner(F, *gens, **args)`.
pub fn groebner(f: &[Expr], opt: &Options) -> GroebnerBasis {
    let (mut polys, opt) = match parallel_poly_from_expr(f, opt) {
        Ok(r) => r,
        Err(e) => e.computation_failed("groebner"),
    };
    let ring = ring_of(&opt);
    polys.retain(|p| !p.rep.is_zero());
    let g = groebnertools::groebner(&to_ring(&polys, &ring), &ring, opt.method.as_deref());
    GroebnerBasis {
        basis: to_polys(&g, &opt),
        opt,
    }
}

impl GroebnerBasis {
    /// The object as a `Basic` node.
    pub fn expr(&self) -> Expr {
        let tuple = |v| Expr::make(C::Tuple, Data::None, v);
        let args = vec![tuple(self.exprs()), tuple(self.opt.gens.clone())];
        Expr::make(
            C::GroebnerBasis,
            Data::Groebner(Arc::new(self.clone())),
            args,
        )
    }

    /// `GroebnerBasis(F, gens)`, as the args of a node give it.
    pub fn from_args(args: &[Expr]) -> GroebnerBasis {
        match args {
            [f, gens] => groebner(f.args(), &Options::with_gens(gens.args())),
            _ => raise(ErrorKind::TypeError, "GroebnerBasis takes 2 arguments"),
        }
    }

    /// Whether [`GroebnerBasis::from_args`] of its args makes it again: the
    /// options are no args.
    pub fn rebuilds(&self) -> bool {
        let keys = |g: &GroebnerBasis| {
            let mut keys: Vec<String> = g.opt.items().iter().map(|(k, _)| k.to_string()).collect();
            keys.in_order();
            keys
        };
        if self.opt.order() != rsympy_poly::Order::Lex
            || keys(self) != ["domain", "gens", "polys"]
            || self.opt.polys()
        {
            return false;
        }
        let again = groebner(&self.exprs(), &Options::with_gens(&self.opt.gens));
        again.basis == self.basis && again.opt.domain == self.opt.domain
    }

    /// The basis a node is.
    pub fn of(e: &Expr) -> Option<&GroebnerBasis> {
        match e.data() {
            Data::Groebner(g) => Some(g),
            _ => None,
        }
    }

    pub fn exprs(&self) -> Vec<Expr> {
        self.basis.iter().map(Poly::as_expr).collect()
    }

    /// `list(self)`: the polynomials, or their expressions without the
    /// option `polys`.
    pub fn items(&self) -> Vec<Expr> {
        if self.opt.polys() {
            self.basis.iter().map(Poly::expr).collect()
        } else {
            self.exprs()
        }
    }

    /// `is_zero_dimensional`: for each generator there is a leading monomial
    /// that is a power of it.
    pub fn is_zero_dimensional(&self) -> bool {
        let order = self.opt.order();
        let mut bounded = vec![false; self.opt.gens.len()];
        for p in &self.basis {
            let lm = p.monoms(Some(&order)).swap_remove(0);
            let mut used = lm.iter().enumerate().filter(|(_, e)| **e != 0);
            if let (Some((i, _)), None) = (used.next(), used.next()) {
                bounded[i] = true;
            }
        }
        bounded.iter().all(|b| *b)
    }

    /// `fglm(order)`: the basis for another order.
    pub fn fglm(&self, order: &Order) -> GroebnerBasis {
        if self.opt.order() == *order {
            return self.clone();
        }
        if !self.is_zero_dimensional() {
            raise(
                ErrorKind::NotImplementedError,
                "Cannot convert Groebner bases of ideals with positive dimension",
            );
        }
        let domain = self.opt.dom().clone();
        let mut opt = Options {
            domain: Some(domain.get_field()),
            ..self.opt.clone()
        };
        let ring = ring_of(&opt);
        opt.order = Some(order.clone());
        let g = matrix_fglm(&to_ring(&self.basis, &ring), &ring, order);
        let mut basis = to_polys(&g, &opt);
        if !domain.is_field() {
            basis = basis.iter().map(|g| g.clear_denoms(true).1).collect();
            opt.domain = Some(domain);
        }
        GroebnerBasis { basis, opt }
    }

    /// `reduce(expr, auto)`: the quotients and the remainder.
    pub fn reduce(&self, e: &Expr, auto: bool) -> (Vec<Poly>, Poly) {
        let domain = self.opt.dom();
        let poly = match Poly::of(e) {
            Some(p) if p.gens != self.opt.gens => raise(
                ErrorKind::ValueError,
                "Polynomial generators don't match Groebner basis generators",
            ),
            Some(p) => p.set_domain(domain),
            None => Poly::from_expr(e, &self.opt),
        };
        let up = auto && !domain.is_field();
        let mut opt = self.opt.clone();
        if up {
            opt.domain = Some(domain.get_field());
        }
        let ring = ring_of(&opt);
        let f = to_ring(std::slice::from_ref(&poly), &ring).remove(0);
        let (q, r) = f.div_list(&to_ring(&self.basis, &ring));
        let (q, r) = (to_polys(&q, &opt), to_polys(&[r], &opt).remove(0));
        if up
            && let Ok(v) = catch_any(&[ErrorKind::CoercionFailed], || {
                (q.iter().map(Poly::to_ring).collect(), r.to_ring())
            })
        {
            return v;
        }
        (q, r)
    }

    /// `contains(poly)`: whether it is in the ideal.
    pub fn contains(&self, e: &Expr) -> bool {
        self.reduce(e, true).1.rep.is_zero()
    }

    /// `result`, with expressions for polynomials without `opt.polys`.
    pub(crate) fn out(&self, p: &Poly) -> Obj {
        Obj::Expr(if self.opt.polys() {
            p.expr()
        } else {
            p.as_expr()
        })
    }
}
