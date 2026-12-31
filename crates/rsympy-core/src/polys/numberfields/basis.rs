//! `sympy.polys.numberfields.basis`: the ring of integers of a number field
//! by Zassenhaus's "Round 2".

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::{Arc, Weak};

use rsympy_num::Int;
use rsympy_poly::Dom;
use rsympy_poly::domain::AlgField;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::polys::poly::Poly;

use super::modules::{
    Hnf, Module, PowerBasis, Submodule, endo_kernel, field, hom_kernel, quo_int, represent_inner,
};
use super::utilities::{extract_fundamental_discriminant, floor, int_of};

/// The value of an `Integer`.
pub(super) fn integer(e: &Expr) -> Int {
    (e.as_int().cloned()).unwrap_or_else(|| not_ported("a discriminant that is no integer"))
}

/// `Poly(f, modulus=p)`.
pub(super) fn over_field(f: &Poly, p: &Int) -> Poly {
    f.set_domain(&field(p))
}

/// `_apply_Dedekind_criterion(T, p)`.
fn apply_dedekind_criterion(t: &Poly, p: &Int) -> (Poly, i64) {
    let t_bar = over_field(t, p);
    let (_, factors) = t_bar.factor_list();
    let one = t_bar.one();
    let g_bar = factors.iter().fold(one, |g, (f, _)| g.mul(f));
    let h_bar = t_bar.quo(&g_bar, true);
    let (g, h) = (g_bar.set_domain(&Dom::ZZ), h_bar.set_domain(&Dom::ZZ));
    let f = quo_int(&g.mul(&h).sub(t), p);
    let z_bar = [&g_bar, &h_bar]
        .iter()
        .fold(over_field(&f, p), |z, b| z.gcd(b));
    let m = z_bar.degree(0).unwrap_or(0);
    (t_bar.quo(&z_bar, true), m)
}

/// The least power of `p`, from `p` on, that is not below `n`.
fn power_from(p: &Int, n: usize) -> Int {
    let mut q = p.clone();
    while q < n as i64 {
        q = &q * p;
    }
    q
}

/// `nilradical_mod_p(H, p, q)`.
pub fn nilradical_mod_p(h: &Module, p: &Int, q: Option<&Int>) -> Rc<Submodule> {
    let q = q.cloned().unwrap_or_else(|| power_from(p, h.n()));
    let q = small(&q);
    let f = |x: &super::modules::Element| {
        x.pow(q)
            .unwrap_or_else(|| raise(ErrorKind::TypeError, "a negative power"))
    };
    endo_kernel(h, f, Some(p))
}

pub(super) fn small(q: &Int) -> i64 {
    q.as_i64()
        .unwrap_or_else(|| not_ported("an exponent of this size"))
}

/// `_second_enlargement(H, p, q)`.
fn second_enlargement(h: &Rc<Submodule>, p: &Int, q: &Int) -> (Rc<Submodule>, Rc<Submodule>) {
    let within = |s: &Submodule, denom: Int| {
        h.parent
            .submodule_from_matrix(h.matrix.times(&s.matrix), denom)
    };
    let ip = nilradical_mod_p(&h.module(), p, Some(q));
    let b = within(&ip, h.denom.clone());
    let c = b.add(&h.mul_int(p), Hnf::PLAIN).module();
    let rows = c.n() * c.n();
    let gamma = hom_kernel(&h.module(), rows, |x| represent_inner(&c, x), Some(p));
    let g = within(&gamma, &h.denom * p);
    (g.add(h, Hnf::PLAIN), ip)
}

/// What [`round_two`] finds.
#[derive(Clone)]
pub struct RoundTwo {
    /// The ring of integers, in the power basis of `T`.
    pub order: Rc<Submodule>,
    /// The discriminant of the field.
    pub discriminant: Int,
    /// The last prime that was looked at with its nilradical (what SymPy
    /// puts into `radicals`).
    pub radical: Option<(Int, Rc<Submodule>)>,
}

thread_local! {
    /// What is known of the fields in use (`K._maximal_order`,
    /// `K._discriminant` and `K._nilradicals_mod_p`).
    static KNOWN: RefCell<Vec<(Weak<AlgField>, RoundTwo)>> = const { RefCell::new(vec![]) };
}

/// `round_two(K, radicals)`; a field keeps the answer, so that its ring of
/// integers is one object.
pub fn round_two_of(k: &Dom) -> RoundTwo {
    let Dom::Alg(f) = k else {
        not_ported("round_two of a field that is no algebraic field")
    };
    let known = KNOWN.with_borrow_mut(|known| {
        known.retain(|(field, _)| field.strong_count() > 0);
        let mut known = known.iter();
        known
            .find(|(field, _)| std::ptr::eq(field.as_ptr(), Arc::as_ptr(f)))
            .map(|(_, r)| r.clone())
    });
    known.unwrap_or_else(|| {
        let g = crate::polys::domains::generator(f);
        let g = crate::polys::algebraicnumber::number(&g).expect("K.ext");
        let r = enlarge(&g.minpoly_of_element(), Some(k));
        KNOWN.with_borrow_mut(|known| known.push((Arc::downgrade(f), r.clone())));
        r
    })
}

/// `round_two(T, radicals)`.
pub fn round_two(t: &Poly) -> RoundTwo {
    enlarge(t, None)
}

fn enlarge(t: &Poly, k: Option<&Dom>) -> RoundTwo {
    if !t.is_univariate() || !t.rep.is_irreducible() || !(t.dom().is_zz() || t.dom().is_qq()) {
        raise(
            ErrorKind::ValueError,
            "Round 2 requires an irreducible univariate polynomial over ZZ or QQ.",
        );
    }
    let whole_t = t.clone();
    let (t, _) = t.make_monic_over_integers_by_scaling_roots();
    let n = t.degree(0).unwrap_or(0);
    let d = integer(&t.discriminant().as_expr());
    let modulus = d.abs();
    let (_, mut primes) = extract_fundamental_discriminant(&d);
    // (`PowerBasis(K)` has the polynomial of the generator, which is not
    // scaled)
    let theta = PowerBasis::within(k.map_or(&t, |_| &whole_t), k);
    let whole = Module::Power(theta.clone());
    let mut h = whole.whole_submodule();
    let mut radical = None;
    while let Some((p, e)) = primes.pop() {
        // (SymPy files the nilradical under the last prime of all)
        if let Some((last, _)) = &mut radical {
            *last = p.clone();
        }
        let (u_bar, m) = apply_dedekind_criterion(&t, &p);
        if m == 0 {
            continue;
        }
        let u = theta.element_from_poly(&u_bar.set_domain(&Dom::ZZ));
        let u = u.div_rational(&rsympy_num::Rational::from_int(p.clone()));
        let more = (h.mul_element(&u, Hnf::PLAIN))
            .unwrap_or_else(|| unreachable!("both are over the power basis"));
        let by_modulus = Hnf {
            hnf: true,
            modulus: Some(&modulus),
        };
        h = h.add(&more, by_modulus);
        if e <= m {
            continue;
        }
        let q = power_from(&p, n as usize);
        let (mut h1, mut nilrad) = second_enlargement(&h, &p, &q);
        while h1.module() != h.module() {
            h = h1;
            (h1, nilrad) = second_enlargement(&h, &p, &q);
        }
        radical = Some((p, nilrad));
    }
    h.unity.set(Some(true));
    h.square.set(Some(true));
    let det = int_of(&h.matrix.det());
    let discriminant = floor(&(&d * &det.pow(2)), &h.denom.pow(2 * n as u64));
    RoundTwo {
        order: h,
        discriminant,
        radical,
    }
}
