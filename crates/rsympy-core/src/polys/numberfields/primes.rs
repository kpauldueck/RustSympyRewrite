//! `sympy.polys.numberfields.primes`: prime ideals of the ring of integers
//! of a number field.

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

use rsympy_num::{Int, Rational};
use rsympy_poly::Dom;

use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expr::Expr;
use crate::polys::matrices::DomainMatrix;
use crate::polys::poly::Poly;

use super::basis::{integer, nilradical_mod_p, over_field, round_two, small};
use super::modules::{
    Element, Hnf, Module, Submodule, columns, endo_kernel, field, find_min_poly, inner_matrix,
    over_int, power, sum, times_int,
};
use super::utilities::{CoeffSearch, floor, int_coeffs, int_of, modulo, supplement_a_subspace};

/// `_check_formal_conditions_for_maximal_order(submodule)`.
pub fn check_maximal_order(m: &Rc<Submodule>) {
    let missing = if !matches!(m.parent, Module::Power(_)) {
        "be a direct submodule of a power basis."
    } else if !m.starts_with_unity() {
        "have 1 as its first generator."
    } else if !m.is_sq_maxrank_hnf() {
        "have square matrix, of maximal rank, in Hermite Normal Form."
    } else {
        return;
    };
    raise(
        ErrorKind::StructureError,
        format!("The submodule representing the maximal order should {missing}"),
    );
}

/// A `PrimeIdeal`. (Clones are the same object.)
#[derive(Clone)]
pub struct PrimeIdeal(Rc<PrimeData>);

pub struct PrimeData {
    /// The ring of integers.
    pub order: Rc<Submodule>,
    pub p: Int,
    pub alpha: Element,
    /// The inertia degree.
    pub f: i64,
    pub test_factor: RefCell<Option<Element>>,
    /// The ramification index.
    pub e: i64,
}

impl std::ops::Deref for PrimeIdeal {
    type Target = PrimeData;

    fn deref(&self) -> &PrimeData {
        &self.0
    }
}

/// `a == b`: as submodules.
impl PartialEq for PrimeIdeal {
    fn eq(&self, other: &PrimeIdeal) -> bool {
        self.as_submodule().module() == other.as_submodule().module()
    }
}

impl fmt::Display for PrimeIdeal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.is_inert() {
            true => write!(f, "({})", self.p),
            false => write!(
                f,
                "({}, {})",
                self.p,
                self.alpha.poly(Some(&self.alpha.symbol())).as_expr()
            ),
        }
    }
}

impl PrimeIdeal {
    pub fn new(order: &Rc<Submodule>, p: &Int, alpha: &Element, f: i64, e: Option<i64>) -> Self {
        check_maximal_order(order);
        let ideal = PrimeIdeal::from_parts(order, p, alpha, f, None, e.unwrap_or(0));
        if e.is_some() {
            return ideal;
        }
        let e = ideal.valuation(&order.mul_int(p));
        let factor = ideal.test_factor.borrow().clone();
        PrimeIdeal::from_parts(order, p, alpha, f, factor, e)
    }

    pub fn from_parts(
        order: &Rc<Submodule>,
        p: &Int,
        alpha: &Element,
        f: i64,
        test_factor: Option<Element>,
        e: i64,
    ) -> Self {
        PrimeIdeal(Rc::new(PrimeData {
            order: order.clone(),
            p: p.clone(),
            alpha: alpha.clone(),
            f,
            test_factor: RefCell::new(test_factor),
            e,
        }))
    }

    /// Where the object is, which tells it from equal ones.
    pub fn place(&self) -> *const () {
        Rc::as_ptr(&self.0).cast()
    }

    pub fn is_inert(&self) -> bool {
        self.f == self.order.n as i64
    }

    /// `repr(field_gen, just_gens)`.
    pub fn repr(&self, field_gen: Option<&Expr>, just_gens: bool) -> String {
        let mut alpha = self.alpha.numerator(field_gen).as_expr().to_string();
        if self.alpha.denom > 1 {
            alpha = format!("({alpha})/{}", self.alpha.denom);
        }
        let gens = format!("({}, {alpha})", self.p);
        match just_gens {
            true => gens,
            false => format!("[ {gens} e={}, f={} ]", self.e, self.f),
        }
    }

    pub fn as_submodule(&self) -> Rc<Submodule> {
        let order = &self.order;
        let Some(part) = order.mul_element(&self.alpha, Hnf::PLAIN) else {
            raise(ErrorKind::TypeError, "unsupported operand type(s) for *");
        };
        let m = order.mul_int(&self.p).add(&part, Hnf::PLAIN);
        m.unity.set(Some(false));
        m.square.set(Some(true));
        m
    }

    /// `test_factor()`.
    pub fn test_factor(&self) -> Element {
        let mut factor = self.test_factor.borrow_mut();
        factor
            .get_or_insert_with(|| {
                compute_test_factor(&self.p, std::slice::from_ref(&self.alpha), &self.order)
            })
            .clone()
    }

    /// `valuation(I)`.
    pub fn valuation(&self, ideal: &Submodule) -> i64 {
        prime_valuation(ideal, self)
    }

    /// `self ** n` for `n > 1`.
    pub fn power(&self, n: u64) -> Rc<Submodule> {
        // (P * P is P.as_submodule() * P, and that again two submodules)
        let product = |a: &Rc<Submodule>, b: &Rc<Submodule>| {
            a.mul(b, Hnf::PLAIN)
                .unwrap_or_else(|| unreachable!("both are in one module"))
        };
        power(&self.as_submodule(), n, product)
    }
}

/// `_compute_test_factor(p, gens, ZK)`.
fn compute_test_factor(p: &Int, gens: &[Element], order: &Rc<Submodule>) -> Element {
    check_maximal_order(order);
    let module = order.module();
    let matrices: Vec<DomainMatrix> = (gens.iter())
        .map(|g| inner_matrix(&module, g, Some(p)))
        .collect();
    let b =
        DomainMatrix::zeros((0, order.n), &field(p)).vstack(&matrices.iter().collect::<Vec<_>>());
    let null = b.nullspace(false);
    if null.shape().0 == 0 {
        raise(ErrorKind::IndexError, "index out of range");
    }
    let all: Vec<usize> = (0..order.n).collect();
    let x = null.extract_slice(&[0], &all).transpose();
    (order.parent).call(
        order.matrix.times(&x.convert_to(&Dom::ZZ)),
        order.denom.clone(),
    )
}

/// `prime_valuation(I, P)`.
pub fn prime_valuation(ideal: &Submodule, prime: &PrimeIdeal) -> i64 {
    let (p, order) = (&prime.p, &prime.order);
    let (n, w, d) = (order.n, &order.matrix, &order.denom);
    let a = w.convert_to(&Dom::QQ).inv().times(&ideal.matrix);
    let mut a = over_int(&times_int(&a, d), &ideal.denom).convert_to(&Dom::ZZ);
    if !modulo(&int_of(&a.det()), p).is_zero() {
        return 0;
    }
    let beta = prime.test_factor();
    let index = floor(&d.pow(n as u64), &int_of(&w.det()));
    let need_complete_test = modulo(&index, p).is_zero();
    let mut v = 0;
    loop {
        a = w.times(&a);
        let cols: Vec<DomainMatrix> = (0..n)
            .map(|j| {
                let c = order.parent.call(columns(&a, j, j + 1), d.clone());
                let c = c.mul(&beta).unwrap_or_else(|| {
                    raise(ErrorKind::TypeError, "unsupported operand type(s) for *")
                });
                order.represent(&c)
            })
            .collect();
        a = cols[0].hstack(&cols[1..].iter().collect::<Vec<_>>());
        if !modulo(&int_of(&a.get(n - 1, n - 1)), p).is_zero() {
            return v;
        }
        let next = over_int(&a, p);
        a = match catch(|| next.convert_to(&Dom::ZZ)) {
            Ok(a) => a,
            Err(e) if need_complete_test && e.kind.is_subclass_of(ErrorKind::CoercionFailed) => {
                return v;
            }
            Err(e) => reraise(e),
        };
        v += 1;
    }
}

/// `_two_elt_rep(gens, ZK, p, f, Np)`.
pub fn two_elt_rep(
    gens: &[Element],
    order: &Rc<Submodule>,
    p: &Int,
    f: Option<i64>,
    norm: Option<&Int>,
) -> Element {
    check_maximal_order(order);
    let theta = &order.parent;
    let zero = Rational::from_int(Int::ZERO);
    if gens.iter().all(|g| g.rem_int(p).equiv_rational(&zero)) {
        return theta.zero();
    }
    let norm = match (norm, f) {
        (Some(n), _) => n.clone(),
        (None, Some(f)) => p.pow(f as u64),
        (None, None) => {
            let m = theta.submodule_from_gens(gens, Hnf::PLAIN);
            int_of(&m.matrix.det()).abs()
        }
    };
    let omega = order.pullbacks();
    let mut beta: Vec<Element> = omega[1..].iter().map(|om| om.mul_int(p)).collect();
    beta.extend(gens.iter().cloned());
    let t = &theta.power_basis().t;
    for c in CoeffSearch::new(beta.len(), 1) {
        let alpha = combination(c.into_iter().map(Int::from).zip(&beta));
        let n = floor(&integer(&alpha.norm(Some(t))), &norm);
        if !modulo(&n, p).is_zero() {
            return alpha.rem_int(p);
        }
    }
    unreachable!("the search does not end")
}

/// `sum(c * x for ...)`.
fn combination<'a>(terms: impl Iterator<Item = (Int, &'a Element)>) -> Element {
    let all = terms.fold(None, |s: Option<Element>, (c, x)| {
        let x = x.mul_int(&c);
        Some(match s {
            // (Python begins with 0 + x)
            None => (x.add_rational(&Rational::from_int(Int::ZERO)))
                .unwrap_or_else(|| unreachable!("a rational number is in every module")),
            Some(s) => sum(&s, &x),
        })
    });
    all.unwrap_or_else(|| unreachable!("there are generators"))
}

/// `_prime_decomp_easy_case(p, ZK)`.
fn easy_case(p: &Int, order: &Rc<Submodule>) -> Vec<PrimeIdeal> {
    let theta = order.parent.power_basis();
    let (_, factors) = over_field(&theta.t, p).factor_list();
    if let [(_, 1)] = &factors[..] {
        let zero = order.parent.zero();
        return vec![PrimeIdeal::new(order, p, &zero, order.n as i64, Some(1))];
    }
    let ideal = |(t, e): &(Poly, i64)| {
        let alpha = theta.element_from_poly(&t.set_domain(&Dom::ZZ));
        PrimeIdeal::new(order, p, &alpha, t.degree(0).unwrap_or(0), Some(*e))
    };
    factors.iter().map(ideal).collect()
}

/// `_prime_decomp_compute_kernel(I, p, ZK)`.
fn compute_kernel(i: &Submodule, p: &Int, order: &Rc<Submodule>) -> (Rc<Submodule>, Rc<Submodule>) {
    let w = &i.matrix;
    let (n, r) = w.shape();
    let eye = DomainMatrix::eye((n, n), &Dom::ZZ);
    let mut b = match r {
        0 => eye,
        _ => w.hstack(&[&columns(&eye, 0, 1)]),
    };
    if b.shape().1 < n {
        b = supplement_a_subspace(&b.convert_to(&field(p))).convert_to(&Dom::ZZ);
    }
    let g = order.module().submodule_from_matrix(b, Int::ONE);
    g.compute_mult_tab();
    let g = g.discard_before(r);
    let q = small(p);
    let frobenius = |x: &Element| {
        let y = (x.pow(q)).unwrap_or_else(|| raise(ErrorKind::TypeError, "a negative power"));
        sum(&y, &x.neg())
    };
    let kernel = endo_kernel(&g.module(), frobenius, Some(p));
    if !kernel.starts_with_unity() {
        raise(ErrorKind::AssertionError, "");
    }
    (kernel, g)
}

/// `_prime_decomp_maximal_ideal(I, p, ZK)`.
fn maximal_ideal(i: &Submodule, p: &Int, order: &Rc<Submodule>) -> PrimeIdeal {
    let (m, n) = i.matrix.shape();
    let f = (m - n) as i64;
    let g = order.matrix.times(&i.matrix);
    let gens: Vec<Element> = (0..g.shape().1)
        .map(|j| (order.parent).call(columns(&g, j, j + 1), order.denom.clone()))
        .collect();
    let alpha = two_elt_rep(&gens, order, p, Some(f), None);
    PrimeIdeal::new(order, p, &alpha, f, None)
}

/// `_prime_decomp_split_ideal(I, p, N, G, ZK)`.
fn split_ideal(
    i: &Submodule,
    p: &Int,
    n: &Rc<Submodule>,
    order: &Rc<Submodule>,
) -> [Rc<Submodule>; 2] {
    let alpha = n.module().generator(1).to_parent();
    let k = field(p);
    let (Some(m), powers) = find_min_poly(&alpha, &k, None) else {
        raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'factor_list'",
        );
    };
    let (_, factors) = m.factor_list();
    let m1 = &factors[0].0;
    let m2 = m.quo(m1, true);
    let (u, _, g) = m1.gcdex(&m2, true);
    if g != g.one() {
        raise(ErrorKind::AssertionError, "");
    }
    let e = int_coeffs(&u.mul(m1).set_domain(&Dom::ZZ));
    let eps1 = combination(e.into_iter().rev().zip(&powers));
    let eps2 = (eps1.neg())
        .add_rational(&Rational::from_int(Int::ONE))
        .unwrap_or_else(|| unreachable!("1 is in the module"));
    [eps1, eps2].map(|eps| {
        let e = eps.to_parent();
        let more: Vec<DomainMatrix> = (order.module().basis_elements().iter())
            .map(|om| match e.mul(om) {
                Some(x) => x.col.convert_to(&k),
                None => unreachable!("both are in one module"),
            })
            .collect();
        let d = (i.matrix.convert_to(&k)).hstack(&more.iter().collect::<Vec<_>>());
        let w = d.columnspace().convert_to(&Dom::ZZ);
        order.module().submodule_from_matrix(w, Int::ONE)
    })
}

/// `prime_decomp(p, T, ZK, dK, radical)`: the prime ideals above `p`.
pub fn prime_decomp(
    p: &Int,
    t: Option<&Poly>,
    order: Option<&Rc<Submodule>>,
    discriminant: Option<&Int>,
    radical: Option<&Rc<Submodule>>,
) -> Vec<PrimeIdeal> {
    if let Some(order) = order {
        check_maximal_order(order);
    }
    let t = match (t, order) {
        (Some(t), _) => t.clone(),
        (None, Some(order)) => order.parent.power_basis().t.clone(),
        (None, None) => raise(
            ErrorKind::ValueError,
            "At least one of T or ZK must be provided.",
        ),
    };
    let mut found = None;
    let (order, discriminant) = match (order, discriminant) {
        (Some(o), Some(d)) => (o.clone(), d.clone()),
        _ => {
            let r = round_two(&t);
            found = r.radical.filter(|(q, _)| q == p).map(|(_, m)| m);
            (r.order, r.discriminant)
        }
    };
    let index = floor(&integer(&t.discriminant().as_expr()), &discriminant);
    if !modulo(&index, p).is_zero() {
        return easy_case(p, &order);
    }
    let radical =
        (radical.cloned().or(found)).unwrap_or_else(|| nilradical_mod_p(&order.module(), p, None));
    let mut stack = vec![radical];
    let mut primes = vec![];
    while let Some(i) = stack.pop() {
        let (kernel, _) = compute_kernel(&i, p, &order);
        if kernel.n == 1 {
            primes.push(maximal_ideal(&i, p, &order));
        } else {
            stack.extend(split_ideal(&i, p, &kernel, &order));
        }
    }
    primes
}
