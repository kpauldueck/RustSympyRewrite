//! `DifferentialOperators`, `DifferentialOperatorAlgebra` and
//! `DifferentialOperator`.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::parsing::Obj;
use crate::parsing::instance::Instance;
use crate::polys::DMP;
use crate::polys::polyroots::{RootsOptions, roots};

use super::py::{self, List, num, sstr, sym};
use super::ring::{Dmf, Ring};

pub(crate) const ALGEBRA: &str = "sympy.holonomic.holonomic.DifferentialOperatorAlgebra";
pub(crate) const OPERATOR: &str = "sympy.holonomic.holonomic.DifferentialOperator";

/// A `DifferentialOperatorAlgebra`.
#[derive(Clone)]
pub(crate) struct Algebra(pub Rc<Instance>);

/// A `DifferentialOperator`.
#[derive(Clone)]
pub(crate) struct Operator(pub Rc<Instance>);

pub(super) fn instance(o: &Obj, path: &str) -> Option<Rc<Instance>> {
    match o {
        Obj::Inst(i) if i.is(path) => Some(i.clone()),
        _ => None,
    }
}

pub(super) fn new_list(v: Vec<Obj>) -> List {
    Rc::new(RefCell::new(v))
}

pub(super) fn dmp_obj(p: DMP) -> Obj {
    Obj::Dmp(Rc::new(p))
}

/// The polynomial `o` is. (`composition` leaves expressions in the
/// operator it is called on.)
pub(super) fn as_dmp(o: &Obj) -> Rc<DMP> {
    match o {
        Obj::Dmp(p) => p.clone(),
        o => py::no_attribute(o, "to_list"),
    }
}

/// `a * b` where `a` may be such an expression.
pub(super) fn times(a: &Obj, b: &Obj) -> Obj {
    match (a, b) {
        (Obj::Dmp(a), Obj::Dmp(b)) => dmp_obj(a.mul(b)),
        _ => not_ported("an operator whose coefficients composition() has changed"),
    }
}

pub(super) fn plus(a: &Obj, b: &Obj) -> Obj {
    match (a, b) {
        (Obj::Dmp(a), Obj::Dmp(b)) => dmp_obj(a.add(b)),
        _ => not_ported("an operator whose coefficients composition() has changed"),
    }
}

/// `_add_lists(list1, list2)`.
pub(super) fn add_lists<T: Clone>(a: &[T], b: &[T], plus: impl Fn(&T, &T) -> T) -> Vec<T> {
    let mut sol: Vec<T> = a.iter().zip(b).map(|(x, y)| plus(x, y)).collect();
    let longer = if a.len() <= b.len() { b } else { a };
    sol.extend_from_slice(&longer[sol.len()..]);
    sol
}

/// The generator's symbol: `name` when given as a string.
pub(super) fn gen_symbol(name: &str) -> Expr {
    crate::symbol::symbol_with(name, &[(crate::facts::Fact::Commutative, false)])
}

/// `self.gen_symbol = ...` of the two kinds of algebras.
pub(super) fn set_gen_symbol(i: &Instance, generator: &Obj, default: &str) {
    let g = match generator {
        Obj::None => gen_symbol(default),
        Obj::Str(s) => gen_symbol(s),
        Obj::Expr(e) if e.is_Symbol() => e.clone(),
        // (the attribute is not set)
        _ => return,
    };
    i.set("gen_symbol", Obj::Expr(g));
}

/// `roots(e, x, filter=filter)`.
pub(super) fn roots_of(e: &Expr, x: &Expr, filter: Option<&str>) -> Vec<(Expr, i64)> {
    let o = RootsOptions {
        filter: filter.map(str::to_string),
        ..RootsOptions::default()
    };
    let r = roots(e, &[Obj::Expr(x.clone())], &o);
    r.iter().map(|(k, n)| (k.clone(), *n)).collect()
}

impl Algebra {
    pub fn new(base: &Ring, generator: &Obj) -> Algebra {
        let i = Instance::new(ALGEBRA, Obj::None, vec![("base", base.obj())]);
        let a = Algebra(i.clone());
        let d = Operator::new(new_list(vec![base.zero(), base.one()]), &a);
        i.set("derivative_operator", Obj::Inst(d.0));
        set_gen_symbol(&i, generator, "Dx");
        a
    }

    pub fn of(o: &Obj) -> Option<Algebra> {
        instance(o, ALGEBRA).map(Algebra)
    }

    pub fn base(&self) -> Ring {
        let b = self.0.get("base");
        Ring::of(&b).unwrap_or_else(|| not_ported(format!("operators over the ring {b:?}")))
    }

    pub fn derivative_operator(&self) -> Operator {
        Operator(instance(&self.0.get("derivative_operator"), OPERATOR).expect("an operator"))
    }

    pub fn eq(&self, other: &Algebra) -> bool {
        self.base().same(&other.base())
            && py::eq(&self.0.get("gen_symbol"), &other.0.get("gen_symbol"))
    }

    pub fn str(&self) -> String {
        format!(
            "Univariate Differential Operator Algebra in intermediate {} over the base ring {}",
            sstr(&self.0.get("gen_symbol")),
            self.base().str()
        )
    }
}

/// What the coefficients of an operator are made from.
#[derive(Clone)]
pub(crate) enum Coefficient {
    Poly(Rc<DMP>),
    Fraction(Dmf),
    Expr(Expr),
}

impl Operator {
    /// `DifferentialOperator(list_of_poly, parent)`: the operator keeps the
    /// list and converts its items in place.
    pub fn new(list: List, parent: &Algebra) -> Operator {
        let base = parent.base();
        let n = list.borrow().len();
        let i = Instance::new(
            OPERATOR,
            Obj::None,
            vec![
                ("parent", Obj::Inst(parent.0.clone())),
                ("x", Obj::Expr(base.gens[0].clone())),
            ],
        );
        if !base.gens[0].is_Symbol() {
            // `base.gens[0][0]`
            let e = &base.gens[0];
            if e.is_Add() || e.is_Mul() || e.is_Pow() || e.is_Function() {
                raise(
                    ErrorKind::TypeError,
                    format!("'{}' object is not subscriptable", e.class_name()),
                );
            }
            not_ported("operators over a ring whose generator is no Symbol");
        }
        for k in 0..n {
            let j = list.borrow()[k].clone();
            let e = match &j {
                Obj::Dmp(p) => base.to_sympy(p),
                j => sym(j),
            };
            list.borrow_mut()[k] = dmp_obj(base.from_sympy(&e));
        }
        i.set("listofpoly", Obj::List(list));
        i.set("order", num(n as i64 - 1));
        Operator(i)
    }

    pub fn from_vec(v: Vec<Obj>, parent: &Algebra) -> Operator {
        Operator::new(new_list(v), parent)
    }

    pub fn of(o: &Obj) -> Option<Operator> {
        instance(o, OPERATOR).map(Operator)
    }

    pub fn obj(&self) -> Obj {
        Obj::Inst(self.0.clone())
    }

    pub fn parent(&self) -> Algebra {
        Algebra::of(&self.0.get("parent")).expect("an algebra")
    }

    pub fn order(&self) -> usize {
        py::int(&self.0.get("order")) as usize
    }

    pub fn shared_list(&self) -> List {
        match self.0.get("listofpoly") {
            Obj::List(l) => l,
            _ => unreachable!("listofpoly is a list"),
        }
    }

    pub fn list(&self) -> Vec<Obj> {
        self.shared_list().borrow().clone()
    }

    pub fn polys(&self) -> Vec<Rc<DMP>> {
        self.list().iter().map(as_dmp).collect()
    }

    /// `[K.new(j.to_list()) for j in self.listofpoly]`.
    pub fn fractions(&self, base: &Ring) -> Vec<Dmf> {
        self.polys()
            .iter()
            .map(|p| base.frac(p.rep.clone()))
            .collect()
    }

    /// `base.from_sympy(sympify(o))`, but for an element of the ring.
    fn element(base: &Ring, o: &Obj) -> Obj {
        match o {
            Obj::Dmp(_) => o.clone(),
            o => dmp_obj(base.from_sympy(&sym(o))),
        }
    }

    /// `self * other`.
    pub fn mul(&self, other: &Obj) -> Operator {
        let parent = self.parent();
        let base = parent.base();
        let mut list = match Operator::of(other) {
            Some(o) => o.list(),
            None => vec![Operator::element(&base, other)],
        };
        let of_self = self.list();
        let scaled = |b: &Obj, l: &[Obj]| -> Vec<Obj> { l.iter().map(|i| times(i, b)).collect() };
        let mut sol = scaled(&of_self[0], &list);
        for b in &of_self[1..] {
            // Dx*list
            let mut sol1 = vec![base.zero()];
            sol1.extend(list.iter().cloned());
            let sol2: Vec<Obj> = (list.iter())
                .map(|i| dmp_obj(as_dmp(i).diff(1, 0)))
                .collect();
            list = add_lists(&sol1, &sol2, plus);
            sol = add_lists(&sol, &scaled(b, &list), plus);
        }
        Operator::from_vec(sol, &parent)
    }

    /// `other * self` for an `other` that is no operator.
    pub fn rmul(&self, other: &Obj) -> Operator {
        let parent = self.parent();
        let other = Operator::element(&parent.base(), other);
        let sol = self.list().iter().map(|j| times(&other, j)).collect();
        Operator::from_vec(sol, &parent)
    }

    pub fn add(&self, other: &Obj) -> Operator {
        let parent = self.parent();
        let mut l = self.list();
        let sol = match Operator::of(other) {
            Some(o) => add_lists(&l, &o.list(), plus),
            None => {
                l[0] = plus(&l[0], &Operator::element(&parent.base(), other));
                l
            }
        };
        Operator::from_vec(sol, &parent)
    }

    /// `(-1) * other`.
    fn minus(other: &Obj) -> Obj {
        match Operator::of(other) {
            Some(o) => o.neg().obj(),
            None => py::mul(&num(-1), other),
        }
    }

    pub fn sub(&self, other: &Obj) -> Operator {
        self.add(&Operator::minus(other))
    }

    pub fn rsub(&self, other: &Obj) -> Operator {
        self.neg().add(other)
    }

    pub fn neg(&self) -> Operator {
        self.rmul(&num(-1))
    }

    pub fn truediv(&self, other: &Obj) -> Operator {
        self.mul(&py::div(&Obj::Expr(s::one()), other))
    }

    pub fn pow(&self, n: &Obj) -> Operator {
        if py::eq(n, &num(1)) {
            return self.clone();
        }
        let parent = self.parent();
        let base = parent.base();
        let result = Operator::from_vec(vec![base.one()], &parent);
        if py::eq(n, &num(0)) {
            return result;
        }
        let n = py::exponent(n);
        // if self is `Dx`
        if same_list(&self.list(), &parent.derivative_operator().list()) {
            // (`[zero]*n` is empty for a negative n)
            let mut sol = vec![base.zero(); n.max(0) as usize];
            sol.push(base.one());
            return Operator::from_vec(sol, &parent);
        }
        power(self.clone(), n, result, |a, b| a.mul(&b.obj()))
    }

    pub fn str(&self) -> String {
        let parent = self.parent();
        // `%s` of the symbol
        let g = sstr(&parent.0.get("gen_symbol"));
        operator_str(&self.list(), &parent.base(), &format!("*{g}"))
    }

    pub fn eq(&self, other: &Obj) -> bool {
        let l = self.list();
        match Operator::of(other) {
            Some(o) => same_list(&l, &o.list()) && self.parent().eq(&o.parent()),
            None => equals_element(&l, other, &self.parent().base()),
        }
    }

    /// `self.is_singular(x0)`.
    pub fn is_singular(&self, x0: &Obj) -> bool {
        let base = self.parent().base();
        let last = self.list().last().map(as_dmp).expect("a coefficient");
        let Obj::Expr(x) = self.0.get("x") else {
            unreachable!("x is a symbol")
        };
        roots_of(&base.to_sympy(&last), &x, None)
            .iter()
            .any(|(r, _)| py::eq(&Obj::Expr(r.clone()), x0))
    }
}

/// The powers by squaring in `__pow__`. (No end for a negative `n`.)
pub(super) fn power<T: Clone>(mut x: T, mut n: i64, mut result: T, mul: impl Fn(&T, &T) -> T) -> T {
    if n < 0 {
        not_ported("a negative power, for which SymPy does not stop");
    }
    loop {
        if n % 2 == 1 {
            result = mul(&result, &x);
        }
        n >>= 1;
        if n == 0 {
            return result;
        }
        x = mul(&x, &x);
    }
}

/// `==` for the items of the lists.
fn same_item(a: &Obj, b: &Obj) -> bool {
    match (a, b) {
        (Obj::Dmp(a), Obj::Dmp(b)) => a.py_eq(b),
        (Obj::Dmp(_), _) | (_, Obj::Dmp(_)) => false,
        _ => py::eq(a, b),
    }
}

pub(super) fn same_list(a: &[Obj], b: &[Obj]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same_item(a, b))
}

/// `self == other` for an `other` that is no operator.
pub(super) fn equals_element(list: &[Obj], other: &Obj, base: &Ring) -> bool {
    let zero = |o: &Obj| match (o, base.zero()) {
        (Obj::Dmp(a), Obj::Dmp(b)) => Rc::ptr_eq(a, &b),
        _ => false,
    };
    same_item(&list[0], other) && list[1..].iter().all(zero)
}

/// `__str__` of the two kinds of operators, with the generator as
/// `name`.
pub(super) fn operator_str(list: &[Obj], base: &Ring, name: &str) -> String {
    let mut out = String::new();
    for (i, j) in list.iter().enumerate() {
        if same_item(j, &base.zero()) {
            continue;
        }
        let j = sstr(&Obj::Expr(base.to_sympy(&as_dmp(j))));
        if i == 0 {
            out += &format!("({j})");
            continue;
        }
        if !out.is_empty() {
            out += " + ";
        }
        out += &format!("({j}){name}");
        if i > 1 {
            out += &format!("**{i}");
        }
    }
    out
}

/// `_normalize(list_of, parent, negative)`: the operator with these
/// coefficients, without common factors and denominators.
pub(super) fn normalize(list: Vec<Coefficient>, parent: &Algebra, negative: bool) -> Operator {
    let base = parent.base();
    let coeffs: Vec<Dmf> = list
        .into_iter()
        .map(|c| match c {
            Coefficient::Poly(p) => base.frac(p.rep.clone()),
            Coefficient::Fraction(f) => f,
            Coefficient::Expr(e) => base.frac_from_sympy(&e),
        })
        .collect();
    let nums: Vec<DMP> = coeffs.iter().map(Dmf::numer).collect();
    let mut lcm = base.from_sympy(&s::one());
    for f in &coeffs {
        lcm = f.denom().lcm(&lcm);
    }
    if negative {
        lcm = lcm.neg();
    }
    let lcm = base.frac(lcm.rep);
    let coeffs: Vec<Dmf> = coeffs.iter().map(|f| f.mul(&lcm)).collect();
    let whole = |f: &Dmf| base.from_list(f.numer().exquo(&f.denom()).rep);
    let Some(last) = coeffs.last() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let mut gcd = whole(last);
    for n in &nums {
        gcd = n.gcd(&gcd);
    }
    let gcd = base.frac(gcd.rep);
    let sol = coeffs
        .iter()
        .map(|f| dmp_obj(whole(&f.div(&gcd))))
        .collect();
    Operator::from_vec(sol, parent)
}

/// `_derivate_diff_eq(listofpoly, K)`: the coefficients after
/// differentiating `sum(list[i]*y^(i))`.
pub(super) fn derivate_diff_eq(list: &[Dmf]) -> Vec<Dmf> {
    let Some(first) = list.first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let mut sol = vec![first.diff()];
    for (i, f) in list[1..].iter().enumerate() {
        sol.push(f.diff().add(&list[i]));
    }
    sol.push(list[list.len() - 1].clone());
    sol
}
