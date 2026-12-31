//! `HolonomicFunction`: the operations that keep a function holonomic.
//! (Its series and closed forms are in `closed.rs`.)

use std::rc::Rc;

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::functions::factorials::{binomial, factorial};
use crate::generated::ClassId as C;
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::instance::Instance;
use crate::polys::Poly;

use super::closed;
use super::numerical;
use super::operators::{
    Algebra, Coefficient, Operator, add_lists, as_dmp, derivate_diff_eq, dmp_obj, instance,
    normalize, power,
};
use super::py::{self, num, sstr, sym};
use super::ring::{Dmf, Ring, find_nonzero_solution};
use super::sequence::extend_y0;

pub(crate) const FUNCTION: &str = "sympy.holonomic.holonomic.HolonomicFunction";

/// A `HolonomicFunction`.
#[derive(Clone)]
pub(crate) struct Function(pub Rc<Instance>);

fn zero() -> Obj {
    Obj::Expr(s::zero())
}

/// `[j / factorial(i) for i, j in enumerate(y)]`.
pub(super) fn over_factorials(y: &[Obj]) -> Vec<Obj> {
    y.iter()
        .enumerate()
        .map(|(i, j)| py::div(j, &Obj::Expr(factorial(&Expr::integer(i as i64)))))
        .collect()
}

pub(super) fn list_of(o: &Obj) -> Vec<Obj> {
    py::items(o)
}

fn pairs_of(o: &Obj) -> Vec<(Obj, Obj)> {
    match o {
        Obj::Dict(d) => d.borrow().to_vec(),
        // (`for i in None`, `y1[i]` of a list, ...)
        _ => raise(ErrorKind::TypeError, "initial conditions that are no dict"),
    }
}

/// The errors of a power series that is none.
pub(super) const NO_SERIES: [ErrorKind; 2] = [
    ErrorKind::NotHyperSeriesError,
    ErrorKind::NotPowerSeriesError,
];

/// The items of a dict.
type Pairs = Vec<(Obj, Obj)>;

impl Function {
    /// `HolonomicFunction(annihilator, x, x0, y0)`.
    pub fn raw(annihilator: Obj, x: Obj, x0: Obj, y0: Obj) -> Function {
        Function(Instance::new(
            FUNCTION,
            Obj::None,
            vec![
                ("y0", y0),
                ("x0", x0),
                ("annihilator", annihilator),
                ("x", x),
            ],
        ))
    }

    pub fn new(ann: &Operator, x: &Expr, x0: &Obj, y0: Obj) -> Function {
        Function::raw(ann.obj(), Obj::Expr(x.clone()), x0.clone(), y0)
    }

    /// `HolonomicFunction(annihilator, x)`.
    pub fn bare(ann: &Operator, x: &Expr) -> Function {
        Function::new(ann, x, &num(0), Obj::None)
    }

    pub fn of(o: &Obj) -> Option<Function> {
        instance(o, FUNCTION).map(Function)
    }

    pub fn obj(&self) -> Obj {
        Obj::Inst(self.0.clone())
    }

    pub fn annihilator(&self) -> Operator {
        let a = self.0.get("annihilator");
        Operator::of(&a).unwrap_or_else(|| match a {
            Obj::Expr(_) | Obj::Int(_) | Obj::List(_) | Obj::Dict(_) => {
                raise(ErrorKind::AttributeError, "no attribute 'parent'")
            }
            a if Function::of(&a).is_some() => {
                raise(ErrorKind::AttributeError, "no attribute 'parent'")
            }
            a => not_ported(format!("the annihilator {a:?}")),
        })
    }

    pub fn parent(&self) -> Algebra {
        self.annihilator().parent()
    }

    pub fn base(&self) -> Ring {
        self.parent().base()
    }

    pub fn x(&self) -> Expr {
        sym(&self.0.get("x"))
    }

    pub fn x0(&self) -> Obj {
        self.0.get("x0")
    }

    pub fn y0(&self) -> Obj {
        self.0.get("y0")
    }

    fn with(&self, ann: &Operator, y0: Obj) -> Function {
        Function::new(ann, &self.x(), &self.x0(), y0)
    }

    pub fn str(&self) -> String {
        let ann = self.0.get("annihilator");
        let ann = Operator::of(&ann).map_or_else(|| sstr(&ann), |a| a.str());
        let x = sstr(&self.0.get("x"));
        if self.have_init_cond() {
            let (x0, y0) = (sstr(&self.x0()), sstr(&self.y0()));
            format!("HolonomicFunction({ann}, {x}, {x0}, {y0})")
        } else {
            format!("HolonomicFunction({ann}, {x})")
        }
    }

    /// `self.unify(other)`.
    pub fn unify(&self, other: &Function) -> (Function, Function) {
        let (r1, r2) = (self.base(), other.base());
        if r1.same(&r2) {
            return (self.clone(), other.clone());
        }
        let r = Ring::new(&r1.dom.unify(&r2.dom), &[self.x()]);
        let g = sstr(&self.parent().0.get("gen_symbol"));
        let parent = Algebra::new(&r, &Obj::str(&g));
        let moved = |f: &Function, r: &Ring| {
            let l = f.annihilator().polys();
            let l = l.iter().map(|p| Obj::Expr(r.to_sympy(p))).collect();
            f.with(&Operator::from_vec(l, &parent), f.y0())
        };
        (moved(self, &r1), moved(other, &r2))
    }

    /// `self.is_singularics()`.
    pub fn is_singularics(&self) -> Option<bool> {
        match self.y0() {
            Obj::Dict(_) => Some(true),
            Obj::List(_) => Some(false),
            _ => None,
        }
    }

    pub fn have_init_cond(&self) -> bool {
        self.y0().truthy()
    }

    /// `self._singularics_to_ord()`.
    pub fn singularics_to_ord(&self) -> Option<Function> {
        let y0 = pairs_of(&self.y0());
        let Some((a, b)) = y0.first() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        if y0.len() != 1 || !py::eq(a, &num(py::int(a))) || !py::test(">", a, &num(0)) {
            return None;
        }
        let a = py::int(a);
        let mut y = vec![zero(); a as usize];
        for (i, j) in list_of(b).iter().enumerate() {
            let f = factorial(&Expr::integer(a + i as i64));
            y.push(py::mul(j, &Obj::Expr(f)));
        }
        Some(self.with(&self.annihilator(), Obj::list(y)))
    }

    /// The other operand of `+`, which must be a holonomic function.
    fn operand(other: &Obj) -> Function {
        Function::of(other).unwrap_or_else(|| py::no_attribute(other, "annihilator"))
    }

    /// `self + other`.
    pub fn add(&self, other: &Obj) -> Function {
        let other = Function::operand(other);
        let parent = self.parent();
        let base = parent.base();
        if !base.same(&other.base()) {
            let (a, b) = self.unify(&other);
            return a.add(&b.obj());
        }
        let (ann, ann_other) = (self.annihilator(), other.annihilator());
        let (deg1, deg2) = (ann.order(), ann_other.order());
        let mut dim = deg1.max(deg2);
        let derive = parent.derivative_operator();
        let mut rows_self = vec![ann.clone()];
        let mut rows_other = vec![ann_other];
        let grow = |rows: &mut Vec<Operator>| {
            let d = derive.mul(&rows[rows.len() - 1].obj());
            rows.push(d);
        };
        (deg1..dim).for_each(|_| grow(&mut rows_self));
        (deg2..dim).for_each(|_| grow(&mut rows_other));
        let sol = loop {
            let rows: Vec<Vec<Dmf>> = rows_self
                .iter()
                .chain(&rows_other)
                .map(|r| {
                    let mut p = r.fractions(&base);
                    p.resize(dim + 1, base.frac_zero());
                    p
                })
                .collect();
            if let Some(sol) = find_nonzero_solution(&base, &rows) {
                break sol;
            }
            dim += 1;
            grow(&mut rows_self);
            grow(&mut rows_other);
        };
        let sol = sol[..dim + 1 - deg1].iter().cloned();
        let sol1 = normalize(sol.map(Coefficient::Fraction).collect(), &parent, true);
        let sol = sol1.mul(&ann.obj());
        let sol = normalize(
            sol.polys().into_iter().map(Coefficient::Poly).collect(),
            &parent,
            false,
        );
        if !(self.have_init_cond() && other.have_init_cond()) {
            return Function::bare(&sol, &self.x());
        }
        if self.is_singularics() == Some(false) && other.is_singularics() == Some(false) {
            if py::eq(&self.x0(), &other.x0()) {
                let y1 = list_of(&extend_y0(self, sol.order() as i64));
                let y2 = list_of(&extend_y0(&other, sol.order() as i64));
                let y0 = y1.iter().zip(&y2).map(|(a, b)| py::add(a, b)).collect();
                return self.with(&sol, Obj::list(y0));
            }
            return self.at_one_point(&other, |a, b| a.add(&b.obj()));
        }
        if !py::eq(&self.x0(), &other.x0()) {
            return Function::bare(&sol, &self.x());
        }
        let (y1, y2) = self.singular_pair(&other);
        let sum = |a: &Obj, b: &Obj| {
            let (a, b) = (list_of(a), list_of(b));
            Obj::list(a.iter().zip(&b).map(|(a, b)| py::add(a, b)).collect())
        };
        let mut y0: Vec<(Obj, Obj)> = Vec::new();
        for (i, a) in &y1 {
            let v = match py::get(&y2, i) {
                Some(b) => sum(a, &b),
                None => a.clone(),
            };
            y0.push((i.clone(), v));
        }
        for (i, b) in &y2 {
            if py::get(&y1, i).is_none() {
                y0.push((i.clone(), b.clone()));
            }
        }
        self.with(&sol, py::dict(y0))
    }

    /// `op(self, other)` for functions known at different points: one of
    /// them is moved.
    fn at_one_point(
        &self,
        other: &Function,
        op: impl Fn(&Function, &Function) -> Function,
    ) -> Function {
        let zero = num(0);
        let (a, b) = (self.annihilator(), other.annihilator());
        let regular = !a.is_singular(&zero) & !b.is_singular(&zero);
        if py::eq(&self.x0(), &zero) && regular {
            return op(self, &other.change_ics(&zero, None));
        }
        if py::eq(&other.x0(), &zero) && regular {
            return op(&self.change_ics(&zero, None), other);
        }
        let x0 = self.x0();
        if !a.is_singular(&x0) & !b.is_singular(&x0) {
            return op(self, &other.change_ics(&x0, None));
        }
        op(&self.change_ics(&other.x0(), None), other)
    }

    /// The initial conditions of both as dicts, where at least one has
    /// a dict.
    fn singular_pair(&self, other: &Function) -> (Pairs, Pairs) {
        let singular = |f: &Function| {
            let y0 = f.y0();
            match f.is_singularics() {
                Some(true) => pairs_of(&y0),
                Some(false) => vec![(zero(), Obj::list(over_factorials(&list_of(&y0))))],
                // (`y1` stays None)
                None => raise(ErrorKind::TypeError, "'NoneType' object is not iterable"),
            }
        };
        (singular(self), singular(other))
    }

    /// `self.integrate(limits, initcond)`: a function or a number.
    pub fn integrate(&self, limits: &Obj, initcond: bool) -> Obj {
        let ann = self.annihilator();
        let d = ann.parent().derivative_operator();
        let longer = || ann.mul(&d.obj());
        let (x, x0) = (self.x(), self.x0());
        let is_iterable = match limits {
            Obj::Tuple(_) | Obj::List(_) => true,
            Obj::Expr(e) => e.is_cls(C::Tuple),
            _ => false,
        };
        if self.is_singularics() == Some(true) {
            if let Some(r) = self.singularics_to_ord() {
                return r.integrate(limits, initcond);
            }
            let mut y0 = Vec::new();
            for (i, c) in pairs_of(&self.y0()) {
                let mut c2 = Vec::new();
                for (j, cj) in list_of(&c).iter().enumerate() {
                    let power = py::add(&py::add(&i, &num(j as i64)), &num(1));
                    if py::eq(cj, &num(0)) {
                        c2.push(zero());
                    } else if py::eq(&power, &num(0)) {
                        raise(
                            ErrorKind::NotImplementedError,
                            "logarithmic terms in the series are not supported",
                        );
                    } else {
                        c2.push(py::div(cj, &Obj::Expr(sym(&power))));
                    }
                }
                py::set(&mut y0, py::add(&i, &num(1)), Obj::list(c2));
            }
            if is_iterable {
                raise(
                    ErrorKind::NotImplementedError,
                    "Definite integration for singular initial conditions",
                );
            }
            return self.with(&longer(), py::dict(y0)).obj();
        }
        if !self.have_init_cond() {
            return match initcond {
                true => self.with(&longer(), Obj::list(vec![zero()])),
                false => Function::bare(&longer(), &x),
            }
            .obj();
        }
        let mut y0 = vec![zero()];
        y0.extend(list_of(&self.y0()));
        let limits = is_iterable.then(|| list_of(limits));
        // (the list is one and the same in all the functions made here)
        let shared = Obj::list(y0);
        let indefinite = self.with(&longer(), shared.clone());
        let Some(limits) = limits else {
            return indefinite.obj();
        };
        let (a, b) = match &limits[..] {
            [v, a, b] if py::eq(v, &Obj::Expr(x.clone())) => (a, b),
            _ => raise(ErrorKind::UnboundLocalError, "definite"),
        };
        let b_is_x = py::eq(b, &Obj::Expr(x.clone()));
        let is_number = || sym(b).is_Number();
        let is_nan = |e: &Expr| e.is_cls(C::NaN);
        let limit = |e: &Expr, at: &Obj| crate::integrals::needs::limit(e, &x, &sym(at), "+");
        let at = |e: &Expr, p: &Obj| {
            let v = e.subs(&x, &sym(p));
            if is_nan(&v) { limit(e, p) } else { v }
        };
        if !py::eq(&x0, a) {
            let e = catch_any(&NO_SERIES, || indefinite.to_expr()).ok();
            // (`if indefinite_expr:` is false for 0)
            let e = e.filter(Expr::truthy);
            let value = |p: &Obj| match &e {
                Some(e) => Obj::Expr(at(e, p)),
                None => numerical::evalf(&indefinite, p, None, None, false),
            };
            let lower = value(a);
            if b_is_x {
                let Obj::List(l) = &shared else {
                    unreachable!("a list")
                };
                let first = py::sub(&l.borrow()[0], &lower);
                l.borrow_mut()[0] = first;
                return Function::new(&longer(), &x, &x0, shared).obj();
            } else if is_number() {
                return py::sub(&value(b), &lower);
            }
        }
        if b_is_x {
            return Function::new(&longer(), &x, a, shared).obj();
        } else if is_number() {
            let f = Function::new(&longer(), &x, a, shared.clone());
            let r = catch_any(&NO_SERIES, || at(&f.to_expr(), b));
            return match r {
                Ok(e) => Obj::Expr(e),
                Err(_) => numerical::evalf(
                    &Function::new(&longer(), &x, a, shared),
                    b,
                    None,
                    None,
                    false,
                ),
            };
        }
        Function::bare(&longer(), &x).obj()
    }

    /// `self.diff(*args)`: a function, or 0.
    pub fn diff(&self, args: &[Obj]) -> Obj {
        let x = self.x();
        if let Some(v) = args.first() {
            if !py::eq(v, &Obj::Expr(x.clone())) {
                return zero();
            }
            if let [v, n] = args {
                let mut sol = self.obj();
                for _ in 0..py::index(n) {
                    sol = match Function::of(&sol) {
                        Some(f) => f.diff(std::slice::from_ref(v)),
                        None => Obj::Expr(sym(&sol).diff(&x)),
                    };
                }
                return sol;
            }
        }
        let ann = self.annihilator();
        let parent = ann.parent();
        let list = ann.list();
        if as_dmp(&list[0]).is_zero() {
            if ann.order() == 1 {
                return zero();
            }
            let sol = Operator::from_vec(list[1..].to_vec(), &parent);
            if self.have_init_cond() && self.is_singularics() == Some(false) {
                let y0 = list_of(&self.y0())[1..].to_vec();
                return self.with(&sol, Obj::list(y0)).obj();
            }
            return Function::bare(&sol, &x).obj();
        }
        let base = parent.base();
        let seq = ann.fractions(&base);
        let mut rhs = vec![base.frac_zero()];
        rhs.extend(seq[1..].iter().map(|i| i.div(&seq[0])));
        let sol = derivate_diff_eq(&rhs);
        let sol = add_lists(&sol, &[base.frac_zero(), base.frac_one()], Dmf::add);
        let sol = sol[1..].iter().cloned().map(Coefficient::Fraction);
        let sol = normalize(sol.collect(), &parent, false);
        if !self.have_init_cond() || self.is_singularics() == Some(true) {
            return Function::bare(&sol, &x).obj();
        }
        let y0 = list_of(&extend_y0(self, sol.order() as i64 + 1));
        self.with(&sol, Obj::list(y0.get(1..).unwrap_or_default().to_vec()))
            .obj()
    }

    /// `self == other`.
    pub fn eq(&self, other: &Obj) -> bool {
        let other = Function::operand(other);
        if !self.annihilator().eq(&other.annihilator().obj())
            || !py::eq(&self.0.get("x"), &other.0.get("x"))
        {
            return false;
        }
        if self.have_init_cond() && other.have_init_cond() {
            return py::eq(&self.x0(), &other.x0()) && py::eq(&self.y0(), &other.y0());
        }
        true
    }

    /// `self * other`.
    pub fn mul(&self, other: &Obj) -> Function {
        let Some(other) = Function::of(other) else {
            let e = sym(other);
            if e.has(&self.x()) {
                raise(
                    ErrorKind::NotImplementedError,
                    " Can't multiply a HolonomicFunction and expressions/functions.",
                );
            }
            if !self.have_init_cond() {
                return self.clone();
            }
            let y0 = extend_y0(self, self.annihilator().order() as i64);
            // [(Poly.new(j, self.x) * other).rep for j in y0]
            return match list_of(&y0).first() {
                None => self.with(&self.annihilator(), Obj::list(vec![])),
                Some(Obj::Dmp(_)) => not_ported("initial conditions that are polynomials"),
                Some(j) => raise(
                    ErrorKind::PolynomialError,
                    format!("invalid polynomial representation: {}", sstr(j)),
                ),
            };
        };
        let parent = self.parent();
        let base = parent.base();
        if !base.same(&other.base()) {
            let (a, b) = self.unify(&other);
            return a.mul(&b.obj());
        }
        let list_self = self.annihilator().fractions(&base);
        let list_other = other.annihilator().fractions(&base);
        let (a, b) = (list_self.len() - 1, list_other.len() - 1);
        let red = |l: &[Dmf]| -> Vec<Dmf> {
            let (last, l) = l.split_last().expect("a coefficient");
            l.iter().map(|f| f.neg().div(last)).collect()
        };
        let (self_red, other_red) = (red(&list_self), red(&list_other));
        // coeff[i][j] is the coefficient of Dx^i(f)*Dx^j(g)
        let mut coeff = vec![vec![base.frac_zero(); b + 1]; a + 1];
        coeff[0][0] = base.frac_one();
        let flat =
            |c: &[Vec<Dmf>]| -> Vec<Dmf> { c[..a].iter().flat_map(|r| r[..b].to_vec()).collect() };
        let mut system = vec![flat(&coeff)];
        let sol = loop {
            if let Some(sol) = find_nonzero_solution(&base, &system) {
                break sol;
            }
            for i in (0..a).rev() {
                for j in (0..b).rev() {
                    let c = coeff[i][j].clone();
                    coeff[i][j + 1] = coeff[i][j + 1].add(&c);
                    coeff[i + 1][j] = coeff[i + 1][j].add(&c);
                    coeff[i][j] = c.diff();
                }
            }
            for row in &mut coeff {
                if row[b].is_zero() {
                    continue;
                }
                for j in 0..b {
                    row[j] = row[j].add(&other_red[j].mul(&row[b]));
                }
                row[b] = base.frac_zero();
            }
            // (`coeff_mul[a][j] == 0` is never true: a DMF is no int)
            #[allow(clippy::needless_range_loop)] // a column of `coeff`
            for j in 0..b {
                let c = coeff[a][j].clone();
                for i in 0..a {
                    coeff[i][j] = coeff[i][j].add(&self_red[i].mul(&c));
                }
                coeff[a][j] = base.frac_zero();
            }
            system.push(flat(&coeff));
        };
        let sol = normalize(
            sol.into_iter().map(Coefficient::Fraction).collect(),
            &parent,
            false,
        );
        if !(self.have_init_cond() && other.have_init_cond()) {
            return Function::bare(&sol, &self.x());
        }
        if self.is_singularics() == Some(false) && other.is_singularics() == Some(false) {
            if !py::eq(&self.x0(), &other.x0()) {
                return self.at_one_point(&other, |a, b| a.mul(&b.obj()));
            }
            let u = list_of(&extend_y0(self, sol.order() as i64));
            let v = list_of(&extend_y0(&other, sol.order() as i64));
            let mut y0 = vec![py::mul(&u[0], &v[0])];
            for i in 1..u.len().min(v.len()) {
                let mut sum = num(0);
                for (j, uj) in u.iter().enumerate().take(i + 1) {
                    for (k, vk) in v.iter().enumerate().take(i + 1) {
                        let c = if j + k == i {
                            let n = |i: usize| Expr::integer(i as i64);
                            Obj::Expr(binomial(&n(i), &n(j)))
                        } else {
                            num(0)
                        };
                        sum = py::add(&sum, &py::mul(&py::mul(&c, uj), vk));
                    }
                }
                y0.push(sum);
            }
            return self.with(&sol, Obj::list(y0));
        }
        if !py::eq(&self.x0(), &other.x0()) {
            return Function::bare(&sol, &self.x());
        }
        let (y1, y2) = self.singular_pair(&other);
        let mut y0: Vec<(Obj, Obj)> = Vec::new();
        for (i, u) in &y1 {
            for (j, v) in &y2 {
                let (u, v) = (list_of(u), list_of(v));
                let mut c: Vec<Obj> = (0..u.len().min(v.len()))
                    .map(|a| {
                        (0..=a).fold(zero(), |sum, b| py::add(&sum, &py::mul(&u[b], &v[a - b])))
                    })
                    .collect();
                let key = py::add(i, j);
                if let Some(old) = py::get(&y0, &key) {
                    let old = list_of(&old);
                    c = c.iter().zip(&old).map(|(a, b)| py::add(a, b)).collect();
                }
                py::set(&mut y0, key, Obj::list(c));
            }
        }
        self.with(&sol, py::dict(y0))
    }

    /// `other * -1`, for a function or an expression.
    fn minus(other: &Obj) -> Obj {
        match Function::of(other) {
            Some(f) => f.mul(&num(-1)).obj(),
            None => py::mul(other, &num(-1)),
        }
    }

    pub fn sub(&self, other: &Obj) -> Function {
        self.add(&Function::minus(other))
    }

    pub fn rsub(&self, other: &Obj) -> Function {
        self.mul(&num(-1)).add(other)
    }

    pub fn neg(&self) -> Function {
        self.mul(&num(-1))
    }

    pub fn truediv(&self, other: &Obj) -> Function {
        if Function::of(other).is_some() {
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for /: 'One' and 'HolonomicFunction'",
            );
        }
        self.mul(&py::div(&Obj::Expr(s::one()), other))
    }

    /// `self ** n`.
    pub fn pow(&self, n: &Obj) -> Function {
        let ann = self.annihilator();
        let parent = ann.parent();
        if ann.order() <= 1 {
            let y0 = match self.y0() {
                Obj::None => Obj::None,
                y0 => match list_of(&y0).first() {
                    Some(y) => Obj::list(vec![py::pow(y, n)]),
                    None => raise(ErrorKind::IndexError, "list index out of range"),
                },
            };
            let l = ann.polys();
            let [p0, p1] = &l[..] else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            let p0 = Poly::new((**p0).clone(), vec![self.x()]);
            let p0 = match py::mul(&Obj::Expr(p0.expr()), n) {
                Obj::Expr(e) => Poly::of(&e).map(|p| p.rep.clone()),
                _ => None,
            };
            let Some(p0) = p0 else {
                not_ported("a holonomic function to a power that is no number");
            };
            let base = parent.base();
            let sol = [&p0, p1].map(|p| Obj::Expr(base.to_sympy(p))).to_vec();
            return self.with(&Operator::from_vec(sol, &parent), y0);
        }
        if py::test("<", n, &num(0)) {
            raise(
                ErrorKind::NotHolonomicError,
                "Negative Power on a Holonomic Function",
            );
        }
        let one = Obj::list(vec![Obj::Expr(s::one())]);
        let result = Function::new(&parent.derivative_operator(), &self.x(), &zero(), one);
        if py::eq(n, &num(0)) {
            return result;
        }
        let whole = matches!(n, Obj::Int(_)) || matches!(n, Obj::Expr(e) if e.is_Integer());
        if !whole {
            // `n % 2` is not 0, and then there is no `n >> 1`
            result.mul(&self.obj());
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for >>=: this number and 'int'",
            );
        }
        power(self.clone(), py::int(n), result, |a, b| a.mul(&b.obj()))
    }

    /// `self.degree()`.
    pub fn degree(&self) -> i64 {
        let degrees = self.annihilator().polys();
        degrees
            .iter()
            .map(|p| p.degree(0))
            .max()
            .expect("a coefficient")
    }

    /// `self.composition(expr, *args)`. The operator of `self` is left with
    /// expressions as its coefficients.
    pub fn composition(&self, expr: &Expr, args: &[Obj]) -> Function {
        let ann = self.annihilator();
        let parent = ann.parent();
        let base = parent.base();
        let a = ann.order();
        let x = self.x();
        let diff = expr.diff(&x);
        let list = ann.shared_list();
        for j in list.borrow_mut().iter_mut() {
            if let Obj::Dmp(p) = j {
                *j = Obj::Expr(base.to_sympy(p));
            }
        }
        let list: Vec<Expr> = list.borrow().iter().map(sym).collect();
        let r = list[a].subs(&x, expr);
        let subs: Vec<Expr> = list[..a]
            .iter()
            .map(|p| ops::div(&ops::neg(&p.subs(&x, expr)), &r))
            .collect();
        if a == 0 {
            raise(ErrorKind::IndexError, "list assignment index out of range");
        }
        // coeffs[i] is the coefficient of (D^i f)(expr) in D^k (f(expr))
        let mut coeffs = vec![s::zero(); a];
        coeffs[0] = s::one();
        let mut system = coeffs.clone();
        let homogeneous = Mat::new(MatClass::Dense, a, 1, vec![s::zero(); a]);
        let mut rows = 1;
        let (sol, taus) = loop {
            let mut next: Vec<Expr> = coeffs.iter().map(|p| p.diff(&x)).collect();
            for i in 0..a - 1 {
                next[i + 1] = ops::add(&next[i + 1], &ops::mul(&coeffs[i], &diff));
            }
            for i in 0..a {
                let t = ops::mul(&ops::mul(&coeffs[a - 1], &subs[i]), &diff);
                next[i] = ops::add(&next[i], &t);
            }
            coeffs = next;
            system.extend(coeffs.iter().cloned());
            rows += 1;
            let m = Mat::new(MatClass::Dense, rows, a, system.clone());
            let (sol, taus, _) = m.transpose().gauss_jordan_solve(&homogeneous);
            if sol.is_zero_matrix() != Some(true) {
                break (sol, taus);
            }
        };
        let Some(tau) = taus.flat().first().cloned() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        let sol = sol
            .flat()
            .iter()
            .map(|e| Coefficient::Expr(e.subs(&tau, &s::one())))
            .collect();
        let sol = normalize(sol, &parent, false);
        match args {
            [] => Function::bare(&sol, &x),
            [_] => raise(ErrorKind::IndexError, "tuple index out of range"),
            [x0, y0, ..] => Function::new(&sol, &x, x0, y0.clone()),
        }
    }

    /// `self.change_x(z)`.
    pub fn change_x(&self, z: &Expr) -> Function {
        let r = Ring::new(&self.base().dom, std::slice::from_ref(z));
        let parent = Algebra::new(&r, &Obj::str("Dx"));
        let sol = self.annihilator().polys();
        let sol = sol
            .iter()
            .map(|j| dmp_obj(r.from_list(j.rep.clone())))
            .collect();
        Function::new(&Operator::from_vec(sol, &parent), z, &self.x0(), self.y0())
    }

    /// `self.shift_x(a)`.
    pub fn shift_x(&self, a: &Obj) -> Function {
        let x = self.x();
        let ann = self.annihilator();
        let base = self.base();
        let to = sym(&py::add(&Obj::Expr(x.clone()), a));
        let sol = ann
            .polys()
            .iter()
            .map(|p| dmp_obj(base.from_sympy(&base.to_sympy(p).subs(&x, &to))))
            .collect();
        let sol = Operator::from_vec(sol, &ann.parent());
        let x0 = py::sub(&self.x0(), a);
        if !self.have_init_cond() {
            return Function::bare(&sol, &x);
        }
        Function::new(&sol, &x, &x0, self.y0())
    }

    /// `self.change_ics(b, lenics)`.
    pub fn change_ics(&self, b: &Obj, lenics: Option<Obj>) -> Function {
        let mut lenics = lenics;
        let y0 = self.y0();
        if lenics.is_none() && py::len(&y0) > self.annihilator().order() {
            lenics = Some(num(py::len(&y0) as i64));
        }
        let dom = self.base().dom;
        let sol = catch_any(&NO_SERIES, || {
            super::expr_to_holonomic(
                &self.to_expr(),
                super::Request {
                    x: Some(self.x()),
                    x0: b.clone(),
                    lenics,
                    domain: Some(dom),
                    ..super::Request::default()
                },
            )
        });
        if let Ok(sol) = sol
            && py::eq(&sol.x0(), b)
        {
            return sol;
        }
        let y0 = numerical::evalf(self, b, None, None, true);
        Function::new(&self.annihilator(), &self.x(), b, y0)
    }

    /// `self.to_expr()`.
    pub fn to_expr(&self) -> Expr {
        closed::to_expr(self)
    }
}
