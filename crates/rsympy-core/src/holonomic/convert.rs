//! `from_hyper`, `from_meijerg` and `expr_to_holonomic`: the holonomic
//! functions that expressions stand for.

use rsympy_poly::Dom;

use crate::compare::sorted_default;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::FunctionClass;
use crate::functions::special::hyper::meijerg;
use crate::generated::ClassId as C;
use crate::integrals::meijerint;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::polys::domains;
use crate::simplify::hyperexpand::hyperexpand;
use crate::simptools::collect_dict;
use crate::subs_class::{self, SubsItem};

use super::function::{Function, over_factorials};
use super::operators::{Algebra, Coefficient, Operator, normalize};
use super::py::{self, num, sym};
use super::ring::Ring;
use super::sequence::find_conditions;

/// The arguments of `expr_to_holonomic` after the expression.
pub(crate) struct Request {
    pub x: Option<Expr>,
    pub x0: Obj,
    pub y0: Obj,
    pub lenics: Option<Obj>,
    pub domain: Option<Dom>,
    pub initcond: bool,
}

impl Default for Request {
    fn default() -> Request {
        Request {
            x: None,
            x0: num(0),
            y0: Obj::None,
            lenics: None,
            domain: None,
            initcond: true,
        }
    }
}

fn obj(e: &Expr) -> Obj {
    Obj::Expr(e.clone())
}

fn e(n: i64) -> Expr {
    Expr::integer(n)
}

/// `Dx` over `domain.old_poly_ring(x)`.
fn derivation(domain: &Dom, x: &Expr) -> Operator {
    let ring = Ring::new(domain, std::slice::from_ref(x));
    Algebra::new(&ring, &Obj::str("Dx")).derivative_operator()
}

/// A product or sum that is an operator from the first operator on.
fn as_operator(o: &Obj) -> Option<Operator> {
    Operator::of(o)
}

fn times(a: &Obj, b: &Operator) -> Obj {
    match as_operator(a) {
        Some(a) => a.mul(&b.obj()),
        None => b.rmul(a),
    }
    .obj()
}

/// `a - b` where at least one is an operator.
fn minus(a: &Obj, b: &Obj) -> Operator {
    match (as_operator(a), as_operator(b)) {
        (Some(a), _) => a.sub(b),
        (None, Some(b)) => b.rsub(a),
        // (HolonomicFunction() of an expression)
        (None, None) => not_ported("a G-function without parameters as a holonomic function"),
    }
}

/// `z.atoms(Symbol).pop()`.
fn the_symbol(z: &Expr) -> Expr {
    // (a Dummy is a Symbol, bound ones are atoms too)
    let mut found = Vec::new();
    collect_symbols(z, &mut found);
    match &found[..] {
        [] => raise(ErrorKind::KeyError, "'pop from an empty set'"),
        [x] => x.clone(),
        _ => not_ported("a hypergeometric function of several symbols: SymPy takes any of them"),
    }
}

fn collect_symbols(e: &Expr, out: &mut Vec<Expr>) {
    if e.is_Symbol() {
        if !out.contains(e) {
            out.push(e.clone());
        }
        return;
    }
    e.args().iter().for_each(|a| collect_symbols(a, out));
}

/// The first of `x0`, `x0 + 1`, ... where all the values exist.
fn first_conditions(
    f: &Expr,
    x: &Expr,
    mut x0: Obj,
    order: i64,
    evalf: bool,
    use_limit: bool,
) -> (Obj, Obj) {
    if order <= 0 {
        not_ported("initial conditions for an equation of order 0: SymPy looks for ever");
    }
    for _ in 0..100 {
        if let Some(y0) = find_conditions(f, x, &x0, order, evalf, use_limit) {
            return (x0, Obj::list(y0));
        }
        x0 = py::add(&x0, &num(1));
    }
    not_ported("initial conditions for a function without finite values at 100 points")
}

/// The function for the operator `sol` in `x`, at `z`; `f` is the function
/// of `x` that has the values, `class` what it is when nothing simpler was
/// found.
fn with_conditions(
    sol: &Operator,
    f: &Expr,
    (x, z): (&Expr, &Expr),
    x0: &Obj,
    evalf: bool,
    class: C,
) -> Function {
    let simp = hyperexpand(f, false, Some("default"), None);
    let bare = Function::bare(sol, x);
    if simp == s::infinity() || simp == s::negative_infinity() {
        return bare.composition(z, &[]);
    }
    let order = sol.order() as i64;
    let (x0, y0) = match simp.is_cls(class) {
        false => first_conditions(&simp, x, x0.clone(), order, false, false),
        true => first_conditions(&simp, x, num(1), order, evalf, false),
    };
    bare.composition(z, &[x0, y0])
}

/// `from_hyper(func, x0, evalf)`.
pub(crate) fn from_hyper(func: &Expr, x0: &Obj, evalf: bool) -> Function {
    let z = func.arg(2);
    let x = the_symbol(z);
    let dx = derivation(&Dom::QQ, &x);
    // generalized hypergeometric differential equation
    let xdx = dx.rmul(&obj(&x));
    let mut r1 = num(1);
    for a in func.arg(0).args() {
        r1 = times(&r1, &xdx.add(&obj(a)));
    }
    let xdx_1 = xdx.sub(&num(1));
    let mut r2 = dx.obj();
    for b in func.arg(1).args() {
        r2 = times(&r2, &xdx_1.add(&obj(b)));
    }
    let sol = minus(&r1, &r2);
    with_conditions(&sol, func, (&x, z), x0, evalf, C::Hyper)
}

/// The four lists of parameters of a G-function.
fn parameters(g: &Expr) -> [Vec<Expr>; 4] {
    let v = |i: usize, j: usize| g.arg(i).arg(j).args().to_vec();
    [v(0, 0), v(0, 1), v(1, 0), v(1, 1)]
}

/// `from_meijerg(func, x0, evalf, initcond, domain)`.
pub(crate) fn from_meijerg(
    func: &Expr,
    x0: &Obj,
    evalf: bool,
    initcond: bool,
    domain: &Dom,
) -> Function {
    let [an, aother, bm, bother] = parameters(func);
    let (n, m) = (an.len() as i64, bm.len() as i64);
    let a = [an, aother].concat();
    let b = [bm, bother].concat();
    let z = func.arg(2);
    let x = the_symbol(z);
    let dx = derivation(domain, &x);
    // the differential equation satisfied by the G-function
    let xdx = dx.rmul(&obj(&x));
    let xdx1 = xdx.add(&num(1));
    // (a float for a negative exponent)
    let sign = py::pow(&num(-1), &num(m + n - a.len() as i64));
    let mut r1 = py::mul(&obj(&x), &sign);
    for a in &a {
        r1 = times(&r1, &xdx1.sub(&obj(a)));
    }
    let mut r2 = num(1);
    for b in &b {
        r2 = times(&r2, &xdx.sub(&obj(b)));
    }
    let sol = minus(&r1, &r2);
    if !initcond {
        return Function::bare(&sol, &x).composition(z, &[]);
    }
    with_conditions(&sol, func, (&x, z), x0, evalf, C::Meijerg)
}

/// `Request` after the defaults have been filled in.
struct Place<'a> {
    x: &'a Expr,
    x0: Obj,
    y0: Obj,
    /// `None` if it is false.
    lenics: Option<i64>,
    lenics_is_none: bool,
    domain: &'a Dom,
    initcond: bool,
}

impl Place<'_> {
    fn known(&self) -> bool {
        self.y0.truthy()
    }

    fn order(&self, sol: &Operator) -> i64 {
        self.lenics.unwrap_or(sol.order() as i64)
    }

    /// The initial conditions at a singular point with one simple root of
    /// the indicial equation.
    fn singular(&self, func: &Expr, sol: &Operator, order: i64) -> Option<Function> {
        if !sol.is_singular(&self.x0) {
            return None;
        }
        let r = Function::new(sol, self.x, &self.x0, Obj::None).indicial();
        let [(r, 1)] = &r[..] else { return None };
        let at = ops::sub(self.x, &sym(&self.x0));
        let g = ops::div(func, &crate::power::pow(&at, r));
        let Some(ics) = find_conditions(&g, self.x, &self.x0, order, false, true) else {
            raise(ErrorKind::TypeError, "'NoneType' object is not iterable");
        };
        let y0 = py::dict(vec![(obj(r), Obj::list(over_factorials(&ics)))]);
        Some(Function::new(sol, self.x, &self.x0, y0))
    }

    /// The function with the initial conditions that `func` has.
    fn regular(&self, func: &Expr, sol: &Operator, order: i64) -> Function {
        let (x0, y0) = first_conditions(func, self.x, self.x0.clone(), order, false, true);
        Function::new(sol, self.x, &x0, y0)
    }

    /// `_convert_poly_rat_alg(func, x, ...)`.
    fn algebraic(&self, func: &Expr) -> Option<Function> {
        let x = self.x;
        let ispoly = func.is_polynomial(&[]) == Some(true);
        let israt = ispoly || func.is_rational_function(&[]) == Some(true);
        let (basepoly, ratexp) = func.as_base_exp();
        if !israt && !(basepoly.is_polynomial(&[]) == Some(true) && ratexp.is_Number()) {
            return None;
        }
        // (`nsimplify` comes before everything else)
        let exponent = (!israt).then(|| {
            let q = match ratexp.is_Float() {
                true => super::closed::nsimplify(&ratexp),
                false => ratexp.clone(),
            };
            let Some(v) = q.as_rational() else {
                not_ported(format!(
                    "the power {q} of a polynomial as a holonomic function"
                ));
            };
            (
                Expr::integer(v.numer().clone()),
                Expr::integer(v.denom().clone()),
                q,
            )
        });
        let dx = derivation(self.domain, x);
        let ring = dx.parent().base();
        // if the function is constant
        if !func.has(x) {
            let y0 = Obj::list(vec![obj(func)]);
            return Some(Function::new(&dx, x, &num(0), y0));
        }
        let mut y0 = self.y0.clone();
        let at_0 = matches!(y0, Obj::None) && py::eq(&self.x0, &num(0));
        let polys = |sol: &Operator| {
            let l = sol.polys().into_iter().map(Coefficient::Poly).collect();
            normalize(l, &sol.parent(), false)
        };
        // the coefficients from the first that is not 0 on, and its place
        let from_first = |p: &Expr| -> (i64, Vec<Expr>) {
            let c = super::closed::all_coeffs(&ring.from_sympy(p));
            let c: Vec<Expr> = (c.iter().rev())
                .map(|c| domains::to_sympy(self.domain, c))
                .collect();
            let Some(i) = c.iter().position(|c| !c.is_cls(C::Zero) && c.truthy()) else {
                raise(ErrorKind::UnboundLocalError, "coeff");
            };
            (i as i64, c[i..].to_vec())
        };
        let sol = if ispoly {
            // differential equation satisfied by polynomial
            let sol = polys(&dx.rmul(&obj(func)).sub(&obj(&func.diff(x))));
            if at_0 && sol.is_singular(&self.x0) {
                let (i, coeff) = from_first(func);
                let coeff = Obj::list(coeff.iter().map(obj).collect());
                y0 = py::dict(vec![(num(i), coeff)]);
            }
            sol
        } else if let Some((m, n, ratexp)) = exponent {
            let c = ops::mul(&n, &ops::div(x, &m));
            let sol = dx.rmul(&obj(&c)).sub(&num(1));
            let sol = Function::bare(&sol, x).composition(&basepoly, &[]);
            let sol = sol.annihilator();
            if at_0
                && sol.is_singular(&self.x0)
                && (self.lenics_is_none || self.lenics.is_none_or(|n| n <= 1))
            {
                let (i, coeff) = from_first(&basepoly);
                let coeff = crate::power::pow(&coeff[0], &ratexp);
                let indicial = ops::mul(&e(i), &ratexp);
                y0 = py::dict(vec![(obj(&indicial), Obj::list(vec![obj(&coeff)]))]);
            }
            sol
        } else {
            // differential equation satisfied by rational
            let (p, q) = func.as_numer_denom();
            let sol = dx
                .rmul(&obj(&ops::mul(&p, &q)))
                .add(&obj(&ops::mul(&p, &q.diff(x))))
                .sub(&obj(&ops::mul(&q, &p.diff(x))));
            polys(&sol)
        };
        if y0.truthy() || !self.initcond {
            return Some(Function::new(&sol, x, &self.x0, y0));
        }
        let order = self.order(&sol);
        let singular = self.singular(func, &sol, order);
        Some(singular.unwrap_or_else(|| self.regular(func, &sol, order)))
    }

    /// The function class's own equation, from the table.
    fn from_table(&self, func: &Expr) -> Option<Function> {
        let x = self.x;
        if !func.free_symbols().contains(x) {
            return None;
        }
        let dx = || derivation(self.domain, x);
        // c0 + c1*Dx + ...
        let equation = |c: &[Expr]| {
            let ring = dx().parent();
            Operator::from_vec(c.iter().map(obj).collect(), &ring)
        };
        let (zero, one, two) = (s::zero(), s::one(), e(2));
        let x_times = |n: i64| ops::mul(&e(n), x);
        let sol = match func.cls() {
            C::Sin | C::Cos => equation(&[one, zero, e(1)]),
            C::Exp => equation(&[e(-1), one]),
            C::Log => equation(&[zero, one, x.clone()]),
            C::Erf | C::Erfc => equation(&[zero, x_times(2), one]),
            C::Erfi => equation(&[zero, x_times(-2), one]),
            C::Sinh | C::Cosh => equation(&[e(-1), zero, one]),
            C::Sinc => equation(&[x.clone(), two, x.clone()]),
            C::Si | C::Ci => equation(&[zero, x.clone(), two, x.clone()]),
            C::Shi => equation(&[zero, x_times(-1), two, x.clone()]),
            _ => return None,
        };
        Some(Function::bare(&sol, x))
    }

    /// `_convert_meijerint(func, x, initcond=False, domain)`.
    fn from_meijerint(&self, func: &Expr) -> Option<Function> {
        let x = self.x;
        let (fac, po, terms, _) = meijerint::rewrite1(func, x, true)?;
        let (b, t) = po.as_base_exp();
        let s = if b == *x { t } else { s::zero() };
        let mut sol: Option<Function> = None;
        for t in &terms {
            let (coeff, m) = shift(&t.g, &ops::add(&s, &t.s), x);
            let factor = ops::mul(&ops::mul(&fac, &t.c), &coeff);
            let g = from_meijerg(&m, &num(0), false, false, self.domain);
            let g = g.mul(&obj(&factor));
            sol = Some(match sol {
                None => g,
                Some(sol) => sol.add(&g.obj()),
            });
        }
        if sol.is_none() {
            raise(ErrorKind::IndexError, "list index out of range");
        }
        sol
    }

    /// `func` as a holonomic function when it is a function's value.
    fn function(&self, func: &Expr) -> Function {
        let given = |sol: Function| {
            if self.known() {
                sol.0.set("y0", self.y0.clone());
            }
            sol.0.set("x0", self.x0.clone());
            sol
        };
        let known = self.known() || !self.initcond;
        let Some(sol) = self.from_table(func) else {
            let Some(sol) = self.from_meijerint(func) else {
                raise(ErrorKind::NotImplementedError, "");
            };
            if known {
                return given(sol);
            }
            let ann = sol.annihilator();
            return self.regular(func, &ann, self.order(&ann));
        };
        let inner = func.arg(0);
        if known {
            return given(sol.composition(inner, &[]));
        }
        let order = self.order(&sol.annihilator());
        let (x0, y0) = first_conditions(func, self.x, self.x0.clone(), order, false, true);
        sol.composition(inner, &[x0, y0])
    }
}

/// `_shift(func, s)`: the G-function for `x**s * func` and its factor.
fn shift(g: &Expr, s: &Expr, x: &Expr) -> (Expr, Expr) {
    let mut z = g.arg(2).clone();
    if z.has(&s::imaginary_unit()) {
        let class = |c| SubsItem::Class(FunctionClass::Defined(c));
        let pairs = vec![(class(C::ExpPolar), class(C::Exp))];
        z = match subs_class::subs(&z, pairs, false, false) {
            SubsItem::Expr(z) => z,
            SubsItem::Class(_) => unreachable!("an expression"),
        };
    }
    let d = collect_dict(&z, std::slice::from_ref(x), false);
    let Some((b, a)) = d.iter().next() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let (base, exp) = b.as_base_exp();
    let b = if base == *x { exp } else { s::zero() };
    let r = ops::div(s, &b);
    let [an, ap, bm, bq] =
        parameters(g).map(|v| -> Vec<Expr> { v.iter().map(|i| ops::add(i, &r)).collect() });
    (
        crate::power::pow(a, &ops::neg(&r)),
        meijerg(&an, &ap, &bm, &bq, &z),
    )
}

/// `expr_to_holonomic(func, x, x0, y0, lenics, domain, initcond)`.
pub(crate) fn expr_to_holonomic(func: &Expr, r: Request) -> Function {
    let mut syms = func.free_symbols();
    let x = match r.x {
        None => match &syms[..] {
            [x] => {
                let x = x.clone();
                syms.clear();
                x
            }
            _ => raise(
                ErrorKind::ValueError,
                "Specify the variable for the function",
            ),
        },
        Some(x) => {
            syms.retain(|y| *y != x);
            x
        }
    };
    let domain = r.domain.unwrap_or_else(|| {
        let k = match func.has_cls(C::Float) {
            true => Dom::RR(53),
            false => Dom::QQ,
        };
        if syms.is_empty() {
            return k;
        }
        // (SymPy has the order of a set)
        sorted_default(&mut syms);
        domains::frac_field(&k, &syms)
    });
    let lenics = r.lenics.filter(|l| !matches!(l, Obj::None));
    let place = Place {
        x: &x,
        x0: r.x0,
        y0: r.y0,
        lenics_is_none: lenics.is_none(),
        lenics: lenics.filter(Obj::truthy).map(|l| py::index(&l)),
        domain: &domain,
        initcond: r.initcond,
    };
    // try to convert if the function is polynomial or rational
    if let Some(sol) = place.algebraic(func) {
        return sol;
    }
    if func.is_Function() {
        return place.function(func);
    }
    // iterate through the expression recursively
    let part = |e: &Expr| {
        let r = Request {
            x: Some(x.clone()),
            domain: Some(domain.clone()),
            initcond: false,
            ..Request::default()
        };
        expr_to_holonomic(e, r)
    };
    let args = func.args();
    let Some(first) = args.first() else {
        raise(ErrorKind::IndexError, "tuple index out of range");
    };
    let mut sol = part(first);
    if func.is_cls(C::Add) {
        for a in &args[1..] {
            sol = sol.add(&part(a).obj());
        }
    } else if func.is_cls(C::Mul) {
        for a in &args[1..] {
            sol = sol.mul(&part(a).obj());
        }
    } else if func.is_cls(C::Pow) {
        sol = sol.pow(&obj(&args[1]));
    }
    sol.0.set("x0", place.x0.clone());
    if place.known() {
        sol.0.set("y0", place.y0.clone());
    }
    if place.known() || !place.initcond || sol.y0().truthy() {
        return sol;
    }
    let ann = sol.annihilator();
    let order = place.order(&ann);
    let singular = place.singular(func, &ann, order);
    singular.unwrap_or_else(|| place.regular(func, &ann, order))
}
