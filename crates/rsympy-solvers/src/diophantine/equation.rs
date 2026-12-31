//! `DiophantineEquationType` and its subclasses.

use std::cell::{Cell, RefCell};
use std::ops::ControlFlow;
use std::rc::Rc;

use rsympy_core::compare;
use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::facts::Fact;
use rsympy_core::numbers::s;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::Args;
use rsympy_core::parsing::ext::{self, DefaultDict, PyObject};
use rsympy_core::symbol;
use rsympy_num::Int;

use super::pell::{
    base_solution_linear, descent, diop_DN, divisible, divisors, holzer, integer_symbol, odd,
    rational_pq, reconstruct, remove_gcd, sqf_normal, sqrt, sqrt_mod, three,
};
use super::solution_set::SolutionSet;
use super::sums::power_representation;
use super::transform::{
    check_param, diop_ternary, diop_ternary_normal, find_DN, transformation_to_DN, without_x_terms,
};
use super::value::{V, igcd, ilcm, isqrt, items, range, type_error};
use super::{
    diop_solve, diophantine, expand_force, integer_roots, integer_symbols, is_solution_quad,
    mexpand, total_degree,
};

thread_local! {
    static SOLVE_LEVELS: Cell<u32> = const { Cell::new(0) };
}

/// One level of `solve` calling itself with the variables interchanged, to
/// have a coefficient that isn't zero in front. When they all are (for
/// `x/y - 3`, whose terms no solver looks for), SymPy goes on until Python
/// gives up with a RecursionError; else a few levels are enough.
struct SolveLevel;

impl SolveLevel {
    const LIMIT: u32 = 40;

    fn enter() -> SolveLevel {
        let level = SOLVE_LEVELS.get() + 1;
        if level > Self::LIMIT {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        SOLVE_LEVELS.set(level);
        SolveLevel
    }
}

impl Drop for SolveLevel {
    fn drop(&mut self) {
        SOLVE_LEVELS.set(SOLVE_LEVELS.get() - 1);
    }
}

/// The classes, in the order of `all_diop_classes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Linear,
    Univariate,
    BinaryQuadratic,
    InhomogeneousTernaryQuadratic,
    HomogeneousTernaryQuadraticNormal,
    HomogeneousTernaryQuadratic,
    InhomogeneousGeneralQuadratic,
    HomogeneousGeneralQuadratic,
    GeneralSumOfSquares,
    GeneralPythagorean,
    CubicThue,
    GeneralSumOfEvenPowers,
}

const MODULE: &str = "sympy.solvers.diophantine.diophantine.";

/// `all_diop_classes`: kind, class, `name`.
static CLASSES: [(Kind, &str, &str); 12] = {
    macro_rules! class {
        ($kind:ident, $name:literal) => {
            (
                Kind::$kind,
                concat!("sympy.solvers.diophantine.diophantine.", stringify!($kind)),
                $name,
            )
        };
    }
    [
        class!(Linear, "linear"),
        class!(Univariate, "univariate"),
        class!(BinaryQuadratic, "binary_quadratic"),
        class!(
            InhomogeneousTernaryQuadratic,
            "inhomogeneous_ternary_quadratic"
        ),
        class!(
            HomogeneousTernaryQuadraticNormal,
            "homogeneous_ternary_quadratic_normal"
        ),
        class!(HomogeneousTernaryQuadratic, "homogeneous_ternary_quadratic"),
        class!(
            InhomogeneousGeneralQuadratic,
            "inhomogeneous_general_quadratic"
        ),
        class!(HomogeneousGeneralQuadratic, "homogeneous_general_quadratic"),
        class!(GeneralSumOfSquares, "general_sum_of_squares"),
        class!(GeneralPythagorean, "general_pythagorean"),
        class!(CubicThue, "cubic_thue"),
        class!(GeneralSumOfEvenPowers, "general_sum_of_even_powers"),
    ]
};

impl Kind {
    /// The kind whose class is called `name`.
    pub fn of_class(name: &str) -> Option<Kind> {
        let name = name.strip_prefix(MODULE).unwrap_or(name);
        CLASSES
            .iter()
            .find(|(_, c, _)| c.strip_prefix(MODULE) == Some(name))
            .map(|c| c.0)
    }

    fn entry(self) -> &'static (Kind, &'static str, &'static str) {
        CLASSES.iter().find(|c| c.0 == self).expect("in the table")
    }

    /// `cls.name`
    pub fn name(self) -> &'static str {
        self.entry().2
    }
}

/// An instance of one of the classes.
#[derive(Clone)]
pub struct Equation {
    pub kind: Kind,
    pub equation: Expr,
    /// The list (or what the caller gave).
    pub free_symbols: Obj,
    /// The `defaultdict`; looking up a missing key adds it.
    pub coeff: Rc<DefaultDict>,
    pub total_degree: i64,
    pub homogeneous: bool,
    pub homogeneous_order: bool,
    pub dimension: usize,
    /// `_parameters`
    pub parameters: RefCell<Obj>,
}

/// `list(sol)[0] if len(sol) > 0 else (None, None, None)`
fn unpack_sol(sol: &SolutionSet) -> (V, V, V) {
    match sol.first() {
        Some(v) => three(v),
        None => (V::NONE, V::NONE, V::NONE),
    }
}

/// `classify_diop(eq)`: the first class that matches.
pub fn classify(eq: &Expr) -> Equation {
    classify_known(eq).unwrap_or_else(|| {
        raise(
            ErrorKind::NotImplementedError,
            "This equation is not yet recognized or else has not been simplified \
             sufficiently to put it in a form recognized by diop_classify().",
        )
    })
}

/// `classify_diop`'s loop.
pub(super) fn classify_known(eq: &Expr) -> Option<Equation> {
    let mut c = Equation::new(Kind::Linear, eq, None);
    for (kind, ..) in CLASSES {
        c.kind = kind;
        if c.matches() {
            return Some(c);
        }
    }
    None
}

impl Equation {
    /// `cls(equation, free_symbols)`
    pub fn new(kind: Kind, equation: &Expr, free_symbols: Option<Obj>) -> Equation {
        let equation = expand_force(equation);
        let free_symbols = free_symbols.unwrap_or_else(|| {
            let mut v = equation.free_symbols();
            compare::sorted_default(&mut v);
            Obj::list(v.into_iter().map(Obj::Expr).collect())
        });
        if !free_symbols.truthy() {
            raise(
                ErrorKind::ValueError,
                "equation should have 1 or more free symbols",
            );
        }
        let coeff = equation.as_coefficients_dict(&[]);
        let coeff = DefaultDict::new(
            coeff
                .into_iter()
                .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
                .collect(),
        );
        if !coeff
            .0
            .borrow()
            .iter()
            .all(|(_, c)| V(c.clone()).int_valued())
        {
            type_error("Coefficients should be Integers");
        }
        let vars = items(&free_symbols);
        let has = |k: &V| coeff.0.borrow().iter().any(|(c, _)| V(c.clone()).equals(k));
        Equation {
            kind,
            total_degree: total_degree(&equation, &coeff),
            homogeneous: !has(&1.into()),
            homogeneous_order: !vars.iter().any(has),
            dimension: vars.len(),
            equation,
            free_symbols,
            coeff: Rc::new(coeff),
            parameters: RefCell::new(Obj::None),
        }
    }

    /// `cls(equation)` again: an instance that shares nothing.
    pub fn fresh(&self) -> Equation {
        Equation {
            coeff: Rc::new(DefaultDict::new(self.coeff.0.borrow().to_vec())),
            parameters: RefCell::new(Obj::None),
            ..self.clone()
        }
    }

    pub fn vars(&self) -> Vec<V> {
        items(&self.free_symbols)
    }

    /// The `(key, value)` pairs of `coeff`.
    fn terms(&self) -> Vec<(V, V)> {
        let c = self.coeff.0.borrow();
        c.iter()
            .map(|(k, v)| (V(k.clone()), V(v.clone())))
            .collect()
    }

    /// `self.matches()`
    pub fn matches(&self) -> bool {
        let is = |k: &V, f: fn(&Expr) -> bool| k.expr().is_some_and(f);
        let ternary = self.total_degree == 2 && self.dimension == 3;
        let general = self.total_degree == 2 && self.dimension >= 3;
        let any_mul = || self.terms().iter().any(|(k, _)| is(k, Expr::is_Mul));
        let all_one = || self.terms().iter().all(|(k, c)| k.equals(1) || c.equals(1));
        let normal = || {
            let terms = self.terms();
            let nonzero: Vec<&V> = terms
                .iter()
                .filter(|(_, c)| c.truthy())
                .map(|(k, _)| k)
                .collect();
            nonzero.len() == 3
                && self.vars().iter().all(|i| {
                    let sq = i.pow(2);
                    nonzero.iter().any(|k| k.equals(&sq))
                })
        };
        match self.kind {
            Kind::Linear => self.total_degree == 1,
            Kind::Univariate => self.dimension == 1,
            Kind::BinaryQuadratic => self.total_degree == 2 && self.dimension == 2,
            Kind::InhomogeneousTernaryQuadratic => {
                ternary && self.homogeneous && !self.homogeneous_order
            }
            Kind::HomogeneousTernaryQuadraticNormal => {
                ternary && self.homogeneous && self.homogeneous_order && normal()
            }
            Kind::HomogeneousTernaryQuadratic => {
                ternary && self.homogeneous && self.homogeneous_order && !normal()
            }
            Kind::InhomogeneousGeneralQuadratic => {
                general && (!self.homogeneous_order || (any_mul() && !self.homogeneous))
            }
            Kind::HomogeneousGeneralQuadratic => {
                general && self.homogeneous_order && any_mul() && self.homogeneous
            }
            Kind::GeneralSumOfSquares => {
                general && self.homogeneous_order && !any_mul() && all_one()
            }
            Kind::GeneralPythagorean => {
                if !general || !self.homogeneous_order || any_mul() || all_one() {
                    return false;
                }
                let terms = self.terms();
                if !terms
                    .iter()
                    .all(|(_, c)| rsympy_ntheory::is_square(&c.abs().as_int()))
                {
                    return false;
                }
                // all but one has the same sign
                // e.g. 4*x**2 + y**2 - 4*z**2
                let sum = terms.iter().fold(V::from(0), |a, (_, c)| a + c.sign());
                sum.abs().equals(self.dimension as i64 - 2)
            }
            Kind::CubicThue => self.total_degree == 3 && self.dimension == 2,
            Kind::GeneralSumOfEvenPowers => {
                let even = self.total_degree > 3 && self.total_degree % 2 == 0;
                even && self.terms().iter().all(|(k, _)| {
                    k.equals(1)
                        || k.expr().is_some_and(|e| {
                            e.is_Pow() && V::from(e.arg(1)).equals(self.total_degree)
                        })
                }) && all_one()
            }
        }
    }

    /// `self.n_parameters`
    pub fn n_parameters(&self) -> usize {
        match self.kind {
            Kind::GeneralPythagorean => self.dimension - 1,
            _ => self.dimension,
        }
    }

    /// `self.parameters`
    pub fn get_parameters(&self) -> Obj {
        if matches!(*self.parameters.borrow(), Obj::None) {
            let new = integer_symbols(&format!("t_:{}", self.n_parameters()));
            *self.parameters.borrow_mut() = new;
        }
        self.parameters.borrow().clone()
    }

    /// `self.pre_solve(parameters)`
    pub fn pre_solve(&self, parameters: Option<Obj>) {
        if !self.matches() {
            raise(
                ErrorKind::ValueError,
                format!(
                    "This equation does not match the {} equation type.",
                    self.kind.name()
                ),
            );
        }
        if let Some(p) = &parameters {
            let (want, got) = (self.n_parameters(), items(p).len());
            if want != got {
                raise(
                    ErrorKind::ValueError,
                    format!("Expected {want} parameter(s) but got {got}"),
                );
            }
        }
        *self.parameters.borrow_mut() = parameters.unwrap_or(Obj::None);
    }

    /// `coeff[key]`
    fn c(&self, key: &V) -> V {
        V(self.coeff.get(&key.0))
    }

    /// `self.solve(parameters, limit)`
    pub fn solve(&self, parameters: Option<Obj>, limit: Option<V>) -> Rc<SolutionSet> {
        let _level = SolveLevel::enter();
        Rc::new(match self.kind {
            Kind::Univariate => self.solve_univariate(parameters),
            Kind::Linear => self.solve_linear(parameters),
            Kind::BinaryQuadratic => self.solve_binary_quadratic(parameters),
            Kind::HomogeneousTernaryQuadraticNormal => self.solve_ternary_normal(parameters),
            Kind::HomogeneousTernaryQuadratic => self.solve_ternary(parameters),
            Kind::GeneralSumOfSquares | Kind::GeneralSumOfEvenPowers => {
                self.solve_powers(parameters, &limit.unwrap_or(1.into()))
            }
            Kind::GeneralPythagorean => self.solve_pythagorean(parameters),
            _ => raise(
                ErrorKind::NotImplementedError,
                format!("No solver has been written for {}.", self.kind.name()),
            ),
        })
    }

    fn result(&self) -> SolutionSet {
        SolutionSet::new(&self.free_symbols, &self.get_parameters())
    }

    fn solve_univariate(&self, parameters: Option<Obj>) -> SolutionSet {
        self.pre_solve(parameters);
        let result = self.result();
        for i in integer_roots(&self.equation, &self.vars()[0].s()) {
            result.add(&[i.into()]);
        }
        result
    }

    #[allow(non_snake_case)]
    fn solve_linear(&self, parameters: Option<Obj>) -> SolutionSet {
        self.pre_solve(parameters);
        let var = self.vars();
        let one = V::from(1);
        let has_one = self.terms().iter().any(|(k, _)| k.equals(1));
        // negate coeff[] because input is of the form: ax + by + c ==  0
        //                              but is used as: ax + by     == -c
        let mut c = if has_one { -self.c(&one) } else { 0.into() };
        let result = self.result();
        let params = result.parameters.clone();
        if var.len() == 1 {
            let (q, r) = c.divmod(&self.c(&var[0]));
            if !r.truthy() {
                result.add(&[q]);
            }
            return result;
        }
        // A and B hold the 'a' and 'b' of each of the n-1 bivariate
        // equations that the equation breaks down into
        let mut A: Vec<V> = var.iter().map(|v| self.c(v)).collect();
        let mut B: Vec<V> = vec![];
        let n = var.len();
        if n > 2 {
            B.push(igcd(&[&A[n - 2], &A[n - 1]]).into());
            A[n - 2] = A[n - 2].fdiv(&B[0]);
            A[n - 1] = A[n - 1].fdiv(&B[0]);
            for i in (1..n - 2).rev() {
                let gcd = V::from(igcd(&[&B[0], &A[i]]));
                B[0] = B[0].fdiv(&gcd);
                A[i] = A[i].fdiv(&gcd);
                B.insert(0, gcd);
            }
        }
        B.push(A[n - 1].clone());

        let mut solutions = vec![];
        for (Ai, Bi) in A.iter().zip(&B) {
            let (mut tot_x, mut tot_y) = (vec![], vec![]);
            let e = c.s();
            let args = if e.is_Add() {
                e.args().to_vec()
            } else {
                vec![e]
            };
            for arg in args {
                let (k, p, pnew) = if arg.is_Integer() {
                    // example: 5 -> k = 5
                    (arg, None, params[0].clone())
                } else {
                    // arg is a Mul or Symbol
                    // example: 3*t_1 -> k = 3
                    // example: t_0 -> k = 1
                    let (k, p) = arg.as_coeff_Mul(false);
                    let p = V::from(p);
                    let Some(at) = params.iter().position(|q| q.equals(&p)) else {
                        raise(ErrorKind::ValueError, "tuple.index(x): x not in tuple")
                    };
                    let pnew = params.get(at + 1).cloned().unwrap_or_else(|| {
                        raise(ErrorKind::IndexError, "tuple index out of range")
                    });
                    (k, Some(p), pnew)
                };
                let sol = base_solution_linear(&k.into(), Ai, Bi, Some(&pnew));
                let (sol_x, sol_y) = match (sol, p) {
                    (None, None) => return result,
                    (None, Some(_)) => {
                        // Add(None, ...)
                        raise(ErrorKind::SympifyError, "None")
                    }
                    (Some(sol), None) => sol,
                    (Some((x, y)), Some(p)) => {
                        // convert a + b*pnew -> a*p + b*pnew
                        let convert = |v: V| match v.expr() {
                            Some(e) if e.is_Add() => V::from(e.arg(0)) * &p + V::from(e.arg(1)),
                            _ => v,
                        };
                        (convert(x), convert(y))
                    }
                };
                tot_x.push(sol_x.s());
                tot_y.push(sol_y.s());
            }
            solutions.push(V::from(rsympy_core::add::add(tot_x)));
            c = rsympy_core::add::add(tot_y).into();
        }
        solutions.push(c);
        result.add(&solutions);
        result
    }

    #[allow(non_snake_case)]
    fn solve_binary_quadratic(&self, parameters: Option<Obj>) -> SolutionSet {
        self.pre_solve(parameters.clone());
        let var = self.vars();
        let (x, y) = (&var[0], &var[1]);
        let raw = [
            self.c(&x.pow(2)),
            self.c(&(x * y)),
            self.c(&y.pow(2)),
            self.c(x),
            self.c(y),
            self.c(&s::one().into()),
        ];
        let ints: Vec<V> = remove_gcd(&raw)
            .iter()
            .map(|i| V::from(i.as_int()))
            .collect();
        let [A, B, C, D, E, F] = &ints[..] else {
            unreachable!("six coefficients")
        };
        let result = self.result();
        let (t, u) = (&result.parameters[0].clone(), &result.parameters[1].clone());
        let swapped = |parameters: Obj| {
            let free = Obj::list(vec![y.0.clone(), x.0.clone()]);
            let other = Equation::new(Kind::BinaryQuadratic, &self.equation, Some(free));
            for soln in other.solve(Some(parameters), None).solutions() {
                let soln = items(&soln);
                result.add(&[soln[1].clone(), soln[0].clone()]);
            }
        };
        let tu = || Obj::list(vec![t.0.clone(), u.0.clone()]);

        let discr = B.pow(2) - 4 * A * C;
        // (1) Simple-Hyperbolic case: A = C = 0, B != 0
        // In this case equation can be converted to (Bx + E)(By + D) = DE - BF
        // We consider two cases; DE - BF = 0 and DE - BF != 0
        if A.equals(0) && C.equals(0) && !B.equals(0) {
            let de_bf = D * E - B * F;
            if de_bf.equals(0) {
                let (q, r) = E.divmod(B);
                if !r.truthy() {
                    result.add(&[-q, t.clone()]);
                }
                let (q, r) = D.divmod(B);
                if !r.truthy() {
                    result.add(&[t.clone(), -q]);
                }
            } else {
                let mut div = divisors(&de_bf);
                let minus: Vec<V> = div.iter().map(|d| -d).collect();
                div.extend(minus);
                for d in div {
                    let (x0, r) = (&d - E).divmod(B);
                    if r.truthy() {
                        continue;
                    }
                    let (q, r) = de_bf.divmod(&d);
                    if r.truthy() {
                        continue;
                    }
                    let (y0, r) = (q - D).divmod(B);
                    if !r.truthy() {
                        result.add(&[x0, y0]);
                    }
                }
            }
        }
        // (2) Parabolic case: B**2 - 4*A*C = 0
        // There are two subcases to be considered in this case.
        // sqrt(c)D - sqrt(a)E = 0 and sqrt(c)D - sqrt(a)E != 0
        else if discr.equals(0) {
            if A.equals(0) {
                swapped(tu());
            } else {
                let g = A.sign() * V::from(igcd(&[A, C]));
                let a = A.fdiv(&g);
                let c = C.fdiv(&g);
                // sign(B / A), a float
                let e = B.sign() * A.sign();
                let sqa = V::from(isqrt(&a));
                let sqc = V::from(isqrt(&c));
                let c_ = &e * &sqc * D - &sqa * E;
                if !c_.truthy() {
                    let z = V::from(symbol::symbol_with("z", &[(Fact::Real, true)]));
                    let eq = &sqa * &g * z.pow(2) + D * &z + &sqa * F;
                    for root in integer_roots(&eq.s(), &z.s()) {
                        let eq = &sqa * x + &e * &sqc * y - V::from(root);
                        let ans = items(&diop_solve(&eq.s(), &integer_symbol("t")));
                        let at = |i: usize| match ans.get(i) {
                            Some(v) => v.clone(),
                            None => raise(ErrorKind::IndexError, "tuple index out of range"),
                        };
                        result.add(&[at(0), at(1)]);
                    }
                } else if c.int_valued() {
                    let solve_x = |u: &V| {
                        -&e * &sqc * &g * &c_ * t.pow(2)
                            - (E + 2 * &e * &sqc * &g * u) * t
                            - (&e * &sqc * &g * u.pow(2) + E * u + &e * &sqc * F).fdiv(&c_)
                    };
                    let solve_y = |u: &V| {
                        &sqa * &g * &c_ * t.pow(2)
                            + (D + 2 * &sqa * &g * u) * t
                            + (&sqa * &g * u.pow(2) + D * u + &sqa * F).fdiv(&c_)
                    };
                    for z0 in range(0, &c_.abs()) {
                        // Check if the coefficients of y and x obtained are
                        // integers or not
                        if divisible(&(&sqa * &g * z0.pow(2) + D * &z0 + &sqa * F), &c_)
                            && divisible(
                                &(&e * &sqc * &g * z0.pow(2) + E * &z0 + &e * &sqc * F),
                                &c_,
                            )
                        {
                            result.add(&[solve_x(&z0), solve_y(&z0)]);
                        }
                    }
                }
            }
        }
        // (3) Method used when B**2 - 4*A*C is a square, is described in
        // p. 6 of the below paper by John P. Robertson.
        // https://web.archive.org/web/20160323033111/http://www.jpr2718.org/ax2p.pdf
        else if rsympy_ntheory::is_square(&discr.as_int()) {
            if !A.equals(0) {
                let r = &sqrt(&discr);
                let (u, v) = (&integer_symbol("u"), &integer_symbol("v"));
                let eq = mexpand(
                    &(4 * A * r * u * v
                        + 4 * A * D * (B * v + r * u + r * v - B * u)
                        + 2 * A * 4 * A * E * (u - v)
                        + 4 * A * r * 4 * A * F),
                );
                let solution = match diop_solve(&eq.s(), t) {
                    Obj::Set(v) => v,
                    _ => not_ported("BinaryQuadratic.solve: an equation that is not quadratic"),
                };
                for pair in solution.iter() {
                    let pair = items(pair);
                    let (s0, t0) = (&pair[0], &pair[1]);
                    let num = B * t0 + r * s0 + r * t0 - B * s0;
                    let four = 4 * A * r;
                    let x_0 = &V::from(num.s()) / &four;
                    let y_0 = &V::from((s0 - t0).s()) / &(2 * r);
                    let is_symbol = |v: &V| v.expr().is_some_and(Expr::is_Symbol);
                    let is_integer = |v: &V| v.expr().is_some_and(Expr::is_Integer);
                    if is_symbol(s0) || is_symbol(t0) {
                        let params = parameters.clone().unwrap_or(Obj::None);
                        let Some(ans) = check_param(&x_0, &y_0, &four, &params) else {
                            type_error("object of type 'NoneType' has no len()")
                        };
                        for a in ans.solutions() {
                            result.add(&items(&a));
                        }
                    } else if is_integer(&x_0)
                        && is_integer(&y_0)
                        && is_solution_quad(&var, &self.coeff, &x_0, &y_0)
                    {
                        result.add(&[x_0, y_0]);
                    }
                }
            } else {
                // Interchange x and y
                swapped(tu());
            }
        }
        // (4) B**2 - 4*A*C > 0 and B**2 - 4*A*C not a square or
        // B**2 - 4*A*C < 0
        else {
            self.solve_pell(&result, t);
        }
        result
    }

    /// Case (4) of `BinaryQuadratic.solve`.
    #[allow(non_snake_case)]
    fn solve_pell(&self, result: &SolutionSet, t: &V) {
        let var = self.vars();
        let (P, Q) = transformation_to_DN(&var, &self.coeff);
        let (D, N) = find_DN(&var, &self.coeff);
        let default_t = integer_symbol("t");
        let solns_pell = diop_DN(&D, &N, &default_t);
        let apply = |x: &V, y: &V| P.apply(&[x.s(), y.s()], &Q);
        let as_values = |v: Vec<Expr>| v.into_iter().map(V::from).collect::<Vec<V>>();
        if D.lt(0) {
            for (x0, y0) in &solns_pell {
                for x in [-x0, x0.clone()] {
                    for y in [-y0, y0.clone()] {
                        let s = as_values(apply(&x, &y));
                        if s.iter().all(|v| v.int().is_some()) {
                            let s: Vec<V> = s.iter().map(|v| v.as_int().into()).collect();
                            result.add(&s);
                        }
                    }
                }
            }
            return;
        }
        // In this case equation can be transformed into a Pell equation
        // (the order of this set does not matter)
        let negated: Vec<(V, V)> = solns_pell.iter().map(|(x, y)| (-x, -y)).collect();
        let solns_pell: Vec<(V, V)> = solns_pell.into_iter().chain(negated).collect();
        let a = diop_DN(&D, &1.into(), &default_t);
        let (T, U) = &a[0];
        let half = |e: V| &V::from(e.s()) / &V::from(2);
        let entries: Vec<V> = P.entries.iter().chain(&Q.entries).map(V::from).collect();
        let sq = sqrt(&D);
        if entries.iter().all(V::int_valued) {
            for (r, s) in &solns_pell {
                let a = (r + s * &sq) * (T + U * &sq).pow(t);
                let b = (r - s * &sq) * (T - U * &sq).pow(t);
                let x_n = mexpand(&half(&a + &b));
                let y_n = mexpand(&(&V::from((&a - &b).s()) / &(2 * &sq)));
                result.add(&as_values(apply(&x_n, &y_n)));
            }
            return;
        }
        let q: Vec<V> = entries
            .iter()
            .map(|e| V::from(e.expr().expect("a Rational").q()))
            .collect();
        let L = V::from(ilcm(&q.iter().collect::<Vec<_>>()));
        let mut k = 1;
        let (mut T_k, mut U_k) = (T.clone(), U.clone());
        while !((&T_k - 1) % &L).equals(0) || !(&U_k % &L).equals(0) {
            (T_k, U_k) = (&T_k * T + &D * &U_k * U, &T_k * U + &U_k * T);
            k += 1;
        }
        for (X, Y) in &solns_pell {
            let (mut X, mut Y) = (X.clone(), Y.clone());
            for _ in 0..k {
                if as_values(apply(&X, &Y)).iter().all(V::int_valued) {
                    let a = (&X + &sq * &Y) * (&T_k + &sq * &U_k).pow(t);
                    let b = (&X - &sq * &Y) * (&T_k - &sq * &U_k).pow(t);
                    let Xt = half(&a + &b);
                    let Yt = &V::from((&a - &b).s()) / &(2 * &sq);
                    result.add(&as_values(apply(&Xt, &Yt)));
                }
                (X, Y) = (&X * T + &D * U * &Y, &X * U + &Y * T);
            }
        }
    }

    #[allow(non_snake_case)]
    fn solve_ternary_normal(&self, parameters: Option<Obj>) -> SolutionSet {
        self.pre_solve(parameters);
        let var = self.vars();
        let sq = |i: usize| self.c(&var[i].pow(2));
        let (a, b, c) = (&sq(0), &sq(1), &sq(2));
        let ((sqf_of_a, sqf_of_b, sqf_of_c), (a_1, b_1, c_1), (a_2, b_2, c_2)) =
            sqf_normal(a, b, c);
        let A = -&a_2 * &c_2;
        let B = -&b_2 * &c_2;
        let result = self.result();
        // If following two conditions are satisfied then there are no
        // solutions
        if A.lt(0) && B.lt(0) {
            return result;
        }
        if sqrt_mod(&(-&b_2 * &c_2), &a_2).is_none()
            || sqrt_mod(&(-&c_2 * &a_2), &b_2).is_none()
            || sqrt_mod(&(-&a_2 * &b_2), &c_2).is_none()
        {
            return result;
        }
        let (z_0, x_0, y_0) = descent(&A, &B);
        let (z_0, q) = rational_pq(&z_0, &c_2.abs());
        let (x_0, y_0, z_0) = three(remove_gcd(&[x_0 * &q, y_0 * &q, z_0]));
        // Holzer reduction
        let (aa, ab, ac) = (&a_2.abs(), &b_2.abs(), &c_2.abs());
        let (x_0, y_0, z_0) = if a.sign().equals(b.sign()) {
            holzer(&x_0, &y_0, &z_0, aa, ab, ac)
        } else if a.sign().equals(c.sign()) {
            let (x, z, y) = holzer(&x_0, &z_0, &y_0, aa, ac, ab);
            (x, y, z)
        } else {
            let (y, z, x) = holzer(&y_0, &z_0, &x_0, ab, ac, aa);
            (x, y, z)
        };
        let x_0 = reconstruct(&b_1, &c_1, &x_0);
        let y_0 = reconstruct(&a_1, &c_1, &y_0);
        let z_0 = reconstruct(&a_1, &b_1, &z_0);
        let sq_lcm = V::from(ilcm(&[&sqf_of_a, &sqf_of_b, &sqf_of_c]));
        let scale = |x: V, by: &V| (x * &sq_lcm).fdiv(by).abs();
        result.add(&remove_gcd(&[
            scale(x_0, &sqf_of_a),
            scale(y_0, &sqf_of_b),
            scale(z_0, &sqf_of_c),
        ]));
        result
    }

    #[allow(non_snake_case)]
    fn solve_ternary(&self, parameters: Option<Obj>) -> SolutionSet {
        self.pre_solve(parameters);
        let var = self.vars();
        let (x, y, z) = (&var[0], &var[1], &var[2]);
        let coeff = &self.coeff;
        let c = |a: &V, b: &V| self.c(&(a * b));
        let sq = |a: &V| self.c(&a.pow(2));
        let result = self.result();
        // the solution with the variables a and b interchanged
        let swap = |i: usize, j: usize| {
            let mut var = var.clone();
            var.swap(i, j);
            let mut sol = <[V; 3]>::from(unpack_sol(&diop_ternary(&var, coeff)));
            sol.swap(i, j);
            <(V, V, V)>::from(sol)
        };

        // Equations of the form B*x*y + C*z*x + E*y*z = 0 and At least two
        // of the coefficients A, B, C are non-zero.
        // There are infinitely many solutions for the equation.
        // Ex: (0, 0, t), (0, t, 0), (t, 0, 0)
        // Equation can be re-written as y*(B*x + E*z) = -C*x*z and we can
        // find rather unobvious solutions. Set y = -C and B*x + E*z = x*z.
        // The latter can be solved by using methods for binary quadratic
        // diophantine equations. Let's select the solution which minimizes
        // |x| + |z|
        if !var.iter().any(|i| sq(i).truthy()) {
            if c(x, z).truthy() {
                let eq = c(x, y) * x + c(y, z) * z - x * z;
                let sols = diophantine(&eq.s(), &integer_symbol("t"), None, false);
                let s = smallest(&sols);
                result.add(&remove_gcd(&[s[0].clone(), -c(x, z), s[1].clone()]));
                return result;
            }
            let (x_0, y_0, z_0) = swap(0, 1);
            if !x_0.is_none() {
                result.add(&[x_0, y_0, z_0]);
            }
            return result;
        }

        let (x_0, y_0, z_0) = if sq(x).equals(0) {
            // If the coefficient of x is zero change the variables
            if sq(y).equals(0) {
                swap(0, 2)
            } else {
                swap(0, 1)
            }
        } else if c(x, y).truthy() || c(x, z).truthy() {
            // Apply the transformation x --> X - (B*y + C*z)/(2*A)
            let (A, B, C) = (&sq(x), &c(x, y), &c(x, z));
            let new = without_x_terms(coeff, x, y, z);
            let (x_0, y_0, z_0) = unpack_sol(&diop_ternary(&var, &new));
            if x_0.is_none() {
                return result;
            }
            let (p, q) = rational_pq(&(B * &y_0 + C * &z_0), &(2 * A));
            (x_0 * &q - p, y_0 * &q, z_0 * &q)
        } else if !c(z, y).equals(0) {
            if sq(y).equals(0) {
                if sq(z).equals(0) {
                    // Equations of the form A*x**2 + E*yz = 0.
                    let (b, a) = rational_pq(&-c(y, z), &sq(x));
                    (b.clone(), a, b)
                } else {
                    // Ax**2 + E*y*z + F*z**2  = 0
                    swap(0, 2)
                }
            } else {
                // A*x**2 + D*y**2 + E*y*z + F*z**2 = 0, C may be zero
                swap(0, 1)
            }
        } else {
            // Ax**2 + D*y**2 + F*z**2 = 0, C may be zero
            unpack_sol(&diop_ternary_normal(&var, coeff))
        };
        if x_0.is_none() {
            return result;
        }
        result.add(&remove_gcd(&[x_0, y_0, z_0]));
        result
    }

    /// `solve` of `GeneralSumOfSquares` and `GeneralSumOfEvenPowers`.
    fn solve_powers(&self, parameters: Option<Obj>, limit: &V) -> SolutionSet {
        self.pre_solve(parameters);
        let var = self.vars();
        let squares = self.kind == Kind::GeneralSumOfSquares;
        let mut p = V::from(2);
        if !squares {
            for (q, c) in self.terms() {
                if let Some(e) = q.expr().filter(|e| e.is_Pow() && c.truthy()) {
                    p = e.arg(1).into();
                }
            }
        }
        let n = -self.c(&1.into());
        let result = self.result();
        if n.lt(0) || limit.lt(1) {
            return result;
        }
        let negative: Vec<bool> = var
            .iter()
            .map(|x| x.s().is_nonpositive() == Some(true))
            .collect();
        let k = Int::from(var.len() as i64);
        let mut took = 0;
        let _ = power_representation(&n.as_int(), &p.as_int(), &k, squares, &mut |t| {
            let t: Vec<V> = t
                .into_iter()
                .zip(&negative)
                .map(|(j, minus)| if *minus { -V::from(j) } else { j.into() })
                .collect();
            result.add(&t);
            took += 1;
            if limit.equals(took) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        });
        result
    }

    #[allow(non_snake_case)]
    fn solve_pythagorean(&self, parameters: Option<Obj>) -> SolutionSet {
        self.pre_solve(parameters);
        let var = self.vars();
        let n = self.dimension;
        let sq = |i: usize| self.c(&var[i].pow(2));
        if (sq(0).sign() + sq(1).sign() + sq(2).sign()).lt(0) {
            for (_, c) in self.coeff.0.borrow_mut().iter_mut() {
                *c = (-V(c.clone())).0;
            }
        }
        let result = self.result();
        let mut index = 0;
        for i in 0..n {
            if sq(i).sign().equals(-1) {
                index = i;
            }
        }
        let m = &result.parameters;
        let ith = m.iter().fold(V::from(0), |a, m_i| a + m_i.pow(2));
        let mut sol = vec![&ith - 2 * m[n - 2].pow(2)];
        sol.extend((0..n - 2).map(|i| 2 * &m[i] * &m[n - 2]));
        sol.insert(index, ith);
        let mut lcm = V::from(1);
        for i in 0..n {
            if i == index || (index > 0 && i == 0) || (index == 0 && i == 1) {
                lcm = ilcm(&[&lcm, &sqrt(&sq(i).abs())]).into();
            } else {
                let s = sqrt(&sq(i));
                let s = if odd(&s) { s } else { s.fdiv(2) };
                lcm = ilcm(&[&lcm, &s]).into();
            }
        }
        for (i, x) in sol.iter_mut().enumerate() {
            *x = &(&lcm * &*x) / &sqrt(&sq(i).abs());
        }
        result.add(&sol);
        result
    }

    pub(super) fn read(class: &str, text: &str) -> Option<Obj> {
        let kind = Kind::of_class(class)?;
        let (_, base, attributes) = ext::parse_new(text)?;
        let names: Vec<&str> = attributes.iter().map(|(k, _)| k.as_str()).collect();
        if !matches!(base, Obj::None) || names != ATTRIBUTES {
            return None;
        }
        let v: Vec<Obj> = attributes.into_iter().map(|(_, v)| v).collect();
        let Obj::Py(coeff) = &v[2] else { return None };
        let coeff = coeff.as_any().downcast_ref::<DefaultDict>()?;
        let int = |o: &Obj| V(o.clone()).int()?.as_i64();
        let bool = |o: &Obj| match o {
            Obj::Bool(b) => Some(*b),
            _ => None,
        };
        Some(Obj::Py(Rc::new(Equation {
            kind,
            equation: v[0].as_expr()?.clone(),
            free_symbols: v[1].clone(),
            coeff: Rc::new(DefaultDict::new(coeff.0.borrow().to_vec())),
            total_degree: int(&v[3])?,
            homogeneous: bool(&v[4])?,
            homogeneous_order: bool(&v[5])?,
            dimension: int(&v[6])? as usize,
            parameters: RefCell::new(v[7].clone()),
        })))
    }
}

/// `min(sols, key=lambda r: abs(r[0]) + abs(r[1]))`: of equal ones, the
/// first in the set's order.
fn smallest(sols: &super::value::TupleSet) -> Vec<V> {
    let keyed: Vec<(V, Vec<V>)> = sols
        .iter()
        .map(|r| {
            let r = items(r);
            (r[0].abs() + r[1].abs(), r)
        })
        .collect();
    let Some(first) = keyed.first() else {
        raise(ErrorKind::ValueError, "min() iterable argument is empty")
    };
    if sols.ordered || keyed.len() == 1 {
        let min = keyed[1..]
            .iter()
            .fold(first, |min, r| if r.0.lt(&min.0) { r } else { min });
        return min.1.clone();
    }
    // The order depends on the hash seed: only a solution that is smaller
    // than every other one is SymPy's answer.
    let smaller = |a: &V, b: &V| {
        rsympy_core::error::catch_kind(ErrorKind::TypeError, || a.lt(b)) == Some(true)
    };
    keyed
        .iter()
        .enumerate()
        .find(|(i, r)| {
            keyed
                .iter()
                .enumerate()
                .all(|(j, o)| *i == j || smaller(&r.0, &o.0))
        })
        .map(|(_, r)| r.1.clone())
        .unwrap_or_else(|| {
            not_ported("a smallest solution that depends on the order of a set of expressions")
        })
}

const ATTRIBUTES: [&str; 8] = [
    "equation",
    "free_symbols",
    "coeff",
    "total_degree",
    "homogeneous",
    "homogeneous_order",
    "dimension",
    "_parameters",
];

impl PyObject for Equation {
    fn class(&self) -> &'static str {
        self.kind.entry().1
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        let attributes = ATTRIBUTES
            .iter()
            .map(|name| (*name, self.attribute(name).expect("an attribute")))
            .collect();
        ext::new_text(self.class(), &Obj::None, attributes, &mut 1)
    }

    fn eq(&self, other: &Obj) -> bool {
        // (object.__eq__)
        matches!(other, Obj::Py(o) if std::ptr::addr_eq(o.as_any(), self.as_any()))
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        let int = |i: usize| Obj::Int(Int::from(i as i64));
        Some(match name {
            "equation" => Obj::Expr(self.equation.clone()),
            "free_symbols" => self.free_symbols.clone(),
            "coeff" => Obj::Py(self.coeff.clone()),
            "total_degree" => Obj::Int(Int::from(self.total_degree)),
            "homogeneous" => Obj::Bool(self.homogeneous),
            "homogeneous_order" => Obj::Bool(self.homogeneous_order),
            "dimension" => int(self.dimension),
            "_parameters" => self.parameters.borrow().clone(),
            "parameters" => self.get_parameters(),
            "n_parameters" => int(self.n_parameters()),
            "name" => Obj::str(self.kind.name()),
            _ => return None,
        })
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
        match name {
            "matches" => {
                args.bind::<0>([], 0);
                Obj::Bool(self.matches())
            }
            "pre_solve" => {
                let [p] = args.bind(["parameters"], 0);
                self.pre_solve(given(p));
                Obj::None
            }
            "solve" => {
                let [p, limit] = args.bind(["parameters", "limit"], 0);
                Obj::Py(self.solve(given(p), limit.map(V)))
            }
            _ => not_ported(format!("{}.{name}", self.class())),
        }
    }
}
