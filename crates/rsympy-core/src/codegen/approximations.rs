//! `sympy.codegen.approximations`: `SumApprox` and `SeriesApprox`, which
//! trade precision for speed.

use std::cell::RefCell;

use crate::codegen::rewriting::Optimization;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::exprtools::{py_ge, py_gt, py_le, py_lt};
use crate::functions::abs;
use crate::generated::Tag;
use crate::matching::replace_where;
use crate::numbers::s;
use crate::ops;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{self, sympify_expr};
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;

/// `bounds`: expressions and the lowest and highest value of each.
/// (Python numbers as SymPy ones: they are only compared.)
pub type Bounds = PyDict<Expr, (Expr, Expr)>;

/// `SumApprox(bounds, reltol)`: neglects small terms of sums.
pub struct SumApprox {
    /// Bounds that are found are added.
    pub bounds: RefCell<Bounds>,
    pub reltol: Expr,
}

impl Optimization for SumApprox {
    fn value(&self, add: &Expr) -> Option<Expr> {
        Some(SumApprox::value(self, add))
    }

    fn apply(&self, expr: &Expr) -> Expr {
        replace_where(&super::factor(expr), &Expr::is_Add, &|arg| self.value(arg))
    }
}

impl SumApprox {
    fn bound(&self, e: &Expr) -> Option<(Expr, Expr)> {
        self.bounds.borrow().get(e).cloned()
    }

    pub fn value(&self, add: &Expr) -> Expr {
        for term in add.args() {
            if term.is_number() || self.bound(term).is_some() {
                continue;
            }
            let free = term.free_symbols();
            let [fs] = free.as_slice() else {
                continue;
            };
            let Some((lo, hi)) = self.bound(fs) else {
                continue;
            };
            let at = |x: &Expr| term.subs(fs, x);
            let found = if is_monotonic(term, &lo, &hi, fs, true) {
                (at(&lo), at(&hi))
            } else if is_monotonic(term, &lo, &hi, fs, false) {
                (at(&hi), at(&lo))
            } else {
                return add.clone();
            };
            self.bounds.borrow_mut().insert(term.clone(), found);
        }

        let bounds: Option<Vec<(Expr, Expr)>> = add
            .args()
            .iter()
            .map(|term| {
                if term.is_number() {
                    Some((term.clone(), term.clone()))
                } else {
                    self.bound(term)
                }
            })
            .collect();
        let Some(bounds) = bounds else {
            return add.clone();
        };
        let zero = s::zero();
        let mut largest_abs_guarantee = s::zero();
        for (lo, hi) in &bounds {
            if py_le(lo, &zero) && py_le(&zero, hi) {
                continue;
            }
            let (lo, hi) = (abs(lo), abs(hi));
            let least = if py_lt(&hi, &lo) { hi } else { lo };
            if py_gt(&least, &largest_abs_guarantee) {
                largest_abs_guarantee = least;
            }
        }
        let threshold = ops::mul(&largest_abs_guarantee, &self.reltol);
        let mut new_terms = Vec::new();
        for (term, (lo, hi)) in add.args().iter().zip(&bounds) {
            let (lo, hi) = (abs(lo), abs(hi));
            let most = if py_gt(&hi, &lo) { hi } else { lo };
            if py_ge(&most, &threshold) {
                new_terms.push(term.clone());
            }
        }
        add.func(new_terms)
    }
}

/// `is_increasing(term, Interval(lo, hi), symbol)`, or `is_decreasing`.
fn is_monotonic(term: &Expr, lo: &Expr, hi: &Expr, symbol: &Expr, increasing: bool) -> bool {
    use crate::calculus::singularities::{is_decreasing, is_increasing};
    let interval = crate::sets::interval_with(lo, hi, false, false);
    let answer = match increasing {
        true => is_increasing(term, &interval, Some(symbol)),
        false => is_decreasing(term, &interval, Some(symbol)),
    };
    answer == Some(true)
}

/// `SeriesApprox(bounds, reltol, max_order, n_point_checks)`: functions of
/// one symbol as a series. The bounds are Python numbers or expressions.
pub struct SeriesApprox {
    pub bounds: PyDict<Expr, (Obj, Obj)>,
    pub reltol: f64,
    pub max_order: i64,
    pub n_point_checks: i64,
}

impl SeriesApprox {
    /// `_prec`: the digits of `reltol`.
    pub fn prec(reltol: f64) -> i64 {
        (-reltol.log10()).ceil() as i64
    }

    /// `__init__`'s check.
    pub fn check_points(n_point_checks: i64) {
        if n_point_checks.rem_euclid(2) == 1 {
            raise(
                ErrorKind::ValueError,
                "Checking the solution at expansion point is not helpful",
            );
        }
    }

    fn value(&self, fexpr: &Expr) -> Expr {
        let free = fexpr.free_symbols();
        let [symb] = free.as_slice() else {
            return fexpr.clone();
        };
        let Some((lo, hi)) = self.bounds.get(symb).cloned() else {
            return fexpr.clone();
        };
        let float = crate::numbers::float_from_f64;
        let int = |i: i64| Obj::Int(i.into());
        let binop = |op, a: &Obj, b: &Obj| eval::binop(op, a, b);
        let sum = binop(Kind::Add, &lo, &hi);
        let x0 = sympify_expr(&binop(Kind::Div, &sum, &int(2)));
        let mut cheapest = None;
        for n in (1..=self.max_order + 1).rev() {
            let series = crate::series::expr::series;
            let (zero, by) = (s::zero(), Some(symb));
            let fseri = series(fexpr, by, &x0, n, "+", None, &zero);
            let fseri = crate::series::expr::remove_o(&fseri);
            let good = (0..self.n_point_checks).all(|i| {
                // lo + i*(hi - lo)/(n_point_checks - 1)
                let width = binop(Kind::Mult, &int(i), &binop(Kind::Sub, &hi, &lo));
                let step = binop(Kind::Div, &width, &int(self.n_point_checks - 1));
                let x = sympify_expr(&binop(Kind::Add, &lo, &step));
                let at = crate::matching::Repl::from_iter([(symb.clone(), x)]);
                let (val, reference) = (fseri.xreplace(&at), fexpr.xreplace(&at));
                let error = ops::sub(&s::one(), &ops::div(&val, &reference));
                let error = crate::evalf::evalf(&error, SeriesApprox::prec(self.reltol));
                !py_gt(&abs(&error), &float(self.reltol))
            });
            if !good {
                break;
            }
            cheapest = Some(fseri);
        }
        cheapest.unwrap_or_else(|| fexpr.clone())
    }
}

impl Optimization for SeriesApprox {
    fn value(&self, fexpr: &Expr) -> Option<Expr> {
        Some(SeriesApprox::value(self, fexpr))
    }

    fn apply(&self, expr: &Expr) -> Expr {
        // (isinstance(expr, UndefinedFunction) is false for every
        // expression)
        let query = |e: &Expr| e.is_Function() && e.is_a(Tag::Expr) && e.args().len() == 1;
        replace_where(&super::factor(expr), &query, &|arg| self.value(arg))
    }
}
