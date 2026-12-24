//! `sympy.core.numbers.comp` and `all_close`: whether numbers, or the numbers
//! in two expressions, agree in their digits.

use rsympy_mpf::prec_to_dps;

use crate::error::{ErrorKind, raise};
use crate::evalf::pure_complex;
use crate::expr::Expr;
use crate::generated::Tag;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, strict, sympify, v};
use crate::py::PyDict;

/// `pure_complex(v, or_real)` for any Python value.
fn complex_parts(x: &V, or_real: bool) -> Option<(Expr, Expr)> {
    pure_complex(&x.expr(), or_real)
}

/// `comp(z1, z2, tol=None)`.
pub(crate) fn comp(mut a: Args) -> Obj {
    let [z1, z2, tol] = a.bind(["z1", "z2", "tol"], 2);
    let (z1, z2) = (z1.expect("required"), z2.expect("required"));
    run(V(z1), V(z2), V(tol.unwrap_or(Obj::None))).0
}

fn run(z1: V, z2: V, tol: V) -> V {
    if let Obj::Str(text) = &z2.0 {
        let number = sympify(&z1.0);
        if !matches!(&number.0, Obj::Expr(e) if pure_complex(e, true).is_some()) {
            raise(
                ErrorKind::ValueError,
                "when z2 is a str z1 must be a Number",
            );
        }
        return v(z1.str() == **text);
    }
    let (z1, z2) = if z1.truthy() { (z1, z2) } else { (z2, z1) };
    if !z1.truthy() {
        return v(true);
    }
    if !tol.truthy() {
        if matches!(tol.0, Obj::Str(_)) {
            return v(z1.str() == z2.str());
        }
        if tol.is_none() {
            return digits(sympify(&z1.0), sympify(&z2.0));
        }
    }
    let abs = |x: V| call("builtins.abs", args![x], vec![]);
    let diff = abs(&z1 - &z2);
    let az1 = abs(z1);
    if z2.truthy() && az1.cmp(">", 1) {
        (diff / az1).op("<=", tol)
    } else {
        diff.op("<=", tol)
    }
}

/// The branch without a tolerance.
fn digits(mut a: V, mut b: V) -> V {
    let number = |x: &V| x.attr("is_number").truthy();
    if !number(&a) || !number(&b) {
        raise(ErrorKind::ValueError, "expecting 2 numbers");
    }
    // the precisions of a.atoms(Float)
    let precisions = |x: &V| -> Vec<i64> {
        let floats = x.expr().atoms_where(|e| e.is_Float());
        floats.iter().map(precision).collect()
    };
    let (mut fa, mut fb) = (precisions(&a), precisions(&b));
    if fa.is_empty() && fb.is_empty() {
        // no floats -- compare exactly
        return v(a == b);
    }
    let rounded = |x: &V, p: &[i64]| {
        let p = p.iter().min().expect("a Float");
        x.m("n", args![prec_to_dps(*p)])
    };
    // get a to be pure_complex
    let mut ca = None;
    for _ in 0..2 {
        ca = complex_parts(&a, true);
        if ca.is_none() {
            if !fa.is_empty() {
                a = rounded(&a, &fa);
                ca = complex_parts(&a, true);
                break;
            }
            std::mem::swap(&mut fa, &mut fb);
            std::mem::swap(&mut a, &mut b);
        }
    }
    let mut cb = complex_parts(&b, false);
    if cb.is_none() && !fb.is_empty() {
        b = rounded(&b, &fb);
        cb = complex_parts(&b, true);
    }
    if let (Some(ca), Some(cb)) = (&ca, &cb)
        && (ca.1.truthy() || cb.1.truthy())
    {
        let none = || V(Obj::None);
        let same = |x: &Expr, y: &Expr| run(v(x), v(y), none()).truthy();
        return v(same(&ca.0, &cb.0) && same(&ca.1, &cb.1));
    }
    let (ea, eb) = (a.expr(), b.expr());
    let of = |e: &Expr| match e {
        e if e.is_Float() => Some(precision(e)),
        // Number._prec
        e if e.is_a(Tag::Number) => Some(15),
        _ => None,
    };
    let Some(p) = of(&ea) else {
        crate::error::raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '_prec'", ea.class_name()),
        );
    };
    // getattr(b, '_prec', a._prec)
    let p = p.min(of(&eb).unwrap_or(p));
    let tol = v(10).pow(prec_to_dps(p));
    let x = f("Abs", args![a - b]) * tol;
    v(call("builtins.int", args![x], vec![]).cmp("<=", 5))
}

/// `x._prec` of a Float.
fn precision(e: &Expr) -> i64 {
    e.as_float().expect("a Float").1
}

/// `all_close(expr1, expr2, rtol=1e-5, atol=1e-8)`.
pub(crate) fn all_close(mut a: Args) -> Obj {
    let [x, y, rtol, atol] = a.bind(["expr1", "expr2", "rtol", "atol"], 2);
    let tolerance = Tolerance {
        rtol: V(rtol.unwrap_or(Obj::Float(1e-5))),
        atol: V(atol.unwrap_or(Obj::Float(1e-8))),
    };
    Obj::Bool(tolerance.objects(&x.expect("required"), &y.expect("required")))
}

struct Tolerance {
    rtol: V,
    atol: V,
}

impl Tolerance {
    /// `_all_close(obj1, obj2)`.
    fn objects(&self, x: &Obj, y: &Obj) -> bool {
        let all = |x: &[Obj], y: &[Obj]| {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| self.objects(x, y))
        };
        match (x, y) {
            (Obj::List(x), Obj::List(y)) => all(&x.borrow(), &y.borrow()),
            (Obj::Tuple(x), Obj::Tuple(y)) => all(x, y),
            _ => self.exprs(&strict(x).expr(), &strict(y).expr()),
        }
    }

    /// `_all_close_expr(expr1, expr2)`.
    fn exprs(&self, x: &Expr, y: &Expr) -> bool {
        let num = |e: &Expr| e.is_Rational() || e.is_Float();
        if num(x) != num(y) {
            return false;
        }
        if num(x) {
            return self.numbers(x, y);
        }
        if [x, y].iter().any(|e| e.is_Add() || e.is_Mul()) {
            return self.terms(x, y);
        }
        if x.is_a(crate::generated::Tag::AppliedUndef)
            || y.is_a(crate::generated::Tag::AppliedUndef)
        {
            crate::error::not_ported("all_close of undefined functions");
        }
        x.cls() == y.cls()
            && x.args().len() == y.args().len()
            && x.args().iter().zip(y.args()).all(|(x, y)| self.exprs(x, y))
    }

    /// `_close_num(num1, num2)`.
    fn numbers(&self, x: &Expr, y: &Expr) -> bool {
        let abs = |x: V| call("builtins.abs", args![x], vec![]);
        abs(v(x) - y).cmp("<=", &self.atol + &self.rtol * abs(v(y)))
    }

    /// `_all_close_ac(expr1, expr2)`: compares sums and products by the
    /// coefficients of their terms.
    fn terms(&self, x: &Expr, y: &Expr) -> bool {
        if !x.is_Mul() && !y.is_Mul() {
            let (c1, c2) = (x.as_coefficients_dict(&[]), y.as_coefficients_dict(&[]));
            // this test will assure that the key of 1 is in
            // each dict and that they have equal values
            let one = crate::numbers::s::one();
            let zero = crate::numbers::s::zero();
            let constant = |d: &PyDict<Expr, Expr>| d.get(&one).unwrap_or(&zero).clone();
            let (k1, k2) = (constant(&c1), constant(&c2));
            if !self.numbers(&k1, &k2) {
                return false;
            }
            // (reading the key 1 has put it in both)
            let length =
                |d: &PyDict<Expr, Expr>| d.iter().count() + usize::from(d.get(&one).is_none());
            if length(&c1) != length(&c2) {
                return false;
            }
            for (k, c) in c1.iter() {
                if c2.get(k).is_some_and(|d| !self.numbers(c, d)) {
                    return false;
                }
            }
            // the terms that are not in both might have Floats in a factor
            for (k1, c) in c1.iter().filter(|(k, _)| **k != one) {
                if c2.get(k1).is_some() {
                    continue;
                }
                let close = c2
                    .iter()
                    .filter(|(k, _)| **k != one && c1.get(k).is_none())
                    .find(|(k2, _)| self.exprs(k1, k2));
                if !close.is_some_and(|(_, d)| self.numbers(c, d)) {
                    return false;
                }
            }
            return true;
        }
        // as_coeff_mul automatically will supply coeff of 1
        let split = |e: &Expr| {
            if e.is_Mul() {
                crate::mul::as_coeff_mul(e, false)
            } else if e.is_Number() {
                (e.clone(), vec![])
            } else {
                (crate::numbers::s::one(), vec![e.clone()])
            }
        };
        let ((c1, e1), (c2, e2)) = (split(x), split(y));
        if !self.numbers(&c1, &c2) {
            return false;
        }
        let without = |a: &[Expr], b: &[Expr]| -> Vec<Expr> {
            a.iter().filter(|x| !b.contains(x)).cloned().collect()
        };
        let (s1, s2) = (without(&e1, &e2), without(&e2, &e1));
        if s1.is_empty() {
            return true;
        }
        if !s1
            .iter()
            .chain(&s2)
            .any(|e| e.has_cls(crate::generated::ClassId::Float))
        {
            return false;
        }
        // factors might not be matching, e.g.
        // x != x**1.0, exp(x) != exp(1.0*x), etc...
        let pairs = |s: &[Expr]| -> Vec<(Expr, Expr)> {
            crate::compare::ordered(s.to_vec())
                .iter()
                .map(Expr::as_base_exp)
                .collect()
        };
        let (s1, s2) = (pairs(&s1), pairs(&s2));
        let mut unmatched: Vec<usize> = (0..s1.len()).collect();
        for (b1, e1) in &s1 {
            let found = unmatched.iter().position(|&i| {
                let Some((b2, e2)) = s2.get(i) else {
                    raise(ErrorKind::IndexError, "list index out of range")
                };
                self.exprs(b1, b2) && self.exprs(e1, e2)
            });
            match found {
                Some(i) => drop(unmatched.remove(i)),
                None => return false,
            }
        }
        unmatched.is_empty()
    }
}
