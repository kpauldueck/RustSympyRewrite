//! `sympy.assumptions.refine`.

use crate::assume::fuzzy_not;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{self, HintValue, Hints};
use crate::generated::ClassId::{
    EvenPredicate as Even, ImaginaryPredicate as Imaginary, IntegerPredicate as Integer,
    NegativePredicate as Negative, OddPredicate as Odd, PositivePredicate as Positive,
    RealPredicate as Real, ZeroPredicate as Zero,
};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::and;
use crate::matrices::expressions as mex;
use crate::numbers::s;
use crate::ops;

use super::{ask, q};

fn yes(p: C, x: &Expr, a: &Expr) -> bool {
    ask(&q(p, x), a) == Some(true)
}

fn call(cls: C, x: &Expr) -> Expr {
    functions::call(cls, vec![x.clone()])
}

/// `refine(expr, assumptions)`.
pub fn refine(expr: &Expr, assumptions: &Expr) -> Expr {
    let mut expr = expr.clone();
    if !expr.is_Atom() {
        let args = expr.args().iter().map(|a| refine(a, assumptions)).collect();
        expr = if super::is_applied(&expr) {
            super::new_applied(expr.cls(), args)
        } else {
            expr.func(args)
        };
    }
    if expr.is_a(Tag::Predicate) {
        return expr;
    }
    if let Some(r) = eval_refine(&expr, assumptions) {
        return r;
    }
    let new = match expr.cls() {
        C::Abs => refine_abs(&expr, assumptions),
        C::Pow => refine_pow(&expr, assumptions),
        C::Atan2 => refine_atan2(&expr, assumptions),
        C::Re => refine_re(&expr, assumptions),
        C::Im => refine_im(&expr, assumptions),
        C::Arg => refine_arg(&expr, assumptions),
        C::Sign => Some(refine_sign(&expr, assumptions)),
        C::MatrixElement => refine_matrix_element(&expr, assumptions),
        C::MatDeterminant => refine_determinant(&expr, assumptions),
        C::MatInverse => refine_inverse(&expr, assumptions),
        C::MatTranspose => Some(refine_transpose(&expr, assumptions)),
        C::MatMul => Some(refine_mat_mul(&expr, assumptions)),
        _ => return expr,
    };
    match new {
        None => expr,
        Some(n) if n == expr => expr,
        Some(n) if !n.is_a(Tag::Expr) => n,
        Some(n) => refine(&n, assumptions),
    }
}

/// The handler of a class, `refine_Pow` and its kind; it gives `None` where
/// there is nothing to refine.
pub fn handler(name: &str) -> Option<fn(&Expr, &Expr) -> Option<Expr>> {
    Some(match name {
        "refine_abs" => refine_abs,
        "refine_Pow" => refine_pow,
        "refine_atan2" => refine_atan2,
        "refine_re" => refine_re,
        "refine_im" => refine_im,
        "refine_arg" => refine_arg,
        "refine_sign" => |e, a| Some(refine_sign(e, a)),
        "refine_Determinant" => refine_determinant,
        "refine_Inverse" => refine_inverse,
        "refine_MatMul" => |e, a| Some(refine_mat_mul(e, a)),
        "refine_Transpose" => |e, a| Some(refine_transpose(e, a)),
        "refine_matrixelement" => refine_matrix_element,
        _ => return None,
    })
}

/// `expr._eval_refine(assumptions)`.
fn eval_refine(e: &Expr, a: &Expr) -> Option<Expr> {
    if let Some(r) = crate::parsing::pyrun::nodes::own_expr(
        e,
        "_eval_refine",
        vec![crate::parsing::Obj::Expr(a.clone())],
    ) {
        return r;
    }
    if e.is_a(Tag::Symbol) {
        return Some(e.clone());
    }
    // Boolean._eval_refine
    if e.is_a(Tag::Boolean) {
        return ask(e, a).map(|b| if b { s::true_() } else { s::false_() });
    }
    match e.cls() {
        C::Pow => {
            let (b, x) = e.as_base_exp();
            if yes(Integer, &x, a) && b.could_extract_minus_sign() {
                if yes(Even, &x, a) {
                    return Some(ops::pow(&ops::neg(&b), &x));
                } else if yes(Odd, &x, a) {
                    return Some(ops::neg(&ops::pow(&ops::neg(&b), &x)));
                }
            }
            None
        }
        C::Exp => {
            let arg = e.arg(0);
            if !arg.is_Mul() {
                return None;
            }
            let i = s::imaginary_unit();
            let ioo = ops::mul(&i, &s::infinity());
            if *arg == ioo || *arg == ops::neg(&ioo) {
                return Some(s::nan());
            }
            let coeff = arg
                .as_coefficient(&ops::mul(&s::pi(), &i))
                .filter(Expr::truthy)?;
            let is = |p: C, x: &Expr| yes(p, x, &s::true_());
            if !is(Integer, &ops::mul(&Expr::integer(2), &coeff)) {
                return None;
            }
            let half = ops::add(&coeff, &s::half());
            if is(Even, &coeff) {
                Some(s::one())
            } else if is(Odd, &coeff) {
                Some(s::negative_one())
            } else if is(Even, &half) {
                Some(ops::neg(&i))
            } else if is(Odd, &half) {
                Some(i)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `refine_abs(expr, assumptions)`.
fn refine_abs(e: &Expr, a: &Expr) -> Option<Expr> {
    let arg = e.arg(0);
    if yes(Real, arg, a) && fuzzy_not(ask(&q(Negative, arg), a)) == Some(true) {
        // if it's nonnegative
        return Some(arg.clone());
    }
    if yes(Negative, arg, a) {
        return Some(ops::neg(arg));
    }
    // arg is Mul
    if !arg.is_Mul() {
        return None;
    }
    let (mut non_abs, mut in_abs) = (Vec::new(), Vec::new());
    for x in arg.args() {
        let r = refine(&call(C::Abs, x), a);
        if r.is_cls(C::Abs) {
            in_abs.push(r.arg(0).clone());
        } else {
            non_abs.push(r);
        }
    }
    Some(ops::mul(
        &crate::mul::mul(non_abs),
        &call(C::Abs, &crate::mul::mul(in_abs)),
    ))
}

/// `refine_Pow(expr, assumptions)`.
fn refine_pow(e: &Expr, a: &Expr) -> Option<Expr> {
    let (b, x) = (e.arg(0), e.arg(1));
    let abs = |v: &Expr| call(C::Abs, v);
    if b.is_cls(C::Abs) && yes(Real, b.arg(0), a) && yes(Even, x, a) {
        return Some(ops::pow(b.arg(0), x));
    }
    if !yes(Real, b, a) {
        return None;
    }
    if b.is_number() {
        if yes(Even, x, a) {
            return Some(ops::pow(&abs(b), x));
        }
        if yes(Odd, x, a) {
            return Some(ops::mul(&call(C::Sign, b), &ops::pow(&abs(b), x)));
        }
    }
    if x.is_Rational() && b.is_Pow() {
        return Some(ops::pow(&abs(b.arg(0)), &ops::mul(b.arg(1), x)));
    }
    if !b.is_cls(C::NegativeOne) || !x.is_Add() {
        return None;
    }
    let mut expr = e.clone();
    // For powers of (-1) we can remove
    //  - even terms
    //  - pairs of odd terms
    //  - a single odd term + 1
    //  - A numerical constant N can be replaced with mod(N,2)
    let (coeff, terms) = x.as_coeff_add();
    let mut terms: Vec<Expr> = terms.into_iter().fold(Vec::new(), |mut v, t| {
        if !v.contains(&t) {
            v.push(t);
        }
        v
    });
    let initial = terms.len();
    let (mut even, mut odd) = (Vec::new(), Vec::new());
    for t in &terms {
        if yes(Even, t, a) {
            even.push(t.clone());
        } else if yes(Odd, t, a) {
            odd.push(t.clone());
        }
    }
    terms.retain(|t| !even.contains(t) && !odd.contains(t));
    let two = Expr::integer(2);
    let new_coeff = if odd.len() % 2 == 1 {
        ops::rem(&ops::add(&coeff, &s::one()), &two)
    } else {
        ops::rem(&coeff, &two)
    };
    if new_coeff != coeff || terms.len() < initial {
        if !terms.contains(&new_coeff) {
            terms.push(new_coeff);
        }
        expr = ops::pow(b, &crate::add::add(terms));
    }
    // Handle (-1)**((-1)**n/2 + m/2)
    let (eb, ex) = match expr.is_Pow() {
        true => (expr.arg(0).clone(), expr.arg(1).clone()),
        // (-1)**1 and (-1)**0 are numbers: no `.exp`
        false => not_ported("refine_Pow: a power of -1 that evaluates"),
    };
    let mut e2 = ops::mul(&two, &ex);
    if yes(Even, &e2, a) && e2.could_extract_minus_sign() {
        e2 = ops::mul(&e2, &eb);
    }
    if e2.is_Add() {
        let (i, p) = functions::trigonometric::expand::add_as_two_terms(&e2);
        if p.is_Pow() && p.arg(0).is_cls(C::NegativeOne) && yes(Integer, p.arg(1), a) {
            let i = ops::div(&ops::add(&i, &s::one()), &two);
            let px = p.arg(1);
            return Some(if yes(Even, &i, a) {
                ops::pow(&eb, px)
            } else if yes(Odd, &i, a) {
                ops::pow(&eb, &ops::add(px, &s::one()))
            } else {
                ops::pow(&eb, &ops::add(px, &i))
            });
        }
    }
    (expr != *e).then_some(expr)
}

/// `refine_atan2(expr, assumptions)`.
fn refine_atan2(e: &Expr, a: &Expr) -> Option<Expr> {
    let (y, x) = (e.arg(0), e.arg(1));
    let both = |p: C, r: C| ask(&and(vec![q(p, y), q(r, x)]), a) == Some(true);
    let atan = || call(C::Atan, &ops::div(y, x));
    let pi = s::pi();
    let half = || ops::div(&s::pi(), &Expr::integer(2));
    Some(if both(Real, Positive) {
        atan()
    } else if both(Negative, Negative) {
        ops::sub(&atan(), &pi)
    } else if both(Positive, Negative) {
        ops::add(&atan(), &pi)
    } else if both(Zero, Negative) {
        pi
    } else if both(Positive, Zero) {
        half()
    } else if both(Negative, Zero) {
        ops::neg(&half())
    } else if both(Zero, Zero) {
        s::nan()
    } else {
        e.clone()
    })
}

/// `refine_re(expr, assumptions)`.
fn refine_re(e: &Expr, a: &Expr) -> Option<Expr> {
    let arg = e.arg(0);
    if yes(Real, arg, a) {
        return Some(arg.clone());
    }
    if yes(Imaginary, arg, a) {
        return Some(s::zero());
    }
    refine_reim(e, a)
}

/// `refine_im(expr, assumptions)`.
fn refine_im(e: &Expr, a: &Expr) -> Option<Expr> {
    let arg = e.arg(0);
    if yes(Real, arg, a) {
        return Some(s::zero());
    }
    if yes(Imaginary, arg, a) {
        return Some(ops::mul(&ops::neg(&s::imaginary_unit()), arg));
    }
    refine_reim(e, a)
}

/// `_refine_reim(expr, assumptions)`.
fn refine_reim(e: &Expr, a: &Expr) -> Option<Expr> {
    let mut hints = Hints::default();
    hints.set("complex", HintValue::Bool(true));
    let expanded = e.expand(true, &hints);
    if expanded != *e {
        let refined = refine(&expanded, a);
        if refined != expanded {
            return Some(refined);
        }
    }
    // no nontrivial refinement
    None
}

/// `refine_arg(expr, assumptions)`.
fn refine_arg(e: &Expr, a: &Expr) -> Option<Expr> {
    let rg = e.arg(0);
    if yes(Positive, rg, a) {
        return Some(s::zero());
    }
    yes(Negative, rg, a).then(s::pi)
}

/// `refine_sign(expr, assumptions)`.
fn refine_sign(e: &Expr, a: &Expr) -> Expr {
    let arg = e.arg(0);
    let always = s::true_();
    if yes(Zero, arg, a) {
        return s::zero();
    }
    if yes(Real, arg, &always) {
        if yes(Positive, arg, a) {
            return s::one();
        }
        if yes(Negative, arg, a) {
            return s::negative_one();
        }
    }
    if yes(Imaginary, arg, &always) {
        let (_, im) = arg.as_real_imag();
        if yes(Positive, &im, a) {
            return s::imaginary_unit();
        }
        if yes(Negative, &im, a) {
            return ops::neg(&s::imaginary_unit());
        }
    }
    e.clone()
}

/// `refine_matrixelement(expr, assumptions)`.
fn refine_matrix_element(e: &Expr, a: &Expr) -> Option<Expr> {
    let [m, i, j] = e.args() else {
        unreachable!("a matrix and two indices");
    };
    if !yes(C::SymmetricPredicate, m, a) {
        return None;
    }
    if ops::sub(i, j).could_extract_minus_sign() {
        return Some(e.clone());
    }
    Some(e.func(vec![m.clone(), j.clone(), i.clone()]))
}

/// `refine_Determinant(expr, assumptions)`.
fn refine_determinant(e: &Expr, a: &Expr) -> Option<Expr> {
    let m = e.arg(0);
    if yes(C::OrthogonalPredicate, m, a) {
        Some(s::one())
    } else if yes(C::SingularPredicate, m, a) {
        Some(s::zero())
    } else {
        yes(C::UnitTriangularPredicate, m, a).then(s::one)
    }
}

/// `refine_Transpose(expr, assumptions)`.
fn refine_transpose(e: &Expr, a: &Expr) -> Expr {
    match yes(C::SymmetricPredicate, e, a) {
        true => e.arg(0).clone(),
        false => e.clone(),
    }
}

/// `refine_Inverse(expr, assumptions)`.
fn refine_inverse(e: &Expr, a: &Expr) -> Option<Expr> {
    let m = e.arg(0);
    if yes(C::OrthogonalPredicate, e, a) {
        return Some(mex::transpose_method(m));
    }
    if yes(C::UnitaryPredicate, e, a) {
        return Some(conjugate(m));
    }
    if yes(C::SingularPredicate, e, a) {
        raise(
            ErrorKind::ValueError,
            format!("Inverse of singular matrix {m}"),
        );
    }
    None
}

/// `refine_MatMul(expr, assumptions)`.
fn refine_mat_mul(e: &Expr, a: &Expr) -> Expr {
    let (matrices, mut new): (Vec<Expr>, Vec<Expr>) =
        e.args().iter().cloned().partition(mex::is_matrix);
    let mut matrices = matrices.into_iter();
    let Some(mut last) = matrices.next() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    for m in matrices {
        if m == mex::transpose_method(&last) && yes(C::OrthogonalPredicate, &m, a)
            || m == conjugate(&last) && yes(C::UnitaryPredicate, &m, a)
        {
            last = mex::special::identity(&mex::shape(&m).0);
        } else {
            new.push(std::mem::replace(&mut last, m));
        }
    }
    new.push(last);
    mex::mat_mul(new)
}

/// `m.conjugate()` of a matrix.
fn conjugate(m: &Expr) -> Expr {
    match m.as_mat() {
        Some(m) => m.conjugate().to_expr(),
        None => m.conjugate(),
    }
}
