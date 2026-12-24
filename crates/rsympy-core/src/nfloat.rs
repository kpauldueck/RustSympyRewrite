//! `sympy.core.function.nfloat`.

use crate::basic::{Pattern, Transform, atoms, xreplace_with};
use crate::evalf::evalf;
use crate::expr::Expr;
use crate::functions::lambda::iterable;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{as_mpf_val, float_new};
use crate::ops;
use crate::py::PyDict;
use crate::symbol::dummy;
use rsympy_mpf as mlib;

/// `Float(number, n)`.
fn to_float(number: &Expr, n: i64) -> Expr {
    if number.is_cls(C::Infinity) || number.is_cls(C::NegativeInfinity) || number.is_cls(C::NaN) {
        return number.clone();
    }
    let prec = mlib::dps_to_prec(n);
    float_new(as_mpf_val(number, prec), prec, false)
}

/// `nfloat(expr, n, exponent)`: every Rational in `expr` as a Float, except
/// those in exponents (unless `exponent`) and those in undefined functions.
pub fn nfloat(expr: &Expr, n: i64, exponent: bool) -> Expr {
    let all = |args: &[Expr]| args.iter().map(|a| nfloat(a, n, exponent)).collect();
    if let Some(m) = expr.as_mat() {
        return m.applyfunc(&mut |e| nfloat(e, n, exponent)).to_expr();
    }
    if iterable(expr) {
        return expr.func(all(expr.args()));
    }
    if expr.is_a(Tag::Number) {
        return to_float(expr, n);
    }
    if expr.is_number() {
        // evalf doesn't always set the precision
        let rv = evalf(expr, n);
        return if rv.is_a(Tag::Number) {
            to_float(&evalf(&rv, n), n)
        } else {
            rv
        };
    }
    if expr.is_Atom() {
        return expr.clone();
    }
    if expr.is_Relational() {
        return expr.func(all(expr.args()));
    }
    // watch out for RootOf instances that don't like to have
    // their exponents replaced with Dummies and also sometimes have
    // problems with evaluating at low precision (issue 6393)
    let roots = atoms(expr, &[Pattern::Class(C::ComplexRootOf)]);
    let roots: PyDict<Expr, Expr> = roots
        .into_iter()
        .map(|r| (r.clone(), evalf(&r, n)))
        .collect();
    let mut rv = expr.xreplace(&roots);
    if exponent {
        rv = evalf(&rv, n);
        // Pow._eval_evalf special cases Integer exponents so if
        // exponent is suppose to be handled we have to do so here
        let rule = Transform {
            transform: &|x: &Expr| ops::pow(x.arg(0), &to_float(x.arg(1), n)),
            filter: &|x: &Expr| x.is_Pow() && x.arg(1).is_Integer(),
        };
        rv = xreplace_with(&rv, &rule);
    } else {
        let (mut hide, mut show) = (PyDict::new(), PyDict::new());
        for p in atoms(&rv, &[Pattern::Class(C::Pow)]) {
            let d = dummy(None, &[]);
            let hidden = ops::pow(p.arg(0), &d);
            show.insert(hidden.arg(1).clone(), p.arg(1).clone());
            hide.insert(p, hidden);
        }
        rv = evalf(&rv.xreplace(&hide), n).xreplace(&show);
    }
    let rule = Transform {
        transform: &|x: &Expr| x.func(all(x.args())),
        filter: &|x: &Expr| x.is_a(Tag::Function) && !x.is_cls(C::AppliedUndef),
    };
    xreplace_with(&rv, &rule)
}
