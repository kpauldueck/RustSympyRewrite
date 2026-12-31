//! `as_real_imag` and the `_eval_conjugate`, `_eval_transpose` and
//! `_eval_adjoint` methods of `core`'s classes (`Expr`, `Symbol`, `Number`,
//! `Add`, `Mul`, `Pow`). Those of the function classes are in
//! [`crate::functions`].

use crate::add::add;
use crate::basic::SubsArgs;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_complex, expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{
    HintValue, Hints, adjoint, call, conjugate, expr_eval_adjoint_of, expr_eval_conjugate,
    expr_eval_transpose, head_of, im, re, transpose,
};
use crate::generated::{ClassId as C, Method, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::power::pow;

/// What `as_real_imag(deep, **hints)` returns: `None` when the hint
/// `ignore` equals the expression.
pub type RealImag = Option<(Expr, Expr)>;

#[doc(hidden)]
impl Expr {
    /// `self.as_real_imag()`: `(re, im)`, with complex expansion.
    pub fn as_real_imag(&self) -> (Expr, Expr) {
        self.as_real_imag_deep(true)
    }

    /// `self.as_real_imag(deep=deep)`.
    pub fn as_real_imag_deep(&self, deep: bool) -> (Expr, Expr) {
        self.as_real_imag_with(deep, &Hints::default())
            .expect("only the hint `ignore` gives None")
    }

    /// `self.as_real_imag(deep, **hints)`.
    pub fn as_real_imag_with(&self, deep: bool, hints: &Hints) -> RealImag {
        match self.method_owner(Method::AsRealImag) {
            _ if crate::parsing::pyrun::nodes::has_own(self, "as_real_imag") => {
                head_of(self).as_real_imag(self, deep, hints)
            }
            "Expr" | "Symbol" => expr_as_real_imag(self, hints),
            "Add" => {
                let (mut re_part, mut im_part) = (Vec::new(), Vec::new());
                for term in self.args() {
                    let (re, im) = term.as_real_imag_deep(deep);
                    re_part.push(re);
                    im_part.push(im);
                }
                Some((add(re_part), add(im_part)))
            }
            "Mul" => mul_as_real_imag(self, hints),
            "Pow" => pow_as_real_imag(self, deep, hints),
            "MatrixBase" => Some(crate::matrices::expressions::as_real_imag(self)),
            "" => raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'as_real_imag'",
                    self.class_name()
                ),
            ),
            "MatrixExpr" => Some(crate::matrices::expressions::as_real_imag(self)),
            _ if self.is_a(Tag::Application) => head_of(self).as_real_imag(self, deep, hints),
            o => not_ported(format!("{o}.as_real_imag")),
        }
    }

    /// `self.conjugate()`.
    pub fn conjugate(&self) -> Expr {
        conjugate(self)
    }

    /// `self.transpose()`.
    pub fn transpose(&self) -> Expr {
        transpose(self)
    }

    /// `self.adjoint()`.
    pub fn adjoint(&self) -> Expr {
        adjoint(self)
    }
}

/// `Expr.as_real_imag(deep, **hints)`.
pub(crate) fn expr_as_real_imag(e: &Expr, hints: &Hints) -> RealImag {
    if ignored(hints, e) {
        return None;
    }
    Some((re(e), im(e)))
}

/// `hints.get('ignore') == e`.
pub(crate) fn ignored(hints: &Hints, e: &Expr) -> bool {
    matches!(hints.get("ignore"), Some(HintValue::Expr(i)) if i == e)
}

/// `Mul.as_real_imag(deep, **hints)`.
fn mul_as_real_imag(e: &Expr, hints: &Hints) -> RealImag {
    let mut other: Vec<Expr> = Vec::new();
    let mut coeffr = Vec::new();
    let mut coeffi = Vec::new();
    let mut addterms = s::one();
    for a in e.args() {
        let (r, i) = a.as_real_imag();
        if i.is_zero() == Some(true) {
            coeffr.push(r);
        } else if r.is_zero() == Some(true) {
            coeffi.push(ops::mul(&i, &s::imaginary_unit()));
        } else if a.is_commutative() == Some(true) {
            let aconj = (!other.is_empty()).then(|| a.conjugate());
            // search for complex conjugate pairs:
            let found = aconj.and_then(|c| other.iter().position(|x| *x == c));
            if let Some(i) = found {
                let x = other.remove(i);
                coeffr.push(ops::pow(&call(C::Abs, vec![x]), &Expr::integer(2)));
            } else if a.is_Add() {
                addterms = ops::mul(&addterms, a);
            } else {
                other.push(a.clone());
            }
        } else {
            other.push(a.clone());
        }
    }
    let m = mul(other);
    if ignored(hints, &m) {
        return None;
    }
    let imco = if coeffi.len() % 2 == 1 {
        // all other pairs make a real factor; they will be
        // put into reco below
        im(&coeffi.remove(0))
    } else {
        s::zero()
    };
    coeffr.extend(coeffi);
    let reco = mul(coeffr);
    let (r, i) = (ops::mul(&reco, &re(&m)), ops::mul(&reco, &im(&m)));
    if addterms == s::one() {
        if m == s::one() {
            return Some(if imco.is_zero() == Some(true) {
                (reco, s::zero())
            } else {
                (s::zero(), ops::mul(&reco, &imco))
            });
        }
        if imco.is_cls(C::Zero) {
            return Some((r, i));
        }
        return Some((ops::mul(&ops::neg(&imco), &i), ops::mul(&imco, &r)));
    }
    let (addre, addim) = expand_mul(&addterms, false).as_real_imag();
    if imco.is_cls(C::Zero) {
        Some((
            ops::sub(&ops::mul(&r, &addre), &ops::mul(&i, &addim)),
            ops::add(&ops::mul(&i, &addre), &ops::mul(&r, &addim)),
        ))
    } else {
        let (r, i) = (ops::mul(&ops::neg(&imco), &i), ops::mul(&imco, &r));
        Some((
            ops::sub(&ops::mul(&r, &addre), &ops::mul(&i, &addim)),
            ops::add(&ops::mul(&r, &addim), &ops::mul(&i, &addre)),
        ))
    }
}

/// `Pow.as_real_imag(deep, **hints)`.
fn pow_as_real_imag(p: &Expr, deep: bool, hints: &Hints) -> RealImag {
    let (base, exp) = (p.arg(0), p.arg(1));
    let two = Expr::integer(2);
    if exp.is_Integer() {
        let (mut re_e, mut im_e) = base.as_real_imag_deep(deep);
        if !im_e.truthy() {
            return Some((p.clone(), s::zero()));
        }
        let n = if !exp.p().is_negative() {
            if re_e.is_Number() && im_e.is_Number() {
                // We can be more efficient in this case
                let expr = expand_multinomial(&ops::pow(base, exp), true);
                if expr != *p {
                    return Some(expr.as_real_imag());
                }
            }
            exp.p()
        } else {
            let mag = ops::add(&ops::pow(&re_e, &two), &ops::pow(&im_e, &two));
            (re_e, im_e) = (ops::div(&re_e, &mag), ops::div(&ops::neg(&im_e), &mag));
            if re_e.is_Number() && im_e.is_Number() {
                // We can be more efficient in this case
                let b = ops::add(&re_e, &ops::mul(&im_e, &s::imaginary_unit()));
                let expr = expand_multinomial(&ops::pow(&b, &ops::neg(exp)), true);
                if expr != *p {
                    return Some(expr.as_real_imag());
                }
            }
            ops::neg(exp).p()
        };
        if n.is_zero() {
            not_ported("Pow.as_real_imag: poly((a + b)**0)");
        }
        let n = n
            .as_i64()
            .filter(|&n| n < 1 << 24)
            .unwrap_or_else(|| not_ported("Pow.as_real_imag with a huge exponent"));

        // expr = poly((a + b)**n): a = re, b = im
        let a = crate::symbol::dummy(Some("a"), &[]);
        let b = crate::symbol::dummy(Some("b"), &[]);
        let coeffs = crate::expand::binomial_coefficients(n);
        // `expr.terms()`, in lex order, with the powers of b that `keep`
        // takes
        let part = |keep: &dyn Fn(i64) -> bool| {
            add((0..=n)
                .filter(|&bb| keep(bb))
                .map(|bb| {
                    let cc = Expr::integer(coeffs.get(&vec![n - bb, bb]).expect("coeff").clone());
                    ops::mul(
                        &ops::mul(&cc, &ops::pow(&a, &Expr::integer(n - bb))),
                        &ops::pow(&b, &Expr::integer(bb)),
                    )
                })
                .collect())
        };
        // Terms with even b powers will be real
        let re_part = part(&|bb| bb % 2 == 0);
        // Terms with odd b powers will be imaginary
        let im_part1 = part(&|bb| bb % 4 == 1);
        let im_part3 = part(&|bb| bb % 4 == 3);
        let sub = |e: &Expr, bv: Expr| {
            crate::basic::subs(
                e,
                SubsArgs::Unordered(vec![(a.clone(), re_e.clone()), (b.clone(), bv)]),
                false,
            )
        };
        return Some((
            sub(&re_part, ops::mul(&s::imaginary_unit(), &im_e)),
            ops::add(
                &sub(&im_part1, im_e.clone()),
                &sub(&im_part3, ops::neg(&im_e)),
            ),
        ));
    }

    let cos_sin = |t: &Expr| (call(C::Cos, vec![t.clone()]), call(C::Sin, vec![t.clone()]));
    if exp.is_Rational() {
        let (re_e, im_e) = base.as_real_imag_deep(deep);

        if im_e.is_zero() == Some(true) && exp.is_cls(C::Half) {
            if re_e.is_extended_nonnegative() == Some(true) {
                return Some((p.clone(), s::zero()));
            }
            if re_e.is_extended_nonpositive() == Some(true) {
                return Some((s::zero(), ops::pow(&ops::neg(base), exp)));
            }
        }

        // XXX: This is not totally correct since for x**(p/q) with
        //      x being imaginary there are actually q roots, but
        //      only a single one is returned from here.
        let r = pow(&ops::add(&pow(&re_e, &two), &pow(&im_e, &two)), &s::half());

        let t = call(C::Atan2, vec![im_e, re_e]);

        let (rp, tp) = (pow(&r, exp), ops::mul(&t, exp));
        let (c, sn) = cos_sin(&tp);
        Some((ops::mul(&rp, &c), ops::mul(&rp, &sn)))
    } else if base.is_cls(C::Exp1) {
        let (mut re_e, mut im_e) = exp.as_real_imag();
        if deep {
            re_e = re_e.expand(deep, hints);
            im_e = im_e.expand(deep, hints);
        }
        let (c, sn) = cos_sin(&im_e);
        let ex = call(C::Exp, vec![re_e]);
        Some((ops::mul(&ex, &c), ops::mul(&ex, &sn)))
    } else if deep {
        let mut hints = hints.clone();
        hints.set("complex", HintValue::Bool(false));
        let expanded = p.expand(deep, &hints);
        if ignored(&hints, &expanded) {
            None
        } else {
            Some((re(&expanded), im(&expanded)))
        }
    } else {
        Some((re(p), im(p)))
    }
}

// ---------------------------------------------------------------------------
// conjugate, transpose, adjoint

/// The three operations below.
type Op = fn(&Expr) -> Expr;

/// `self.func(*[op(t) for t in self.args])` for `Add`, and for `Mul`, whose
/// factors `transpose` and `adjoint` reverse.
fn map_args(e: &Expr, op: Op, reverse: bool) -> Expr {
    let mut args: Vec<Expr> = e.args().to_vec();
    if reverse {
        args.reverse();
    }
    e.func(args.iter().map(op).collect())
}

/// `e._eval_conjugate()` for a class of `core` (`owner` defines it).
pub(crate) fn eval_conjugate(e: &Expr, owner: &str) -> Option<Expr> {
    if e.is_a(Tag::MatrixExpr) || e.is_cls(C::MatTrace) && owner == "Trace" {
        return crate::matrices::expressions::eval_conjugate(e);
    }
    match owner {
        "Expr" => expr_eval_conjugate(e),
        "Number" => Some(e.clone()),
        "ComplexRootOf" => {
            let r = crate::polys::rootoftools::RootOf::of(e).expect("a CRootOf");
            Some(r.conjugate())
        }
        "ImaginaryUnit" => Some(ops::neg(&s::imaginary_unit())),
        "Add" | "Mul" => Some(map_args(e, conjugate, false)),
        "Pow" => {
            let (b, x) = (e.arg(0), e.arg(1));
            let (i, p) = (x.is_integer(), b.is_positive());
            if i == Some(true) {
                return Some(ops::pow(&conjugate(b), x));
            }
            if p == Some(true) {
                return Some(ops::pow(b, &conjugate(x)));
            }
            if i == Some(false) && p == Some(false) {
                let expanded = expand_complex(e, true);
                if expanded != *e {
                    return Some(conjugate(&expanded));
                }
            }
            (e.is(Fact::ExtendedReal) == Some(true)).then(|| e.clone())
        }
        "BaseVector" => Some(e.clone()),
        "Order" => crate::order::map(e, crate::functions::eval_conjugate_of),
        "Quaternion" => Some(crate::algebras::quaternion::conjugate(e)),
        "NDimArray" => Some(crate::tensor::array::routes::eval_conjugated(
            e,
            "conjugate",
        )),
        o => crate::concrete::eval_conjugate(e, o)
            .unwrap_or_else(|| not_ported(format!("{o}._eval_conjugate"))),
    }
}

/// `e._eval_transpose()` for a class of `core`.
pub(crate) fn eval_transpose(e: &Expr, owner: &str) -> Option<Expr> {
    if e.is_a(Tag::MatrixExpr) || e.is_cls(C::MatTrace) && owner == "Trace" {
        return crate::matrices::expressions::eval_transpose(e);
    }
    match owner {
        "Expr" => expr_eval_transpose(e),
        "Add" => Some(map_args(e, transpose, false)),
        "Mul" => Some(map_args(e, transpose, true)),
        "Pow" => {
            let (b, x) = (e.arg(0), e.arg(1));
            if b == &s::exp1() {
                return Some(pow(&s::exp1(), &transpose(x)));
            }
            let i = x.is_integer();
            // self.base.is_complex or self.base.is_infinite
            let p = match b.is_complex() {
                Some(true) => Some(true),
                _ => b.is_infinite(),
            };
            if p == Some(true) {
                return Some(ops::pow(b, x));
            }
            if i == Some(true) {
                return Some(ops::pow(&transpose(b), x));
            }
            if i == Some(false) && p == Some(false) {
                let expanded = expand_complex(e, true);
                if expanded != *e {
                    return Some(transpose(&expanded));
                }
            }
            None
        }
        "Order" => crate::order::map(e, crate::functions::eval_transpose_of),
        "NDimArray" => Some(crate::tensor::array::routes::eval_conjugated(
            e,
            "transpose",
        )),
        o => crate::concrete::eval_transpose(e, o)
            .unwrap_or_else(|| not_ported(format!("{o}._eval_transpose"))),
    }
}

/// `e._eval_adjoint()` for a class of `core`.
pub(crate) fn eval_adjoint(e: &Expr, owner: &str) -> Option<Expr> {
    if e.is_a(Tag::MatrixExpr) || e.is_cls(C::MatTrace) && owner == "Trace" {
        return crate::matrices::expressions::eval_adjoint(e);
    }
    match owner {
        "Expr" => expr_eval_adjoint_of(e),
        "Add" => Some(map_args(e, adjoint, false)),
        "Mul" => Some(map_args(e, adjoint, true)),
        "Pow" => {
            let (b, x) = (e.arg(0), e.arg(1));
            let (i, p) = (x.is_integer(), b.is_positive());
            if i == Some(true) {
                return Some(ops::pow(&adjoint(b), x));
            }
            if p == Some(true) {
                return Some(ops::pow(b, &adjoint(x)));
            }
            if i == Some(false) && p == Some(false) {
                let expanded = expand_complex(e, true);
                if expanded != *e {
                    return Some(adjoint(&expanded));
                }
            }
            None
        }
        "NDimArray" => Some(crate::tensor::array::routes::eval_conjugated(e, "adjoint")),
        o => crate::concrete::eval_adjoint(e, o)
            .unwrap_or_else(|| not_ported(format!("{o}._eval_adjoint"))),
    }
}
