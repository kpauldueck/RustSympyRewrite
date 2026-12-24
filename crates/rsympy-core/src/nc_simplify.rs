//! `sympy.simplify.simplify.nc_simplify`: a product of non-commutative
//! factors with repeated subterms grouped into powers.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::factor_nc;
use crate::functions::{HintValue, Hints};
use crate::generated::{ClassId as C, Tag};
use crate::matrices::expressions as mex;
use crate::numbers::{equal_valued, s};
use crate::ops;
use crate::py::PyDict;

/// `_overlaps(args)`: `m[i][j]` has the lengths of all overlaps between
/// `args[:i+1]` and `args[i+1+j:]`; an overlap is a suffix of the prefix
/// that matches a prefix of the suffix.
fn overlaps(args: &[Expr]) -> Vec<Vec<Vec<usize>>> {
    let first = args[1..]
        .iter()
        .map(|a| if *a == args[0] { vec![1, 0] } else { vec![0] })
        .collect();
    let mut m: Vec<Vec<Vec<usize>>> = vec![first];
    for i in 1..args.len() {
        let row = (0..args.len() - i - 1)
            .map(|j| {
                let mut overlap: Vec<usize> = m[i - 1][j + 1]
                    .iter()
                    .filter(|&&v| args.get(j + i + 1 + v) == Some(&args[i]))
                    .map(|v| v + 1)
                    .collect();
                overlap.push(0);
                overlap
            })
            .collect();
        m.push(row);
    }
    m
}

fn inverse(e: &Expr) -> Expr {
    ops::pow(e, &s::negative_one())
}

/// The classes `_Add`, `_Mul`, `_Pow` and `_Symbol` that `nc_simplify` works
/// with.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Classes {
    /// `Add`, `Mul`, `Pow`, `Symbol`.
    Scalar,
    /// `MatAdd`, `MatMul`, `MatPow`, `MatrixSymbol`.
    Matrix,
}

impl Classes {
    fn is_add(self, e: &Expr) -> bool {
        match self {
            Classes::Scalar => e.is_Add(),
            Classes::Matrix => e.is_cls(C::MatAdd),
        }
    }

    fn is_mul(self, e: &Expr) -> bool {
        match self {
            Classes::Scalar => e.is_Mul(),
            Classes::Matrix => e.is_cls(C::MatMul),
        }
    }

    fn is_pow(self, e: &Expr) -> bool {
        match self {
            Classes::Scalar => e.is_Pow(),
            Classes::Matrix => mex::is_matpow(e),
        }
    }

    fn is_symbol(self, e: &Expr) -> bool {
        match self {
            Classes::Scalar => e.is_Symbol(),
            Classes::Matrix => e.is_cls(C::MatrixSymbol),
        }
    }

    fn add(self, args: Vec<Expr>) -> Expr {
        match self {
            Classes::Scalar => crate::add::add(args),
            Classes::Matrix => mex::mat_add(args),
        }
    }

    fn mul(self, args: &[Expr]) -> Expr {
        match self {
            Classes::Scalar => crate::mul::mul(args.to_vec()),
            Classes::Matrix => mex::mat_mul(args.to_vec()),
        }
    }

    fn pow(self, base: &Expr, exp: &Expr) -> Expr {
        match self {
            Classes::Scalar => crate::power::pow(base, exp),
            Classes::Matrix => mex::mat_pow(base, exp),
        }
    }

    /// `get_score(s)`: the number of arguments of `s`, including in nested
    /// expressions, but without exponents.
    fn score(self, s: &Expr) -> usize {
        if self.is_pow(s) {
            self.score(s.arg(0))
        } else if self.is_add(s) || self.is_mul(s) {
            s.args().iter().map(|a| self.score(a)).sum()
        } else {
            1
        }
    }

    /// `(b, e)` of a Pow, `(a, 1)` of anything else.
    fn base_and_exp(self, a: &Expr) -> (Expr, Expr) {
        if self.is_pow(a) {
            (a.arg(0).clone(), a.arg(1).clone())
        } else {
            (a.clone(), s::one())
        }
    }

    /// The base of the Pow `a`.
    fn pow_base(self, a: &Expr) -> Option<&Expr> {
        self.is_pow(a).then(|| a.arg(0))
    }
}

/// `_reduce_inverses(args)`: consecutive negative powers replaced by an
/// inverse of a product of positive powers (`a**-1*b**-1*c` will simplify to
/// `(b*a)**-1*c`), and the number of negative powers in the result.
fn reduce_inverses(cls: Classes, factors: Vec<Expr>) -> (usize, Vec<Expr>) {
    let mut inv_tot = 0;
    let mut inverses: Vec<Expr> = Vec::new();
    let mut args = Vec::new();
    for arg in factors {
        if cls.is_pow(&arg) && arg.arg(1).is_extended_negative() == Some(true) {
            inverses.insert(0, inverse(&arg));
            inv_tot += 1;
            continue;
        }
        if let [one] = inverses.as_slice() {
            args.push(inverse(one));
        } else if inverses.len() > 1 {
            args.push(cls.pow(&cls.mul(&inverses), &s::negative_one()));
            inv_tot -= inverses.len() - 1;
        }
        inverses.clear();
        args.push(arg);
    }
    if !inverses.is_empty() {
        args.push(cls.pow(&cls.mul(&inverses), &s::negative_one()));
        inv_tot -= inverses.len() - 1;
    }
    (inv_tot, args)
}

/// A sequence of repetitions to contract.
struct Contraction {
    start: usize,
    subterm: Expr,
    power: Expr,
    end: usize,
}

/// `nc_simplify(expr, deep)`: priority is given to simplifications that give
/// the fewest number of arguments in the end.
pub fn nc_simplify(expr: &Expr, deep: bool) -> Expr {
    let matrix_doit = |e: &Expr| {
        let mut hints = Hints::default();
        hints.set("inv_expand", HintValue::Bool(false));
        e.doit(&hints)
    };
    let (cls, expr) = if expr.is_a(Tag::MatrixExpr) {
        (Classes::Matrix, &matrix_doit(expr))
    } else {
        (Classes::Scalar, expr)
    };
    if !(cls.is_add(expr) || cls.is_mul(expr) || cls.is_pow(expr))
        || expr.is_commutative() == Some(true)
    {
        return expr.clone();
    }
    let doit = |e: Expr| e.doit(&Hints::default());
    if cls.is_pow(expr) {
        if deep {
            return doit(cls.pow(
                &nc_simplify(expr.arg(0), true),
                expr.arg(1),
            ));
        }
        return expr.clone();
    }
    if cls.is_add(expr) {
        let args = expr.args().iter().map(|a| nc_simplify(a, deep)).collect();
        return doit(cls.add(args));
    }
    // get the non-commutative part
    let (c_args, args) = expr.args_cnc(true);
    let com_coeff = crate::mul::mul(c_args);
    if !equal_valued(&com_coeff, &s::one()) {
        let rest = nc_simplify(&ops::div(expr, &com_coeff), deep);
        return ops::mul(&com_coeff, &rest);
    }

    let (inv_tot, mut args) = reduce_inverses(cls, args);
    // if most arguments are negative, work with the inverse of the
    // expression, e.g. a**-1*b*a**-1*c**-1 will become (c*a*b**-1*a)**-1 at
    // the end so can work with c*a*b**-1*a
    let invert = 2 * inv_tot > args.len();
    if invert {
        args = args.iter().rev().map(inverse).collect();
    }
    if deep {
        args = args.iter().map(|a| nc_simplify(a, true)).collect();
    }
    // (SymPy then has a list instead of a tuple, which no tuple equals and
    // which cannot be a key of `simps`)
    let is_list = invert && !deep;

    let (simp, pre, post) = best_contraction(cls, &args, is_list);
    let mut simp = match simp {
        Some(c) => {
            let subterm = cls.pow(&nc_simplify(&c.subterm, deep), &c.power);
            let pre = nc_simplify(&ops::mul(&cls.mul(&args[..c.start]), &pre), deep);
            let after = args.get(c.end..).unwrap_or_default();
            let post = ops::mul(&post, &nc_simplify(&cls.mul(after), deep));
            let simp = ops::mul(&ops::mul(&pre, &subterm), &post);
            if !pre.is_cls(C::One) || !post.is_cls(C::One) {
                // new simplifications may be possible but no need to recurse
                // over arguments
                nc_simplify(&simp, false)
            } else {
                simp
            }
        }
        None => cls.mul(&args),
    };
    if invert {
        simp = cls.pow(&simp, &s::negative_one());
    }
    if cls == Classes::Matrix {
        return matrix_doit(&simp);
    }

    // see if factor_nc(expr) is simplified better
    let f_expr = factor_nc(expr);
    if f_expr != *expr {
        let alt_simp = nc_simplify(&f_expr, deep);
        if simp != alt_simp && cls.score(&alt_simp) < cls.score(&simp) {
            return alt_simp;
        }
    }
    simp
}

/// The main loop of `nc_simplify`: the contraction that removes the most
/// arguments, and what is left over before and after it.
fn best_contraction(
    cls: Classes,
    args: &[Expr],
    is_list: bool,
) -> (Option<Contraction>, Expr, Expr) {
    let m = overlaps(args);
    let len = args.len();
    let (one, two) = (s::one(), Expr::integer(2));
    // args[i:j], which Python cuts off at the end
    let slice = |i: usize, j: usize| &args[i.min(len)..j.min(len).max(i.min(len))];

    // {subterm: end} where `end` is the ending index of a sequence of
    // repetitions of subterm; this is for not wasting time with subterms
    // that are part of longer, already considered sequences
    let mut simps: PyDict<Vec<Expr>, usize> = PyDict::new();
    let (mut pre, mut post) = (one.clone(), one.clone());
    // the simplification coefficient is the number of arguments by which
    // contracting a given sequence would reduce the word
    let mut max_simp_coeff = 0i64;
    let mut simp = None;

    for i in 1..len {
        let mut start = i; // starting index of the repeated sequence
        let mut end = i + 1; // ending index of the repeated sequence
        let mut p; // the power of a subterm
        let mut subterm: Vec<Expr>;
        let l; // length of a subterm
        if i == len - 1 || m[i][0] == [0] {
            // no subterm is repeated at this stage, at least as far as the
            // arguments are concerned - there may be a repetition if powers
            // are taken into account
            let Some(base) = cls.pow_base(&args[i]).filter(|b| !cls.is_symbol(b)) else {
                continue;
            };
            subterm = base.args().to_vec();
            l = subterm.len();
            if l == 0 {
                not_ported("nc_simplify of a power of an atom that is no Symbol");
            }
            if is_list {
                continue;
            }
            let mut count = 0;
            if i >= l && args[i - l..i] == subterm[..] {
                // e.g. a*b in a*b*(a*b)**2 is not repeated in args (= [a, b,
                // (a*b)**2]) but it can be matched here
                count += 1;
                start -= l;
            }
            if *slice(i + 1, i + 1 + l) == subterm[..] {
                // e.g. a*b in (a*b)**2*a*b
                count += 1;
                end += l;
            }
            if count == 0 {
                continue;
            }
            p = ops::add(&Expr::integer(count), args[i].arg(1));
        } else {
            l = m[i][0][0]; // length of the longest repeated subterm at this point
            start -= l - 1;
            if is_list {
                raise(ErrorKind::TypeError, "unhashable type: 'list'");
            }
            subterm = args[start..end].to_vec();
            p = two.clone();
            end += l;
        }

        if simps.get(&subterm).is_some_and(|e| *e >= start) {
            // the subterm is part of a sequence that has already been
            // considered
            continue;
        }

        // count how many times it's repeated
        while end < len {
            if m[end - 1][0].contains(&l) {
                p = ops::add(&p, &one);
                end += l;
            } else if cls.pow_base(&args[end]).is_some_and(|b| b.args() == subterm) {
                // for cases like a*b*a*b*(a*b)**2*a*b
                p = ops::add(&p, args[end].arg(1));
                end += 1;
            } else {
                break;
            }
        }

        // see if another match can be made, e.g. for b*a**2 in
        // b*a**2*b*a**3 or a*b in a**2*b*a*b
        let mut pre_exp = s::zero();
        let mut pre_arg = one.clone();
        if start >= l && args[start - l + 1..start] == subterm[1..] {
            let (b, exp) = cls.base_and_exp(&subterm[0]);
            let before = &args[start - l];
            let matched = if cls.pow_base(before) == Some(&b) {
                Some(before.arg(1).clone())
            } else {
                (*before == b).then(s::one)
            };
            pre_arg = b;
            if let Some(e) = matched {
                pre_exp = ops::sub(&e, &exp);
                start -= l;
                p = ops::add(&p, &one);
            }
        }

        let mut post_exp = s::zero();
        let mut post_arg = one.clone();
        let mut exp = one.clone();
        if end + l - 1 < len && args[end..end + l - 1] == subterm[..subterm.len() - 1] {
            (post_arg, exp) = cls.base_and_exp(subterm.last().expect("not empty"));
            let after = &args[end + l - 1];
            let matched = if cls.pow_base(after) == Some(&post_arg) {
                Some(after.arg(1).clone())
            } else {
                (*after == post_arg).then(s::one)
            };
            if let Some(e) = matched {
                post_exp = ops::sub(&e, &exp);
                end += l;
                p = ops::add(&p, &one);
            }
        }

        // Consider a*b*a**2*b*a**2*b*a: b*a**2 is explicitly repeated, but
        // note that in this case a*b*a is also repeated so there are two
        // possible simplifications: a*(b*a**2)**3*a**-1 or (a*b*a)**3. The
        // latter is obviously simpler. But in a*b*a**2*b**2*a**2 the
        // simplifications are a*(b*a**2)**2 and (a*b*a)**3*a in which case
        // it's better to stick with the shorter subterm
        if post_exp.truthy() && start > 0 && ops::rem(&exp, &two).is_cls(C::Zero) {
            let half = ops::div(&exp, &two);
            let before = &args[start - 1];
            let (mut new_pre_exp, mut new_post_exp) = (one.clone(), one.clone());
            let matched = if cls.pow_base(before) == Some(&post_arg) {
                Some(before.arg(1).clone())
            } else {
                (*before == post_arg).then(s::one)
            };
            if let Some(e) = matched {
                new_post_exp = ops::add(&post_exp, &half);
                new_pre_exp = ops::sub(&e, &half);
            }
            if new_pre_exp.is_cls(C::Zero) || new_post_exp.is_cls(C::Zero) {
                if !pre_exp.truthy() {
                    start -= 1;
                }
                post_exp = new_post_exp;
                pre_exp = new_pre_exp;
                pre_arg = post_arg.clone();
                let outer = ops::pow(&post_arg, &half);
                subterm.pop();
                subterm.insert(0, outer.clone());
                subterm.push(outer);
            }
        }

        let mut simp_coeff = end as i64 - start as i64;
        simp_coeff -= i64::from(post_exp.truthy()) + i64::from(pre_exp.truthy());
        simps.insert(subterm.clone(), end);
        if simp_coeff > max_simp_coeff {
            max_simp_coeff = simp_coeff;
            simp = Some(Contraction {
                start,
                subterm: cls.mul(&subterm),
                power: p,
                end,
            });
            pre = ops::pow(&pre_arg, &pre_exp);
            post = ops::pow(&post_arg, &post_exp);
        }
    }
    (simp, pre, post)
}
