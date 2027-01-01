//! `Expr` methods that SymPy overrides per class, dispatched on the node's
//! class the way Python's MRO lookup would (`Mul.as_coeff_Mul` before
//! `Expr.as_coeff_Mul`, and so on). The per-class bodies live with their
//! class; the `Expr`/`Basic` defaults live here.

use rsympy_num::HashSet;

use crate::basic::{Pattern, has, has_free};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::Exponent;
use crate::generated::{ClassId as C, Method, Tag};
use crate::memo::Passed;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

#[doc(hidden)]
impl Expr {
    /// `bool(self)`: Python's truthiness of a SymPy object. `Basic` has no
    /// `__bool__`, so most objects are true.
    pub fn truthy(&self) -> bool {
        match self.method_owner(Method::Bool) {
            "Zero" | "BooleanFalse" => false,
            "BooleanTrue" => true,
            "Float" => *self.as_float().expect("Float").0 != rsympy_mpf::FZERO,
            "Relational" => raise(
                ErrorKind::TypeError,
                format!("cannot determine truth value of Relational: {self}"),
            ),
            "AppliedBinaryRelation" => crate::assumptions::truth(self),
            "" => match self.method_owner(Method::Len) {
                "" => true,
                "Tuple" | "FiniteSet" | "Dict" => !self.args().is_empty(),
                "EmptySet" => false,
                "NDimArray" => {
                    crate::tensor::array::NDimArray::of_expr(self).is_some_and(|a| !a.is_empty())
                }
                "ArrayComprehension" => {
                    let n = crate::tensor::array::comprehension::len(self);
                    n != rsympy_num::Int::ZERO
                }
                "MatrixBase" => !self.as_mat().expect("a matrix").is_empty(),
                // Point.__len__
                "Point" => !self.args().is_empty(),
                // its dimension: the number of qubits
                "QubitState" => !self.args().is_empty(),
                // the product of the lengths, each of which may be missing
                "ProductSet" => crate::sets::iter::len(self) != 0,
                // 2**len(self.arg)
                "PowerSet" => {
                    crate::sets::iter::len(self.arg(0));
                    true
                }
                o => not_ported(format!("{o}.__len__ for truthiness")),
            },
            "Range" => crate::sets::range::truthy(self),
            // all(self.sets)
            "ProductSet" => self.args().iter().all(Expr::truthy),
            o => not_ported(format!("{o}.__bool__")),
        }
    }

    /// `self.is_comparable`.
    pub fn is_comparable(&self) -> bool {
        match self.method_owner(Method::IsComparable) {
            "Zero" | "Infinity" | "NegativeInfinity" => true,
            // NaN, and Symbol's class attribute `is_comparable = False`
            "NaN" | "Symbol" => false,
            "Basic" => {
                // Basic._eval_is_comparable is False, Expr's overrides it
                if !self.is_a(Tag::Expr) {
                    return false;
                }
                if self.is_extended_real() == Some(false) {
                    return false;
                }
                if !self.is_number() {
                    return false;
                }
                // XXX: as_real_imag() can be a very expensive operation. It
                // should not be used here because is_comparable is used
                // implicitly in many places.
                let (mut n, mut i) = self.as_real_imag();
                for part in [&mut n, &mut i] {
                    if !part.is_Number() {
                        *part = crate::evalf::evalf(part, 2);
                        if !part.is_Number() {
                            return false;
                        }
                    }
                }
                if i.truthy() {
                    // if _prec = 1 we can't decide and if not,
                    // the answer is False because numbers with
                    // imaginary parts can't be compared
                    // so return False
                    return false;
                }
                crate::numbers::num_prec(&n) != 1
            }
            // class attributes `is_comparable = False`
            "exp_polar" | "polar_lift" | "principal_branch" => false,
            o => not_ported(format!("{o}.is_comparable")),
        }
    }
}

/// `a.args_cnc(cset=True, warn=warn)`: the commutative factors as a set
/// (raising ValueError for repeated ones when `warn`) and the others.
fn args_cnc_set(a: &Expr, warn: bool) -> (HashSet<Expr>, Vec<Expr>) {
    let (c, nc) = a.args_cnc(true);
    let clen = c.len();
    let set: HashSet<Expr> = c.iter().cloned().collect();
    if clen > 0 && warn && set.len() != clen {
        let mut rep: Vec<String> = Vec::new();
        let mut shown = HashSet::default();
        for ci in &c {
            if a.args().iter().filter(|x| *x == ci).count() > 1 && shown.insert(ci.clone()) {
                rep.push(ci.to_string());
            }
        }
        raise(
            ErrorKind::ValueError,
            format!("repeated commutative arguments: [{}]", rep.join(", ")),
        );
    }
    (set, nc)
}

thread_local! {
    static ADDITIVE_LEVELS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// One level of `extract_additively` calling itself. When the coefficient
/// it finds is no help (`0*zoo` is nan, which is true), nothing is taken
/// away and SymPy recurses until Python gives up with a RecursionError.
/// Every level that does take something away leaves less to extract from,
/// so an extraction that ends stays far below the limit.
struct AdditiveLevel;

impl AdditiveLevel {
    const LIMIT: u32 = 100;

    fn enter() -> AdditiveLevel {
        let level = ADDITIVE_LEVELS.get() + 1;
        if level > Self::LIMIT {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        ADDITIVE_LEVELS.set(level);
        AdditiveLevel
    }
}

impl Drop for AdditiveLevel {
    fn drop(&mut self) {
        ADDITIVE_LEVELS.set(ADDITIVE_LEVELS.get() - 1);
    }
}

/// `find(l, sub, first)` in `Expr.coeff`: where `sub` appears in `l`, the
/// first occurrence from the left when `first`, else the last.
fn coeff_find(l: &[Expr], sub: &[Expr], first: bool) -> Option<usize> {
    if sub.is_empty() || l.is_empty() || sub.len() > l.len() {
        return None;
    }
    let n = sub.len();
    let (l2, sub2): (Vec<&Expr>, Vec<&Expr>) = if first {
        (l.iter().collect(), sub.iter().collect())
    } else {
        (l.iter().rev().collect(), sub.iter().rev().collect())
    };
    let i = (0..l2.len() - n + 1).find(|&i| (0..n).all(|j| l2[i + j] == sub2[j]))?;
    Some(if first { i } else { l.len() - (i + n) })
}

/// `incommon(l1, l2)` in `Expr.coeff`: the common leading part.
fn coeff_incommon(l1: Vec<Expr>, l2: Vec<Expr>) -> Vec<Expr> {
    if l1.is_empty() || l2.is_empty() {
        return vec![];
    }
    let n = l1.len().min(l2.len());
    for i in 0..n {
        if l1[i] != l2[i] {
            return l1[..i].to_vec();
        }
    }
    l1
}

/// Python's `l[:stop]` for a possibly negative `stop`.
fn py_slice_to(l: &[Expr], stop: isize) -> &[Expr] {
    let n = l.len() as isize;
    let stop = if stop < 0 {
        (n + stop).max(0)
    } else {
        stop.min(n)
    };
    &l[..stop as usize]
}

#[doc(hidden)]
impl Expr {
    /// `self.as_independent(*deps, as_Add=as_add)`: `(independent,
    /// dependent)` parts of a sum (`as_add`, the default for an Add) or a
    /// product, the dependent ones being those that have one of `deps`
    /// (a symbol in `deps` counts only when it is free). `as_add: None` is
    /// the default.
    pub fn as_independent(&self, deps: &[Pattern], as_add: Option<bool>) -> (Expr, Expr) {
        if !self.is_a(Tag::Expr) {
            raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'as_independent'",
                    self.class_name()
                ),
            );
        }
        if self.is_cls(C::Zero) {
            return (self.clone(), self.clone());
        }

        let want_add = as_add.unwrap_or(self.is_Add());

        // sift out deps into symbolic and other and ignore
        // all symbols but those that are in the free symbols
        let mut sym: Vec<Expr> = Vec::new();
        let mut other: Vec<Pattern> = Vec::new();
        for d in deps {
            match d {
                Pattern::Expr(e) if e.is_Symbol() => {
                    if !sym.contains(e) {
                        sym.push(e.clone());
                    }
                }
                d => other.push(d.clone()),
            }
        }

        // return the standard has() if there are no literal symbols, else
        // check to see that symbol-deps are in the free symbols.
        let has = |e: &Expr| -> bool {
            if other.is_empty()
                && let Some(has) = has_symbol(e, &sym)
            {
                return has;
            }
            let has_other = crate::basic::has(e, &other);
            if sym.is_empty() {
                return has_other;
            }
            has_other || {
                let free: Vec<Pattern> = e
                    .free_symbols()
                    .into_iter()
                    .filter(|s| sym.contains(s))
                    .map(Pattern::Expr)
                    .collect();
                crate::basic::has(e, &free)
            }
        };

        // (a MatAdd or a MatMul is neither, so it stays whole)
        let (func_add, func_mul) = (self.is_cls(C::Add), self.is_cls(C::Mul));
        let want_is_func = if want_add { func_add } else { func_mul };
        if !want_is_func || !func_add && !func_mul {
            let identity = if want_add { s::zero() } else { s::one() };
            return if has(self) {
                (identity, self.clone())
            } else {
                (self.clone(), identity)
            };
        }
        let (args, nc) = if func_add {
            (self.args().to_vec(), vec![])
        } else {
            self.args_cnc(true)
        };

        let (mut depend, mut indep): (Vec<Expr>, Vec<Expr>) = args.into_iter().partition(&has);
        if func_add {
            // all terms were treated as commutative
            return (crate::add::add(indep), crate::add::unevaluated_add(depend));
        }
        // handle noncommutative by stopping at first dependent term
        for (i, n) in nc.iter().enumerate() {
            if has(n) {
                depend.extend(nc[i..].iter().cloned());
                break;
            }
            indep.push(n.clone());
        }
        (crate::mul::mul(indep), crate::mul::unevaluated_mul(depend))
    }

    /// `self.coeff(x, n, right)`: the coefficient of the terms of `self`
    /// that contain `x**n`, without other powers of `x` (for
    /// non-commutative factors, what is left or, with `right`, right of
    /// `x**n`).
    pub fn coeff(&self, x: &Expr, n: i64, right: bool) -> Expr {
        self.coeff_first(x, n, right, true)
    }

    fn coeff_first(&self, x: &Expr, n: i64, right: bool, first: bool) -> Expr {
        use crate::add::add;
        use crate::basic::Pattern;
        use crate::mul::mul;
        use crate::ops;

        if !self.is_a(Tag::Expr) {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'coeff'", self.class_name()),
            );
        }
        if !x.truthy() {
            return s::zero();
        }

        if x == self {
            return if n == 1 { s::one() } else { s::zero() };
        }

        if x.is_cls(C::One) {
            let co2: Vec<Expr> = self
                .add_args()
                .into_iter()
                .filter(|a| a.as_coeff_Mul(false).0.is_cls(C::One))
                .collect();
            if co2.is_empty() {
                return s::zero();
            }
            return add(co2);
        }

        if n == 0 {
            if x.is_Add() && self.is_Add() {
                let c = self.coeff_first(x, 1, right, true);
                if !c.truthy() {
                    return s::zero();
                }
                let terms = c
                    .add_args()
                    .iter()
                    .map(|a| {
                        if right {
                            ops::mul(x, a)
                        } else {
                            ops::mul(a, x)
                        }
                    })
                    .collect();
                return ops::sub(self, &add(terms));
            }
            return self
                .as_independent(&[Pattern::Expr(x.clone())], Some(true))
                .0;
        }

        // continue with the full method, looking for this power of x:
        let x = ops::pow(x, &Expr::integer(n));

        let args = self.add_args();
        let self_c = self.is_commutative() == Some(true);
        let x_c = x.is_commutative() == Some(true);
        if self_c && !x_c {
            return s::zero();
        }
        if first && self.is_Add() && !self_c && !x_c {
            // get the part that depends on x exactly
            let xargs = x.mul_args();
            let dep = self.as_independent(&[Pattern::Expr(x.clone())], None).1;
            let d = add(dep
                .add_args()
                .into_iter()
                .filter(|i| {
                    let margs = i.mul_args();
                    xargs.iter().all(|xi| margs.contains(xi))
                })
                .collect());
            let rv = d.coeff_first(&x, 1, right, false);
            if !rv.is_Add() || !right {
                return rv;
            }
            let (c_part, nc_part): (Vec<Vec<Expr>>, Vec<Vec<Expr>>) =
                rv.args().iter().map(|i| i.args_cnc(true)).unzip();
            // has_variety(c_part)
            if c_part.iter().any(|i| *i != c_part[0]) {
                return rv;
            }
            return add(nc_part
                .into_iter()
                .map(|i| crate::mul::from_args(i, None))
                .collect());
        }

        let one_c = self_c || x_c;
        let (xargs, nx) = args_cnc_set(&x, !x_c);
        // find the parts that pass the commutative terms
        let mut co2: Vec<Expr> = Vec::new();
        let mut co: Vec<(HashSet<Expr>, Vec<Expr>)> = Vec::new();
        for a in &args {
            let (margs, nc) = args_cnc_set(a, !self_c);
            if xargs.len() > margs.len() {
                continue;
            }
            let resid: HashSet<Expr> = margs.difference(&xargs).cloned().collect();
            if resid.len() + xargs.len() == margs.len() {
                if one_c {
                    let mut f: Vec<Expr> = resid.into_iter().collect();
                    f.extend(nc);
                    co2.push(mul(f));
                } else {
                    co.push((resid, nc));
                }
            }
        }
        if one_c {
            if co2.is_empty() {
                return s::zero();
            }
            return add(co2);
        }
        // both nc: now check the non-comm parts
        if co.is_empty() {
            return s::zero();
        }
        let set_mul = |r: &HashSet<Expr>, rest: &[Expr]| -> Expr {
            let mut f: Vec<Expr> = r.iter().cloned().collect();
            f.extend_from_slice(rest);
            mul(f)
        };
        if co.iter().all(|(_, n)| *n == co[0].1)
            && let Some(ii) = coeff_find(&co[0].1, &nx, right)
        {
            if !right {
                return mul(vec![
                    add(co.iter().map(|(r, _)| set_mul(r, &[])).collect()),
                    mul(co[0].1[..ii].to_vec()),
                ]);
            } else {
                return mul(co[0].1[ii + nx.len()..].to_vec());
            }
        }
        let beg = co
            .iter()
            .map(|(_, n)| n.clone())
            .reduce(coeff_incommon)
            .expect("co is not empty");
        if !beg.is_empty()
            && let Some(ii) = coeff_find(&beg, &nx, right)
        {
            if !right {
                let mut gcdc = co[0].0.clone();
                for c in &co[1..] {
                    gcdc = gcdc.intersection(&c.0).cloned().collect();
                    if gcdc.is_empty() {
                        break;
                    }
                }
                return set_mul(&gcdc, &beg[..ii]);
            } else {
                let m = ii + nx.len();
                return add(co
                    .iter()
                    .map(|(r, n)| set_mul(r, &n[m.min(n.len())..]))
                    .collect());
            }
        }
        let mut end = co
            .iter()
            .map(|(_, n)| n.iter().rev().cloned().collect::<Vec<_>>())
            .reduce(coeff_incommon)
            .expect("co is not empty");
        end.reverse();
        if !end.is_empty()
            && let Some(ii) = coeff_find(&end, &nx, right)
        {
            if !right {
                let stop = -(end.len() as isize) + ii as isize;
                return add(co
                    .iter()
                    .map(|(r, n)| set_mul(r, py_slice_to(n, stop)))
                    .collect());
            } else {
                return mul(end[ii + nx.len()..].to_vec());
            }
        }
        // look for single match
        let mut hit: Option<(usize, &HashSet<Expr>, &Vec<Expr>)> = None;
        let mut broke = false;
        for (r, n) in &co {
            if let Some(ii) = coeff_find(n, &nx, right) {
                if hit.is_none() {
                    hit = Some((ii, r, n));
                } else {
                    broke = true;
                    break;
                }
            }
        }
        if !broke && let Some((ii, r, n)) = hit {
            if !right {
                return set_mul(r, &n[..ii]);
            } else {
                return mul(n[ii + nx.len()..].to_vec());
            }
        }

        s::zero()
    }

    /// `self.is_polynomial(*syms)`: whether `self` is a polynomial in
    /// `syms` (all its free symbols when none are given). `None` when an
    /// `Expr` subclass without its own test cannot tell.
    pub fn is_polynomial(&self, syms: &[Expr]) -> Option<bool> {
        self.expr_default(Method::EvalIsPolynomial, "is_polynomial");
        let syms = if !syms.is_empty() {
            let mut v: Vec<Expr> = Vec::new();
            for s in syms {
                if !v.contains(s) {
                    v.push(s.clone());
                }
            }
            v
        } else {
            let syms = self.free_symbols();
            if syms.is_empty() {
                return Some(true);
            }
            syms
        };
        self.eval_is_polynomial(&syms)
    }

    /// `self._eval_is_polynomial(syms)`.
    pub fn eval_is_polynomial(&self, syms: &[Expr]) -> Option<bool> {
        use crate::basic::Pattern;

        let patterns = || -> Vec<Pattern> { syms.iter().cloned().map(Pattern::Expr).collect() };
        match self.method_owner(Method::EvalIsPolynomial) {
            "AtomicExpr" => Some(true),
            "Add" => crate::add::eval_is_polynomial(self, syms),
            "Mul" => crate::mul::eval_is_polynomial(self, syms),
            "Pow" => crate::power::eval_is_polynomial(self, syms),
            "Expr" => {
                if syms.contains(self) {
                    return Some(true);
                }
                if !crate::basic::has_free(self, &patterns()) {
                    // constant polynomial
                    return Some(true);
                }
                // subclasses should return True or False
                None
            }
            "" => raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute '_eval_is_polynomial'",
                    self.class_name()
                ),
            ),
            o => not_ported(format!("{o}._eval_is_polynomial")),
        }
    }

    /// `self._eval_is_algebraic_expr(syms)`, which is
    /// `self.is_algebraic_expr(*syms)` when `syms` are given.
    pub fn eval_is_algebraic_expr(&self, syms: &[Expr]) -> Option<bool> {
        use crate::basic::Pattern;

        let patterns: Vec<Pattern> = syms.iter().cloned().map(Pattern::Expr).collect();
        match self.cls() {
            _ if self.is_a(Tag::AtomicExpr) => Some(true),
            // all(...): the first that is not true makes it False
            C::Add | C::Mul => Some(
                self.args()
                    .iter()
                    .all(|a| a.eval_is_algebraic_expr(syms) == Some(true)),
            ),
            C::Pow => {
                let (base, exp) = (self.arg(0), self.arg(1));
                if crate::basic::has(exp, &patterns) {
                    return Some(false);
                }
                if crate::basic::has(base, &patterns) {
                    return match base.eval_is_algebraic_expr(syms) {
                        Some(true) => Some(exp.is_Rational()),
                        no => no,
                    };
                }
                Some(true)
            }
            _ if syms.contains(self) => Some(true),
            _ if !crate::basic::has_free(self, &patterns) => Some(true),
            // subclasses should return True or False
            _ => None,
        }
    }

    /// `self.is_rational_function(*syms)`: whether `self` is a ratio of
    /// polynomials in `syms` (all its free symbols when none are given).
    pub fn is_rational_function(&self, syms: &[Expr]) -> Option<bool> {
        self.expr_default(Method::EvalIsRationalFunction, "is_rational_function");
        let syms = if !syms.is_empty() {
            let mut v: Vec<Expr> = Vec::new();
            for s in syms {
                if !v.contains(s) {
                    v.push(s.clone());
                }
            }
            v
        } else {
            let syms = self.free_symbols();
            if syms.is_empty() {
                return Some(!crate::basic::is_illegal(self));
            }
            syms
        };
        self.eval_is_rational_function(&syms)
    }

    /// `self._eval_is_rational_function(syms)`.
    pub fn eval_is_rational_function(&self, syms: &[Expr]) -> Option<bool> {
        match self.method_owner(Method::EvalIsRationalFunction) {
            "AtomicExpr" => Some(!crate::basic::is_illegal(self)),
            "Add" => crate::add::eval_is_rational_function(self, syms),
            "Mul" => crate::mul::eval_is_rational_function(self, syms),
            "Pow" => crate::power::eval_is_rational_function(self, syms),
            "Expr" => {
                if syms.contains(self) {
                    return Some(true);
                }
                if !crate::basic::has_xfree(self, syms) {
                    return Some(true);
                }
                // subclasses should return True or False
                None
            }
            "" => raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute '_eval_is_rational_function'",
                    self.class_name()
                ),
            ),
            o => not_ported(format!("{o}._eval_is_rational_function")),
        }
    }
}

impl Expr {
    /// The fallback of a method dispatched below: `Expr`'s default, unless
    /// the class has no such method (a non-`Expr` Basic such as a Boolean
    /// or a Tuple), where Python raises AttributeError.
    fn expr_default(&self, method: Method, name: &str) {
        if self.method_owner(method).is_empty() {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute '{name}'", self.class_name()),
            );
        }
    }
}

#[allow(non_snake_case)]
impl Expr {
    /// `self.as_coeff_Mul(rational)`: `(coeff, rest)` with a Number coeff.
    #[doc(hidden)]
    pub fn as_coeff_Mul(&self, rational: bool) -> (Expr, Expr) {
        if self.is_Rational() {
            return (self.clone(), s::one());
        }
        if self.is_Number() {
            return if rational {
                (s::one(), self.clone())
            } else {
                (self.clone(), s::one())
            };
        }
        if crate::vector::basisdependent::Family::of(self).is_some() {
            // BasisDependent.as_coeff_Mul
            return (s::one(), self.clone());
        }
        if self.is_a(Tag::MatrixExpr) {
            // MatrixExpr.as_coeff_Mul
            return (s::one(), self.clone());
        }
        if self.is_Mul() {
            return crate::mul::as_coeff_Mul(self, rational);
        }
        self.expr_default(Method::AsCoeff_Mul, "as_coeff_Mul");
        (s::one(), self.clone())
    }

    /// `self.as_coeff_Add(rational)`: `(coeff, rest)` with a Number coeff.
    #[doc(hidden)]
    pub fn as_coeff_Add(&self, rational: bool) -> (Expr, Expr) {
        if self.is_Rational() {
            return (self.clone(), s::zero());
        }
        if self.is_Number() {
            return if rational {
                (s::zero(), self.clone())
            } else {
                (self.clone(), s::zero())
            };
        }
        if self.is_Add() {
            return crate::add::as_coeff_Add(self, rational);
        }
        self.expr_default(Method::AsCoeff_Add, "as_coeff_Add");
        (s::zero(), self.clone())
    }

    /// `self.as_coeff_mul()` (no deps, `rational=True`).
    #[doc(hidden)]
    pub fn as_coeff_mul(&self) -> (Expr, Vec<Expr>) {
        if self.is_Number() {
            if self.is_Rational() {
                return (self.clone(), vec![]);
            }
            if self.is_negative() == Some(true) {
                return (s::negative_one(), vec![crate::ops::neg(self)]);
            }
            return (s::one(), vec![self.clone()]);
        }
        if self.is_Mul() {
            return crate::mul::as_coeff_mul(self, true);
        }
        self.expr_default(Method::AsCoeffMul, "as_coeff_mul");
        (s::one(), vec![self.clone()])
    }

    /// `self.as_coeff_add()` (no deps).
    #[doc(hidden)]
    pub fn as_coeff_add(&self) -> (Expr, Vec<Expr>) {
        if self.is_Number() {
            if self.is_Rational() {
                return (self.clone(), vec![]);
            }
            return (s::zero(), vec![self.clone()]);
        }
        if crate::vector::basisdependent::Family::of(self).is_some() {
            return crate::vector::basisdependent::as_coeff_add(self);
        }
        if self.is_Add() {
            return crate::add::as_coeff_add(self);
        }
        self.expr_default(Method::AsCoeffAdd, "as_coeff_add");
        (s::zero(), vec![self.clone()])
    }

    /// `self.as_coeff_mul(*deps)`: the factors of `self` free of `deps`, as
    /// a product, and the others.
    #[doc(hidden)]
    pub fn as_coeff_mul_deps(&self, deps: &[Pattern]) -> (Expr, Vec<Expr>) {
        if deps.is_empty() || self.is_Number() {
            // Number.as_coeff_mul ignores deps
            return self.as_coeff_mul();
        }
        if self.is_Mul() {
            let (l1, l2) = self.args().iter().cloned().partition(|x| has(x, deps));
            return (crate::mul::new_rawargs(self, l2), l1);
        }
        self.expr_default(Method::AsCoeffMul, "as_coeff_mul");
        if !has(self, deps) {
            return (self.clone(), vec![]);
        }
        (s::one(), vec![self.clone()])
    }

    /// `self.as_coeff_add(*deps)`: the terms of `self` free of `deps`, as a
    /// sum, and the others.
    #[doc(hidden)]
    pub fn as_coeff_add_deps(&self, deps: &[Pattern]) -> (Expr, Vec<Expr>) {
        if deps.is_empty() || self.is_Number() {
            return self.as_coeff_add();
        }
        if self.is_Add() {
            let (l1, l2) = self.args().iter().cloned().partition(|x| has_free(x, deps));
            return (crate::add::new_rawargs(self, l2), l1);
        }
        self.expr_default(Method::AsCoeffAdd, "as_coeff_add");
        if !has_free(self, deps) {
            return (self.clone(), vec![]);
        }
        (s::zero(), vec![self.clone()])
    }

    /// `self.as_coefficient(expr)`: `c` with `self == c*expr` and no `expr`
    /// in `c`, or `None`.
    #[doc(hidden)]
    pub fn as_coefficient(&self, expr: &Expr) -> Option<Expr> {
        self.extract_multiplicatively(expr)
            .filter(|r| r.truthy() && !r.has(expr))
    }

    /// `self.as_coefficients_dict(*syms)`: each term of `self` and its
    /// Number coefficient; with `syms`, each generator that depends on them
    /// and its coefficient.
    #[doc(hidden)]
    pub fn as_coefficients_dict(&self, syms: &[Pattern]) -> PyDict<Expr, Expr> {
        let mut d: PyDict<Expr, Vec<Expr>> = PyDict::new();
        if syms.is_empty() {
            for ai in self.add_args() {
                let (c, m) = ai.as_coeff_Mul(false);
                d.setdefault_with(m, Vec::new).push(c);
            }
            return d
                .into_iter()
                .map(|(k, v)| match <[Expr; 1]>::try_from(v) {
                    Ok([c]) => (k, c),
                    Err(v) => (k, crate::add::add(v)),
                })
                .collect();
        }
        let (ind, dep) = self.as_independent(syms, Some(true));
        for i in dep.add_args() {
            if i.is_Mul() {
                let (c, x) = i.as_coeff_mul_deps(syms);
                let key = if c.is_cls(C::One) {
                    i
                } else {
                    crate::mul::new_rawargs(&i, x)
                };
                d.setdefault_with(key, Vec::new).push(c);
            } else if i.truthy() {
                d.setdefault_with(i, Vec::new).push(s::one());
            }
        }
        let mut di: PyDict<Expr, Expr> = d
            .into_iter()
            .map(|(k, v)| (k, crate::add::add(v)))
            .collect();
        if !ind.is_cls(C::Zero) {
            di.insert(s::one(), ind);
        }
        di
    }

    /// `self.extract_branch_factor()`: `self` as `exp_polar(2*pi*I*n)*z`,
    /// returned as `(z, n)`.
    #[doc(hidden)]
    pub fn extract_branch_factor(&self) -> (Expr, Expr) {
        self.extract_branch_factor_with(false)
    }

    /// `self.extract_branch_factor(allow_half)`: with `allow_half`, `n` may
    /// be a half-integer.
    #[doc(hidden)]
    pub fn extract_branch_factor_with(&self, allow_half: bool) -> (Expr, Expr) {
        let mut res = s::one();
        let mut exps = Vec::new();
        for arg in self.mul_args() {
            if arg.is_cls(C::ExpPolar) {
                exps.push(arg.arg(0).clone());
            } else {
                res = crate::ops::mul(&res, &arg);
            }
        }
        let mut piimult = s::zero();
        let mut extras = Vec::new();
        let ipi = crate::ops::mul(&s::pi(), &s::imaginary_unit());
        while let Some(exp) = exps.pop() {
            if exp.is_Add() {
                exps.extend(exp.args().iter().cloned());
                continue;
            }
            if exp.is_Mul()
                && let Some(coeff) = exp.as_coefficient(&ipi)
            {
                piimult = crate::ops::add(&piimult, &coeff);
                continue;
            }
            extras.push(exp);
        }
        let (coeff, tail) = if piimult.is_number() {
            (piimult, Vec::new())
        } else {
            let deps: Vec<Pattern> = piimult
                .free_symbols()
                .into_iter()
                .map(Pattern::Expr)
                .collect();
            piimult.as_coeff_add_deps(&deps)
        };
        // round down to nearest multiple of 2
        let half = crate::ops::sub(&crate::ops::div(&coeff, &Expr::integer(2)), &s::half());
        let branchfact = crate::functions::call(C::Ceiling, vec![half]) * 2;
        let mut n = &branchfact / 2;
        let mut c = coeff - branchfact;
        if allow_half && let Some(nc) = c.extract_additively(&s::one()) {
            n = n + s::half();
            c = nc;
        }
        let mut c = vec![c];
        c.extend(tail);
        let newexp = ipi * crate::add::add(c) + crate::add::add(extras);
        if !newexp.is_cls(C::Zero) {
            res = res * crate::functions::call(C::ExpPolar, vec![newexp]);
        }
        (res, n)
    }

    /// `self.as_coeff_exponent(x)`: `c, e` with `self == c*x**e` (after
    /// collecting on `x`), or the collected expression and 0.
    #[doc(hidden)]
    pub fn as_coeff_exponent(&self, x: &Expr) -> (Expr, Expr) {
        let collected = crate::simptools::collect(self, std::slice::from_ref(x), None, false);
        let (c, p) = collected.as_coeff_mul_deps(&[Pattern::Expr(x.clone())]);
        if let [p] = p.as_slice() {
            let (b, e) = p.as_base_exp();
            if b == *x {
                return (c, e);
            }
        }
        (collected, s::zero())
    }

    /// `self.as_base_exp()`: `b, e` with `self == b**e`.
    #[doc(hidden)]
    pub fn as_base_exp(&self) -> (Expr, Expr) {
        match self.cls() {
            C::Pow => crate::power::as_base_exp(self),
            C::Mul | C::MatMul => crate::mul::as_base_exp(self),
            C::ImaginaryUnit => (s::negative_one(), s::half()),
            C::Exp => crate::functions::exp_as_base_exp(self),
            _ if self.is_a(Tag::Application) => crate::functions::head_of(self).as_base_exp(self),
            _ => {
                self.expr_default(Method::AsBaseExp, "as_base_exp");
                (self.clone(), s::one())
            }
        }
    }

    /// `self.as_numer_denom()`.
    #[doc(hidden)]
    pub fn as_numer_denom(&self) -> (Expr, Expr) {
        match self.cls() {
            C::Integer | C::Zero | C::One | C::NegativeOne => (self.clone(), s::one()),
            C::Rational | C::Half => (Expr::integer(self.p()), Expr::integer(self.q())),
            C::Add => crate::add::as_numer_denom(self),
            C::Mul => crate::mul::as_numer_denom(self),
            C::Pow => crate::power::as_numer_denom(self),
            C::Exp => crate::functions::exp_as_numer_denom(self),
            _ if self.is_a(Tag::Application) => {
                crate::functions::head_of(self).as_numer_denom(self)
            }
            // BasisDependent.as_numer_denom
            _ if crate::vector::basisdependent::Family::of(self).is_some() => {
                (self.clone(), s::one())
            }
            _ => {
                self.expr_default(Method::AsNumerDenom, "as_numer_denom");
                (self.clone(), s::one())
            }
        }
    }

    /// `self.normal()`: the expression as a fraction.
    #[doc(hidden)]
    pub fn normal(&self) -> Expr {
        let (n, d) = self.as_numer_denom();
        if d.is_cls(C::One) {
            n
        } else if d.is_Number() {
            crate::mul::unevaluated_mul(vec![n, ops::div(&s::one(), &d)])
        } else {
            ops::div(&n, &d)
        }
    }

    /// `self.could_extract_minus_sign()`.
    #[doc(hidden)]
    pub fn could_extract_minus_sign(&self) -> bool {
        if self.is_Number() {
            return self.is_extended_negative() == Some(true);
        }
        match self.cls() {
            C::Add | C::MatAdd | C::VectorAdd | C::DyadicAdd => {
                crate::add::could_extract_minus_sign(self)
            }
            C::Mul | C::MatMul | C::VectorMul | C::DyadicMul => {
                crate::mul::could_extract_minus_sign(self)
            }
            _ => false,
        }
    }

    /// `Mul.make_args(self)`.
    #[doc(hidden)]
    pub fn mul_args(&self) -> Vec<Expr> {
        if self.is_Mul() {
            self.args().to_vec()
        } else {
            vec![self.clone()]
        }
    }

    /// `Add.make_args(self)`.
    #[doc(hidden)]
    pub fn add_args(&self) -> Vec<Expr> {
        if self.is_Add() {
            self.args().to_vec()
        } else {
            vec![self.clone()]
        }
    }

    /// `self.args_cnc(split_1=split_1)`: commutative and non-commutative
    /// factors, keeping order.
    #[doc(hidden)]
    pub fn args_cnc(&self, split_1: bool) -> (Vec<Expr>, Vec<Expr>) {
        if !self.is_a(Tag::Expr) {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'args_cnc'", self.class_name()),
            );
        }
        let args = self.mul_args();
        if self.is_cls(C::MatMul) {
            // MatMul.args_cnc
            return args
                .into_iter()
                .partition(|a| a.is_commutative() == Some(true));
        }
        let split = args
            .iter()
            .position(|a| a.is_commutative() != Some(true))
            .unwrap_or(args.len());
        let mut c = args[..split].to_vec();
        let nc = args[split..].to_vec();
        if split_1
            && !c.is_empty()
            && c[0].is_Number()
            && c[0].is_extended_negative() == Some(true)
            && !c[0].is_cls(C::NegativeOne)
        {
            let n = crate::ops::neg(&c[0]);
            c.splice(0..1, [s::negative_one(), n]);
        }
        (c, nc)
    }

    /// `self.free_symbols`, as a list in first-seen order (SymPy returns a
    /// set; callers that iterate it in SymPy depend on hash order).
    pub fn free_symbols(&self) -> Vec<Expr> {
        crate::stack::check();
        let mut out = Vec::new();
        let mut seen = HashSet::default();
        collect_free_symbols(self, &mut out, &mut seen, &mut Passed::default());
        out
    }

    /// `symbol in self.free_symbols`, without the others.
    pub(crate) fn has_free_symbol(&self, symbol: &Expr) -> bool {
        crate::stack::check();
        finds_free_symbol(self, symbol, &mut Passed::default())
    }

    /// `self.has(pattern)` for an expression pattern: whether `pattern`
    /// occurs as a subtree (for an Add or Mul pattern, also as part of a
    /// node of its class: see [`crate::basic::has`]).
    pub fn has(&self, pattern: &Expr) -> bool {
        crate::basic::has(self, &[crate::basic::Pattern::Expr(pattern.clone())])
    }

    /// `self.has(cls)`: whether any subtree is an instance of `tag`.
    #[doc(hidden)]
    pub fn has_a(&self, tag: Tag) -> bool {
        self.is_a(tag) || self.args().iter().any(|a| a.has_a(tag))
    }

    /// `self.has(cls)` for a concrete class.
    #[doc(hidden)]
    pub fn has_cls(&self, cls: C) -> bool {
        self.cls() == cls || self.args().iter().any(|a| a.has_cls(cls))
    }

    /// `isinstance(self, Integral)`: an `Integral`, or a
    /// `NonElementaryIntegral` of the Risch algorithm.
    #[doc(hidden)]
    pub fn is_integral(&self) -> bool {
        matches!(
            self.cls(),
            C::Integral | C::NonElementaryIntegral | C::IndexedIntegral
        )
    }

    /// `self.has(Integral)`.
    #[doc(hidden)]
    pub fn has_integral(&self) -> bool {
        self.has_cls(C::Integral) || self.has_cls(C::NonElementaryIntegral)
    }

    /// `preorder_traversal(self)`.
    pub fn preorder(&self) -> Vec<Expr> {
        let mut out = Vec::new();
        let mut stack = vec![self.clone()];
        while let Some(e) = stack.pop() {
            for a in e.args().iter().rev() {
                stack.push(a.clone());
            }
            out.push(e);
        }
        out
    }
}

#[allow(non_snake_case)]
#[doc(hidden)]
impl Expr {
    /// `self.as_content_primitive(radical, clear)`: `(content, primitive)`
    /// with a positive Rational content and `content*primitive == self`.
    pub fn as_content_primitive(&self, radical: bool, clear: bool) -> (Expr, Expr) {
        use crate::memo::{self, Call};
        // (`factor_terms` asks at each level, and each goes through all below)
        if !memo::is_deep(self) {
            return self.new_content_primitive(radical, clear);
        }
        let flags = u8::from(radical) << 1 | u8::from(clear);
        let calls = (Call::Content(flags), Call::Primitive(flags));
        memo::pair_of_one(calls, self, |e| e.new_content_primitive(radical, clear))
    }

    fn new_content_primitive(&self, radical: bool, clear: bool) -> (Expr, Expr) {
        match self.method_owner(Method::AsContentPrimitive) {
            // Basic's stub and Expr's default
            "Basic" | "Expr" => (s::one(), self.clone()),
            "Rational" => crate::numbers::rational_as_content_primitive(self),
            "Add" => crate::add::as_content_primitive(self, radical, clear),
            "Mul" => crate::mul::as_content_primitive(self, radical, clear),
            "Pow" => crate::power::as_content_primitive(self, radical, clear),
            o => not_ported(format!("{o}.as_content_primitive")),
        }
    }

    /// `self.primitive()`: the positive Rational that can be taken out of
    /// every term of `self` (treated as an Add), and the rest.
    pub fn primitive(&self) -> (Expr, Expr) {
        match self.method_owner(Method::Primitive) {
            "Add" => crate::add::primitive(self),
            "Expr" => {
                // Expr.primitive
                if !self.truthy() {
                    return (s::one(), s::zero());
                }
                let (c, r) = self.as_coeff_Mul(true);
                if c.is_negative() == Some(true) {
                    return (crate::ops::neg(&c), crate::ops::neg(&r));
                }
                (c, r)
            }
            "" => raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'primitive'",
                    self.class_name()
                ),
            ),
            o => not_ported(format!("{o}.primitive")),
        }
    }

    /// `self.as_powers_dict()`: `{base: exponent}` for the factors of
    /// `self` (a `defaultdict(int)` in SymPy; its values can be Python
    /// ints).
    pub fn as_powers_dict(&self) -> PyDict<Expr, Exponent> {
        match self.method_owner(Method::AsPowersDict) {
            "Expr" => {
                let (b, e) = self.as_base_exp();
                let mut d = PyDict::new();
                d.insert(b, Exponent::Expr(e));
                d
            }
            "Mul" => crate::mul::as_powers_dict(self),
            "NegativeInfinity" => {
                // {S.NegativeOne: 1, S.Infinity: 1}
                let mut d = PyDict::new();
                d.insert(s::negative_one(), Exponent::Int(rsympy_num::Int::ONE));
                d.insert(s::infinity(), Exponent::Int(rsympy_num::Int::ONE));
                d
            }
            "" => raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'as_powers_dict'",
                    self.class_name()
                ),
            ),
            o => not_ported(format!("{o}.as_powers_dict")),
        }
    }

    /// `self.extract_multiplicatively(c)`: `self/c` when that keeps the
    /// properties of the arguments of `self`, else `None`.
    pub fn extract_multiplicatively(&self, c: &Expr) -> Option<Expr> {
        match self.method_owner(Method::ExtractMultiplicatively) {
            "Expr" => {}
            "" => raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'extract_multiplicatively'",
                    self.class_name()
                ),
            ),
            o => not_ported(format!("{o}.extract_multiplicatively")),
        }
        use crate::ops;
        let mut c = c.clone();
        if self.is_cls(C::NaN) {
            return None;
        }
        if c.is_cls(C::One) {
            return Some(self.clone());
        } else if c == *self {
            return Some(s::one());
        }

        if c.is_Add() {
            let (cc, pc) = c.primitive();
            if !cc.is_cls(C::One) {
                c = crate::mul::mul_with(vec![cc, pc], false);
            }
        }

        if c.is_Mul() {
            let (a, b) = crate::mul::as_two_terms(&c);
            let x = self.extract_multiplicatively(&a);
            return match x {
                Some(x) => x.extract_multiplicatively(&b),
                None => None,
            };
        }

        let quotient = ops::div(self, &c);
        if self.is_Number() {
            if self.is_cls(C::Infinity) {
                if c.is_positive() == Some(true) {
                    return Some(s::infinity());
                }
            } else if self.is_cls(C::NegativeInfinity) {
                if c.is_negative() == Some(true) {
                    return Some(s::infinity());
                } else if c.is_positive() == Some(true) {
                    return Some(s::negative_infinity());
                }
            } else if self.is_cls(C::ComplexInfinity) {
                if c.is_zero() != Some(true) {
                    return Some(s::complex_infinity());
                }
            } else if self.is_Integer() {
                if !quotient.is_Integer() {
                    return None;
                } else if self.is_positive() == Some(true) && quotient.is_negative() == Some(true) {
                    return None;
                } else {
                    return Some(quotient);
                }
            } else if self.is_Rational() {
                if !quotient.is_Rational() {
                    return None;
                } else if self.is_positive() == Some(true) && quotient.is_negative() == Some(true) {
                    return None;
                } else {
                    return Some(quotient);
                }
            } else if self.is_Float() {
                if !quotient.is_Float() {
                    return None;
                } else if self.is_positive() == Some(true) && quotient.is_negative() == Some(true) {
                    return None;
                } else {
                    return Some(quotient);
                }
            }
        } else if self.is_NumberSymbol() || self.is_Symbol() || self.is_cls(C::ImaginaryUnit) {
            if quotient.is_Mul() && quotient.args().len() == 2 {
                if quotient.arg(0).is_Integer()
                    && quotient.arg(0).is_positive() == Some(true)
                    && quotient.arg(1) == self
                {
                    return Some(quotient);
                }
            } else if quotient.is_Integer() && c.is_Number() {
                return Some(quotient);
            }
        } else if self.is_Add() {
            let (cs, ps) = self.primitive();
            // assert cs >= 1
            if c.is_Number() && !c.is_cls(C::NegativeOne) {
                // assert c != 1 (handled at top)
                if !cs.is_cls(C::One) {
                    let xc = if c.is_negative() == Some(true) {
                        cs.extract_multiplicatively(&ops::neg(&c))
                            .map(|xc| ops::neg(&xc))
                    } else {
                        cs.extract_multiplicatively(&c)
                    };
                    if let Some(xc) = xc {
                        return Some(ops::mul(&xc, &ps)); // rely on 2-arg Mul to restore Add
                    }
                }
                return None; // |c| != 1 can only be extracted from cs
            }
            if c == ps {
                return Some(cs);
            }
            // check args of ps
            let mut newargs = Vec::new();
            for arg in ps.args() {
                // all or nothing
                newargs.push(arg.extract_multiplicatively(&c)?);
            }
            if !cs.is_cls(C::One) {
                let args = newargs.iter().map(|t| ops::mul(&cs, t)).collect();
                // args may be in different order
                return Some(crate::add::unevaluated_add(args));
            } else {
                return Some(crate::add::from_args(newargs, None));
            }
        } else if self.is_Mul() {
            let mut args = self.args().to_vec();
            for i in 0..args.len() {
                if let Some(newarg) = args[i].extract_multiplicatively(&c) {
                    args[i] = newarg;
                    return Some(crate::mul::mul(args));
                }
            }
        } else if self.is_Pow() || self.is_cls(C::Exp) {
            let (sb, se) = self.as_base_exp();
            let (cb, ce) = c.as_base_exp();
            if cb == sb {
                if let Some(new_exp) = se.extract_additively(&ce) {
                    return Some(crate::power::pow(&sb, &new_exp));
                }
            } else if c == sb
                && let Some(new_exp) = se.extract_additively(&s::one())
            {
                return Some(crate::power::pow(&sb, &new_exp));
            }
        }

        None
    }

    /// `self.extract_additively(c)`: `self - c` when that moves all matching
    /// coefficients towards zero, else `None`.
    pub fn extract_additively(&self, c: &Expr) -> Option<Expr> {
        use crate::exprtools::{py_ge, py_gt, py_le, py_lt};
        use crate::ops;
        if !self.is_a(Tag::Expr) {
            raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'extract_additively'",
                    self.class_name()
                ),
            );
        }
        let _level = AdditiveLevel::enter();
        if self.is_cls(C::NaN) {
            return None;
        }
        if c.is_zero() == Some(true) {
            return Some(self.clone());
        } else if c == self {
            return Some(s::zero());
        } else if self.is_cls(C::Zero) {
            return None;
        }

        if self.is_Number() {
            if !c.is_Number() {
                return None;
            }
            let co = self;
            let diff = ops::sub(co, c);
            // XXX should we match types? i.e should 3 - .1 succeed?
            let zero = s::zero();
            if (py_gt(co, &zero) && py_ge(&diff, &zero) && py_lt(&diff, co))
                || (py_lt(co, &zero) && py_le(&diff, &zero) && py_gt(&diff, co))
            {
                return Some(diff);
            }
            return None;
        }

        if c.is_Number() {
            let (co, t) = self.as_coeff_Add(false);
            let xa = co.extract_additively(c)?;
            return Some(ops::add(&xa, &t));
        }

        // `x or y` on SymPy objects: `x` unless it is falsy.
        let or_else = |x: Option<Expr>, y: Expr| x.filter(|x| x.truthy()).unwrap_or(y);
        let one = s::one();
        // `diff.extract_additively(c) or diff`
        let extract_rest = |diff: &Expr| or_else(diff.extract_additively(c), diff.clone());

        // handle the args[0].is_Number case separately
        // since we will have trouble looking for the coeff of
        // a number.
        if c.is_Add() && c.arg(0).is_Number() {
            // whole term as a term factor
            let co = self.coeff(c, 1, false);
            let xa0 = ops::mul(&or_else(co.extract_additively(&one), s::zero()), c);
            if xa0.truthy() {
                let diff = ops::sub(self, &ops::mul(&co, c));
                let rv = ops::add(&xa0, &extract_rest(&diff));
                return rv.truthy().then_some(rv);
            }
            // term-wise
            let (h, t) = c.as_coeff_Add(false);
            let (sh, st) = self.as_coeff_Add(false);
            let xa = sh.extract_additively(&h)?;
            let xa2 = st.extract_additively(&t)?;
            return Some(ops::add(&xa, &xa2));
        }

        // whole term as a term factor
        let (co, diff) = {
            // _corem(self, c): co, diff from co*c + diff
            let mut co = Vec::new();
            let mut non = Vec::new();
            for i in self.add_args() {
                let ci = i.coeff(c, 1, false);
                if !ci.truthy() {
                    non.push(i);
                } else {
                    co.push(ci);
                }
            }
            (crate::add::add(co), crate::add::add(non))
        };
        let xa0 = ops::mul(&or_else(co.extract_additively(&one), s::zero()), c);
        if xa0.truthy() {
            let rv = ops::add(&xa0, &extract_rest(&diff));
            return rv.truthy().then_some(rv);
        }
        // term-wise
        let mut this = self.clone();
        let mut coeffs = Vec::new();
        for a in c.add_args() {
            let (ac, at) = a.as_coeff_Mul(false);
            let co = this.coeff(&at, 1, false);
            if !co.truthy() {
                return None;
            }
            let (coc, cot) = co.as_coeff_Add(false);
            let xa = coc.extract_additively(&ac)?;
            this = ops::sub(&this, &ops::mul(&co, &at));
            coeffs.push(ops::mul(&ops::add(&cot, &xa), &at));
        }
        coeffs.push(this);
        Some(crate::add::add(coeffs))
    }

    /// `self.atoms(*types)` for the nodes `is_type` picks: a set in SymPy,
    /// here in preorder (callers do not depend on the order).
    pub fn atoms_where(&self, is_type: impl Fn(&Expr) -> bool) -> Vec<Expr> {
        let mut out: Vec<Expr> = Vec::new();
        let mut seen = HashSet::default();
        for node in self.preorder() {
            if is_type(&node) && seen.insert(node.clone()) {
                out.push(node);
            }
        }
        out
    }
}

fn collect_free_symbols(
    e: &Expr,
    out: &mut Vec<Expr>,
    seen: &mut HashSet<Expr>,
    passed: &mut Passed,
) {
    // (`seen` is only filled if there are many)
    const FEW: usize = 8;
    let mut add = |s: &Expr| {
        let new = if out.len() < FEW {
            !out.iter()
                .any(|x| x.hash_value() == s.hash_value() && x == s)
        } else {
            if seen.is_empty() {
                seen.extend(out.iter().cloned());
            }
            seen.insert(s.clone())
        };
        if new {
            out.push(s.clone());
        }
    };
    if e.is_Symbol() {
        return add(e);
    }
    if let Some(syms) = crate::free_symbols::overridden(e) {
        return syms.iter().for_each(add);
    }
    if passed.again(e) {
        return;
    }
    for a in e.args() {
        collect_free_symbols(a, out, seen, passed);
    }
}

/// Whether the walk of [`collect_free_symbols`] comes to `symbol`.
fn finds_free_symbol(e: &Expr, symbol: &Expr, passed: &mut Passed) -> bool {
    if e.lacks(symbol) {
        return false;
    }
    if e.is_Symbol() {
        return e == symbol;
    }
    if e.is_cls(C::Derivative) {
        // the function's, and those of symbolic counts
        let (of, counts) = (e.arg(0), &e.args()[1..]);
        return finds_free_symbol(of, symbol, passed)
            || counts
                .iter()
                .any(|c| finds_free_symbol(c.arg(1), symbol, passed));
    }
    if let Some(syms) = crate::free_symbols::overridden(e) {
        return syms.contains(symbol);
    }
    !passed.again(e)
        && e.args()
            .iter()
            .any(|a| finds_free_symbol(a, symbol, passed))
}

/// Whether one of `symbols` occurs in `e`, if `e` is made of symbols and
/// numbers by addition, multiplication and powers.
fn has_symbol(e: &Expr, symbols: &[Expr]) -> Option<bool> {
    match e.cls() {
        C::Symbol | C::Dummy => Some(symbols.contains(e)),
        C::Add | C::Mul | C::Pow => {
            let mut found = false;
            for a in e.args() {
                found |= has_symbol(a, symbols)?;
            }
            Some(found)
        }
        _ => e.is_Number().then_some(false),
    }
}
