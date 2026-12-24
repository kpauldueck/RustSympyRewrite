//! `sympy.assumptions.handlers`: the functions multipledispatch picks for a
//! predicate and the class of its argument.
//!
//! The generated table gives the registered classes in the order
//! `Dispatcher.__call__` tries them; a handler that raises
//! `MDNotImplementedError` ([`Next`]) passes the question on to the next.

use crate::assume::{fuzzy_and, fuzzy_group, fuzzy_not, fuzzy_or};
use crate::basic::{Pattern, atoms};
use crate::construct::raw;
use crate::error::{ErrorKind, catch, not_ported, raise};
use crate::evalf::evalf;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions;
use crate::generated::ClassId as C;
use crate::generated::ClassId::{
    AlgebraicPredicate as Algebraic, AntihermitianPredicate as Antihermitian,
    CommutativePredicate as Commutative, ComplexElementsPredicate as ComplexElements,
    ComplexPredicate as Complex, CompositePredicate as Composite, DiagonalPredicate as Diagonal,
    EvenPredicate as Even, ExtendedNegativePredicate as ExtendedNegative,
    ExtendedNonNegativePredicate as ExtendedNonnegative,
    ExtendedNonPositivePredicate as ExtendedNonpositive,
    ExtendedNonZeroPredicate as ExtendedNonzero, ExtendedPositivePredicate as ExtendedPositive,
    ExtendedRealPredicate as ExtendedReal, FinitePredicate as Finite,
    FullRankPredicate as FullRank, HermitianPredicate as Hermitian,
    ImaginaryPredicate as Imaginary, InfinitePredicate as Infinite,
    IntegerElementsPredicate as IntegerElements, IntegerPredicate as Integer,
    InvertiblePredicate as Invertible, IrrationalPredicate as Irrational,
    IsTruePredicate as IsTrue, LowerTriangularPredicate as LowerTriangular,
    NegativeInfinitePredicate as NegativeInfinite, NegativePredicate as Negative,
    NonNegativePredicate as Nonnegative, NonPositivePredicate as Nonpositive,
    NonZeroPredicate as Nonzero, OddPredicate as Odd, OrthogonalPredicate as Orthogonal,
    PositiveDefinitePredicate as PositiveDefinite, PositiveInfinitePredicate as PositiveInfinite,
    PositivePredicate as Positive, PrimePredicate as Prime, RationalPredicate as Rational,
    RealElementsPredicate as RealElements, RealPredicate as Real, SquarePredicate as Square,
    SymmetricPredicate as Symmetric, UnitaryPredicate as Unitary,
    UpperTriangularPredicate as UpperTriangular, ZeroPredicate as Zero,
};
use crate::generated_assumptions::{HANDLER_LISTS, HANDLERS};
use crate::logic::boolalg::{and, conjuncts, or};
use crate::matrices::expressions as mex;
use crate::numbers::s;
use crate::{ops, relational};

use super::{ask, eval_ask, inv, q, relation};

/// `raise MDNotImplementedError`.
struct Next;

type Answer = Result<Option<bool>, Next>;

const YES: Option<bool> = Some(true);
const NO: Option<bool> = Some(false);

/// `predicate.eval(args, assumptions)`: what the first handler that has an
/// answer says.
pub fn eval(pred: C, args: &[Expr], assumptions: &Expr) -> Option<bool> {
    let row = HANDLERS.iter().find(|(c, _)| *c == pred)?;
    let [e] = args else {
        return None; // no handler takes more than one argument
    };
    for cls in HANDLER_LISTS[row.1[e.cls() as usize] as usize] {
        let ctx = Ctx { e, a: assumptions };
        if let Ok(r) = ctx.handle(pred, cls) {
            return r;
        }
    }
    None
}

/// `x._prec` of a number: 1 when `evalf` could not find a digit.
fn prec(x: &Expr) -> i64 {
    if let Some((_, p)) = x.as_float() {
        return p;
    }
    if !x.is_Number() {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '_prec'", x.class_name()),
        );
    }
    -1
}

fn negative(x: &Expr) -> Option<bool> {
    Some(relational::lt(x, &s::zero()).truthy())
}

fn positive(x: &Expr) -> Option<bool> {
    Some(relational::gt(x, &s::zero()).truthy())
}

/// The sign of the real part, when the imaginary part is 0: `test` of the
/// real part as a number.
fn real_part(e: &Expr, test: fn(&Expr) -> Option<bool>) -> Option<bool> {
    let (r, i) = e.as_real_imag();
    if r.is_cls(C::NaN) || i.is_cls(C::NaN) {
        return None;
    }
    // If the imaginary part can symbolically be shown to be zero then
    // we just evaluate the real part; otherwise we evaluate the imaginary
    // part to see if it actually evaluates to zero and if it does then
    // we make the comparison between the real part and zero.
    if i.truthy() {
        let i = evalf(&i, 2);
        if prec(&i) == 1 {
            return None;
        }
        if !i.is_cls(C::Zero) && i.truthy() {
            return NO;
        }
    }
    let r = evalf(&r, 2);
    if prec(&r) != 1 { test(&r) } else { None }
}

/// `_NegativePredicate_number(expr, assumptions)`.
fn negative_number(e: &Expr) -> Option<bool> {
    real_part(e, negative)
}

/// `_PositivePredicate_number(expr, assumptions)`.
fn positive_number(e: &Expr) -> Option<bool> {
    real_part(e, positive)
}

/// `int(expr.round())`, or `None` for a `TypeError`.
fn rounded(e: &Expr) -> Option<Expr> {
    match catch(|| {
        let r = crate::rounding::round(e, None);
        if !r.is_Integer() {
            // int(nan), int(I): TypeError; int(oo) as well
            if r.is_Number() && r.is_finite() == YES {
                not_ported("int() of a rounded number that is not an Integer");
            }
            raise(ErrorKind::TypeError, "Cannot convert to integer");
        }
        r
    }) {
        Ok(r) => Some(r),
        Err(e) if e.kind == ErrorKind::TypeError => None,
        Err(e) => raise(e.kind, e.message),
    }
}

/// `(expr - i).equals(0)` for numbers.
fn equals_zero(e: &Expr, i: &Expr) -> Option<bool> {
    let d = ops::sub(e, i);
    if d.is_zero() == YES {
        return YES;
    }
    if d.is_number() {
        // a value that evaluates to something else is not zero
        let v = evalf(&d, 2);
        if v.is_Float() && prec(&v) != 1 && v.is_zero() == NO {
            return NO;
        }
    }
    relational::equals(&d, &s::zero())
}

/// `_IntegerPredicate_number(expr, assumptions)`.
fn integer_number(e: &Expr) -> Option<bool> {
    Some(rounded(e).is_some_and(|i| equals_zero(e, &i) == YES))
}

/// `_PrimePredicate_number(expr, assumptions)`.
fn prime_number(e: &Expr) -> Option<bool> {
    let exact = atoms(e, &[Pattern::Class(C::Float)]).is_empty();
    let Some(i) = rounded(e) else { return NO };
    if equals_zero(e, &i) == NO {
        return NO;
    }
    // when not exact, we won't give a True or False
    // since the number represents an approximate value
    if exact {
        Some(rsympy_ntheory::isprime(&i.p()))
    } else {
        None
    }
}

/// `_EvenPredicate_number(expr, assumptions)`.
fn even_number(e: &Expr) -> Option<bool> {
    if e.is_Float() {
        return if crate::numbers::int_valued(e) {
            None
        } else {
            NO
        };
    }
    let Some(i) = rounded(e) else { return NO };
    if equals_zero(e, &i) != YES {
        return NO;
    }
    Some(!i.p().is_odd())
}

/// `_RealPredicate_number(expr, assumptions)`.
fn real_number(e: &Expr) -> Option<bool> {
    // let as_real_imag() work first since the expression may
    // be simpler to evaluate
    let i = evalf(&e.as_real_imag().1, 2);
    (prec(&i) != 1).then(|| !i.truthy())
}

/// `_Imaginary_number(expr, assumptions)`.
fn imaginary_number(e: &Expr) -> Option<bool> {
    let r = evalf(&e.as_real_imag().0, 2);
    (prec(&r) != 1).then(|| !r.truthy())
}

/// `expr.func == exp or (expr.is_Pow and expr.base == E)`.
fn is_exp(e: &Expr) -> bool {
    e.is_cls(C::Exp) || e.is_Pow() && e.arg(0).is_cls(C::Exp1)
}

/// `expr.exp` of an `exp` or a Pow.
fn exponent(e: &Expr) -> &Expr {
    if e.is_Pow() { e.arg(1) } else { e.arg(0) }
}

/// `x/I/pi`.
fn over_i_pi(x: &Expr) -> Expr {
    ops::div(&ops::div(x, &s::imaginary_unit()), &s::pi())
}

fn twice(x: &Expr) -> Expr {
    ops::mul(&Expr::integer(2), x)
}

fn minus_one(x: &Expr) -> Expr {
    ops::sub(x, &s::one())
}

/// A question: the argument and the assumptions.
struct Ctx<'a> {
    e: &'a Expr,
    a: &'a Expr,
}

impl Ctx<'_> {
    fn ask(&self, p: &Expr) -> Option<bool> {
        ask(p, self.a)
    }

    /// `ask(Q.<c>(x), assumptions)`.
    fn is(&self, c: C, x: &Expr) -> Option<bool> {
        self.ask(&q(c, x))
    }

    /// `ask(Q.<c>(x), assumptions)`, whether it is true.
    fn t(&self, c: C, x: &Expr) -> bool {
        self.is(c, x) == YES
    }

    /// `ask(Q.<c1>(expr) | Q.<c2>(expr) | ..., assumptions)`.
    fn any_of(&self, cs: &[C]) -> Answer {
        Ok(self.ask(
            &cs.iter()
                .map(|c| q(*c, self.e))
                .reduce(|a, b| or(vec![a, b]))
                .expect("predicates"),
        ))
    }

    /// `test_closed_group(expr, assumptions, key)`.
    fn closed_group(&self, key: C) -> Answer {
        Ok(fuzzy_group(
            self.e.args().iter().map(|a| self.is(key, a)),
            true,
        ))
    }

    /// The old assumption, or the next handler.
    fn old(&self, fact: Fact) -> Answer {
        match self.e.is(fact) {
            None => Err(Next),
            v => Ok(v),
        }
    }

    /// The handler of `pred` registered for the class `cls`.
    fn handle(&self, pred: C, cls: &str) -> Answer {
        match pred {
            Commutative | IsTrue => self.common(pred, cls),
            Finite | Infinite | PositiveInfinite | NegativeInfinite => self.calculus(pred, cls),
            Prime | Composite | Even | Odd => self.ntheory(pred, cls),
            Negative | Nonnegative | Nonzero | Zero | Nonpositive | Positive | ExtendedNegative
            | ExtendedNonnegative | ExtendedNonpositive | ExtendedNonzero | ExtendedPositive => {
                self.order(pred, cls)
            }
            Integer | Rational | Irrational | Real | ExtendedReal | Hermitian | Complex
            | Imaginary | Antihermitian | Algebraic => self.sets(pred, cls),
            _ => self.matrices(pred, cls),
        }
    }

    // -----------------------------------------------------------------------
    // handlers/matrices.py

    /// `all(ask(pred(arg), assumptions) for arg in args)`.
    fn all_of(&self, pred: C, args: &[Expr]) -> bool {
        args.iter().all(|a| self.t(pred, a))
    }

    /// Whether the matrix can be raised to the power `x`: `x` is an integer,
    /// and not negative unless the base is invertible.
    fn power_exists(&self, b: &Expr, x: &Expr) -> bool {
        if !self.t(Integer, x) {
            return false;
        }
        match self.ask(&inv(&q(Negative, x))) {
            YES => true,
            NO => self.t(Invertible, b),
            None => false,
        }
    }

    fn matrices(&self, pred: C, cls: &str) -> Answer {
        let (e, args) = (self.e, self.e.args());
        let square = || mex::is_square(e) == YES;
        let assumed = || conjuncts(self.a).contains(&q(pred, e)).then_some(true);
        let one = |n: &Expr| *n == s::one();
        let is_1x1 = || {
            let (r, c) = mex::shape(e);
            one(&r) && one(&c)
        };
        let small = || {
            let (r, c) = mex::shape(e);
            r == c && (one(&r) || r == s::zero())
        };
        // (of a MatrixSlice)
        let on_diag = || args[1] == args[2];
        let truth = |b: bool| b.then_some(true);
        Ok(match (pred, cls) {
            (Square, "MatrixExpr") => {
                let (r, c) = mex::shape(e);
                Some(r == c)
            }

            (Symmetric, "MatMul") => {
                let (_, m) = mex::as_coeff_mmul(e);
                let m = m.args();
                if self.all_of(Symmetric, m) || self.t(Diagonal, e) {
                    return Ok(YES);
                }
                if m.len() >= 2 && m[0] == mex::transpose_method(&m[m.len() - 1]) {
                    if m.len() == 2 {
                        return Ok(YES);
                    }
                    return Ok(self.is(Symmetric, &mex::mat_mul(m[1..m.len() - 1].to_vec())));
                }
                None
            }
            (Symmetric, "MatAdd") => Some(self.all_of(Symmetric, args)),
            (Symmetric, "MatrixSymbol") => {
                if !square() {
                    return Ok(NO);
                }
                if self.t(Diagonal, e) { YES } else { assumed() }
            }
            (Symmetric, "OneMatrix" | "ZeroMatrix") => self.is(Square, e),
            (Symmetric, "MatrixSlice") if self.t(Diagonal, e) => YES,

            (Invertible, "MatMul") => {
                let (_, m) = mex::as_coeff_mmul(e);
                if self.all_of(Invertible, m.args()) {
                    return Ok(YES);
                }
                m.args()
                    .iter()
                    .any(|a| self.is(Invertible, a) == NO)
                    .then_some(false)
            }
            (Invertible, "MatPow") => {
                if self.t(Integer, &args[1]) && args[1].is_negative() == NO {
                    self.is(Invertible, &args[0])
                } else {
                    None
                }
            }
            (Invertible, "MatAdd") => None,
            (Invertible, "MatrixBase") => {
                use crate::matrices::reductions::{ISZERO, SIMPLIFY};
                let m = e.as_mat().expect("a matrix");
                Some(m.is_square() && m.rank(ISZERO, SIMPLIFY) == m.rows())
            }
            (Invertible, "MatrixSymbol") if square() => assumed(),
            (Invertible, "MatrixExpr" | "MatrixSymbol") => (!square()).then_some(false),
            (Invertible, "BlockMatrix") => {
                if !square() {
                    return Ok(NO);
                }
                mex::blockmatrix::ask_invertible(e, &|x| self.is(Invertible, x))
            }
            (Invertible, "BlockDiagMatrix") => {
                if mex::blockmatrix::row_sizes(e) != mex::blockmatrix::col_sizes(e) {
                    return Ok(None);
                }
                fuzzy_and(args.iter().map(|a| self.is(Invertible, a)))
            }

            (Orthogonal | Unitary, "MatMul") => {
                let (factor, m) = mex::as_coeff_mmul(e);
                let unit = || match pred {
                    Orthogonal => one(&factor),
                    _ => one(&functions::call(C::Abs, vec![factor.clone()])),
                };
                if self.all_of(pred, m.args()) && unit() {
                    return Ok(YES);
                }
                m.args()
                    .iter()
                    .any(|a| self.is(Invertible, a) == NO)
                    .then_some(false)
            }
            (Orthogonal | Unitary, "MatPow") => {
                if self.t(Integer, &args[1]) {
                    self.is(pred, &args[0])
                } else {
                    None
                }
            }
            (Orthogonal, "MatAdd") => truth(args.len() == 1 && self.t(Orthogonal, &args[0])),
            (Orthogonal | Unitary, "MatrixSymbol") => {
                if !square() || self.is(Invertible, e) == NO {
                    return Ok(NO);
                }
                assumed()
            }

            (FullRank, "MatMul") => truth(self.all_of(FullRank, args)),
            (FullRank, "MatPow") => {
                if self.t(Integer, &args[1]) && self.ask(&inv(&q(Negative, &args[1]))) == YES {
                    self.is(FullRank, &args[0])
                } else {
                    None
                }
            }
            (FullRank, "MatrixSlice") => truth(self.t(Orthogonal, &args[0])),

            (PositiveDefinite, "MatMul") => {
                let (factor, m) = mex::as_coeff_mmul(e);
                let m = m.args();
                if self.all_of(PositiveDefinite, m) && relational::gt(&factor, &s::zero()).truthy()
                {
                    return Ok(YES);
                }
                if m.len() >= 2
                    && m[0] == mex::transpose_method(&m[m.len() - 1])
                    && self.t(FullRank, &m[0])
                {
                    let inner = mex::mat_mul(m[1..m.len() - 1].to_vec());
                    return Ok(self.is(PositiveDefinite, &inner));
                }
                None
            }
            // a power of a positive definite matrix is positive definite
            (PositiveDefinite, "MatPow") => truth(self.t(PositiveDefinite, &args[0])),
            (PositiveDefinite | UpperTriangular | LowerTriangular | Diagonal, "MatAdd") => {
                truth(self.all_of(pred, args))
            }
            (PositiveDefinite, "MatrixSymbol") if square() => assumed(),
            (PositiveDefinite, "MatrixSymbol") => NO,

            (Diagonal, "MatMul" | "MatrixSymbol" | "MatrixSlice") if small() => YES,
            (UpperTriangular | LowerTriangular | Diagonal, "MatMul") => {
                truth(self.all_of(pred, &mex::as_coeff_matrices(e).1))
            }
            (UpperTriangular | LowerTriangular | Diagonal, "MatrixSymbol") => assumed(),
            (UpperTriangular, "Transpose") => self.is(LowerTriangular, &args[0]),
            (LowerTriangular, "Transpose") => self.is(UpperTriangular, &args[0]),
            (Diagonal, "DiagonalMatrix" | "DiagMatrix") => YES,
            (Unitary | ComplexElements, "DFT") => YES,
            (RealElements | ComplexElements, "Factorization") => return self.closed_group(pred),
            // _Factorization: `predicate in expr.predicates`
            (_, "Factorization") => {
                if e.is_cls(C::Factorization) {
                    raise(ErrorKind::AttributeError, "predicates");
                }
                truth(mex::factorizations::predicate(e.cls()) == Some(pred))
            }

            (IntegerElements, "MatPow") => {
                if self.t(Integer, &args[1]) && args[1].is_negative() == NO {
                    self.is(pred, &args[0])
                } else {
                    None
                }
            }
            (
                Symmetric | UpperTriangular | LowerTriangular | Diagonal | RealElements
                | ComplexElements,
                "MatPow",
            ) => {
                if self.power_exists(&args[0], &args[1]) {
                    self.is(pred, &args[0])
                } else {
                    None
                }
            }
            (IntegerElements | RealElements | ComplexElements, "MatMul") => {
                let scalar = match pred {
                    IntegerElements => Integer,
                    RealElements => Real,
                    _ => Complex,
                };
                let group = |matrices: bool, key: C| {
                    let of = args.iter().filter(|x| mex::is_matrix_expr(x) == matrices);
                    fuzzy_group(of.map(|x| self.is(key, x)), true)
                };
                fuzzy_and([group(false, scalar), group(true, pred)])
            }
            (IntegerElements | RealElements | ComplexElements, "MatrixSlice") => {
                self.is(pred, &args[0])
            }
            (IntegerElements | RealElements | ComplexElements, "BlockMatrix") => Some(
                mex::blockmatrix::blocks(e)
                    .flat()
                    .iter()
                    .all(|b| self.t(pred, b)),
            ),
            (
                IntegerElements | RealElements | ComplexElements,
                "Determinant" | "HadamardProduct" | "MatAdd" | "Trace" | "Transpose" | "Inverse",
            ) => return self.closed_group(pred),
            (IntegerElements, "Identity" | "OneMatrix" | "ZeroMatrix") => YES,

            // what most of them have in common
            (Invertible, "Inverse") => YES,
            (_, "Inverse" | "Transpose") => self.is(pred, &args[0]),
            (_, "MatrixSlice") => {
                if on_diag() {
                    self.is(pred, &args[0])
                } else {
                    None
                }
            }
            (_, "Identity") => YES,
            (_, "ZeroMatrix") => Some(matches!(pred, UpperTriangular | LowerTriangular | Diagonal)),
            (_, "OneMatrix") => Some(is_1x1()),
            _ => unported(pred, cls),
        })
    }

    /// `HermitianPredicate` and `AntihermitianPredicate` of an explicit
    /// matrix.
    fn hermitian_matrix(&self, anti: bool) -> Answer {
        let m = self.e.as_mat().expect("a matrix");
        let mut known = true;
        for i in 0..m.rows() {
            for j in i..m.cols() {
                let mut c = m.get(j, i).conjugate();
                if anti {
                    c = ops::neg(&c);
                }
                let cond = relational::equality(&m.get(i, j), &c);
                match cond.cls() {
                    C::BooleanTrue => {}
                    C::BooleanFalse => return Ok(NO),
                    _ => known = false,
                }
            }
        }
        if known { Ok(YES) } else { Err(Next) }
    }

    // -----------------------------------------------------------------------
    // handlers/common.py

    fn common(&self, pred: C, cls: &str) -> Answer {
        let (e, a) = (self.e, self.a);
        Ok(match (pred, cls) {
            (Commutative, "Symbol") => {
                let assumps = conjuncts(a);
                let p = q(Commutative, e);
                let not_p = assumps.contains(&inv(&p));
                match e.is_commutative() {
                    Some(c) => Some(c && !not_p),
                    None if assumps.contains(&p) => YES,
                    None => Some(!not_p),
                }
            }
            (Commutative, "Basic") => Some(e.args().iter().all(|x| self.t(Commutative, x))),
            (Commutative, _) => YES,
            (IsTrue, "BooleanTrue") => YES,
            (IsTrue, "BooleanFalse") => NO,
            (IsTrue, "AppliedPredicate") => self.ask(e),
            (IsTrue, "Not") => {
                let arg = e.arg(0);
                if arg.is_Symbol() {
                    // symbol used as abstract boolean object
                    return Ok(None);
                }
                self.ask(arg).map(|v| !v)
            }
            (IsTrue, "Or") => {
                let mut result = NO;
                for arg in e.args() {
                    match self.ask(arg) {
                        YES => return Ok(YES),
                        None => result = None,
                        _ => {}
                    }
                }
                result
            }
            (IsTrue, "And") => {
                let mut result = YES;
                for arg in e.args() {
                    match self.ask(arg) {
                        NO => return Ok(NO),
                        None => result = None,
                        _ => {}
                    }
                }
                result
            }
            (IsTrue, "Implies") => self.ask(&or(vec![inv(e.arg(0)), e.arg(1).clone()])),
            (IsTrue, "Equivalent") => {
                let [p, q] = e.args() else {
                    raise(
                        ErrorKind::ValueError,
                        "too many values to unpack (expected 2)",
                    )
                };
                let Some(pt) = self.ask(p) else {
                    return Ok(None);
                };
                self.ask(q).map(|qt| pt == qt)
            }
            _ => unported(pred, cls),
        })
    }

    // -----------------------------------------------------------------------
    // handlers/calculus.py

    fn calculus(&self, pred: C, cls: &str) -> Answer {
        let (e, a) = (self.e, self.a);
        Ok(match (pred, cls) {
            (Finite, "Symbol") => match e.is_finite() {
                Some(b) => Some(b),
                None => conjuncts(a).contains(&q(Finite, e)).then_some(true),
            },
            (Finite, "Add") => {
                // `sign` is -1 before the first unbounded term
                let mut sign: Option<Option<bool>> = None;
                let mut result = YES;
                for arg in e.args() {
                    let bounded = self.is(Finite, arg);
                    if bounded == YES {
                        continue;
                    }
                    let s = self.is(ExtendedPositive, arg);
                    // if there has been more than one sign or if the sign of this arg
                    // is None and Bounded is None or there was already
                    // an unknown sign, return None
                    if sign.is_some_and(|x| x != s)
                        || s.is_none() && (bounded.is_none() || sign == Some(None))
                    {
                        return Ok(None);
                    }
                    sign = Some(s);
                    // once False, do not change
                    if result != NO {
                        result = bounded;
                    }
                }
                result
            }
            (Finite, "Mul") => {
                let mut result = YES;
                let mut possible_zero = false;
                for arg in e.args() {
                    match self.is(Finite, arg) {
                        YES => {
                            if self.is(Zero, arg) != NO {
                                if result == NO {
                                    return Ok(None);
                                }
                                possible_zero = true;
                            }
                        }
                        None => {
                            if result.is_none() || self.is(ExtendedNonzero, arg).is_none() {
                                return Ok(None);
                            }
                            if result != NO {
                                result = None;
                            }
                        }
                        _ => {
                            if possible_zero {
                                return Ok(None);
                            }
                            result = NO;
                        }
                    }
                }
                result
            }
            (Finite, "Pow") => {
                let (b, x) = (e.arg(0), e.arg(1));
                if b.is_cls(C::Exp1) {
                    return Ok(self.is(Finite, x));
                }
                let base_bounded = self.is(Finite, b);
                let exp_bounded = self.is(Finite, x);
                if base_bounded.is_none() && exp_bounded.is_none() {
                    // Common Case
                    return Ok(None);
                }
                if base_bounded == NO && self.t(ExtendedNonzero, x) {
                    return Ok(NO);
                }
                if base_bounded == YES && exp_bounded == YES {
                    let is_base_zero = self.is(Zero, b);
                    let is_exp_negative = self.is(Negative, x);
                    if is_base_zero == YES && is_exp_negative == YES {
                        return Ok(NO);
                    }
                    if is_base_zero != NO && is_exp_negative != NO {
                        return Ok(None);
                    }
                    return Ok(YES);
                }
                let abs = functions::call(C::Abs, vec![b.clone()]);
                let le_one = || relational::le(&abs, &s::one()).is_cls(C::BooleanTrue);
                let ge_one = || relational::ge(&abs, &s::one()).is_cls(C::BooleanTrue);
                if le_one() && self.t(ExtendedPositive, x)
                    || ge_one() && self.t(ExtendedNegative, x)
                {
                    return Ok(YES);
                }
                if ge_one() && exp_bounded == NO {
                    return Ok(NO);
                }
                None
            }
            (Finite, "exp") => self.is(Finite, e.arg(0)),
            (Finite, "log") => {
                // After complex -> finite fact is registered to new assumption system,
                // querying Q.infinite may be removed.
                if self.t(Infinite, e.arg(0)) {
                    return Ok(NO);
                }
                self.ask(&inv(&q(Zero, e.arg(0))))
            }
            (Finite, "ComplexInfinity" | "Infinity" | "NegativeInfinity") => NO,
            (Finite, "NaN") => None,
            (
                Finite,
                "cos" | "sin" | "Number" | "Pi" | "Exp1" | "GoldenRatio" | "TribonacciConstant"
                | "ImaginaryUnit" | "sign",
            ) => YES,
            (Infinite, "Expr") => fuzzy_not(eval_ask(&q(Finite, e), a)),
            (PositiveInfinite, c) => Some(c == "Infinity"),
            (NegativeInfinite, c) => Some(c == "NegativeInfinity"),
            _ => unported(pred, cls),
        })
    }

    // -----------------------------------------------------------------------
    // handlers/ntheory.py

    fn ntheory(&self, pred: C, cls: &str) -> Answer {
        let e = self.e;
        let args = e.args();
        Ok(match (pred, cls) {
            (Prime, "Expr") => return self.old(Fact::Prime),
            (Composite, "Expr") => return self.old(Fact::Composite),
            (Even, "Expr") => return self.old(Fact::Even),
            (Odd, "Expr") => return self.old(Fact::Odd),
            (Prime, "Mul" | "Pow" | "Basic") if e.is_number() => prime_number(e),
            (Prime, "Basic") => None,
            (Prime, "Mul") => {
                if args.iter().any(|x| !self.t(Integer, x)) {
                    return Ok(None);
                }
                args.iter()
                    .any(|x| x.is_number() && x.is_composite() == YES)
                    .then_some(false)
            }
            (Prime, "Pow") => {
                let (b, x) = (&args[0], &args[1]);
                if !(self.t(Integer, x) && self.t(Integer, b)) {
                    return Ok(None);
                }
                let prime_base = self.is(Prime, b);
                if prime_base == NO {
                    return Ok(NO);
                }
                let is_exp_one = self.ask(&relation(C::EqualityPredicate, x, &s::one()));
                match (prime_base, is_exp_one) {
                    (_, NO) => NO,
                    (YES, YES) => YES,
                    _ => None,
                }
            }
            (Prime, "Integer") => Some(rsympy_ntheory::isprime(&e.p())),
            (Prime | Even, "Rational" | "Infinity" | "NegativeInfinity" | "ImaginaryUnit") => NO,
            (Prime, "Float" | "NumberSymbol") => prime_number(e),
            (Prime | Even, "NaN") => None,
            (Composite, "Basic") => match self.is(Positive, e) {
                YES => match self.is(Integer, e) {
                    YES => {
                        let Some(prime) = self.is(Prime, e) else {
                            return Ok(None);
                        };
                        // Positive integer which is not prime is not
                        // necessarily composite
                        match self.ask(&relation(C::EqualityPredicate, e, &s::one())) {
                            YES => NO,
                            None => None,
                            _ => Some(!prime),
                        }
                    }
                    other => other,
                },
                other => other,
            },
            (Even, "Basic" | "Mul" | "Add" | "Pow") if e.is_number() => even_number(e),
            (Even, "Basic") => None,
            (Even, "Mul") => {
                // Even * Integer    -> Even
                // Integer*Odd       -> Integer
                // Odd * Odd         -> Odd
                // Even * Even       -> Even
                // Integer*Integer   -> Even if Integer + Integer = Odd
                // otherwise         -> ?
                let (mut even, mut odd, mut irrational) = (false, 0, false);
                let mut acc = s::one();
                for arg in args {
                    // check for all integers and at least one even
                    if self.t(Integer, arg) {
                        if self.t(Even, arg) {
                            even = true;
                        } else if self.t(Odd, arg) {
                            odd += 1;
                        } else if !even && !acc.is_cls(C::One) && self.t(Odd, &ops::add(&acc, arg))
                        {
                            even = true;
                        }
                    } else if self.t(Irrational, arg) {
                        // one irrational makes the result False
                        // two makes it undefined
                        if irrational {
                            return Ok(None);
                        }
                        irrational = true;
                    } else {
                        return Ok(None);
                    }
                    acc = arg.clone();
                }
                if irrational {
                    NO
                } else if even {
                    YES
                } else {
                    (odd == args.len()).then_some(false)
                }
            }
            (Even, "Add") => {
                let mut result = true;
                for arg in args {
                    if self.t(Even, arg) {
                    } else if self.t(Odd, arg) {
                        result = !result;
                    } else {
                        return Ok(None);
                    }
                }
                Some(result)
            }
            (Even, "Pow") => {
                let (b, x) = (&args[0], &args[1]);
                if !self.t(Integer, x) {
                    return Ok(None);
                }
                if self.t(Positive, x) {
                    return Ok(self.is(Even, b));
                }
                let odd = and(vec![inv(&q(Negative, x)), q(Odd, b)]);
                (self.ask(&odd) == YES || b.is_cls(C::NegativeOne)).then_some(false)
            }
            (Even, "Integer") => Some(!e.p().is_odd()),
            (Even, "NumberSymbol") => even_number(e),
            (Even, "Abs" | "re") => {
                if !self.t(Real, &args[0]) {
                    return Ok(None);
                }
                self.is(Even, &args[0])
            }
            (Even, "im") => self.t(Real, &args[0]).then_some(true),
            (Odd, "Basic") => match self.is(Integer, e) {
                YES => fuzzy_not(self.is(Even, e)),
                other => other,
            },
            _ => unported(pred, cls),
        })
    }

    // -----------------------------------------------------------------------
    // handlers/order.py

    fn order(&self, pred: C, cls: &str) -> Answer {
        let e = self.e;
        let args = e.args();
        Ok(match (pred, cls) {
            (Negative, "Expr") => return self.old(Fact::Negative),
            (Nonnegative, "Expr") => return self.old(Fact::Nonnegative),
            (Nonzero, "Expr") => return self.old(Fact::Nonzero),
            (Zero, "Expr") => return self.old(Fact::Zero),
            (Nonpositive, "Expr") => return self.old(Fact::Nonpositive),
            (Positive, "Expr") => return self.old(Fact::Positive),
            (Negative, "Pow") if args[0].is_cls(C::Exp1) => {
                // Exponential is always positive:
                self.t(Real, &args[1]).then_some(false)
            }
            (Negative, "Basic" | "Add" | "Mul" | "Pow") if e.is_number() => negative_number(e),
            (Negative | Positive | Nonnegative | Nonpositive, "Basic") if !e.is_number() => None,
            (Negative | Positive, "Add") if !e.is_number() => {
                // Positive + Positive -> Positive, ...
                let real = self.is(Real, e);
                if real != YES {
                    return Ok(real);
                }
                let opposite = if pred == Negative { Positive } else { Negative };
                let mut weak = 0;
                for arg in args {
                    if self.is(pred, arg) != YES {
                        if self.is(opposite, arg) != NO {
                            return Ok(None);
                        }
                        weak += 1;
                    }
                }
                (weak < args.len()).then_some(true)
            }
            (Negative, "Mul") => {
                let mut result = None;
                for arg in args {
                    let r = result.unwrap_or(false);
                    if self.t(Negative, arg) {
                        result = Some(!r);
                    } else if self.t(Positive, arg) {
                        result = Some(r);
                    } else {
                        return Ok(None);
                    }
                }
                result
            }
            (Negative, "Pow") => {
                let (b, x) = (&args[0], &args[1]);
                if self.t(Real, b) {
                    if self.t(Positive, b) && self.t(Real, x) {
                        return Ok(NO);
                    }
                    if self.t(Even, x) {
                        return Ok(NO);
                    }
                    if self.t(Odd, x) {
                        return Ok(self.is(Negative, b));
                    }
                }
                None
            }
            (Negative, "Abs" | "ImaginaryUnit") => NO,
            (Negative, "exp") => {
                if self.t(Real, &args[0]) {
                    return Ok(NO);
                }
                return Err(Next);
            }
            (Nonnegative, "Basic") => match fuzzy_not(negative_number(e)) {
                YES => self.is(Real, e),
                other => other,
            },
            (Nonpositive, "Basic") => match fuzzy_not(positive_number(e)) {
                YES => self.is(Real, e),
                other => other,
            },
            (Nonzero, "Basic") => {
                if ask(&q(Real, e), &s::true_()) == NO {
                    return Ok(NO);
                }
                if !e.is_number() {
                    return Ok(None);
                }
                // if there are no symbols just evalf
                let (r, i) = evalf(e, 2).as_real_imag();
                fuzzy_or([r, i].iter().map(|x| (prec(x) != 1).then(|| x.truthy())))
            }
            (Nonzero, "Add") => {
                let all = |c: C| args.iter().all(|x| self.t(c, x));
                (all(Positive) || all(Negative)).then_some(true)
            }
            (Nonzero, "Mul") => {
                for arg in args {
                    let result = self.is(Nonzero, arg);
                    if result != YES {
                        return Ok(result);
                    }
                }
                YES
            }
            (Nonzero, "Pow" | "Abs") => self.is(Nonzero, &args[0]),
            (Nonzero | Positive, "NaN") => None,
            (Zero, "Basic") => fuzzy_and([Nonzero, Real].iter().map(|c| {
                let v = self.is(*c, e);
                if *c == Nonzero { fuzzy_not(v) } else { v }
            })),
            (Zero, "Mul") => {
                // TODO: This should be deducible from the nonzero handler
                fuzzy_or(args.iter().map(|x| self.is(Zero, x)))
            }
            (Positive, "Determinant" | "Trace") => {
                self.t(PositiveDefinite, &args[0]).then_some(true)
            }
            (Positive, "MatrixElement") => {
                (args[1] == args[2] && self.t(PositiveDefinite, &args[0])).then_some(true)
            }
            (Positive, "Pow") if args[0].is_cls(C::Exp1) => {
                let x = &args[1];
                if self.t(Real, x) {
                    return Ok(YES);
                }
                if self.t(Imaginary, x) {
                    return Ok(self.even_over_i_pi(x));
                }
                None
            }
            (Positive, "Basic" | "Add" | "Mul" | "Pow") if e.is_number() => positive_number(e),
            (Positive, "Mul") => {
                let mut result = true;
                for arg in args {
                    if self.t(Positive, arg) {
                    } else if self.t(Negative, arg) {
                        result = !result;
                    } else {
                        return Ok(None);
                    }
                }
                Some(result)
            }
            (Positive, "Pow") => {
                let (b, x) = (&args[0], &args[1]);
                if self.t(Positive, b) && self.t(Real, x) {
                    return Ok(YES);
                }
                if self.t(Negative, b) {
                    if self.t(Even, x) {
                        return Ok(YES);
                    }
                    if self.t(Odd, x) {
                        return Ok(NO);
                    }
                }
                None
            }
            (Positive, "exp") => {
                let x = &args[0];
                if self.t(Real, x) {
                    return Ok(YES);
                }
                if self.t(Imaginary, x) {
                    return Ok(self.even_over_i_pi(x));
                }
                None
            }
            (Positive, "log") => {
                let r = self.is(Real, &args[0]);
                if r != YES {
                    return Ok(r);
                }
                let x = minus_one(&args[0]);
                if self.t(Positive, &x) {
                    return Ok(YES);
                }
                self.t(Negative, &x).then_some(false)
            }
            (Positive, "factorial") => {
                let x = &args[0];
                (self.ask(&and(vec![q(Integer, x), q(Positive, x)])) == YES).then_some(true)
            }
            (Positive, "ImaginaryUnit") => NO,
            (Positive, "Abs") => self.is(Nonzero, e),
            (Positive, "atan") => self.is(Positive, &args[0]),
            (Positive, "asin") => {
                let x = &args[0];
                let plus = ops::add(x, &s::one());
                if self.ask(&and(vec![q(Positive, x), q(Nonpositive, &minus_one(x))])) == YES {
                    return Ok(YES);
                }
                (self.ask(&and(vec![q(Negative, x), q(Nonnegative, &plus)])) == YES)
                    .then_some(false)
            }
            (Positive, "acos") => {
                let x = &args[0];
                let plus = ops::add(x, &s::one());
                let inside = and(vec![q(Nonpositive, &minus_one(x)), q(Nonnegative, &plus)]);
                (self.ask(&inside) == YES).then_some(true)
            }
            (Positive, "acot") => self.is(Real, &args[0]),
            (ExtendedNegative, "object") => return self.any_of(&[Negative, NegativeInfinite]),
            (ExtendedPositive, "object") => return self.any_of(&[Positive, PositiveInfinite]),
            (ExtendedNonzero, "object") => {
                return self.any_of(&[NegativeInfinite, Negative, Positive, PositiveInfinite]);
            }
            (ExtendedNonpositive, "object") => {
                return self.any_of(&[NegativeInfinite, Negative, Zero]);
            }
            (ExtendedNonnegative, "object") => {
                return self.any_of(&[Zero, Positive, PositiveInfinite]);
            }
            _ => unported(pred, cls),
        })
    }

    /// `ask(Q.even(x/(I*pi)), assumptions)`.
    fn even_over_i_pi(&self, x: &Expr) -> Option<bool> {
        let d = ops::mul(&s::imaginary_unit(), &s::pi());
        self.is(Even, &ops::div(x, &d))
    }

    // -----------------------------------------------------------------------
    // handlers/sets.py

    fn sets(&self, pred: C, cls: &str) -> Answer {
        let e = self.e;
        let args = e.args();
        let old = match pred {
            Integer => Fact::Integer,
            Rational => Fact::Rational,
            Irrational => Fact::Irrational,
            Real => Fact::Real,
            Complex => Fact::Complex,
            _ => Fact::Imaginary,
        };
        if cls == "Expr" {
            return self.old(old);
        }
        let yes = |b: bool| b.then_some(true);
        Ok(match (pred, cls) {
            (Integer, "int" | "Integer") => YES,
            (Integer, "Add" | "Pow" | "Mul") if e.is_number() => integer_number(e),
            (Integer, "Add") => return self.closed_group(Integer),
            (Integer, "Pow") => {
                let (b, x) = (&args[0], &args[1]);
                let all = |qs: &[Expr]| fuzzy_and(qs.iter().map(|p| self.ask(p))) == YES;
                if all(&[inv(&q(Zero, b)), q(Finite, b), q(Zero, x)]) {
                    return Ok(YES);
                }
                if !all(&[q(Integer, b), q(Integer, x)]) {
                    return Ok(None);
                }
                let any = [
                    q(Positive, x),
                    and(vec![q(Nonnegative, x), inv(&q(Zero, b))]),
                    q(Zero, &minus_one(b)),
                    q(Zero, &ops::add(b, &s::one())),
                ];
                yes(fuzzy_or(any.iter().map(|p| self.ask(p))) == YES)
            }
            (Integer, "Mul") => {
                let mut output = true;
                for arg in args {
                    if self.t(Integer, arg) {
                        continue;
                    }
                    if arg.is_Rational() {
                        if arg.q() == rsympy_num::Int::from(2) {
                            return Ok(self.is(Even, &twice(e)));
                        }
                        // `if ~(arg.q & 1)` is always true
                        return Ok(None);
                    } else if self.t(Irrational, arg) {
                        if !output {
                            return Ok(None);
                        }
                        output = false;
                    } else {
                        return Ok(None);
                    }
                }
                Some(output)
            }
            (Integer, "Abs") => yes(self.t(Integer, &args[0])),
            (
                Integer | Rational,
                "Exp1" | "GoldenRatio" | "ImaginaryUnit" | "Infinity" | "NegativeInfinity" | "Pi"
                | "TribonacciConstant",
            )
            | (Integer, "Rational") => NO,
            (Rational, "Rational") => YES,
            (Rational, "Float") => None,
            (Rational, "Add" | "Mul") => {
                if e.is_number() && e.as_real_imag().1.truthy() {
                    return Ok(NO);
                }
                return self.closed_group(Rational);
            }
            (Rational, "Pow") => {
                let (b, x) = (&args[0], &args[1]);
                if b.is_cls(C::Exp1) {
                    if self.t(Rational, x) {
                        return Ok(self.is(Zero, x));
                    }
                    return Ok(None);
                }
                let always = |p: &Expr| ask(p, &s::true_()) == YES;
                let is_exp_integer = self.is(Integer, x);
                if is_exp_integer == YES {
                    if self.t(Rational, b) {
                        let is_base_zero = self.is(Zero, b);
                        if is_base_zero == NO {
                            return Ok(YES);
                        }
                        if is_base_zero == YES && always(&q(Positive, x)) {
                            return Ok(YES);
                        }
                    }
                    if self.is(Algebraic, b) == NO {
                        return Ok(self.is(Zero, x));
                    }
                    if self.t(Irrational, b)
                        && always(&relation(C::EqualityPredicate, x, &s::negative_one()))
                    {
                        return Ok(NO);
                    }
                } else if self.t(Rational, x) {
                    if self.t(Prime, b) && is_exp_integer == NO {
                        return Ok(NO);
                    }
                    if always(&q(Zero, b)) && always(&q(Positive, x)) {
                        return Ok(YES);
                    }
                    if always(&relation(C::EqualityPredicate, b, &s::one())) {
                        return Ok(YES);
                    }
                }
                None
            }
            (Rational | Algebraic, "asin" | "atan" | "cos" | "sin" | "tan" | "exp") => {
                if !self.t(pred, &args[0]) {
                    return Ok(None);
                }
                self.ask(&inv(&q(Nonzero, &args[0])))
            }
            (Rational | Algebraic, "acot" | "cot") => self.t(pred, &args[0]).then_some(false),
            (Rational | Algebraic, "acos" | "log") => {
                if !self.t(pred, &args[0]) {
                    return Ok(None);
                }
                self.ask(&inv(&q(Nonzero, &minus_one(&args[0]))))
            }
            (Irrational, "Basic") => match self.is(Real, e) {
                YES => fuzzy_not(self.is(Rational, e)),
                other => other,
            },
            (
                Real,
                "Abs" | "Exp1" | "Float" | "GoldenRatio" | "im" | "Pi" | "Rational" | "re"
                | "TribonacciConstant",
            ) => YES,
            (Real, "ImaginaryUnit" | "Infinity" | "NegativeInfinity") => NO,
            (Real, "Add" | "Mul" | "Pow") if e.is_number() => real_number(e),
            (Real, "Add") => return self.closed_group(Real),
            (Real, "Mul") => {
                let mut result = true;
                for arg in args {
                    if self.t(Real, arg) {
                    } else if self.t(Imaginary, arg) {
                        result = !result;
                    } else {
                        return Ok(None);
                    }
                }
                Some(result)
            }
            (Real, "Pow") => self.real_pow(),
            (Real, "cos" | "sin") => yes(self.t(Real, &args[0])),
            (Real, "exp") => self.exp_is_real(&args[0]),
            (Real, "log") => self.is(Positive, &args[0]),
            (ExtendedReal, "object") => {
                return self.any_of(&[
                    NegativeInfinite,
                    Negative,
                    Zero,
                    Positive,
                    PositiveInfinite,
                ]);
            }
            (ExtendedReal, "Infinity" | "NegativeInfinity") => YES,
            (ExtendedReal, "Add" | "Mul" | "Pow") => return self.closed_group(ExtendedReal),
            (Hermitian | Antihermitian, "MatrixBase") => {
                return self.hermitian_matrix(pred == Antihermitian);
            }
            (Hermitian | Antihermitian, "object") if e.as_mat().is_some() => None,
            (Integer, "Determinant" | "MatrixElement" | "Trace") => {
                self.is(IntegerElements, &args[0])
            }
            (Real, "Determinant" | "MatrixElement" | "Trace") => self.is(RealElements, &args[0]),
            (Complex, "Determinant" | "MatrixElement" | "Trace") => {
                self.is(ComplexElements, &args[0])
            }
            (Hermitian, "object") => self.is(Real, e),
            (Hermitian | Antihermitian, "Add" | "Mul" | "Pow") if e.is_number() => {
                return Err(Next);
            }
            (Hermitian | Antihermitian, "Add") => return self.closed_group(pred),
            (Hermitian | Antihermitian, "Mul") => {
                let mut nccount = 0;
                let mut result = pred == Hermitian;
                for arg in args {
                    if self.t(Antihermitian, arg) {
                        result = !result;
                    } else if !self.t(Hermitian, arg) {
                        return Ok(None);
                    }
                    if self.ask(&inv(&q(Commutative, arg))) == YES {
                        nccount += 1;
                        if nccount > 1 {
                            return Ok(None);
                        }
                    }
                }
                Some(result)
            }
            (Hermitian, "Pow") => {
                let (b, x) = (&args[0], &args[1]);
                let holds = if b.is_cls(C::Exp1) {
                    self.t(Hermitian, x)
                } else {
                    self.t(Hermitian, b) && self.t(Integer, x)
                };
                if !holds {
                    return Err(Next);
                }
                YES
            }
            (Hermitian, "cos" | "sin" | "exp") => {
                if !self.t(Hermitian, &args[0]) {
                    return Err(Next);
                }
                YES
            }
            (
                Complex,
                "Abs" | "cos" | "exp" | "im" | "ImaginaryUnit" | "log" | "Number" | "NumberSymbol"
                | "re" | "sin",
            ) => YES,
            (Complex, "Infinity" | "NegativeInfinity") => NO,
            (Complex, "Pow") if args[0].is_cls(C::Exp1) => YES,
            (Complex, "Add" | "Mul" | "Pow") => return self.closed_group(Complex),
            (Complex | Imaginary, "NaN") => None,
            (Imaginary, "ImaginaryUnit") => YES,
            (Imaginary, "Add" | "Mul" | "Pow") if e.is_number() => imaginary_number(e),
            (Imaginary, "Add") => {
                let mut reals = 0;
                for arg in args {
                    if self.t(Imaginary, arg) {
                    } else if self.t(Real, arg) {
                        reals += 1;
                    } else {
                        return Ok(None);
                    }
                }
                if reals == 0 {
                    YES
                } else {
                    // two reals could sum 0 thus giving an imaginary
                    (reals == 1 || reals == args.len()).then_some(false)
                }
            }
            (Imaginary, "Mul") => {
                let mut result = false;
                for arg in args {
                    if self.t(Imaginary, arg) {
                        result = !result;
                    } else if !self.t(Real, arg) {
                        return Ok(None);
                    }
                }
                Some(result)
            }
            (Imaginary, "Pow") => self.imaginary_pow(),
            (Imaginary, "exp") => self.exp_is_imaginary(&args[0]),
            (Imaginary, "log") => {
                let x = &args[0];
                if self.t(Real, x) {
                    return Ok(self.t(Positive, x).then_some(false));
                }
                // XXX it should be enough to do
                // return ask(Q.nonpositive(expr.args[0]), assumptions)
                // but ask(Q.nonpositive(exp(x)), Q.imaginary(x)) -> None;
                // it should return True since exp(x) will be either 0 or complex
                if is_exp(x) {
                    let i = s::imaginary_unit();
                    let y = exponent(x);
                    if *y == i || *y == ops::neg(&i) {
                        return Ok(YES);
                    }
                }
                (self.is(Imaginary, x) == NO).then_some(false)
            }
            (Imaginary, "Number" | "NumberSymbol") => Some(!e.as_real_imag().1.is_cls(C::Zero)),
            (Antihermitian, "object") => {
                if self.t(Zero, e) {
                    return Ok(YES);
                }
                self.is(Imaginary, e)
            }
            (Antihermitian, "Pow") => {
                let (b, x) = (&args[0], &args[1]);
                if self.t(Hermitian, b) {
                    if self.t(Integer, x) {
                        return Ok(NO);
                    }
                } else if self.t(Antihermitian, b) {
                    if self.t(Even, x) {
                        return Ok(NO);
                    } else if self.t(Odd, x) {
                        return Ok(YES);
                    }
                }
                return Err(Next);
            }
            (
                Algebraic,
                "Float" | "GoldenRatio" | "ImaginaryUnit" | "TribonacciConstant" | "Rational",
            ) => YES,
            (Algebraic, "ComplexInfinity" | "Exp1" | "Infinity" | "NegativeInfinity" | "Pi") => NO,
            (Algebraic, "Add" | "Mul") => return self.closed_group(Algebraic),
            (Algebraic, "Pow") => {
                let (b, x) = (&args[0], &args[1]);
                if b.is_cls(C::Exp1) {
                    if self.t(Algebraic, x) {
                        return Ok(self.ask(&inv(&q(Nonzero, x))));
                    }
                    return Ok(None);
                }
                if b.is_cls(C::Pi) {
                    return Ok((self.t(Integer, x) && self.t(Positive, x)).then_some(false));
                }
                let exp_rational = self.is(Rational, x);
                let base_algebraic = self.is(Algebraic, b);
                let exp_algebraic = self.is(Algebraic, x);
                if base_algebraic == YES && exp_algebraic == YES {
                    if exp_rational == YES {
                        return Ok(YES);
                    }
                    // Check based on the Gelfond-Schneider theorem:
                    // If the base is algebraic and not equal to 0 or 1, and the exponent
                    // is irrational,then the result is transcendental.
                    let ne = |n: &Expr| relation(C::UnequalityPredicate, b, n);
                    let known = and(vec![ne(&s::zero()), ne(&s::one())]);
                    if ask(&known, &s::true_()) == YES && exp_rational == NO {
                        return Ok(NO);
                    }
                }
                None
            }
            _ => unported(pred, cls),
        })
    }

    /// `ask(Q.integer(x/I/pi) | Q.real(x), assumptions)`.
    fn exp_is_real(&self, x: &Expr) -> Option<bool> {
        self.ask(&or(vec![q(Integer, &over_i_pi(x)), q(Real, x)]))
    }

    /// `ask(Q.integer(2*a) & ~Q.integer(a), assumptions)`, `a = x/I/pi`.
    fn exp_is_imaginary(&self, x: &Expr) -> Option<bool> {
        let a = over_i_pi(x);
        self.ask(&and(vec![q(Integer, &twice(&a)), inv(&q(Integer, &a))]))
    }

    /// For a base `exp(x)`: `(S.NegativeOne**i)**expr.exp` with `i = x/I/pi`,
    /// if `2*i` is an integer.
    fn root_of_unity(&self) -> Option<Expr> {
        let i = over_i_pi(exponent(self.e.arg(0)));
        self.t(Integer, &twice(&i))
            .then(|| ops::pow(&ops::pow(&s::negative_one(), &i), self.e.arg(1)))
    }

    fn real_pow(&self) -> Option<bool> {
        let (b, x) = (self.e.arg(0), self.e.arg(1));
        if b.is_cls(C::Exp1) {
            return self.exp_is_real(x);
        }
        if is_exp(b) {
            if self.t(Imaginary, exponent(b)) && self.t(Imaginary, x) {
                return YES;
            }
            // If the i = (exp's arg)/(I*pi) is an integer or half-integer
            // multiple of I*pi then 2*i will be an integer. In addition,
            // exp(i*I*pi) = (-1)**i so the overall realness of the expr
            // can be determined by replacing exp(i*I*pi) with (-1)**i.
            return self.root_of_unity().and_then(|r| self.is(Real, &r));
        }
        if self.t(Imaginary, b) && self.t(Integer, x) {
            return fuzzy_not(self.is(Odd, x));
        }
        if self.t(Imaginary, x) {
            let log = functions::call(C::Log, vec![b.clone()]);
            let imlog = self.is(Imaginary, &log);
            if imlog.is_some() {
                // I**i -> real, log(I) is imag;
                // (2*I)**i -> complex, log(2*I) is not imag
                return imlog;
            }
        }
        if self.t(Real, b) && self.t(Real, x) {
            if self.is(Zero, b) != NO {
                return self.t(Positive, x).then_some(true);
            }
            if x.is_Rational() && self.t(Even, &Expr::integer(x.q())) {
                return self.is(Positive, b);
            } else if self.t(Integer, x) || self.t(Positive, b) {
                return YES;
            }
        }
        None
    }

    fn imaginary_pow(&self) -> Option<bool> {
        let (b, x) = (self.e.arg(0), self.e.arg(1));
        if b.is_cls(C::Exp1) {
            return self.exp_is_imaginary(x);
        }
        if is_exp(b) && self.t(Imaginary, exponent(b)) {
            if self.t(Imaginary, x) {
                return NO;
            }
            if let Some(r) = self.root_of_unity() {
                return self.is(Imaginary, &r);
            }
        }
        if self.t(Imaginary, b) && self.t(Integer, x) {
            return self.is(Odd, x);
        }
        if self.t(Imaginary, x) {
            let log = functions::call(C::Log, vec![b.clone()]);
            if self.is(Imaginary, &log).is_some() {
                // I**i -> real; (2*I)**i -> complex ==> not imaginary
                return NO;
            }
        }
        if self.ask(&and(vec![q(Real, b), q(Real, x)])) == YES {
            if self.t(Positive, b) {
                return NO;
            }
            let rat = self.is(Rational, x);
            if rat != YES {
                return rat;
            }
            if self.t(Integer, x) {
                return NO;
            }
            let half = self.is(Integer, &twice(x));
            if half == YES {
                return self.is(Negative, b);
            }
            return half;
        }
        None
    }
}

fn unported(pred: C, cls: &str) -> ! {
    not_ported(format!(
        "the ask handler of {} for {cls}",
        super::name(&raw(pred, Vec::new()))
    ))
}
