//! The handlers of the predicates (`sympy.assumptions.handlers`).
//!
//! SymPy registers a function for each predicate and class with
//! multipledispatch. Which of them apply to an argument, and in which order,
//! is in the generated table [`HANDLERS`]; [`run`] is the body of each.

pub mod calculus;
pub mod common;
mod matrices;
pub mod ntheory;
pub mod order;
pub mod sets;

use super::{P, ask};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated_assumptions::{H, HANDLER_CHAINS, HANDLERS};
use common::{askq, test_closed_group};

/// `raise MDNotImplementedError`: the next handler of the chain is tried.
pub struct Unhandled;

/// What a handler returns.
pub type Handled = Result<Option<bool>, Unhandled>;

/// `Q.<p>.handler(x, assumptions=a)`. Raises `NotImplementedError` when no
/// handler is for the class of `x`, or none that is gives an answer.
pub fn dispatch(p: P, x: &Expr, a: &Expr) -> Option<bool> {
    let chain = HANDLER_CHAINS[HANDLERS[p as usize][x.cls() as usize] as usize];
    for h in chain {
        if let Ok(v) = run(*h, x, a) {
            return v;
        }
    }
    raise(
        ErrorKind::NotImplementedError,
        format!("no handler for Q.{} of a {}", p.name(), x.class_name()),
    )
}

/// The handlers for `Expr` that ask the old assumptions: `expr.is_<fact>`,
/// or the next handler when that is None.
fn old(x: &Expr, fact: Fact) -> Handled {
    x.is(fact).map(Some).ok_or(Unhandled)
}

fn run(h: H, x: &Expr, a: &Expr) -> Handled {
    use H::*;
    match h {
        // sets
        IntegerInt => Ok(Some(true)),
        IntegerExp1 => Ok(Some(false)),
        IntegerExpr => old(x, Fact::Integer),
        IntegerAdd => sets::integer_add(x, a),
        IntegerPow => sets::integer_pow(x, a),
        IntegerMul => sets::integer_mul(x, a),
        IntegerAbs => sets::integer_abs(x, a),
        IntegerDeterminant => sets::of_elements(P::IntegerElements, x, a),

        RationalRational => Ok(Some(true)),
        RationalFloat => Ok(None),
        RationalExp1 => Ok(Some(false)),
        RationalExpr => old(x, Fact::Rational),
        RationalAdd => sets::rational_add(x, a),
        RationalPow => sets::rational_pow(x, a),
        RationalAsin | RationalExp => sets::rational_sin(x, a),
        RationalAcot => sets::rational_cot(x, a),
        RationalAcos => sets::rational_log(x, a),

        IrrationalExpr => old(x, Fact::Irrational),
        IrrationalBasic => sets::irrational_basic(x, a),

        RealAbs => Ok(Some(true)),
        RealImaginaryUnit => Ok(Some(false)),
        RealExpr => old(x, Fact::Real),
        RealAdd => sets::real_add(x, a),
        RealMul => sets::real_mul(x, a),
        RealPow => sets::real_pow(x, a),
        RealCos => sets::real_cos(x, a),
        RealExp => sets::real_exp(x, a),
        RealLog => sets::real_log(x, a),
        RealDeterminant => sets::of_elements(P::RealElements, x, a),

        ExtendedRealObject => order::ask_or(
            &[
                P::NegativeInfinite,
                P::Negative,
                P::Zero,
                P::Positive,
                P::PositiveInfinite,
            ],
            x,
            a,
        ),
        ExtendedRealInfinity => Ok(Some(true)),
        ExtendedRealAdd => Ok(test_closed_group(x, a, P::ExtendedReal)),

        HermitianObject => sets::hermitian_object(x, a),
        HermitianAdd => sets::hermitian_add(P::Hermitian, x, a),
        HermitianMul => sets::hermitian_mul(true, x, a),
        HermitianPow => sets::hermitian_pow(x, a),
        HermitianCos | HermitianExp => sets::hermitian_cos(x, a),
        HermitianMatrixBase => matrices::hermitian_matrix(x, false),

        ComplexAbs => Ok(Some(true)),
        ComplexInfinity => Ok(Some(false)),
        ComplexExpr => old(x, Fact::Complex),
        ComplexAdd => Ok(test_closed_group(x, a, P::Complex)),
        ComplexPow => sets::complex_pow(x, a),
        ComplexDeterminant => sets::of_elements(P::ComplexElements, x, a),
        ComplexNaN => Ok(None),

        ImaginaryImaginaryUnit => Ok(Some(true)),
        ImaginaryExpr => old(x, Fact::Imaginary),
        ImaginaryAdd => sets::imaginary_add(x, a),
        ImaginaryMul => sets::imaginary_mul(x, a),
        ImaginaryPow => sets::imaginary_pow(x, a),
        ImaginaryLog => sets::imaginary_log(x, a),
        ImaginaryExp => sets::imaginary_exp(x, a),
        ImaginaryNumber => sets::imaginary_of_number(x),
        ImaginaryNaN => Ok(None),

        AntihermitianObject => sets::antihermitian_object(x, a),
        AntihermitianAdd => sets::hermitian_add(P::Antihermitian, x, a),
        AntihermitianMul => sets::hermitian_mul(false, x, a),
        AntihermitianPow => sets::antihermitian_pow(x, a),
        AntihermitianMatrixBase => matrices::hermitian_matrix(x, true),

        AlgebraicAlgebraicNumber => Ok(Some(true)),
        AlgebraicComplexInfinity => Ok(Some(false)),
        AlgebraicAdd => Ok(test_closed_group(x, a, P::Algebraic)),
        AlgebraicPow => sets::algebraic_pow(x, a),
        // expr.q != 0
        AlgebraicRational => Ok(Some(true)),
        AlgebraicAsin | AlgebraicExp => sets::algebraic_sin(x, a),
        AlgebraicAcot => sets::algebraic_cot(x, a),
        AlgebraicAcos => sets::algebraic_log(x, a),

        // calculus
        FiniteSymbol => calculus::finite_symbol(x, a),
        FiniteAdd => calculus::finite_add(x, a),
        FiniteMul => calculus::finite_mul(x, a),
        FinitePow => calculus::finite_pow(x, a),
        FiniteExp => calculus::finite_exp(x, a),
        FiniteLog => calculus::finite_log(x, a),
        FiniteCos => Ok(Some(true)),
        FiniteComplexInfinity => Ok(Some(false)),
        FiniteNaN => Ok(None),
        InfiniteExpr => calculus::infinite_expr(x, a),
        PositiveInfiniteInfinity | NegativeInfiniteNegativeInfinity => Ok(Some(true)),
        PositiveInfiniteNegativeInfinity | NegativeInfiniteInfinity => Ok(Some(false)),

        // order
        PositiveExpr => old(x, Fact::Positive),
        PositiveBasic => order::positive_basic(x),
        PositiveMul => order::positive_mul(x, a),
        PositiveAdd => order::positive_add(x, a),
        PositivePow => order::positive_pow(x, a),
        PositiveExp => order::positive_exponential(x.arg(0), a),
        PositiveLog => order::positive_log(x, a),
        PositiveFactorial => order::positive_factorial(x, a),
        PositiveImaginaryUnit => Ok(Some(false)),
        PositiveAbs => Ok(askq(P::Nonzero, x, a)),
        PositiveTrace | PositiveDeterminant => order::positive_trace(x, a),
        PositiveMatrixElement => order::positive_matrix_element(x, a),
        PositiveAtan => Ok(askq(P::Positive, x.arg(0), a)),
        PositiveAsin => order::positive_asin(x, a),
        PositiveAcos => order::positive_acos(x, a),
        PositiveAcot => Ok(askq(P::Real, x.arg(0), a)),
        PositiveNaN => Ok(None),

        NegativeBasic => order::negative_basic(x),
        NegativeExpr => old(x, Fact::Negative),
        NegativeAdd => order::negative_add(x, a),
        NegativeMul => order::negative_mul(x, a),
        NegativePow => order::negative_pow(x, a),
        NegativeAbs => Ok(Some(false)),
        NegativeExp => order::negative_exp(x, a),

        ZeroExpr => old(x, Fact::Zero),
        ZeroBasic => order::zero_basic(x, a),
        ZeroMul => order::zero_mul(x, a),

        NonzeroExpr => old(x, Fact::Nonzero),
        NonzeroBasic => order::nonzero_basic(x),
        NonzeroAdd => order::nonzero_add(x, a),
        NonzeroMul => order::nonzero_mul(x, a),
        NonzeroPow | NonzeroAbs => order::nonzero_arg(x, a),
        NonzeroNaN => Ok(None),

        NonpositiveExpr => old(x, Fact::Nonpositive),
        NonpositiveBasic => order::nonpositive_basic(x, a),
        NonnegativeBasic => order::nonnegative_basic(x, a),
        NonnegativeExpr => old(x, Fact::Nonnegative),

        ExtendedPositiveObject => order::ask_or(&[P::Positive, P::PositiveInfinite], x, a),
        ExtendedNegativeObject => order::ask_or(&[P::Negative, P::NegativeInfinite], x, a),
        ExtendedNonzeroObject => order::ask_or(
            &[
                P::NegativeInfinite,
                P::Negative,
                P::Positive,
                P::PositiveInfinite,
            ],
            x,
            a,
        ),
        ExtendedNonpositiveObject => {
            order::ask_or(&[P::NegativeInfinite, P::Negative, P::Zero], x, a)
        }
        ExtendedNonnegativeObject => {
            order::ask_or(&[P::Zero, P::Positive, P::PositiveInfinite], x, a)
        }

        // ntheory
        EvenExpr => old(x, Fact::Even),
        EvenBasic => ntheory::even_basic(x),
        EvenMul => ntheory::even_mul(x, a),
        EvenAdd => ntheory::even_add(x, a),
        EvenPow => ntheory::even_pow(x, a),
        EvenInteger => Ok(Some(x.p().is_even())),
        EvenRational => Ok(Some(false)),
        EvenNumberSymbol => ntheory::even_number(x),
        EvenAbs | EvenRe => ntheory::even_abs(x, a),
        EvenIm => ntheory::even_im(x, a),
        EvenNaN => Ok(None),

        OddExpr => old(x, Fact::Odd),
        OddBasic => ntheory::odd_basic(x, a),

        PrimeExpr => old(x, Fact::Prime),
        PrimeBasic => ntheory::prime_basic(x),
        PrimeMul => ntheory::prime_mul(x, a),
        PrimePow => ntheory::prime_pow(x, a),
        PrimeInteger => ntheory::prime_integer(x),
        PrimeRational => Ok(Some(false)),
        PrimeFloat | PrimeNumberSymbol => ntheory::prime_number(x),
        PrimeNaN => Ok(None),

        CompositeExpr => old(x, Fact::Composite),
        CompositeBasic => ntheory::composite_basic(x, a),

        // common
        CommutativeSymbol => common::commutative_symbol(x, a),
        CommutativeBasic => common::commutative_basic(x, a),
        CommutativeNumber | CommutativeNaN => Ok(Some(true)),
        IsTrueBool => unreachable!("a Python bool is no Expr"),
        IsTrueBooleanTrue => Ok(Some(true)),
        IsTrueBooleanFalse => Ok(Some(false)),
        IsTrueAppliedPredicate => Ok(ask(x, a)),
        IsTrueNot => common::is_true_not(x, a),
        IsTrueOr => common::is_true_or(x, a),
        IsTrueAnd => common::is_true_and(x, a),
        IsTrueImplies => common::is_true_implies(x, a),
        IsTrueEquivalent => common::is_true_equivalent(x, a),

        _ => matrices::run(h, x, a),
    }
}
