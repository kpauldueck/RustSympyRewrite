//! Python exceptions.
//!
//! SymPy signals errors by raising, and parts of it catch and carry on
//! (`except PrecisionExhausted: pass`). The port keeps that control flow:
//! [`raise`] unwinds with a [`SympyError`] payload and [`catch`] turns it
//! back into a `Result`, the way `try`/`except` does. Public entry points
//! of the facade wrap their work in [`catch`], so callers get a `Result`.
//!
//! `NotPortedYet` is not a Python exception: it marks a SymPy code path
//! that this port has not reached yet, so a missing piece shows up as a
//! named error and never as a wrong answer.

use std::fmt;
use std::panic::{self, AssertUnwindSafe};
use std::sync::Once;

/// The Python exception class, or `NotPortedYet`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    TypeError,
    ValueError,
    ZeroDivisionError,
    RuntimeError,
    NotImplementedError,
    AttributeError,
    NameError,
    /// `UnboundLocalError` (a `NameError` subclass).
    UnboundLocalError,
    /// `mpmath.libmp.NoConvergence`.
    NoConvergence,
    /// `sympy.testing.pytest.Failed`: `raises` or `warns` that found nothing.
    Failed,
    SyntaxError,
    /// `IndentationError` (a `SyntaxError` subclass).
    IndentationError,
    /// `TabError` (an `IndentationError` subclass).
    TabError,
    /// `tokenize.TokenError`, a plain `Exception` subclass.
    TokenError,
    /// `UnicodeDecodeError` (a `ValueError` subclass, through `UnicodeError`).
    UnicodeDecodeError,
    /// `UnicodeEncodeError` (a `ValueError` subclass, through `UnicodeError`).
    UnicodeEncodeError,
    SympifyError,
    /// `sympy.integrals.meijerint._CoeffExpValueError` (a `ValueError`
    /// subclass).
    CoeffExpValueError,
    PrecisionExhausted,
    /// `InconsistentAssumptions` (a `ValueError` subclass in SymPy).
    InconsistentAssumptions,
    /// mpmath's `ComplexResult` (a `ValueError` subclass).
    ComplexResult,
    PolificationFailed,
    RecursionError,
    MemoryError,
    OverflowError,
    IndexError,
    KeyError,
    /// An `assert` in SymPy's code failing.
    AssertionError,
    /// `sympy.core.function.BadSignatureError` (a `TypeError` subclass).
    BadSignatureError,
    /// `sympy.physics.vector.vector.VectorTypeError` (a `TypeError`
    /// subclass).
    VectorTypeError,
    /// `sympy.core.function.BadArgumentsError` (a `TypeError` subclass).
    BadArgumentsError,
    /// `sympy.core.function.ArgumentIndexError` (a `ValueError` subclass).
    ArgumentIndexError,
    /// `sympy.polys.polyerrors.PolynomialError` (`PolificationFailed`'s
    /// base class).
    PolynomialError,
    /// `sympy.core.coreerrors.NonCommutativeExpression`.
    NonCommutativeExpression,
    /// `sympy.tensor.functions.NoShapeError`, a plain `Exception` subclass.
    NoShapeError,
    ImportError,
    /// (an `ImportError` subclass)
    ModuleNotFoundError,
    /// (an `OSError` subclass)
    FileNotFoundError,
    /// `sympy.physics.quantum.qexpr.QuantumError`, a plain `Exception`
    /// subclass.
    QuantumError,
    /// `sympy.physics.secondquant.SecondQuantizationError`'s subclasses.
    ContractionAppliesOnlyToFermions,
    SubstitutionOfAmbigousOperatorFailed,
    ViolationOfPauliPrinciple,
    /// `sympy.logic.algorithms.lra_theory.UnhandledInput`.
    UnhandledInput,
    /// `sympy.tensor.indexed.IndexException`.
    IndexException,
    /// `sympy.tensor.index_methods.IndexConformanceException`.
    IndexConformanceException,
    /// `sympy.printing.codeprinter.PrintMethodNotImplementedError` (a
    /// `NotImplementedError` subclass).
    PrintMethodNotImplementedError,
    /// `sympy.printing.codeprinter.AssignmentError`.
    AssignmentError,
    /// `sympy.utilities.codegen.CodeGenError`.
    CodeGenError,
    /// `sympy.utilities.codegen.CodeGenArgumentListError`.
    CodeGenArgumentListError,
    /// `sympy.concrete.expr_with_intlimits.ReorderError` (a
    /// `NotImplementedError` subclass).
    ReorderError,
    // the rest of sympy.polys.polyerrors
    BasePolynomialError,
    ExactQuotientFailed,
    PolynomialDivisionFailed,
    OperationNotSupported,
    HeuristicGCDFailed,
    ModularGCDFailed,
    HomomorphismFailed,
    IsomorphismFailed,
    /// The classes of warnings, which filters can turn into errors.
    UserWarning,
    RuntimeWarning,
    DeprecationWarning,
    PendingDeprecationWarning,
    /// (a `DeprecationWarning` subclass)
    SymPyDeprecationWarning,
    /// `sympy.multipledispatch.conflict.AmbiguityWarning`, a plain `Warning`
    /// subclass.
    AmbiguityWarning,
    /// `sympy.crypto.crypto.NonInvertibleCipherWarning` (a `RuntimeWarning`
    /// subclass).
    NonInvertibleCipherWarning,
    /// `sympy.polys.numberfields.galoisgroups.MaxTriesException`.
    MaxTriesException,
    ExtraneousFactors,
    EvaluationFailed,
    RefinementFailed,
    CoercionFailed,
    NotInvertible,
    NotReversible,
    NotAlgebraic,
    DomainError,
    UnificationFailed,
    UnsolvableFactorError,
    GeneratorsError,
    GeneratorsNeeded,
    ComputationFailed,
    UnivariatePolynomialError,
    MultivariatePolynomialError,
    OptionError,
    FlagError,
    /// `sympy.polys.solvers.PolyNonlinearError`.
    PolyNonlinearError,
    /// `sympy.matrices.exceptions.MatrixError`.
    MatrixError,
    // sympy.polys.matrices.exceptions: subclasses of `DMError`
    DMError,
    DMBadInputError,
    DMDomainError,
    /// A `DMDomainError`.
    DMNotAField,
    DMFormatError,
    DMNonInvertibleMatrixError,
    DMRankError,
    DMShapeError,
    /// A `DMShapeError`.
    DMNonSquareMatrixError,
    DMValueError,
    // sympy.polys.numberfields.exceptions
    ClosureFailure,
    StructureError,
    /// A `StructureError`.
    MissingUnityError,
    /// `ShapeError` (a `ValueError` and `MatrixError`).
    ShapeError,
    /// `NonSquareMatrixError` (a `ShapeError`).
    NonSquareMatrixError,
    /// `NonInvertibleMatrixError` (a `ValueError` and `MatrixError`).
    NonInvertibleMatrixError,
    /// `NonPositiveDefiniteMatrixError` (a `ValueError` and `MatrixError`).
    NonPositiveDefiniteMatrixError,
    /// `sympy.solvers.ode.single.ODEMatchError` (a `NotImplementedError`
    /// subclass).
    ODEMatchError,
    /// `sympy.solvers.solveset.NonlinearError` (a `ValueError` subclass).
    NonlinearError,
    /// `sympy.solvers.ode.systems.ODENonlinearError` (a `NonlinearError`
    /// subclass).
    ODENonlinearError,
    /// `sympy.solvers.ode.systems.ODEOrderError` (a `ValueError` subclass).
    ODEOrderError,
    /// `sympy.solvers.polysys.SolveFailed`.
    SolveFailed,
    /// `sympy.solvers.simplex.UnboundedLPError`.
    UnboundedLPError,
    /// `sympy.solvers.simplex.InfeasibleLPError`.
    InfeasibleLPError,
    /// `sympy.integrals.transforms.IntegralTransformError` (a
    /// `NotImplementedError` subclass).
    IntegralTransformError,
    /// `sympy.integrals.transforms.MellinTransformStripError` (a
    /// `ValueError` subclass).
    MellinTransformStripError,
    /// `sympy.integrals.risch.NonElementaryIntegralException`, a plain
    /// `Exception` subclass.
    NonElementaryIntegralException,
    // sympy.holonomic.holonomicerrors
    NotPowerSeriesError,
    NotHolonomicError,
    SingularityError,
    NotHyperSeriesError,
    /// `sympy.core.function.PoleError`, a plain `Exception` subclass.
    PoleError,
    /// `sympy.multipledispatch.dispatcher.MDNotImplementedError` (a
    /// `NotImplementedError` subclass).
    MDNotImplementedError,
    /// `next()` of an iterator that is at its end.
    StopIteration,
    /// `sympy.simplify.sqrtdenest.SqrtdenestStopIteration`.
    SqrtdenestStopIteration,
    /// `sympy.parsing.latex.errors.LaTeXParsingError`, a plain `Exception`
    /// subclass.
    LaTeXParsingError,
    // `lark.exceptions`, plain `Exception` subclasses
    UnexpectedCharacters,
    UnexpectedEOF,
    VisitError,
    /// `sympy.geometry.exceptions.GeometryError` (a `ValueError` subclass).
    GeometryError,
    /// `sympy.utilities.misc.Undecidable` (a `ValueError` subclass).
    Undecidable,
    /// A class of Python code that derives from `Exception`, by its name.
    OfPython(&'static str),
    NotPortedYet,
}

impl ErrorKind {
    const ALL: &'static [ErrorKind] = &[
        ErrorKind::TypeError,
        ErrorKind::ValueError,
        ErrorKind::ZeroDivisionError,
        ErrorKind::RuntimeError,
        ErrorKind::NotImplementedError,
        ErrorKind::AttributeError,
        ErrorKind::NameError,
        ErrorKind::UnboundLocalError,
        ErrorKind::NoConvergence,
        ErrorKind::Failed,
        ErrorKind::SyntaxError,
        ErrorKind::IndentationError,
        ErrorKind::TabError,
        ErrorKind::TokenError,
        ErrorKind::UnicodeDecodeError,
        ErrorKind::UnicodeEncodeError,
        ErrorKind::SympifyError,
        ErrorKind::CoeffExpValueError,
        ErrorKind::PrecisionExhausted,
        ErrorKind::InconsistentAssumptions,
        ErrorKind::ComplexResult,
        ErrorKind::PolificationFailed,
        ErrorKind::RecursionError,
        ErrorKind::MemoryError,
        ErrorKind::OverflowError,
        ErrorKind::IndexError,
        ErrorKind::KeyError,
        ErrorKind::AssertionError,
        ErrorKind::BadSignatureError,
        ErrorKind::VectorTypeError,
        ErrorKind::BadArgumentsError,
        ErrorKind::ArgumentIndexError,
        ErrorKind::PolynomialError,
        ErrorKind::NonCommutativeExpression,
        ErrorKind::NoShapeError,
        ErrorKind::ImportError,
        ErrorKind::ModuleNotFoundError,
        ErrorKind::FileNotFoundError,
        ErrorKind::QuantumError,
        ErrorKind::ContractionAppliesOnlyToFermions,
        ErrorKind::SubstitutionOfAmbigousOperatorFailed,
        ErrorKind::ViolationOfPauliPrinciple,
        ErrorKind::UnhandledInput,
        ErrorKind::IndexException,
        ErrorKind::IndexConformanceException,
        ErrorKind::PrintMethodNotImplementedError,
        ErrorKind::AssignmentError,
        ErrorKind::CodeGenError,
        ErrorKind::CodeGenArgumentListError,
        ErrorKind::ReorderError,
        ErrorKind::BasePolynomialError,
        ErrorKind::ExactQuotientFailed,
        ErrorKind::PolynomialDivisionFailed,
        ErrorKind::OperationNotSupported,
        ErrorKind::HeuristicGCDFailed,
        ErrorKind::ModularGCDFailed,
        ErrorKind::HomomorphismFailed,
        ErrorKind::IsomorphismFailed,
        ErrorKind::MaxTriesException,
        ErrorKind::ExtraneousFactors,
        ErrorKind::EvaluationFailed,
        ErrorKind::RefinementFailed,
        ErrorKind::CoercionFailed,
        ErrorKind::NotInvertible,
        ErrorKind::NotReversible,
        ErrorKind::NotAlgebraic,
        ErrorKind::DomainError,
        ErrorKind::UnificationFailed,
        ErrorKind::UnsolvableFactorError,
        ErrorKind::GeneratorsError,
        ErrorKind::GeneratorsNeeded,
        ErrorKind::ComputationFailed,
        ErrorKind::UnivariatePolynomialError,
        ErrorKind::MultivariatePolynomialError,
        ErrorKind::OptionError,
        ErrorKind::FlagError,
        ErrorKind::PolyNonlinearError,
        ErrorKind::MatrixError,
        ErrorKind::DMError,
        ErrorKind::DMBadInputError,
        ErrorKind::DMDomainError,
        ErrorKind::DMNotAField,
        ErrorKind::DMFormatError,
        ErrorKind::DMNonInvertibleMatrixError,
        ErrorKind::DMRankError,
        ErrorKind::DMShapeError,
        ErrorKind::DMNonSquareMatrixError,
        ErrorKind::DMValueError,
        ErrorKind::ClosureFailure,
        ErrorKind::StructureError,
        ErrorKind::MissingUnityError,
        ErrorKind::ShapeError,
        ErrorKind::NonSquareMatrixError,
        ErrorKind::NonInvertibleMatrixError,
        ErrorKind::NonPositiveDefiniteMatrixError,
        ErrorKind::ODEMatchError,
        ErrorKind::NonlinearError,
        ErrorKind::ODENonlinearError,
        ErrorKind::ODEOrderError,
        ErrorKind::SolveFailed,
        ErrorKind::UnboundedLPError,
        ErrorKind::InfeasibleLPError,
        ErrorKind::IntegralTransformError,
        ErrorKind::MellinTransformStripError,
        ErrorKind::NonElementaryIntegralException,
        ErrorKind::NotPowerSeriesError,
        ErrorKind::NotHolonomicError,
        ErrorKind::SingularityError,
        ErrorKind::NotHyperSeriesError,
        ErrorKind::PoleError,
        ErrorKind::MDNotImplementedError,
        ErrorKind::StopIteration,
        ErrorKind::SqrtdenestStopIteration,
        ErrorKind::LaTeXParsingError,
        ErrorKind::UnexpectedCharacters,
        ErrorKind::UnexpectedEOF,
        ErrorKind::VisitError,
        ErrorKind::GeometryError,
        ErrorKind::Undecidable,
        ErrorKind::NotPortedYet,
        ErrorKind::CoeffExpValueError,
        ErrorKind::VectorTypeError,
        ErrorKind::NoShapeError,
        ErrorKind::ImportError,
        ErrorKind::ModuleNotFoundError,
        ErrorKind::FileNotFoundError,
        ErrorKind::QuantumError,
        ErrorKind::ContractionAppliesOnlyToFermions,
        ErrorKind::SubstitutionOfAmbigousOperatorFailed,
        ErrorKind::ViolationOfPauliPrinciple,
        ErrorKind::UserWarning,
        ErrorKind::RuntimeWarning,
        ErrorKind::DeprecationWarning,
        ErrorKind::PendingDeprecationWarning,
        ErrorKind::SymPyDeprecationWarning,
        ErrorKind::AmbiguityWarning,
        ErrorKind::NonInvertibleCipherWarning,
        ErrorKind::MaxTriesException,
        ErrorKind::DMError,
        ErrorKind::DMBadInputError,
        ErrorKind::DMDomainError,
        ErrorKind::DMNotAField,
        ErrorKind::DMFormatError,
        ErrorKind::DMNonInvertibleMatrixError,
        ErrorKind::DMRankError,
        ErrorKind::DMNonSquareMatrixError,
        ErrorKind::DMValueError,
        ErrorKind::ClosureFailure,
        ErrorKind::StructureError,
        ErrorKind::MissingUnityError,
        ErrorKind::ODEMatchError,
        ErrorKind::NonlinearError,
        ErrorKind::ODENonlinearError,
        ErrorKind::ODEOrderError,
        ErrorKind::SolveFailed,
        ErrorKind::UnboundedLPError,
        ErrorKind::InfeasibleLPError,
        ErrorKind::IntegralTransformError,
        ErrorKind::MellinTransformStripError,
        ErrorKind::NonElementaryIntegralException,
        ErrorKind::NotPowerSeriesError,
        ErrorKind::NotHolonomicError,
        ErrorKind::SingularityError,
        ErrorKind::NotHyperSeriesError,
        ErrorKind::PoleError,
        ErrorKind::StopIteration,
        ErrorKind::SqrtdenestStopIteration,
        ErrorKind::LaTeXParsingError,
        ErrorKind::UnexpectedCharacters,
        ErrorKind::UnexpectedEOF,
        ErrorKind::VisitError,
        ErrorKind::GeometryError,
        ErrorKind::Undecidable,
    ];

    /// The class of this Python name.
    pub fn from_python_name(name: &str) -> Option<ErrorKind> {
        let known = |k: &&ErrorKind| k.python_name() == name && **k != ErrorKind::NotPortedYet;
        ErrorKind::ALL.iter().find(known).copied()
    }

    /// The Python class name, as the golden cases record it.
    pub fn python_name(self) -> &'static str {
        match self {
            ErrorKind::TypeError => "TypeError",
            ErrorKind::ValueError => "ValueError",
            ErrorKind::ZeroDivisionError => "ZeroDivisionError",
            ErrorKind::RuntimeError => "RuntimeError",
            ErrorKind::NotImplementedError => "NotImplementedError",
            ErrorKind::AttributeError => "AttributeError",
            ErrorKind::NameError => "NameError",
            ErrorKind::UnboundLocalError => "UnboundLocalError",
            ErrorKind::NoConvergence => "NoConvergence",
            ErrorKind::Failed => "Failed",
            ErrorKind::SyntaxError => "SyntaxError",
            ErrorKind::IndentationError => "IndentationError",
            ErrorKind::TabError => "TabError",
            ErrorKind::TokenError => "TokenError",
            ErrorKind::UnicodeDecodeError => "UnicodeDecodeError",
            ErrorKind::UnicodeEncodeError => "UnicodeEncodeError",
            ErrorKind::SympifyError => "SympifyError",
            ErrorKind::CoeffExpValueError => "_CoeffExpValueError",
            ErrorKind::PrecisionExhausted => "PrecisionExhausted",
            ErrorKind::InconsistentAssumptions => "InconsistentAssumptions",
            ErrorKind::ComplexResult => "ComplexResult",
            ErrorKind::PolificationFailed => "PolificationFailed",
            ErrorKind::RecursionError => "RecursionError",
            ErrorKind::MemoryError => "MemoryError",
            ErrorKind::OverflowError => "OverflowError",
            ErrorKind::IndexError => "IndexError",
            ErrorKind::KeyError => "KeyError",
            ErrorKind::AssertionError => "AssertionError",
            ErrorKind::BadSignatureError => "BadSignatureError",
            ErrorKind::VectorTypeError => "VectorTypeError",
            ErrorKind::BadArgumentsError => "BadArgumentsError",
            ErrorKind::ArgumentIndexError => "ArgumentIndexError",
            ErrorKind::PolynomialError => "PolynomialError",
            ErrorKind::NonCommutativeExpression => "NonCommutativeExpression",
            ErrorKind::NoShapeError => "NoShapeError",
            ErrorKind::ImportError => "ImportError",
            ErrorKind::ModuleNotFoundError => "ModuleNotFoundError",
            ErrorKind::FileNotFoundError => "FileNotFoundError",
            ErrorKind::QuantumError => "QuantumError",
            ErrorKind::ContractionAppliesOnlyToFermions => "ContractionAppliesOnlyToFermions",
            ErrorKind::SubstitutionOfAmbigousOperatorFailed => {
                "SubstitutionOfAmbigousOperatorFailed"
            }
            ErrorKind::ViolationOfPauliPrinciple => "ViolationOfPauliPrinciple",
            ErrorKind::UnhandledInput => "UnhandledInput",
            ErrorKind::IndexException => "IndexException",
            ErrorKind::IndexConformanceException => "IndexConformanceException",
            ErrorKind::PrintMethodNotImplementedError => "PrintMethodNotImplementedError",
            ErrorKind::MDNotImplementedError => "MDNotImplementedError",
            ErrorKind::AssignmentError => "AssignmentError",
            ErrorKind::CodeGenError => "CodeGenError",
            ErrorKind::CodeGenArgumentListError => "CodeGenArgumentListError",
            ErrorKind::ReorderError => "ReorderError",
            ErrorKind::BasePolynomialError => "BasePolynomialError",
            ErrorKind::ExactQuotientFailed => "ExactQuotientFailed",
            ErrorKind::PolynomialDivisionFailed => "PolynomialDivisionFailed",
            ErrorKind::OperationNotSupported => "OperationNotSupported",
            ErrorKind::HeuristicGCDFailed => "HeuristicGCDFailed",
            ErrorKind::ModularGCDFailed => "ModularGCDFailed",
            ErrorKind::HomomorphismFailed => "HomomorphismFailed",
            ErrorKind::IsomorphismFailed => "IsomorphismFailed",
            ErrorKind::UserWarning => "UserWarning",
            ErrorKind::RuntimeWarning => "RuntimeWarning",
            ErrorKind::DeprecationWarning => "DeprecationWarning",
            ErrorKind::PendingDeprecationWarning => "PendingDeprecationWarning",
            ErrorKind::SymPyDeprecationWarning => "SymPyDeprecationWarning",
            ErrorKind::AmbiguityWarning => "AmbiguityWarning",
            ErrorKind::NonInvertibleCipherWarning => "NonInvertibleCipherWarning",
            ErrorKind::MaxTriesException => "MaxTriesException",
            ErrorKind::ExtraneousFactors => "ExtraneousFactors",
            ErrorKind::EvaluationFailed => "EvaluationFailed",
            ErrorKind::RefinementFailed => "RefinementFailed",
            ErrorKind::CoercionFailed => "CoercionFailed",
            ErrorKind::NotInvertible => "NotInvertible",
            ErrorKind::NotReversible => "NotReversible",
            ErrorKind::NotAlgebraic => "NotAlgebraic",
            ErrorKind::DomainError => "DomainError",
            ErrorKind::UnificationFailed => "UnificationFailed",
            ErrorKind::UnsolvableFactorError => "UnsolvableFactorError",
            ErrorKind::GeneratorsError => "GeneratorsError",
            ErrorKind::GeneratorsNeeded => "GeneratorsNeeded",
            ErrorKind::ComputationFailed => "ComputationFailed",
            ErrorKind::UnivariatePolynomialError => "UnivariatePolynomialError",
            ErrorKind::MultivariatePolynomialError => "MultivariatePolynomialError",
            ErrorKind::OptionError => "OptionError",
            ErrorKind::FlagError => "FlagError",
            ErrorKind::PolyNonlinearError => "PolyNonlinearError",
            ErrorKind::MatrixError => "MatrixError",
            ErrorKind::DMError => "DMError",
            ErrorKind::DMBadInputError => "DMBadInputError",
            ErrorKind::DMDomainError => "DMDomainError",
            ErrorKind::DMNotAField => "DMNotAField",
            ErrorKind::DMFormatError => "DMFormatError",
            ErrorKind::DMNonInvertibleMatrixError => "DMNonInvertibleMatrixError",
            ErrorKind::DMRankError => "DMRankError",
            ErrorKind::DMShapeError => "DMShapeError",
            ErrorKind::DMNonSquareMatrixError => "DMNonSquareMatrixError",
            ErrorKind::DMValueError => "DMValueError",
            ErrorKind::ClosureFailure => "ClosureFailure",
            ErrorKind::StructureError => "StructureError",
            ErrorKind::MissingUnityError => "MissingUnityError",
            ErrorKind::ShapeError => "ShapeError",
            ErrorKind::NonSquareMatrixError => "NonSquareMatrixError",
            ErrorKind::NonInvertibleMatrixError => "NonInvertibleMatrixError",
            ErrorKind::NonPositiveDefiniteMatrixError => "NonPositiveDefiniteMatrixError",
            ErrorKind::ODEMatchError => "ODEMatchError",
            ErrorKind::NonlinearError => "NonlinearError",
            ErrorKind::ODENonlinearError => "ODENonlinearError",
            ErrorKind::ODEOrderError => "ODEOrderError",
            ErrorKind::SolveFailed => "SolveFailed",
            ErrorKind::UnboundedLPError => "UnboundedLPError",
            ErrorKind::InfeasibleLPError => "InfeasibleLPError",
            ErrorKind::IntegralTransformError => "IntegralTransformError",
            ErrorKind::MellinTransformStripError => "MellinTransformStripError",
            ErrorKind::NonElementaryIntegralException => "NonElementaryIntegralException",
            ErrorKind::NotPowerSeriesError => "NotPowerSeriesError",
            ErrorKind::NotHolonomicError => "NotHolonomicError",
            ErrorKind::SingularityError => "SingularityError",
            ErrorKind::NotHyperSeriesError => "NotHyperSeriesError",
            ErrorKind::PoleError => "PoleError",
            ErrorKind::StopIteration => "StopIteration",
            ErrorKind::SqrtdenestStopIteration => "SqrtdenestStopIteration",
            ErrorKind::LaTeXParsingError => "LaTeXParsingError",
            ErrorKind::UnexpectedCharacters => "UnexpectedCharacters",
            ErrorKind::UnexpectedEOF => "UnexpectedEOF",
            ErrorKind::VisitError => "VisitError",
            ErrorKind::GeometryError => "GeometryError",
            ErrorKind::Undecidable => "Undecidable",
            ErrorKind::OfPython(name) => name,
            ErrorKind::NotPortedYet => "NotPortedYet",
        }
    }

    /// `isinstance(err, ValueError)` and the like, for `except` clauses
    /// that name a base class.
    pub fn is_subclass_of(self, base: ErrorKind) -> bool {
        self == base
            || matches!((self.poly_kind(), base.poly_kind()), (Some(a), Some(b)) if a.is_subclass_of(b))
            || matches!(
                (self, base),
                (ErrorKind::InconsistentAssumptions, ErrorKind::ValueError)
                    | (ErrorKind::ShapeError, ErrorKind::ValueError)
                    | (ErrorKind::ReorderError, ErrorKind::NotImplementedError)
                    | (
                        ErrorKind::MDNotImplementedError,
                        ErrorKind::NotImplementedError | ErrorKind::RuntimeError
                    )
                    | (ErrorKind::UnboundLocalError, ErrorKind::NameError)
                    | (ErrorKind::ComplexResult, ErrorKind::ValueError)
                    | (ErrorKind::CoeffExpValueError, ErrorKind::ValueError)
                    | (ErrorKind::SympifyError, ErrorKind::ValueError)
                    | (ErrorKind::UnicodeDecodeError, ErrorKind::ValueError)
                    | (ErrorKind::UnicodeEncodeError, ErrorKind::ValueError)
                    | (ErrorKind::IndentationError, ErrorKind::SyntaxError)
                    | (
                        ErrorKind::SymPyDeprecationWarning,
                        ErrorKind::DeprecationWarning
                    )
                    | (
                        ErrorKind::NonInvertibleCipherWarning,
                        ErrorKind::RuntimeWarning
                    )
                    | (ErrorKind::TabError, ErrorKind::SyntaxError)
                    | (ErrorKind::TabError, ErrorKind::IndentationError)
                    | (ErrorKind::BadSignatureError, ErrorKind::TypeError)
                    | (ErrorKind::BadArgumentsError, ErrorKind::TypeError)
                    | (ErrorKind::ModuleNotFoundError, ErrorKind::ImportError)
                    | (ErrorKind::VectorTypeError, ErrorKind::TypeError)
                    | (ErrorKind::ArgumentIndexError, ErrorKind::ValueError)
                    | (ErrorKind::GeometryError, ErrorKind::ValueError)
                    | (ErrorKind::SqrtdenestStopIteration, ErrorKind::StopIteration)
                    | (ErrorKind::Undecidable, ErrorKind::ValueError)
                    | (ErrorKind::NonlinearError, ErrorKind::ValueError)
                    | (ErrorKind::PolificationFailed, ErrorKind::PolynomialError)
                    | (ErrorKind::ODEMatchError, ErrorKind::NotImplementedError)
                    | (ErrorKind::ODENonlinearError, ErrorKind::ValueError)
                    | (ErrorKind::ODENonlinearError, ErrorKind::NonlinearError)
                    | (ErrorKind::ODEOrderError, ErrorKind::ValueError)
                    | (
                        ErrorKind::PrintMethodNotImplementedError,
                        ErrorKind::NotImplementedError
                    )
                    | (
                        ErrorKind::NotImplementedError | ErrorKind::RecursionError,
                        ErrorKind::RuntimeError,
                    )
                    | (
                        ErrorKind::ShapeError
                            | ErrorKind::NonSquareMatrixError
                            | ErrorKind::NonInvertibleMatrixError
                            | ErrorKind::NonPositiveDefiniteMatrixError,
                        ErrorKind::ValueError | ErrorKind::MatrixError
                    )
                    | (ErrorKind::NonSquareMatrixError, ErrorKind::ShapeError)
                    | (
                        ErrorKind::IntegralTransformError,
                        ErrorKind::NotImplementedError
                    )
                    | (ErrorKind::MellinTransformStripError, ErrorKind::ValueError)
                    | (
                        ErrorKind::DMBadInputError
                            | ErrorKind::DMDomainError
                            | ErrorKind::DMNotAField
                            | ErrorKind::DMFormatError
                            | ErrorKind::DMNonInvertibleMatrixError
                            | ErrorKind::DMRankError
                            | ErrorKind::DMShapeError
                            | ErrorKind::DMNonSquareMatrixError
                            | ErrorKind::DMValueError,
                        ErrorKind::DMError
                    )
                    | (ErrorKind::DMNotAField, ErrorKind::DMDomainError)
                    | (ErrorKind::MissingUnityError, ErrorKind::StructureError)
                    | (ErrorKind::DMNonSquareMatrixError, ErrorKind::DMShapeError)
            )
    }
}

macro_rules! poly_kinds {
    ($($name:ident),* $(,)?) => {
        impl ErrorKind {
            /// The same class in `rsympy-poly`'s list.
            fn poly_kind(self) -> Option<rsympy_poly::error::Kind> {
                match self {
                    $(ErrorKind::$name => Some(rsympy_poly::error::Kind::$name),)*
                    _ => None,
                }
            }

            fn of_poly(kind: rsympy_poly::error::Kind) -> ErrorKind {
                match kind {
                    $(rsympy_poly::error::Kind::$name => ErrorKind::$name,)*
                }
            }
        }
    };
}

poly_kinds!(
    BasePolynomialError,
    ExactQuotientFailed,
    PolynomialDivisionFailed,
    OperationNotSupported,
    HeuristicGCDFailed,
    ModularGCDFailed,
    HomomorphismFailed,
    IsomorphismFailed,
    ExtraneousFactors,
    EvaluationFailed,
    RefinementFailed,
    CoercionFailed,
    NotInvertible,
    NotReversible,
    NotAlgebraic,
    DomainError,
    UnificationFailed,
    UnsolvableFactorError,
    GeneratorsError,
    GeneratorsNeeded,
    ComputationFailed,
    UnivariatePolynomialError,
    MultivariatePolynomialError,
    OptionError,
    FlagError,
    RuntimeError,
    PolynomialError,
    PolificationFailed,
    TypeError,
    ValueError,
    ZeroDivisionError,
    NotImplementedError,
    AttributeError,
    IndexError,
    KeyError,
    AssertionError,
    OverflowError,
    NotPortedYet,
);

/// Re-raises an mpmath error as the Python exception mpmath raised.
pub fn raise_mpf(e: rsympy_mpf::MpfError) -> ! {
    use rsympy_mpf::MpfError as M;
    let kind = match e {
        M::ZeroDivision => ErrorKind::ZeroDivisionError,
        M::ComplexResult(_) => ErrorKind::ComplexResult,
        M::Value(_) => ErrorKind::ValueError,
        M::NotImplemented => ErrorKind::NotImplementedError,
        M::UnboundLocal(_) => ErrorKind::UnboundLocalError,
    };
    raise(kind, e.to_string())
}

/// Re-raises an error of an mpmath context function.
pub fn raise_ctx(e: rsympy_mpf::ctx::CtxError) -> ! {
    use rsympy_mpf::ctx::CtxError as X;
    let kind = match e {
        X::Mpf(e) => raise_mpf(e),
        X::Type(_) => ErrorKind::TypeError,
        X::Attribute(_) => ErrorKind::AttributeError,
        X::NotImplemented(_) => ErrorKind::NotImplementedError,
        X::Assertion(_) => ErrorKind::AssertionError,
        X::Recursion => ErrorKind::RecursionError,
        X::NoConvergence(_) => ErrorKind::NoConvergence,
        X::NotPorted(_) => ErrorKind::NotPortedYet,
    };
    raise(kind, e.to_string())
}

/// A raised exception.
#[derive(Clone, Debug)]
pub struct SympyError {
    pub kind: ErrorKind,
    pub message: String,
}

impl fmt::Display for SympyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.kind.python_name(), self.message)
    }
}

impl std::error::Error for SympyError {}

pub type SympyResult<T> = Result<T, SympyError>;

/// `raise kind(message)`.
pub fn raise(kind: ErrorKind, message: impl Into<String>) -> ! {
    install_quiet_hook();
    panic::panic_any(SympyError {
        kind,
        message: message.into(),
    })
}

/// Marks a SymPy code path that is not ported yet.
pub fn not_ported(what: impl Into<String>) -> ! {
    raise(ErrorKind::NotPortedYet, what)
}

/// Says `what` is not ported because it depends on the order of a Python set,
/// unless any order will do ([`crate::ctx::allow_any_set_order`]).
pub fn needs_set_order(what: impl Into<String>) {
    if !crate::ctx::any_set_order() {
        not_ported(what);
    }
}

/// For a loop that goes on until nothing changes. Under `evaluate(False)`
/// the steps of some of them wrap the expression once more each time, until
/// it is too deep for Python, which raises a RecursionError
/// (`(a*b - c*d).expand()`). Loops that end take a few rounds.
#[derive(Default)]
pub(crate) struct Rounds(u32);

impl Rounds {
    /// One more round.
    pub fn next(&mut self) {
        self.0 += 1;
        if self.0 > 100 && !crate::ctx::evaluate() {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
    }
}

/// Re-raises a caught error.
pub fn reraise(err: SympyError) -> ! {
    install_quiet_hook();
    panic::panic_any(err)
}

/// `try: f() except Exception as e: ...`: runs `f`, returning the raised
/// [`SympyError`] instead of unwinding. Other panics (bugs) keep unwinding.
pub fn catch<T>(f: impl FnOnce() -> T) -> SympyResult<T> {
    install_quiet_hook();
    panic::catch_unwind(AssertUnwindSafe(f)).map_err(raised)
}

/// The Python error a panic stands for; any other goes on. (Apart from
/// [`catch`], of which there is a copy for each call.)
#[cold]
#[inline(never)]
fn raised(payload: Box<dyn std::any::Any + Send>) -> SympyError {
    let payload = match payload.downcast::<SympyError>() {
        Ok(e) => return *e,
        Err(other) => other,
    };
    let payload = match payload.downcast::<rsympy_poly::error::PolyError>() {
        Ok(e) => {
            return SympyError {
                kind: ErrorKind::of_poly(e.kind),
                message: e.message,
            };
        }
        Err(other) => other,
    };
    let payload = match payload.downcast::<rsympy_num::limit::TooLarge>() {
        Ok(e) => {
            return SympyError {
                kind: ErrorKind::MemoryError,
                message: e.0,
            };
        }
        Err(other) => other,
    };
    let payload = match payload.downcast::<rsympy_mpf::ctx::CtxError>() {
        Ok(e) => return catch(|| raise_ctx(*e)).unwrap_or_else(|e| e),
        Err(other) => other,
    };
    // `.expect(..)` on a division by zero of rsympy-num, where Python
    // raises ZeroDivisionError
    if let Some(m) = payload.downcast_ref::<String>()
        && m.ends_with(": ZeroDivision")
    {
        return SympyError {
            kind: ErrorKind::ZeroDivisionError,
            message: "integer division or modulo by zero".into(),
        };
    }
    // `.expect(..)` on an `NtError::Value` of rsympy-ntheory, where SymPy
    // raises the ValueError itself (a lazy iterator cannot return it)
    if let Some(m) = payload.downcast_ref::<String>()
        && let Some((_, v)) = m.split_once(": Value(\"")
        && let Some(v) = v.strip_suffix("\")")
    {
        return SympyError {
            kind: ErrorKind::ValueError,
            message: v.into(),
        };
    }
    let message = if payload.is::<rsympy_mpf::ExponentRange>() {
        // mpmath's exponents are unbounded, rsympy-mpf's are not
        "a number of more than 8 GB".to_string()
    } else {
        match payload.downcast::<rsympy_scipy::special::exact::NoValue>() {
            Ok(e) => e.0,
            Err(other) => panic::resume_unwind(other),
        }
    };
    SympyError {
        kind: ErrorKind::NotPortedYet,
        message,
    }
}

/// `try: f() except (kinds): ...`: the error if it is of one of these
/// classes; any other keeps unwinding.
pub fn catch_any<T>(kinds: &[ErrorKind], f: impl FnOnce() -> T) -> SympyResult<T> {
    catch(f).map_err(|e| of_kinds(e, kinds))
}

/// The error, if it is of one of these classes.
#[cold]
#[inline(never)]
fn of_kinds(e: SympyError, kinds: &[ErrorKind]) -> SympyError {
    if !kinds.iter().any(|k| e.kind.is_subclass_of(*k)) {
        reraise(e);
    }
    e
}

/// `try: f() except kind: ...`: catches only `kind` (and its subclasses).
pub fn catch_kind<T>(kind: ErrorKind, f: impl FnOnce() -> T) -> Option<T> {
    catch(f).map_err(|e| drop(of_kinds(e, &[kind]))).ok()
}

/// Raised errors are control flow, so they must not print a panic message.
/// Everything else goes to the previous hook.
fn install_quiet_hook() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let previous = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            let p = info.payload();
            let quiet = p.is::<SympyError>()
                || p.is::<rsympy_num::limit::TimeUp>()
                || p.is::<rsympy_num::limit::TooLarge>()
                || p.is::<rsympy_mpf::ExponentRange>()
                || p.is::<rsympy_mpf::ctx::CtxError>()
                || p.is::<rsympy_scipy::special::exact::NoValue>()
                || p.is::<rsympy_poly::error::PolyError>();
            // RSYMPY_TRACE=1 (with RUST_BACKTRACE=1) shows where each error
            // is raised.
            if !quiet || std::env::var_os("RSYMPY_TRACE").is_some() {
                previous(info);
            }
        }));
    });
}
