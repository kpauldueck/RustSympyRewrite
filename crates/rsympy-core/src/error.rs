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
    NotImplementedError,
    AttributeError,
    NameError,
    /// `UnboundLocalError` (a `NameError` subclass).
    UnboundLocalError,
    SyntaxError,
    /// `IndentationError` (a `SyntaxError` subclass).
    IndentationError,
    /// `TabError` (an `IndentationError` subclass).
    TabError,
    /// `tokenize.TokenError`, a plain `Exception` subclass.
    TokenError,
    /// `UnicodeDecodeError` (a `ValueError` subclass, through `UnicodeError`).
    UnicodeDecodeError,
    SympifyError,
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
    /// `sympy.core.function.BadArgumentsError` (a `TypeError` subclass).
    BadArgumentsError,
    /// `sympy.core.function.ArgumentIndexError` (a `ValueError` subclass).
    ArgumentIndexError,
    /// `sympy.polys.polyerrors.PolynomialError` (`PolificationFailed`'s
    /// base class).
    PolynomialError,
    /// `sympy.core.coreerrors.NonCommutativeExpression`.
    NonCommutativeExpression,
<<<<<<< HEAD
<<<<<<< HEAD
<<<<<<< HEAD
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
    /// `sympy.matrices.exceptions.NonSquareMatrixError` (a `ValueError`
    /// subclass, through `ShapeError`).
    NonSquareMatrixError,
=======
    /// `sympy.matrices.exceptions.NonInvertibleMatrixError` (a `ValueError`
    /// subclass).
    NonInvertibleMatrixError,
>>>>>>> s1/solve
=======
    /// `sympy.solvers.solveset.NonlinearError` (a `ValueError` subclass).
    NonlinearError,
>>>>>>> s1/solveset
=======
    /// `sympy.matrices.exceptions.ShapeError` (a `ValueError` subclass).
    ShapeError,
    /// `sympy.solvers.solveset.NonlinearError` (a `ValueError` subclass).
    NonlinearError,
    /// `sympy.polys.polyerrors.GeneratorsNeeded`; like the four below it
    /// derives from `BasePolynomialError`, not from `PolynomialError`.
    GeneratorsNeeded,
    /// `sympy.polys.polyerrors.ComputationFailed`.
    ComputationFailed,
    /// `sympy.polys.polyerrors.CoercionFailed`.
    CoercionFailed,
    /// `sympy.polys.polyerrors.DomainError`.
    DomainError,
    /// `sympy.polys.polyerrors.UnsolvableFactorError`.
    UnsolvableFactorError,
    /// `sympy.solvers.polysys.SolveFailed`.
    SolveFailed,
    /// `sympy.solvers.simplex.UnboundedLPError`.
    UnboundedLPError,
    /// `sympy.solvers.simplex.InfeasibleLPError`.
    InfeasibleLPError,
>>>>>>> s1/systems
    NotPortedYet,
}

impl ErrorKind {
    /// The Python class name, as the golden cases record it.
    pub fn python_name(self) -> &'static str {
        match self {
            ErrorKind::TypeError => "TypeError",
            ErrorKind::ValueError => "ValueError",
            ErrorKind::ZeroDivisionError => "ZeroDivisionError",
            ErrorKind::NotImplementedError => "NotImplementedError",
            ErrorKind::AttributeError => "AttributeError",
            ErrorKind::NameError => "NameError",
            ErrorKind::UnboundLocalError => "UnboundLocalError",
            ErrorKind::SyntaxError => "SyntaxError",
            ErrorKind::IndentationError => "IndentationError",
            ErrorKind::TabError => "TabError",
            ErrorKind::TokenError => "TokenError",
            ErrorKind::UnicodeDecodeError => "UnicodeDecodeError",
            ErrorKind::SympifyError => "SympifyError",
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
            ErrorKind::BadArgumentsError => "BadArgumentsError",
            ErrorKind::ArgumentIndexError => "ArgumentIndexError",
            ErrorKind::PolynomialError => "PolynomialError",
            ErrorKind::NonCommutativeExpression => "NonCommutativeExpression",
<<<<<<< HEAD
<<<<<<< HEAD
<<<<<<< HEAD
            ErrorKind::ODEMatchError => "ODEMatchError",
            ErrorKind::NonlinearError => "NonlinearError",
            ErrorKind::ODENonlinearError => "ODENonlinearError",
            ErrorKind::ODEOrderError => "ODEOrderError",
            ErrorKind::NonSquareMatrixError => "NonSquareMatrixError",
=======
            ErrorKind::NonInvertibleMatrixError => "NonInvertibleMatrixError",
>>>>>>> s1/solve
=======
            ErrorKind::NonlinearError => "NonlinearError",
>>>>>>> s1/solveset
=======
            ErrorKind::ShapeError => "ShapeError",
            ErrorKind::NonlinearError => "NonlinearError",
            ErrorKind::GeneratorsNeeded => "GeneratorsNeeded",
            ErrorKind::ComputationFailed => "ComputationFailed",
            ErrorKind::CoercionFailed => "CoercionFailed",
            ErrorKind::DomainError => "DomainError",
            ErrorKind::UnsolvableFactorError => "UnsolvableFactorError",
            ErrorKind::SolveFailed => "SolveFailed",
            ErrorKind::UnboundedLPError => "UnboundedLPError",
            ErrorKind::InfeasibleLPError => "InfeasibleLPError",
>>>>>>> s1/systems
            ErrorKind::NotPortedYet => "NotPortedYet",
        }
    }

    /// `isinstance(err, ValueError)` and the like, for `except` clauses
    /// that name a base class.
    pub fn is_subclass_of(self, base: ErrorKind) -> bool {
        self == base
            || matches!(
                (self, base),
                (ErrorKind::InconsistentAssumptions, ErrorKind::ValueError)
                    | (ErrorKind::UnboundLocalError, ErrorKind::NameError)
                    | (ErrorKind::ComplexResult, ErrorKind::ValueError)
                    | (ErrorKind::SympifyError, ErrorKind::ValueError)
                    | (ErrorKind::UnicodeDecodeError, ErrorKind::ValueError)
                    | (ErrorKind::IndentationError, ErrorKind::SyntaxError)
                    | (ErrorKind::TabError, ErrorKind::SyntaxError)
                    | (ErrorKind::TabError, ErrorKind::IndentationError)
                    | (ErrorKind::BadSignatureError, ErrorKind::TypeError)
                    | (ErrorKind::BadArgumentsError, ErrorKind::TypeError)
                    | (ErrorKind::ArgumentIndexError, ErrorKind::ValueError)
<<<<<<< HEAD
                    | (ErrorKind::NonInvertibleMatrixError, ErrorKind::ValueError)
=======
                    | (ErrorKind::NonlinearError, ErrorKind::ValueError)
>>>>>>> s1/solveset
                    | (ErrorKind::PolificationFailed, ErrorKind::PolynomialError)
<<<<<<< HEAD
                    | (ErrorKind::ODEMatchError, ErrorKind::NotImplementedError)
                    | (ErrorKind::NonlinearError, ErrorKind::ValueError)
                    | (ErrorKind::ODENonlinearError, ErrorKind::ValueError)
                    | (ErrorKind::ODENonlinearError, ErrorKind::NonlinearError)
                    | (ErrorKind::ODEOrderError, ErrorKind::ValueError)
                    | (ErrorKind::NonSquareMatrixError, ErrorKind::ValueError)
=======
                    | (ErrorKind::ShapeError, ErrorKind::ValueError)
                    | (ErrorKind::NonlinearError, ErrorKind::ValueError)
>>>>>>> s1/systems
            )
    }
}

/// Re-raises an mpmath error as the Python exception mpmath raised.
pub fn raise_mpf(e: rsympy_mpf::MpfError) -> ! {
    use rsympy_mpf::MpfError as M;
    let kind = match e {
        M::ZeroDivision => ErrorKind::ZeroDivisionError,
        M::ComplexResult(_) => ErrorKind::ComplexResult,
        M::Value(_) => ErrorKind::ValueError,
        M::NotImplemented => ErrorKind::NotImplementedError,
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
        X::Recursion => ErrorKind::RecursionError,
        X::NoConvergence(_) | X::NotPorted(_) => ErrorKind::NotPortedYet,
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

/// Re-raises a caught error.
pub fn reraise(err: SympyError) -> ! {
    install_quiet_hook();
    panic::panic_any(err)
}

/// `try: f() except Exception as e: ...`: runs `f`, returning the raised
/// [`SympyError`] instead of unwinding. Other panics (bugs) keep unwinding.
pub fn catch<T>(f: impl FnOnce() -> T) -> SympyResult<T> {
    install_quiet_hook();
    match panic::catch_unwind(AssertUnwindSafe(f)) {
        Ok(v) => Ok(v),
        Err(payload) => match payload.downcast::<SympyError>() {
            Ok(err) => Err(*err),
            // mpmath's exponents are unbounded, rsympy-mpf's are not
            Err(other) if other.is::<rsympy_mpf::ExponentRange>() => Err(SympyError {
                kind: ErrorKind::NotPortedYet,
                message: "an mpf exponent past 64 bits".to_string(),
            }),
            Err(other) => panic::resume_unwind(other),
        },
    }
}

/// `try: f() except kind: ...`: catches only `kind` (and its subclasses).
pub fn catch_kind<T>(kind: ErrorKind, f: impl FnOnce() -> T) -> Option<T> {
    match catch(f) {
        Ok(v) => Some(v),
        Err(e) if e.kind.is_subclass_of(kind) => None,
        Err(e) => reraise(e),
    }
}

/// Raised errors are control flow, so they must not print a panic message.
/// Everything else goes to the previous hook.
fn install_quiet_hook() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let previous = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            let p = info.payload();
            if !p.is::<SympyError>() && !p.is::<rsympy_mpf::ExponentRange>() {
                previous(info);
            }
        }));
    });
}
