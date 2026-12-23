//! Python exceptions of the polynomial code.
//!
//! As in `rsympy-core` (its `error` module), `raise` unwinds with a
//! [`PolyError`] and [`catch`] is `try`/`except`; `rsympy-core` turns a
//! [`PolyError`] that reaches it into its own error type.

use std::panic::{self, AssertUnwindSafe};
use std::sync::Once;

macro_rules! kinds {
    ($($name:ident),* $(,)?) => {
        /// The Python exception class, or `NotPortedYet`.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Kind { $($name),* }

        /// Every class.
        pub const ALL: &[Kind] = &[$(Kind::$name),*];

        impl Kind {
            /// The Python class name.
            pub fn python_name(self) -> &'static str {
                match self { $(Kind::$name => stringify!($name)),* }
            }

            /// The class with this name.
            pub fn from_name(name: &str) -> Option<Kind> {
                match name { $(stringify!($name) => Some(Kind::$name),)* _ => None }
            }
        }
    };
}

kinds!(
    TypeError,
    ValueError,
    ZeroDivisionError,
    NotImplementedError,
    AttributeError,
    IndexError,
    KeyError,
    AssertionError,
    OverflowError,
    RuntimeError,
    // sympy.polys.polyerrors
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
    PolynomialError,
    UnificationFailed,
    UnsolvableFactorError,
    GeneratorsError,
    GeneratorsNeeded,
    ComputationFailed,
    UnivariatePolynomialError,
    MultivariatePolynomialError,
    PolificationFailed,
    OptionError,
    FlagError,
    NotPortedYet,
);

impl Kind {
    /// `issubclass(self, base)`.
    pub fn is_subclass_of(self, base: Kind) -> bool {
        use Kind::*;
        if self == base {
            return true;
        }
        match base {
            BasePolynomialError => matches!(
                self,
                ExactQuotientFailed
                    | PolynomialDivisionFailed
                    | OperationNotSupported
                    | HeuristicGCDFailed
                    | ModularGCDFailed
                    | HomomorphismFailed
                    | IsomorphismFailed
                    | ExtraneousFactors
                    | EvaluationFailed
                    | RefinementFailed
                    | CoercionFailed
                    | NotInvertible
                    | NotReversible
                    | NotAlgebraic
                    | DomainError
                    | PolynomialError
                    | UnificationFailed
                    | UnsolvableFactorError
                    | GeneratorsError
                    | GeneratorsNeeded
                    | ComputationFailed
                    | UnivariatePolynomialError
                    | MultivariatePolynomialError
                    | PolificationFailed
                    | OptionError
                    | FlagError
            ),
            PolynomialError => matches!(
                self,
                PolificationFailed | UnivariatePolynomialError | MultivariatePolynomialError
            ),
            GeneratorsError => self == GeneratorsNeeded,
            OptionError => self == FlagError,
            RuntimeError => self == NotImplementedError,
            _ => false,
        }
    }
}

/// A raised exception.
#[derive(Clone, Debug)]
pub struct PolyError {
    pub kind: Kind,
    pub message: String,
}

impl std::fmt::Display for PolyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.kind.python_name(), self.message)
    }
}

impl std::error::Error for PolyError {}

/// `raise kind(message)`.
pub fn raise(kind: Kind, message: impl Into<String>) -> ! {
    quiet_hook();
    panic::panic_any(PolyError {
        kind,
        message: message.into(),
    })
}

/// Marks a SymPy code path that is not ported yet.
pub fn not_ported(what: impl Into<String>) -> ! {
    raise(Kind::NotPortedYet, what)
}

/// `raise ZeroDivisionError('polynomial division')`.
pub fn zero_division() -> ! {
    raise(Kind::ZeroDivisionError, "polynomial division")
}

/// `try: f() except (kinds): ...`: the raised error if it is of one of these
/// classes; anything else keeps unwinding.
pub fn catch<T>(kinds: &[Kind], f: impl FnOnce() -> T) -> Result<T, PolyError> {
    quiet_hook();
    match panic::catch_unwind(AssertUnwindSafe(f)) {
        Ok(v) => Ok(v),
        Err(payload) => match payload.downcast::<PolyError>() {
            Ok(e) if kinds.iter().any(|k| e.kind.is_subclass_of(*k)) => Err(*e),
            Ok(e) => panic::resume_unwind(e),
            Err(other) => panic::resume_unwind(other),
        },
    }
}

/// Raised errors are control flow, so they must not print a panic message.
fn quiet_hook() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let previous = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            if !info.payload().is::<PolyError>() {
                previous(info);
            }
        }));
    });
}
