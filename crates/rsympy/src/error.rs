//! What can go wrong.

use std::fmt;

use rsympy_core::error::{ErrorKind, SympyError};

/// Why a call has no answer. No function of this crate panics instead.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// The text is not mathematics that can be read, or what it says makes no
    /// sense (`"(x + "`, `"sin(1, 2, 3)"`), or is no single expression
    /// (`"1, 2"`).
    Unreadable(String),
    /// The text has a name that [`Parser::only`](crate::Parser::only) does
    /// not allow, or something that is no plain formula.
    NotAllowed(String),
    /// SymPy raises this exception for this call: `NotImplementedError` where
    /// it knows no way to solve an equation, `NonInvertibleMatrixError`, ...
    Raised { kind: ErrorKind, message: String },
    /// The [time limit](crate::set_time_limit) was over first.
    TimeLimit,
    /// SymPy can do this, rsympy cannot yet.
    NotPorted(String),
    /// The answer is there, but it is of another kind than this function
    /// gives: [`Value::into_expr`](crate::Value::into_expr) of a list. [`call`]
    /// gives answers of every kind.
    ///
    /// [`call`]: crate::call
    OtherKind(String),
    /// A mistake in rsympy. Please report it.
    Bug(String),
}

pub type Result<T, E = Error> = std::result::Result<T, E>;

impl Error {
    /// The Python name of the exception that SymPy raises (`"ValueError"`),
    /// if this is one of its own.
    pub fn python_name(&self) -> Option<&'static str> {
        match self {
            Error::Raised { kind, .. } => Some(kind.python_name()),
            _ => None,
        }
    }

    /// Whether it is the fault of the text that was read.
    pub fn is_unreadable(&self) -> bool {
        matches!(self, Error::Unreadable(_) | Error::NotAllowed(_))
    }

    /// Any failure while reading a text as what it is for who wrote the text.
    pub(crate) fn while_reading(self) -> Error {
        match self {
            Error::Raised { kind, message } => {
                Error::Unreadable(format!("{}: {message}", kind.python_name()))
            }
            // (`1, 2`, or LaTeX that can be read in two ways)
            Error::OtherKind(what) => Error::Unreadable(format!("it is {what}")),
            other => other,
        }
    }
}

impl From<SympyError> for Error {
    fn from(e: SympyError) -> Error {
        match e.kind {
            ErrorKind::NotPortedYet => Error::NotPorted(e.message),
            kind => Error::Raised {
                kind,
                message: e.message,
            },
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Unreadable(why) => write!(f, "cannot read this: {why}"),
            Error::NotAllowed(what) => write!(f, "not allowed here: {what}"),
            Error::Raised { kind, message } if message.is_empty() => {
                f.write_str(kind.python_name())
            }
            Error::Raised { kind, message } => write!(f, "{}: {message}", kind.python_name()),
            Error::TimeLimit => f.write_str("the time limit is over"),
            Error::NotPorted(what) => write!(f, "not ported from SymPy yet: {what}"),
            Error::OtherKind(what) => write!(f, "the answer is {what}"),
            Error::Bug(what) => write!(f, "a mistake in rsympy: {what}"),
        }
    }
}

impl std::error::Error for Error {}
