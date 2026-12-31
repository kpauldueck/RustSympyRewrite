//! What can go wrong.

use std::fmt;

use rsympy_core::error::{ErrorKind, SympyError};

use crate::explain::{self, Problem};

/// Why a call has no answer. No function of this crate panics instead.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// The text is not mathematics that can be read, or what it says makes no
    /// sense (`"(x + "`, `"sin(1, 2, 3)"`), or is no single expression
    /// (`"1, 2"`).
    Unreadable {
        /// What is wrong, in words for who typed it: `the bracket ( is not
        /// closed`.
        reason: String,
        /// At which character of the text, counted from 0, if that is known.
        at: Option<usize>,
        /// SymPy's own message: `SympifyError: ...`; empty if it was not asked.
        sympy: String,
    },
    /// The text has a name that [`Parser::only`](crate::Parser::only) does
    /// not allow, or something that is no plain formula.
    NotAllowed(String),
    /// SymPy raises this exception for this call: `NotImplementedError` where
    /// it knows no way to solve an equation, `NonInvertibleMatrixError`, ...
    Raised {
        /// Which exception it is.
        kind: ErrorKind,
        /// Its text; empty for some.
        message: String,
    },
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

/// What the functions here give.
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
        matches!(self, Error::Unreadable { .. } | Error::NotAllowed(_))
    }

    /// At which character of the text the mistake is, counted from 0.
    pub fn position(&self) -> Option<usize> {
        match self {
            Error::Unreadable { at, .. } => *at,
            _ => None,
        }
    }

    /// Whether the calculation reached a limit, of time or of memory: the
    /// question may be fine, but nobody will wait for the answer.
    pub fn is_too_much(&self) -> bool {
        let memory = ErrorKind::MemoryError;
        *self == Error::TimeLimit || matches!(self, Error::Raised { kind, .. } if *kind == memory)
    }

    /// The same for a text of which `before` characters were not read.
    pub(crate) fn moved(mut self, before: usize) -> Error {
        if let Error::Unreadable { at: Some(at), .. } = &mut self {
            *at += before;
        }
        self
    }

    /// Any failure while reading a text as what it is for who wrote the text;
    /// `problem` finds the mistake in it.
    pub(crate) fn while_reading(self, problem: impl FnOnce() -> Option<Problem>) -> Error {
        let (sympy, message) = match self {
            // (nothing is wrong with the text)
            Error::Raised {
                kind: ErrorKind::MemoryError,
                ..
            } => return self,
            Error::Raised { kind, message } => (
                format!("{}: {message}", kind.python_name()),
                explain::message(&message),
            ),
            // (`1, 2`, or LaTeX that can be read in two ways)
            Error::OtherKind(what) => {
                let reason = format!("it is {what}, not one expression");
                return Error::Unreadable {
                    reason,
                    at: None,
                    sympy: what,
                };
            }
            other => return other,
        };
        let (reason, at) = problem().unwrap_or(message);
        Error::Unreadable { reason, at, sympy }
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
            Error::Unreadable { reason, at, .. } => {
                write!(f, "cannot read this: {reason}")?;
                at.map_or(Ok(()), |at| write!(f, " (character {})", at + 1))
            }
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
