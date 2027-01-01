//! SymPy 1.14 in Rust: a computer algebra system that gives SymPy's answers.
//!
//! ```
//! use rsympy::{Parser, equivalent, latex, parse, solve, symbol};
//!
//! let right = parse("(x + 1)/2")?;
//! let reader = Parser::new().implicit_multiplication().only(["x"]);
//! let answer = reader.parse("0.5x + 1/2")?;
//! assert!(equivalent(&answer, &right)?);
//!
//! let roots = solve(parse("x**2 - 2")?, symbol("x"))?;
//! assert_eq!(latex(&roots[1])?, r"\sqrt{2}");
//! # Ok::<(), rsympy::Error>(())
//! ```
//!
//! - **Reading**: [`parse`], [`parse_latex`], and [`Parser`] for texts of
//!   strangers, implicit multiplication, exact decimals and units.
//! - **Calculating**: the functions here, [`functions`], [`sets`], [`units`],
//!   [`geometry`], [`stats`] and [`Matrix`]. [`call`] reaches everything else of SymPy by its name.
//! - **Expressions**: an [`Expr`] is cheap to clone, can go to other threads
//!   and has the operators `+ - * /`, with integers too; `x.pow(&y)` and
//!   `x.powi(2)` are powers, never `^`. `==` compares how expressions are
//!   built; [`equivalent`] compares what they mean.
//!   `args()`, `class_name()`, `free_symbols()`, `has(&part)` and `preorder()`
//!   look inside, [`rewrite`] changes parts.
//! - **Numbers**: [`evalf`] to any number of digits, [`lambdify`] for fast
//!   functions of `f64`, and [`scipy`] for what comes next: differential
//!   equations, roots, fitting, minima.
//! - **Whole programs**: [`python`] runs a Python script that uses SymPy.
//! - **Writing**: `to_string()` gives SymPy's `str`; [`latex`],
//!   [`Latex`] for one's own way of writing, [`pretty`].
//!
//! # Errors and time
//!
//! Every function gives a [`Result`]; none panics, whatever the input (but
//! [`Lambdified::eval`] wants the right number of numbers).
//! Some inputs take for ever, in SymPy as here: set a [time
//! limit](set_time_limit) before working with texts of strangers.
//! [`warm_up`] at the start of a program spares its first answers a wait.
//!
//! The profile of the application must not have `panic = "abort"`, as errors
//! unwind inside.
//!
//! Each thread that calls gets one helper thread with a large stack, on which
//! its calculations run one after the other. Calls from several threads run
//! at the same time. Two things run in the calling thread and have neither
//! time limit nor safety net: operators on expressions and `to_string()`.
//! That is fine for what is not huge; [`run`] puts any code of yours on the
//! helper thread, and [`text`] is the safe `to_string()`.
//!
//! In a browser (`wasm32-unknown-unknown`) calculations run in the calling
//! thread, which should be a web worker's, and time limits need a clock from
//! the application: `rsympy::set_clock`. Rust has to build its standard
//! library again for errors to unwind there; `docs/PLATFORMS.md` tells how.

#![warn(missing_docs)]

#[cfg(all(panic = "abort", target_family = "wasm", not(doc)))]
compile_error!(
    "rsympy turns SymPy's exceptions into errors by unwinding, which WebAssembly needs a nightly \
     Rust for: RUSTFLAGS=-Cpanic=unwind cargo +nightly build -Zbuild-std=std,panic_unwind; \
     see docs/PLATFORMS.md"
);

#[cfg(all(panic = "abort", not(target_family = "wasm"), not(doc)))]
compile_error!(
    "rsympy turns SymPy's exceptions into errors by unwinding: remove `panic = \"abort\"` from the profile"
);

#[doc(hidden)]
pub use rsympy_core as core;
#[doc(hidden)]
pub use rsympy_ntheory as ntheory;
#[doc(hidden)]
pub use rsympy_num as num;
#[doc(hidden)]
pub use rsympy_solvers as solvers;

pub mod check;
pub mod functions;
pub mod geometry;
#[doc(hidden)]
pub mod raw;
pub mod scipy;
pub mod sets;
pub mod stats;
pub mod units;

/// The licence of rsympy and the notices of all programs whose code it follows
/// or contains: SymPy, mpmath, CPython, NumPy, SciPy, Matplotlib with its fonts
/// and others. Who gets a program that uses rsympy has to get this text too, in
/// a file or on a page of the program.
///
/// ```
/// assert!(rsympy::NOTICES.contains("SymPy Development Team"));
/// ```
pub const NOTICES: &str = concat!(
    "rsympy\n======\n\n",
    include_str!("../../../LICENSE-MIT"),
    "\n\nSymPy\n=====\n\n",
    include_str!("../../../licenses/SYMPY"),
    "\n\nmpmath\n======\n\n",
    include_str!("../../../licenses/MPMATH"),
    "\n\nCPython\n=======\n\n",
    include_str!("../../../licenses/CPYTHON"),
    "\n\nANTLR\n=====\n\n",
    include_str!("../../../licenses/ANTLR"),
    "\n\nLark\n====\n\n",
    include_str!("../../../licenses/LARK"),
    "\n\nNumPy\n=====\n\n",
    include_str!("../../rsympy-numpy/LICENSE-NUMPY"),
    "\n\nSciPy\n=====\n\n",
    include_str!("../../rsympy-scipy/LICENSE-SCIPY"),
    "\n\nMatplotlib\n==========\n\n",
    include_str!("../../rsympy-matplotlib/LICENSE-MATPLOTLIB"),
    "\n\n",
    include_str!("../../../licenses/CRATES"),
    "\n",
    include_str!("../../../LICENSE-APACHE"),
);

/// The examples of the guide run as tests.
#[cfg(doctest)]
#[doc = include_str!("../../../docs/MOVING.md")]
mod moving {}

/// So does that of the first page.
#[cfg(doctest)]
#[doc = include_str!("../../../README.md")]
mod readme {}

mod calc;
mod compare;
mod error;
mod explain;
mod latex;
mod matrix;
mod names;
mod numeric;
mod read;
mod script;
mod solve;
mod value;
mod warm;
mod worker;

pub use calc::*;
pub use compare::{Comparison, compare};
pub use error::{Error, Result};
pub use latex::{Inner, Latex};
pub use matrix::Matrix;
pub use numeric::{Lambdified, lambdify};
pub use read::{LatexBackend, Parser, SCHOOL_NAMES, evaluate, parse, parse_latex};
pub use rsympy_core::{ErrorKind, Expr, Fact};
#[cfg(all(target_family = "wasm", target_os = "unknown"))]
pub use rsympy_num::clock::set_clock;
pub use script::python;
pub use solve::{
    Solution, dsolve, eq, ge, gt, le, lt, ne, nroots, nsolve, nsolve_system, real_roots, rsolve,
    solve, solve_system, solve_unsimplified, solveset,
};
pub use value::{Value, attribute, call, call_method, call_with, operate};
pub use warm::warm_up;
pub use worker::{
    like_sympy, run, run_within, set_call_memory_limit, set_like_sympy, set_memory_limit,
    set_time_limit, set_total_memory_limit, time_limit,
};
