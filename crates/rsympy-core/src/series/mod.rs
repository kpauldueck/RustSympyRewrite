//! `sympy.series`, and the series methods of `Expr` and its core classes.
//!
//! [`protocol`] is what the rest of the crate calls (`nseries`,
//! `as_leading_term`, ...): it picks the method of the expression's class.
//! A function class provides its part through the `Head` hooks
//! `eval_nseries`, `eval_as_leading_term`, `eval_aseries` and `taylor_term`
//! (see `functions`). The methods themselves are in one module per class:
//!
//! | module | SymPy |
//! |---|---|
//! | `expr` | `core.expr.Expr` |
//! | `add`, `mul`, `power` | `core.add.Add`, `core.mul.Mul`, `core.power.Pow` |
//! | `function` | `core.function.Function` |
//! | `nodes` | `Derivative`, `Subs` and `Integral` |
//! | [`lseries`] | the generators: `Expr.lseries`, `_eval_lseries` |
//! | [`aseries`] | `Expr.aseries` |
//! | `taylor` | (none: a direct way for rational coefficients) |
//! | `outside` | calls into code that is not in this crate yet |

pub mod acceleration;
pub(crate) mod add;
pub mod approximants;
pub mod aseries;
pub mod expr;
pub mod formal;
pub mod fourier;
pub(crate) mod function;
pub mod gruntz;
pub mod hooks;
pub mod kauers;
pub mod limitseq;
pub mod lseries;
pub mod meromorphic;
pub(crate) mod mul;
pub(crate) mod nested;
pub(crate) mod nodes;
pub(crate) mod outside;
pub(crate) mod power;
pub mod protocol;
pub mod residues;
pub mod sequences;
pub mod series_class;
pub(crate) mod taylor;
