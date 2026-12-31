//! SymPy's expression core (Tier 2 of `docs/PLAN.md`), ported from SymPy
//! 1.14 to behave 1:1.
//!
//! Layout follows SymPy's modules:
//!
//! | module | SymPy source |
//! |---|---|
//! | [`expr`] | `Basic`/`Expr` nodes, equality, hashing |
//! | [`basic`], [`traversal`] | `Basic.has`/`atoms`/`subs`/`xreplace`, `core.traversal` |
//! | [`matching`] | `Basic.match`, `matches`, `replace`, `find`, `count` |
//! | [`simptools`] | `count_ops`, `simplify.signsimp`, `radsimp.collect` |
//! | [`facts`], [`assume`] | `core.facts`, `core.assumptions` (`is_*`) |
//! | [`assumptions`] | `sympy.assumptions`: `Q`, `ask`, `refine`, ... |
//! | [`numbers`] | `core.numbers` |
//! | [`symbol`] | `core.symbol` |
//! | [`compare`] | `Basic.compare`, `sort_key`, `core.sorting`, `list.sort` |
//! | [`add`], [`mul`], [`power`] | `core.add`, `core.mul`, `core.power` |
//! | [`ops`] | Python's binary operators on `Expr` (`__add__`, ...) |
//! | [`methods`] | `Expr` methods dispatched on class (`as_coeff_Mul`, ...) |
//! | [`expand`], [`complexparts`] | `Expr.expand` and the `_eval_expand_*` of core; `as_real_imag`, `conjugate`, ... of core classes |
//! | [`cse`](mod@cse) | `simplify.cse_main`, `simplify.cse_opts` |
//! | [`nsimplify`](mod@nsimplify), [`nc_simplify`](mod@nc_simplify) | `simplify.simplify`: these two functions |
//! | [`simplify`] | `replace`, `signsimp`, `logcombine`, `count_ops` as evaluation uses them |
//! | [`fu`], [`strategies`] | `simplify.fu`, and the part of `sympy.strategies` it uses |
//! | [`trigsimp`] | `simplify.trigsimp` |
//! | [`epathtools`] | `simplify.epathtools` |
//! | [`exprtools`] | `core.exprtools` and `simplify.radsimp.fraction` |
//! | [`derivative`], [`subs_node`] | `core.function`: `Derivative`, `diff`, `Function.fdiff`; `Subs` |
//! | [`concrete`], [`integrals`], [`limit`], [`order`] | the unevaluated `Sum`, `Product`, `Integral`, `Limit` and `Order` |
//! | [`polys`] | `polys`: `Poly`, `factor`, `cancel`, ... on top of the crate `rsympy-poly` |
//! | [`functions`] | `core.function` and the `functions.elementary` kernel |
//! | [`evalf`], [`rounding`] | `core.evalf`; `Expr.round`, `__int__`, `__float__`, `__complex__` |
//! | [`printing`] | `printing.printer`, `printing.str`, `printing.repr`, `printing.latex`, `printing.precedence`, `printing.conventions` |
//! | [`parsing`], [`sympify`] | `parsing.sympy_parser`, `core.sympify` |
//! | [`relational`] | `core.relational`: `Eq`, `Lt`, ..., the fuzzy comparisons (`is_ge`, `is_eq`, ...) and Python's `<`, `<=`, ... |
//! | [`logic`] | `logic.boolalg`: `And`, `Or`, `Not`, ..., `to_nnf`, `to_cnf`, ... |
//! | [`sets`] | `sympy.sets` |
//! | [`algebras`] | `sympy.algebras`: `Quaternion` |
//! | [`diffgeom`] | `sympy.diffgeom` |
//! | [`accumbounds`] | `calculus.accumulationbounds` |
//! | [`discrete`] | `sympy.discrete` |
//! | [`containers`] | `core.containers`: `Tuple` and `Dict` |
//! | [`tensor`] | `sympy.tensor`: indexed objects |
//! | [`discrete`] | `sympy.discrete` |
//! | [`crypto`] | `sympy.crypto.crypto` |
//! | [`random`] | `core.random`, and `core.numbers.comp` |
//! | [`py`] | Python built-ins results depend on (`dict` order, `repr(str)`) |
//! | [`testing`] | the oracle's expression encoding, for differential tests |
//!
//! Errors follow Python: see [`error`].

// The skeleton stage: many contract functions have no callers yet.
#![allow(dead_code)]
// Expr caches assumptions in an atomic, but Hash and Eq never read it.
#![allow(clippy::mutable_key_type)]
// Ports keep SymPy's if/elif chains branch for branch, so they can be read
// side by side, even where two branches return the same value.
#![allow(clippy::if_same_then_else)]

pub mod accumbounds;
pub mod add;
pub mod algebras;
pub mod assume;
pub mod assumptions;
pub mod basic;
pub mod binding;
pub mod calculus;
pub mod categories;
pub mod codegen;
pub mod combinatorics;
mod comp;
pub mod compare;
pub mod complexparts;
pub mod concrete;
pub mod construct;
pub mod containers;
pub mod crypto;
pub mod cse;
pub mod cse_diff;
pub mod ctx;
pub mod derivative;
pub mod diffgeom;
pub mod discrete;
mod doit;
pub mod epathtools;
pub mod error;
pub mod evalf;
pub mod expand;
pub(crate) mod expand_poly;
pub mod expr;
pub mod exprtools;
pub(crate) mod factor_nc;
pub mod facts;
mod free_symbols;
pub mod fu;
pub mod functions;
mod generated;
mod generated_assumptions;
mod generated_boolalg;
mod generated_codeprinters;
mod generated_compare;
mod generated_crypto;
mod generated_function;
mod generated_hyperexpand;
mod generated_mathml;
mod generated_meijerint;
mod generated_mro;
mod generated_pretty;
mod generated_printing;
mod generated_quintic;
mod generated_relational;
mod generated_sets;
mod generated_stats;
pub mod geometry;
pub mod holonomic;
pub mod integrals;
pub mod kind;
pub mod liealgebras;
pub mod limit;
pub mod linear;
pub mod logic;
mod long_sum;
pub mod matching;
pub mod matrices;
mod memo;
pub mod methods;
pub mod mul;
mod names;
pub mod nc_simplify;
pub mod nfloat;
pub mod nsimplify;
pub mod number_methods;
pub mod numbers;
pub mod ops;
pub mod order;
pub mod parsing;
pub mod physics;
pub(crate) mod places;
pub(crate) mod plotting;
pub mod polyhooks;
pub mod polys;
mod postprocess;
pub mod power;
pub mod powsimp;
pub mod printing;
pub mod py;
mod pyclasses;
pub mod radsimp;
pub mod random;
pub mod rcall;
pub mod relational;
pub mod rewrite;
pub mod rewrite_sums;
pub mod rounding;
pub mod sets;

pub mod series;
pub mod simplify;
pub mod simptools;
mod solver_calls;
pub mod sqrtdenest;
mod stack;
pub mod stats;
pub mod strategies;
pub mod subs_class;
pub mod subs_node;
pub mod symbol;
pub mod sympify;
pub mod tensor;
pub mod testing;
pub mod traversal;
pub mod trigsimp;
pub mod unify;
#[cfg(debug_assertions)]
#[doc(hidden)]
pub mod unit_tests;
pub mod univariate;
pub mod utilities;
pub mod vector;
pub mod warnings;

pub use error::{ErrorKind, SympyError, SympyResult, catch};
pub use expr::Expr;
pub use facts::Fact;
pub use generated::{ClassId, Flag, Method, Tag};
pub use numbers::s;
#[cfg(target_family = "wasm")]
pub use stack::stack_left;
pub use stack::{check as check_stack, limit_stack, set_deadline};
