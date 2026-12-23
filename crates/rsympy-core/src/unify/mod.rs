//! `sympy.unify`: matching expression trees against each other, with
//! associative and commutative nodes.
//!
//! | module | SymPy source |
//! |---|---|
//! | [`core`] | `unify.core`: the algorithm, for trees of any type |
//! | [`usympy`] | `unify.usympy`: SymPy objects as such trees |
//! | [`rewrite`] | `unify.rewrite`: rules made of two patterns |

pub mod core;
pub mod rewrite;
pub mod usympy;

pub use rewrite::rewriterule;
pub use usympy::{rebuild, unify};
