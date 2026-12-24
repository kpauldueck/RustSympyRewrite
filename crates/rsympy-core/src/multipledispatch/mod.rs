//! `sympy.multipledispatch`: functions chosen by the types of all their
//! arguments.
//!
//! | module | SymPy source |
//! |---|---|
//! | [`conflict`] | `multipledispatch.conflict` |
//! | [`utils`] | `multipledispatch.utils` |
//! | [`dispatcher`] | `multipledispatch.dispatcher` |
//! | [`core`] | `multipledispatch.core` |
//! | [`classes`] | Python's `type`: names, MROs, `issubclass`, `hash` |
//!
//! **Hashes.** `ambiguities` compares `hash(a) < hash(b)` and collects a
//! `set`, so which signature of a pair comes first, and which pair comes
//! first, follows from the hashes of the classes. Python takes those from
//! the addresses of the class objects: they are others in each process, under
//! any `PYTHONHASHSEED`. What depends on them in SymPy is the text of the
//! ambiguity warning (order of the pairs, and which of two equally long MROs
//! `super_signature` finds first) and the order in which
//! `ambiguity_register_error_ignore_dup` registers its functions. Here a
//! class has the hash it was made with ([`Class::with_hash`]), and all of
//! this is exactly what SymPy does for classes of the same hashes. `ordering`
//! does not depend on them: it only walks dicts and lists.

pub mod classes;
pub mod conflict;
pub mod core;
pub mod dispatcher;
mod generated_classes;
pub(crate) mod routes;
pub mod utils;

pub use classes::Class;
pub use core::dispatch;
pub use dispatcher::{Dispatcher, halt_ordering, restart_ordering};
