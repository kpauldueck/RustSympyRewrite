//! `sympy.combinatorics`: permutations and the groups they generate, free
//! and finitely presented groups, and the smaller structures around them.
//!
//! The algorithms work on array forms (`Vec<usize>`) and plain structs; the
//! objects of Python around them are in `parsing::objects`. SymPy's choices
//! (the order of generators, of transversals, of random numbers) show in its
//! answers, so every loop here runs in SymPy's order.

pub mod coset;
pub mod fp;
pub mod free;
pub mod group;
pub mod homs;
pub mod named;
pub mod pc;
pub mod perm;
pub mod pyset;
pub mod rewriting;
pub mod tensor_can;
