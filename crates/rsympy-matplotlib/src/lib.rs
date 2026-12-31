//! The part of Matplotlib 3.11 that SymPy draws with.
//!
//! Follows the source of Matplotlib (see `LICENSE-MATPLOTLIB`).

pub mod color;
pub(crate) mod font;
mod generated;
pub mod geom;
pub mod mathtext;
pub mod ticker;

#[cfg(test)]
mod tests;
