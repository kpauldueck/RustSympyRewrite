//! The part of Matplotlib 3.11 that SymPy draws with.
//!
//! Follows the source of Matplotlib (see `LICENSE-MATPLOTLIB`).

pub mod artist;
pub mod axes;
pub mod color;
pub mod contour;
pub mod draw;
pub mod figure;
pub(crate) mod font;
mod generated;
pub mod geom;
pub mod legend;
pub mod marker;
pub mod mathtext;
pub mod png;
pub mod raster;
pub mod svg;
pub mod text;
pub mod three;
pub mod ticker;

#[cfg(test)]
mod tests;
