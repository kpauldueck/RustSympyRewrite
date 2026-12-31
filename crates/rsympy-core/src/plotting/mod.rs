//! `sympy.plotting`: what plots are computed from, without the drawing.

pub(crate) mod array;
pub(crate) mod array_text;
use rsympy_numpy::cmath;
pub(crate) mod experimental_lambdify;
mod generated_lambdify;
mod generated_numpy;
pub(crate) mod intervalmath;
pub(crate) mod numeric;
pub(crate) mod plot;
pub(crate) use plot::shows;
pub(crate) mod plot_implicit;
pub(crate) mod series;
pub(crate) mod textplot;
pub(crate) mod utils;
