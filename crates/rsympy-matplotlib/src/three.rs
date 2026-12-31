//! Axes in three dimensions (`mpl_toolkits.mplot3d`).

use crate::axes::{Axes, Page};
use crate::draw::Op;
use crate::geom::Bbox;

/// Where the plot is seen from, and the limits of z.
#[derive(Clone, Debug)]
pub struct View {
    pub elev: f64,
    pub azim: f64,
}

pub(crate) fn prepare(_axes: &mut Axes) {}

pub(crate) fn axis_boxes(_axes: &Axes, _page: Page) -> Vec<Bbox> {
    vec![]
}

pub(crate) fn draw(_axes: &mut Axes, _page: Page, _out: &mut Vec<Op>) {}
