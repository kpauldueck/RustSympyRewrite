//! Figures: axes in a grid (`matplotlib.figure`, `matplotlib.gridspec`,
//! `matplotlib._tight_layout`).

use crate::artist::background;
use crate::axes::{Axes, Page, Shared, Spec};
use crate::draw::Drawing;
use crate::geom::{Bbox, Path};

/// `SubplotParams`.
#[derive(Clone, Copy, Debug)]
pub struct Margins {
    pub left: f64,
    pub right: f64,
    pub bottom: f64,
    pub top: f64,
    pub wspace: f64,
    pub hspace: f64,
}

#[derive(Clone, Debug)]
pub struct Figure {
    /// In inches.
    pub size: [f64; 2],
    pub dpi: f64,
    pub axes: Vec<Shared<Axes>>,
    pub margins: Margins,
    /// The axes that `gca` gives, by their number.
    pub current: usize,
}

impl Default for Figure {
    fn default() -> Figure {
        Figure::new([6.4, 4.8])
    }
}

impl Figure {
    pub fn new(size: [f64; 2]) -> Figure {
        Figure {
            size,
            dpi: 100.0,
            current: 0,
            axes: vec![],
            margins: Margins {
                left: 0.125,
                right: 0.9,
                bottom: 0.11,
                top: 0.88,
                wspace: 0.2,
                hspace: 0.2,
            },
        }
    }

    fn page(&self, dpi: f64) -> Page {
        Page {
            width: self.size[0] * dpi,
            height: self.size[1] * dpi,
            dpi,
        }
    }

    /// `SubplotSpec.get_position`.
    fn cell(&self, spec: Spec) -> Bbox {
        let m = self.margins;
        let [rows, cols] = spec.grid.map(|n| n as f64);
        let h = (m.top - m.bottom) / (rows + m.hspace * (rows - 1.0));
        let w = (m.right - m.left) / (cols + m.wspace * (cols - 1.0));
        let (sep_h, sep_w) = (m.hspace * h, m.wspace * w);
        let top = |i: usize| m.top - (h + sep_h) * i as f64;
        let left = |i: usize| m.left + (w + sep_w) * i as f64;
        Bbox::new(
            left(spec.cols[0]),
            top(spec.rows[1]) - h,
            left(spec.cols[1]) + w,
            top(spec.rows[0]),
        )
    }

    fn place(&self) {
        for a in &self.axes {
            let spec = a.borrow().spec;
            let b = self.cell(spec);
            let mut a = a.borrow_mut();
            a.original = b;
            a.active = b;
        }
    }

    /// `add_subplot`.
    pub fn add(&mut self, axes: Axes) -> Shared<Axes> {
        let axes = std::rc::Rc::new(std::cell::RefCell::new(axes));
        self.current = self.axes.len();
        self.axes.push(axes.clone());
        self.place();
        axes
    }

    /// What the figure draws, at so many pixels an inch.
    pub fn draw(&self, dpi: f64) -> Drawing {
        let page = self.page(dpi);
        let whole = Bbox::new(0.0, 0.0, page.width, page.height);
        let mut paper = background(Path::unit_rectangle().transformed(whole.transform_to()));
        if let crate::draw::Op::Path { smooth, .. } = &mut paper {
            *smooth = false;
        }
        let mut ops = vec![paper];
        for a in &self.axes {
            a.borrow_mut().draw(page, &mut ops);
        }
        Drawing {
            width: page.width,
            height: page.height,
            ops,
        }
    }

    /// `tight_layout()`.
    pub fn tight_layout(&mut self) {
        if self.axes.is_empty() {
            return;
        }
        self.place();
        let page = self.page(self.dpi);
        let grids: Vec<Spec> = self.axes.iter().map(|a| a.borrow().spec).collect();
        let rows = grids.iter().map(|s| s.grid[0]).max().expect("axes");
        let cols = grids.iter().map(|s| s.grid[1]).max().expect("axes");
        if grids
            .iter()
            .any(|s| rows % s.grid[0] != 0 || cols % s.grid[1] != 0)
        {
            return;
        }
        let mut across = vec![vec![0f64; cols + 1]; rows];
        let mut down = vec![vec![0f64; cols]; rows + 1];
        for (a, s) in self.axes.iter().zip(&grids) {
            if !a.borrow().visible {
                continue;
            }
            let cell = self.cell(*s);
            let t = a.borrow_mut().tight_box(page);
            let (dr, dc) = (rows / s.grid[0], cols / s.grid[1]);
            let (r0, r1) = (s.rows[0] * dr, (s.rows[1] + 1) * dr);
            let (c0, c1) = (s.cols[0] * dc, (s.cols[1] + 1) * dc);
            for row in &mut across[r0..r1] {
                row[c0] += cell.x0 - t.x0 / page.width;
                row[c1] += t.x1 / page.width - cell.x1;
            }
            let (above, below) = (t.y1 / page.height - cell.y1, cell.y0 - t.y0 / page.height);
            for (r, more) in [(r0, above), (r1, below)] {
                down[r][c0..c1].iter_mut().for_each(|x| *x += more);
            }
        }
        let pad = 1.08 * 10.0 / 72.0;
        let (pad_x, pad_y) = (pad / self.size[0], pad / self.size[1]);
        let most = |x: &mut dyn Iterator<Item = f64>| x.fold(f64::NEG_INFINITY, f64::max);
        let left = most(&mut across.iter().map(|r| r[0])).max(0.0) + pad_x;
        let right = most(&mut across.iter().map(|r| r[cols])).max(0.0) + pad_x;
        let top = most(&mut down[0].iter().copied()).max(0.0) + pad_y;
        let bottom = most(&mut down[rows].iter().copied()).max(0.0) + pad_y;
        if left + right >= 1.0 || bottom + top >= 1.0 {
            return;
        }
        let mut m = Margins {
            left,
            right: 1.0 - right,
            bottom,
            top: 1.0 - top,
            ..self.margins
        };
        if cols > 1 {
            let gap = most(&mut across.iter().flat_map(|r| r[1..cols].iter().copied())) + pad_x;
            let w = (1.0 - right - left - gap * (cols - 1) as f64) / cols as f64;
            if w < 0.0 {
                return;
            }
            m.wspace = gap / w;
        }
        if rows > 1 {
            let gap = most(&mut down[1..rows].iter().flatten().copied()) + pad_y;
            let h = (1.0 - top - bottom - gap * (rows - 1) as f64) / rows as f64;
            if h < 0.0 {
                return;
            }
            m.hspace = gap / h;
        }
        self.margins = m;
        self.place();
    }
}
