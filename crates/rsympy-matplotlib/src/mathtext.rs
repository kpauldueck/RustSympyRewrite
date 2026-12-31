//! Formulas in labels: the parser of TeX and the boxes of
//! `matplotlib._mathtext`, with the DejaVu Sans fonts.

use crate::font::{self, Font, Metrics};
use crate::generated::{ARROWS, BINARY, DELIMITERS, FUNCTIONS, RELATIONS, STIX, TEX};
use crate::geom::{Affine, Path};
use crate::text::pixels;

const SHRINK: f64 = 0.7;
const LEVELS: u32 = 6;

// DejaVuSansFontConstants
const X: f64 = 1120.0;
const X_HEIGHT: f64 = X / 2048.0;
const SUPDROP: f64 = 790.527 / X;
const SUBDROP: f64 = 102.4 / X;
const SUP1: f64 = 845.824 / X;
const SUB1: f64 = 307.199 / X;
const SUB2: f64 = 632.832 / X;
const NUM1: f64 = 1529.86 / X;
const NUM2: f64 = 868.352 / X;
const NUM3: f64 = 970.752 / X;
const DENOM1: f64 = 1548.29 / X;
const DENOM2: f64 = 768.0 / X;
const AXIS_HEIGHT: f64 = 512.0 / 2048.0;
const SCRIPT_SPACE: f64 = 0.05;
const DELTA: f64 = 0.025;
const DELTA_SLANTED: f64 = 0.2;
const DELTA_INTEGRAL: f64 = 0.1;

/// Why a formula cannot be read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unreadable(pub String);

type Res<T> = Result<T, Unreadable>;

fn fail<T>(what: &str) -> Res<T> {
    Err(Unreadable(what.to_string()))
}

fn has(list: &[&str], x: &str) -> bool {
    list.binary_search(&x).is_ok()
}

/// `get_unicode_index`.
fn unicode_index(sym: &str) -> Option<u32> {
    let mut chars = sym.chars();
    if let (Some(c), None) = (chars.next(), chars.next()) {
        return Some(c as u32);
    }
    let name = sym.trim_matches('\\');
    let i = TEX.binary_search_by_key(&name, |(k, _)| k).ok()?;
    Some(TEX[i].1)
}

fn is_letter(c: u32) -> bool {
    let greek_capital = matches!(c,
        0x37F | 0x386 | 0x388..=0x38F | 0x391..=0x3AB | 0x3F4 | 0x3F7 | 0x3F9 | 0x3FA | 0x3FD..=0x3FF);
    !greek_capital && char::from_u32(c).is_some_and(char::is_alphabetic)
}

/// A glyph: its font, the character there, whether it is slanted.
type Found = (&'static Font, u32, bool);

/// `DejaVuSansFonts._get_glyph`.
fn glyph(name: &str, class: &str, sym: &str) -> Option<Found> {
    if sym == r"\prime" {
        return Some((font::font("cmsy"), 0x30, false));
    }
    let c = unicode_index(sym)?;
    let slanted = matches!(sym, r"\int" | r"\oint");
    let ex = font::font("ex");
    if ex.has(c) {
        return Some((ex, c, slanted));
    }
    let file = match name {
        "normal" if c < 0x10000 => {
            if is_letter(c) {
                "it"
            } else {
                "rm"
            }
        }
        "rm" | "sf" | "0" | "default" | "regular" => "rm",
        other => other,
    };
    let known = ["rm", "it", "bf", "bfit", "tt", "1", "2", "3", "4", "5"];
    if known.contains(&file) && font::font(file).has(c) {
        return Some((font::font(file), c, file == "it" || slanted));
    }
    // from the STIX fonts
    let name = match name {
        "sf" | "0" | "default" | "regular" => "rm",
        n => n,
    };
    let entry = STIX.iter().find(|(f, kind, a, b, ..)| {
        *f == name && (*kind == class || *kind == "*") && (*a..=*b).contains(&c)
    });
    Some(match entry {
        Some((_, _, a, _, file, first, slanted)) => (font::font(file), c - a + first, *slanted),
        None => (font::font("rm"), 0xA4, false),
    })
}

#[derive(Clone, Debug)]
struct State {
    font: String,
    class: String,
    size: f64,
    dpi: f64,
}

impl State {
    fn set_font(&mut self, name: &str) {
        if matches!(name, "normal" | "rm" | "it" | "bf" | "bfit") {
            self.class = name.to_string();
        }
        self.font = name.to_string();
    }

    fn thickness(&self) -> f64 {
        0.75 / 12.0 * self.size * self.dpi / 72.0
    }

    fn x_height(&self) -> f64 {
        X_HEIGHT * self.size * self.dpi / 72.0
    }
}

#[derive(Clone, Debug)]
struct CharNode {
    c: String,
    font: String,
    class: String,
    size: f64,
    dpi: f64,
    accent: bool,
    metrics: Metrics,
    slanted: bool,
    width: f64,
    height: f64,
    depth: f64,
}

impl CharNode {
    fn new(c: &str, state: &State, accent: bool) -> Res<CharNode> {
        let mut out = CharNode {
            c: c.to_string(),
            font: state.font.clone(),
            class: state.class.clone(),
            size: state.size,
            dpi: state.dpi,
            accent,
            metrics: Metrics {
                advance: 0.0,
                xmin: 0.0,
                xmax: 0.0,
                ymin: 0.0,
                ymax: 0.0,
            },
            slanted: false,
            width: 0.0,
            height: 0.0,
            depth: 0.0,
        };
        out.update()?;
        Ok(out)
    }

    fn glyph(&self) -> Res<Found> {
        glyph(&self.font, &self.class, &self.c)
            .ok_or_else(|| Unreadable(format!("Unknown symbol: {}", self.c)))
    }

    /// `_update_metrics`.
    fn update(&mut self) -> Res<()> {
        let (font, c, slanted) = self.glyph()?;
        let m = font.metrics(c, pixels(self.size, self.dpi));
        self.metrics = m;
        self.slanted = slanted;
        self.width = m.xmax - m.xmin;
        if self.accent {
            self.height = m.ymax - m.ymin;
            self.depth = 0.0;
            return Ok(());
        }
        if self.c == " " {
            self.width = m.advance;
        }
        self.height = m.ymax;
        self.depth = -m.ymin;
        Ok(())
    }

    fn kerning(&self, next: Option<&Node>) -> f64 {
        let mut kern = 0.0;
        if let Some(Node {
            kind: Kind::Char(n),
            ..
        }) = next
            && self.font == n.font
            && self.size == n.size
            && let (Ok((f, a, _)), Ok((g, b, _))) = (self.glyph(), n.glyph())
        {
            // (glyphs of two fonts have no kerning; matplotlib asks the
            // first font about them)
            if std::ptr::eq(f, g) {
                kern = f.fitted_kerning(a, b, pixels(self.size, self.dpi));
            }
        }
        self.metrics.advance - self.width + kern
    }
}

#[derive(Clone, Debug)]
struct ListNode {
    vertical: bool,
    width: f64,
    height: f64,
    depth: f64,
    shift: f64,
    children: Vec<Node>,
    glue_set: f64,
    glue_sign: i32,
    glue_order: usize,
    phantom: bool,
    function: Option<String>,
}

#[derive(Clone, Copy, Debug)]
struct GlueSpec {
    stretch: f64,
    stretch_order: usize,
    shrink: f64,
    shrink_order: usize,
}

#[derive(Clone, Debug)]
enum Kind {
    Char(CharNode),
    /// (`rule`: a filled one)
    Box {
        width: f64,
        height: f64,
        depth: f64,
        rule: bool,
    },
    List(ListNode),
    Glue(GlueSpec),
    Kern(f64),
}

#[derive(Clone, Debug)]
struct Node {
    level: u32,
    kind: Kind,
}

fn node(kind: Kind) -> Node {
    Node { level: 0, kind }
}

fn hbox(width: f64) -> Node {
    node(Kind::Box {
        width,
        height: 0.0,
        depth: 0.0,
        rule: false,
    })
}

fn vbox(height: f64, depth: f64) -> Node {
    node(Kind::Box {
        width: 0.0,
        height,
        depth,
        rule: false,
    })
}

fn hrule(thickness: f64) -> Node {
    node(Kind::Box {
        width: f64::INFINITY,
        height: thickness * 0.5,
        depth: thickness * 0.5,
        rule: true,
    })
}

fn kern(width: f64) -> Node {
    node(Kind::Kern(width))
}

/// `Glue("ss")`.
fn ss() -> Node {
    node(Kind::Glue(GlueSpec {
        stretch: 1.0,
        stretch_order: 1,
        shrink: -1.0,
        shrink_order: 1,
    }))
}

/// `Glue("fill")`.
fn fill() -> Node {
    node(Kind::Glue(GlueSpec {
        stretch: 1.0,
        stretch_order: 2,
        shrink: 0.0,
        shrink_order: 0,
    }))
}

impl Node {
    fn width(&self) -> f64 {
        match &self.kind {
            Kind::Char(c) => c.width,
            Kind::Box { width, .. } => *width,
            Kind::List(l) => l.width,
            Kind::Glue(_) => 0.0,
            Kind::Kern(w) => *w,
        }
    }

    fn height(&self) -> f64 {
        match &self.kind {
            Kind::Char(c) => c.height,
            Kind::Box { height, .. } => *height,
            Kind::List(l) => l.height,
            _ => 0.0,
        }
    }

    fn depth(&self) -> f64 {
        match &self.kind {
            Kind::Char(c) => c.depth,
            Kind::Box { depth, .. } => *depth,
            Kind::List(l) => l.depth,
            _ => 0.0,
        }
    }

    fn shift(&self) -> f64 {
        match &self.kind {
            Kind::List(l) => l.shift,
            _ => 0.0,
        }
    }

    fn is_char_node(&self) -> bool {
        match &self.kind {
            Kind::List(l) => !l.vertical && l.children.iter().all(Node::is_char_node),
            _ => true,
        }
    }

    fn shrink(&mut self) {
        if let Kind::List(l) = &mut self.kind {
            l.children.iter_mut().for_each(Node::shrink);
        }
        self.level += 1;
        let small = self.level < LEVELS;
        match &mut self.kind {
            Kind::Char(c) => {
                if small {
                    c.size *= SHRINK;
                    c.width *= SHRINK;
                    c.height *= SHRINK;
                    c.depth *= SHRINK;
                }
                if c.accent {
                    // (its name was found before)
                    let _ = c.update();
                }
            }
            Kind::Box {
                width,
                height,
                depth,
                ..
            } if small => {
                *width *= SHRINK;
                *height *= SHRINK;
                *depth *= SHRINK;
            }
            Kind::List(l) if small => {
                l.width *= SHRINK;
                l.height *= SHRINK;
                l.depth *= SHRINK;
                l.shift *= SHRINK;
                l.glue_set *= SHRINK;
            }
            Kind::Kern(w) if small => *w *= SHRINK,
            _ => {}
        }
    }

    fn list(&mut self) -> &mut ListNode {
        match &mut self.kind {
            Kind::List(l) => l,
            _ => unreachable!("a list"),
        }
    }
}

fn new_list(vertical: bool, children: Vec<Node>) -> ListNode {
    ListNode {
        vertical,
        width: 0.0,
        height: 0.0,
        depth: 0.0,
        shift: 0.0,
        children,
        glue_set: 0.0,
        glue_sign: 0,
        glue_order: 0,
        phantom: false,
        function: None,
    }
}

fn wrap(l: ListNode) -> Node {
    node(Kind::List(l))
}

/// `Hlist(children)`.
fn hlist(children: Vec<Node>) -> Node {
    let mut l = new_list(false, children);
    l.kern();
    l.hpack(None);
    wrap(l)
}

fn hlist_as_is(children: Vec<Node>) -> Node {
    let mut l = new_list(false, children);
    l.hpack(None);
    wrap(l)
}

/// `HCentered(children)`, of a width.
fn centred(mut children: Vec<Node>, width: f64) -> Node {
    children.insert(0, ss());
    children.push(ss());
    let mut l = new_list(false, children);
    l.hpack(None);
    l.hpack(Some(width));
    wrap(l)
}

fn vlist(children: Vec<Node>) -> Node {
    let mut l = new_list(true, children);
    l.vpack(None, f64::INFINITY);
    wrap(l)
}

impl ListNode {
    fn kern(&mut self) {
        let old = std::mem::take(&mut self.children);
        let spaces: Vec<f64> = (0..old.len())
            .map(|i| match &old[i].kind {
                Kind::Char(c) => c.kerning(old.get(i + 1)),
                _ => 0.0,
            })
            .collect();
        for (n, space) in old.into_iter().zip(spaces) {
            self.children.push(n);
            if space != 0.0 {
                self.children.push(kern(space));
            }
        }
    }

    fn set_glue(&mut self, x: f64, stretch: [f64; 3], shrink: [f64; 3]) {
        if x == 0.0 {
            self.glue_sign = 0;
            self.glue_order = 0;
            return;
        }
        let totals = if x > 0.0 { stretch } else { shrink };
        let o = (0..3).rev().find(|i| totals[*i] != 0.0).unwrap_or(0);
        self.glue_order = o;
        self.glue_sign = if totals[o] == 0.0 {
            0
        } else if x > 0.0 {
            1
        } else {
            -1
        };
        if totals[o] != 0.0 {
            self.glue_set = x / totals[o];
        }
    }

    fn hpack(&mut self, exactly: Option<f64>) {
        let (mut h, mut d, mut x) = (0f64, 0f64, 0f64);
        let (mut stretch, mut shrink) = ([0.0; 3], [0.0; 3]);
        for p in &self.children {
            x += p.width();
            match &p.kind {
                Kind::Char(c) => {
                    h = h.max(c.height);
                    d = d.max(c.depth);
                }
                Kind::Box { .. } | Kind::List(_) => {
                    if p.height().is_finite() && p.depth().is_finite() {
                        h = h.max(p.height() - p.shift());
                        d = d.max(p.depth() + p.shift());
                    }
                }
                Kind::Glue(g) => {
                    stretch[g.stretch_order] += g.stretch;
                    shrink[g.shrink_order] += g.shrink;
                }
                Kind::Kern(_) => {}
            }
        }
        self.height = h;
        self.depth = d;
        self.width = exactly.unwrap_or(x);
        self.set_glue(self.width - x, stretch, shrink);
    }

    fn vpack(&mut self, exactly: Option<f64>, l: f64) {
        let (mut w, mut d, mut x) = (0f64, 0f64, 0f64);
        let (mut stretch, mut shrink) = ([0.0; 3], [0.0; 3]);
        for p in &self.children {
            match &p.kind {
                Kind::Glue(g) => {
                    x += d;
                    d = 0.0;
                    stretch[g.stretch_order] += g.stretch;
                    shrink[g.shrink_order] += g.shrink;
                }
                Kind::Kern(k) => {
                    x += d + k;
                    d = 0.0;
                }
                _ => {
                    x += d + p.height();
                    d = p.depth();
                    if p.width().is_finite() {
                        w = w.max(p.width() + p.shift());
                    }
                }
            }
        }
        self.width = w;
        if d > l {
            x += d - l;
            self.depth = l;
        } else {
            self.depth = d;
        }
        self.height = exactly.unwrap_or(x);
        self.set_glue(self.height - x, stretch, shrink);
    }
}

/// `Glue` in `ship`: how far it goes, with the rounding of TeX.
struct GlueRun {
    order: usize,
    sign: i32,
    set: f64,
    glue: f64,
    given: f64,
}

impl GlueRun {
    fn new(l: &ListNode) -> GlueRun {
        GlueRun {
            order: l.glue_order,
            sign: l.glue_sign,
            set: l.glue_set,
            glue: 0.0,
            given: 0.0,
        }
    }

    fn next(&mut self, g: &GlueSpec) -> f64 {
        let before = self.given;
        let (order, amount) = if self.sign == 1 {
            (g.stretch_order, g.stretch)
        } else {
            (g.shrink_order, g.shrink)
        };
        if self.sign != 0 && order == self.order {
            self.glue += amount;
            self.given = (self.set * self.glue).clamp(-1e9, 1e9).round_ties_even();
        }
        self.given - before
    }
}

/// What a formula draws, from the left end of its baseline, y upwards.
#[derive(Clone, Debug, Default)]
pub struct Formula {
    pub width: f64,
    pub height: f64,
    pub descent: f64,
    /// `(font, size, character, x, y)`.
    glyphs: Vec<(&'static str, f64, u32, f64, f64)>,
    /// `(x, y, width, height)`.
    pub rects: Vec<[f64; 4]>,
}

#[derive(Default)]
struct Ship {
    v: f64,
    h: f64,
    off_v: f64,
    out: Formula,
    phantom: usize,
}

impl Ship {
    fn char(&mut self, c: &CharNode) {
        if self.phantom > 0 {
            return;
        }
        let Ok((font, code, _)) = c.glyph() else {
            return;
        };
        let (mut x, mut y) = (self.h, self.v + self.off_v);
        if c.accent {
            x -= c.metrics.xmin;
            y += c.metrics.ymin;
        }
        self.out
            .glyphs
            .push((&font.name, pixels(c.size, c.dpi), code, x, y));
    }

    fn rect(&mut self, rule: bool, width: f64, height: f64) {
        if rule && self.phantom == 0 {
            let y = self.v + self.off_v - height;
            self.out.rects.push([self.h, y, width, height]);
        }
    }

    fn list(&mut self, l: &ListNode, width: f64) {
        if l.vertical {
            self.vlist(l, width);
        } else {
            self.hlist(l);
        }
    }

    fn hlist(&mut self, l: &ListNode) {
        let base = self.v;
        let mut glue = GlueRun::new(l);
        self.phantom += usize::from(l.phantom);
        for p in &l.children {
            match &p.kind {
                Kind::Char(c) => {
                    self.char(c);
                    self.h += c.width;
                }
                Kind::Kern(w) => self.h += w,
                Kind::List(q) => {
                    let edge = self.h;
                    if !q.children.is_empty() {
                        self.v = base + q.shift;
                        self.list(q, q.width);
                    }
                    self.h = edge + q.width;
                    self.v = base;
                }
                Kind::Box {
                    width,
                    height,
                    depth,
                    rule,
                } => {
                    let height = if height.is_infinite() {
                        l.height
                    } else {
                        *height
                    };
                    let depth = if depth.is_infinite() { l.depth } else { *depth };
                    if height > 0.0 && *width > 0.0 {
                        self.v = base + depth;
                        self.rect(*rule, *width, height);
                        self.v = base;
                    }
                    self.h += width;
                }
                Kind::Glue(g) => self.h += glue.next(g),
            }
        }
        self.phantom -= usize::from(l.phantom);
    }

    fn vlist(&mut self, l: &ListNode, width: f64) {
        let left = self.h;
        self.v -= l.height;
        let mut glue = GlueRun::new(l);
        for p in &l.children {
            match &p.kind {
                Kind::Kern(w) => self.v += w,
                Kind::List(q) => {
                    if q.children.is_empty() {
                        self.v += q.height + q.depth;
                    } else {
                        self.v += q.height;
                        self.h = left + q.shift;
                        let save = self.v;
                        self.list(q, width);
                        self.v = save + q.depth;
                        self.h = left;
                    }
                }
                Kind::Box {
                    width: w,
                    height,
                    depth,
                    rule,
                } => {
                    let w = if w.is_infinite() { width } else { *w };
                    let height = height + depth;
                    if height > 0.0 && *depth > 0.0 {
                        self.v += height;
                        self.rect(*rule, w, height);
                    }
                }
                Kind::Glue(g) => self.v += glue.next(g),
                Kind::Char(_) => {}
            }
        }
    }
}

/// `AutoHeightChar`.
fn auto_height(c: &str, height: f64, depth: f64, state: &State, factor: Option<f64>) -> Res<Node> {
    let (c, names) = alternatives(c)?;
    let mut state = state.clone();
    let x_height = state.x_height();
    let target = height + depth;
    let mut found = None;
    for name in &names {
        state.set_font(name);
        let ch = CharNode::new(&c, &state, false)?;
        let enough = ch.height + ch.depth >= target - 0.2 * x_height;
        found = Some(ch);
        if enough {
            break;
        }
    }
    let mut ch = found.expect("a font");
    let mut shift = 0.0;
    if state.font != "0" || names.len() == 1 {
        state.size *= factor.unwrap_or(target / (ch.height + ch.depth));
        ch = CharNode::new(&c, &state, false)?;
        shift = depth - ch.depth;
    }
    let mut out = hlist(vec![node(Kind::Char(ch))]);
    out.list().shift = shift;
    Ok(out)
}

/// `AutoWidthChar`, of an accent.
fn auto_width(c: &str, width: f64, state: &State) -> Res<Node> {
    let (c, names) = alternatives(c)?;
    let mut state = state.clone();
    let mut found = 0.0;
    for name in &names {
        state.set_font(name);
        found = CharNode::new(&c, &state, true)?.width;
        if found >= width {
            break;
        }
    }
    state.size *= width / found;
    let ch = CharNode::new(&c, &state, true)?;
    let w = ch.width;
    let mut out = hlist(vec![node(Kind::Char(ch))]);
    out.list().width = w;
    Ok(out)
}

/// `get_sized_alternatives_for_symbol`: the character and the fonts.
fn alternatives(sym: &str) -> Res<(String, Vec<&'static str>)> {
    let fixed = match sym {
        r"\{" => "{",
        r"\}" => "}",
        r"\[" => "[",
        r"\]" => "]",
        "<" => "\u{27e8}",
        ">" => "\u{27e9}",
        s => s,
    };
    let Some(c) = unicode_index(fixed) else {
        return fail(&format!("Unknown symbol: {sym}"));
    };
    let mut fonts = vec!["0"];
    fonts.extend(
        ["1", "2", "3", "4", "5"]
            .into_iter()
            .filter(|f| font::font(f).has(c)),
    );
    if sym == r"\__sqrt__" {
        fonts.pop();
    }
    let c = char::from_u32(c).expect("a character");
    Ok((c.to_string(), fonts))
}

const SPACES: [(&str, f64); 12] = [
    (r"\thinspace", 0.16667),
    (r"\enspace", 0.5),
    (r"\qquad", 2.0),
    (r"\quad", 1.0),
    (r"\,", 0.16667),
    (r"\/", 0.16667),
    (r"\>", 0.22222),
    (r"\:", 0.22222),
    (r"\;", 0.27778),
    (r"\ ", 0.33333),
    ("~", 0.33333),
    (r"\!", -0.16667),
];

const FONT_NAMES: [&str; 14] = [
    "regular", "default", "normal", "frak", "bfit", "scr", "cal", "rm", "it", "tt", "sf", "bf",
    "bb", "",
];

const OVER_UNDER: [&str; 12] = [
    r"\sum",
    r"\prod",
    r"\coprod",
    r"\bigcap",
    r"\bigcup",
    r"\bigsqcup",
    r"\bigvee",
    r"\bigwedge",
    r"\bigodot",
    r"\bigotimes",
    r"\bigoplus",
    r"\biguplus",
];

const DROP_SUB: [&str; 7] = [
    r"\int", r"\oint", r"\iint", r"\oiint", r"\iiint", r"\oiiint", r"\iiiint",
];

fn accent_symbol(name: &str) -> Option<&'static str> {
    Some(match name {
        "hat" | "^" => r"\circumflexaccent",
        "breve" => r"\combiningbreve",
        "bar" => r"\combiningoverline",
        "grave" | "`" => r"\combininggraveaccent",
        "acute" | "'" => r"\combiningacuteaccent",
        "tilde" | "~" => r"\combiningtilde",
        "dot" | "." => r"\combiningdotabove",
        "ddot" | "\"" => r"\combiningdiaeresis",
        "dddot" => r"\combiningthreedotsabove",
        "ddddot" => r"\combiningfourdotsabove",
        "vec" => r"\combiningrightarrowabove",
        "overrightarrow" => r"\rightarrow",
        "overleftarrow" => r"\leftarrow",
        "mathring" => r"\circ",
        "widehat" => r"\widehat",
        "widetilde" => r"\widetilde",
        "widebar" => r"\widebar",
        _ => return None,
    })
}

struct Parser<'a> {
    s: &'a str,
    at: usize,
    states: Vec<State>,
    /// `_needs_space_after_subsuper`.
    space_after: bool,
    /// How many formulas stand around this one.
    depth: usize,
}

/// More formulas in one another than this are not read. In Python the
/// recursion ends before: with 30 roots.
const DEEPEST: usize = 100;

/// What stands between `\left` and `\right`.
enum Middle {
    Node(Node),
    Delimiter(String),
}

impl<'a> Parser<'a> {
    fn state(&self) -> &State {
        self.states.last().expect("a state")
    }

    fn push(&mut self) {
        let s = self.state().clone();
        self.states.push(s);
    }

    fn space(&self, share: f64) -> Node {
        // get_quad("normal"): the advance of an m
        let (f, c, _) = glyph("normal", "normal", "m").expect("a letter");
        kern(
            f.metrics(c, pixels(self.state().size, self.state().dpi))
                .advance
                * share,
        )
    }

    fn rest(&self) -> &'a str {
        &self.s[self.at..]
    }

    fn skip_white(&mut self) {
        let rest = self.rest();
        self.at += rest.len() - rest.trim_start_matches([' ', '\t', '\n', '\r']).len();
    }

    fn eat(&mut self, what: &str) -> bool {
        self.skip_white();
        let there = self.rest().starts_with(what);
        if there {
            self.at += what.len();
        }
        there
    }

    fn need(&mut self, what: &str) -> Res<()> {
        if self.eat(what) {
            Ok(())
        } else {
            fail(&format!("Expected {what}"))
        }
    }

    /// The name of the command here: letters, or one other character.
    fn command(&self) -> Option<&'a str> {
        let rest = self.rest().strip_prefix('\\')?;
        let n = rest.bytes().take_while(u8::is_ascii_alphabetic).count();
        if n > 0 {
            return Some(&rest[..n]);
        }
        rest.chars().next().map(|c| &rest[..c.len_utf8()])
    }

    /// `token*`, to where none begins.
    fn tokens(&mut self) -> Res<Vec<Node>> {
        let mut out = vec![];
        loop {
            self.skip_white();
            if self.rest().is_empty() || self.rest().starts_with('}') {
                return Ok(out);
            }
            if matches!(self.command(), Some("right" | "middle")) {
                return Ok(out);
            }
            match self.token()? {
                Some(Some(n)) => out.push(n),
                Some(None) => {}
                None => return Ok(out),
            }
        }
    }

    /// A token, which may draw nothing; or nothing begins here.
    #[expect(clippy::option_option, reason = "a token without a node, no token")]
    fn token(&mut self) -> Res<Option<Option<Node>>> {
        self.skip_white();
        for (name, share) in SPACES {
            if self.rest().starts_with(name) {
                self.at += name.len();
                return Ok(Some(Some(self.space(share))));
            }
        }
        if let Some(name) = self.command() {
            if name == "hspace" {
                self.at += name.len() + 1;
                self.need("{")?;
                let x = self.float()?;
                self.need("}")?;
                return Ok(Some(Some(self.space(x))));
            }
            if FONT_NAMES.contains(&name) {
                self.at += name.len() + 1;
                self.states.last_mut().expect("a state").set_font(name);
                return Ok(Some(None));
            }
        }
        if let Some(n) = self.subsuper()? {
            return Ok(Some(Some(n)));
        }
        match self.command() {
            Some(name) => fail(&format!("Unknown symbol: \\{name}")),
            None => Ok(None),
        }
    }

    fn float(&mut self) -> Res<f64> {
        self.skip_white();
        let rest = self.rest();
        let n = rest
            .bytes()
            .take_while(|b| b"+-.0123456789".contains(b))
            .count();
        self.at += n;
        rest[..n].parse().or_else(|_| fail("Expected a number"))
    }

    /// `{ token* }`, a list.
    fn group(&mut self, required: bool) -> Res<Node> {
        self.need("{")?;
        let items = self.tokens()?;
        if required && items.is_empty() {
            return fail("Expected a token");
        }
        self.need("}")?;
        Ok(hlist(items))
    }

    fn delimiter(&mut self) -> Option<&'a str> {
        self.skip_white();
        let name = match self.command() {
            Some(name) => &self.rest()[..=name.len()],
            None => {
                let rest = self.rest();
                &rest[..rest.chars().next()?.len_utf8()]
            }
        };
        has(DELIMITERS, name).then(|| {
            self.at += name.len();
            name
        })
    }

    fn symbol(&self, c: &str, loc: usize) -> Res<Node> {
        let c = if c == "-" { "\u{2212}" } else { c };
        let ch = node(Kind::Char(CharNode::new(c, self.state(), false)?));
        let before = &self.s[..loc];
        let previous = before.chars().rev().find(|c| *c != ' ');
        if has(BINARY, c) || has(RELATIONS, c) || has(ARROWS, c) {
            let opens = |c: char| matches!(c, '{' | '(' | '[' | '<' | '=' | '>' | ':');
            let first = before.trim().is_empty() || previous.is_some_and(opens);
            if self.space_after || (has(BINARY, c) && first) {
                return Ok(ch);
            }
            return Ok(hlist(vec![self.space(0.2), ch, self.space(0.2)]));
        }
        if matches!(c, "," | ";" | "." | "!" | r"\ldotp" | r"\cdotp") {
            let after = self.s[loc..].chars().skip(1).find(|c| *c != ' ');
            let digit = |c: Option<char>| c.is_some_and(char::is_numeric);
            if (c == "," && previous == Some('{') && after == Some('}'))
                || (c == "." && digit(previous) && digit(after))
            {
                return Ok(ch);
            }
            return Ok(hlist(vec![ch, self.space(0.2)]));
        }
        Ok(ch)
    }

    /// `operatorname(s, loc, toks)`; `tokens` is the length of the name.
    fn operator(&mut self, items: Vec<Node>, next_at: usize) -> Node {
        let next = self.s.chars().skip(next_at).find(|c| *c != ' ');
        let mut buffer = [0; 4];
        let next: &str = next.map_or("", |c| c.encode_utf8(&mut buffer));
        let mut items = items;
        if !(has(DELIMITERS, next) || matches!(next, "^" | "_")) {
            items.push(self.space(0.16667));
        }
        self.states.pop();
        self.space_after = matches!(next, "^" | "_");
        hlist(items)
    }

    /// Something that can have a subscript.
    fn placeable(&mut self) -> Res<Option<Node>> {
        rsympy_num::limit::tick();
        if self.depth == DEEPEST {
            return fail("maximum recursion depth exceeded");
        }
        self.depth += 1;
        let got = self.any_placeable();
        self.depth -= 1;
        got
    }

    fn any_placeable(&mut self) -> Res<Option<Node>> {
        self.skip_white();
        let loc = self.at;
        let Some(first) = self.rest().chars().next() else {
            return Ok(None);
        };
        if first == '{' {
            return self.braces("").map(Some);
        }
        let Some(name) = self.command() else {
            let plain = first.is_ascii_alphanumeric()
                || "+-*/<>=:,.;!?&'@()[]|".contains(first)
                || first >= '\u{80}';
            if !plain || first == '\'' {
                // (apostrophes are the business of `subsuper`)
                return Ok(None);
            }
            self.at += first.len_utf8();
            return self.symbol(&self.s[loc..self.at], loc).map(Some);
        };
        let end = loc + 1 + name.len();
        self.at = end;
        if let Some(font) = name.strip_prefix("math")
            && FONT_NAMES.contains(&font)
        {
            return self.braces(font).map(Some);
        }
        let out = match name {
            "phantom" => {
                let mut n = self.group(false)?;
                n.list().phantom = true;
                n
            }
            "llap" => {
                let n = self.group(false)?;
                hlist(vec![kern(-n.width()), n])
            }
            "rlap" => {
                let n = self.group(false)?;
                let w = n.width();
                hlist(vec![n, kern(-w)])
            }
            "frac" | "dfrac" => {
                let (num, den) = (self.group(true)?, self.group(true)?);
                let rule = self.state().thickness();
                self.fraction("", "", rule, u32::from(name == "frac"), num, den)?
            }
            "binom" => {
                let (num, den) = (self.group(true)?, self.group(true)?);
                self.fraction("(", ")", 0.0, 1, num, den)?
            }
            "genfrac" => {
                let mut ends = [""; 2];
                for e in &mut ends {
                    self.need("{")?;
                    *e = self.delimiter().unwrap_or("");
                    self.need("}")?;
                }
                self.need("{")?;
                let rule = self.float()?;
                self.need("}")?;
                self.need("{")?;
                let style = ["0", "1", "2", "3"].iter().position(|x| self.eat(x));
                self.need("}")?;
                let (num, den) = (self.group(true)?, self.group(true)?);
                let style = style.unwrap_or(1) as u32;
                self.fraction(ends[0], ends[1], rule, style, num, den)?
            }
            "overset" | "underset" => {
                let (a, b) = (self.group(false)?, self.group(false)?);
                self.over(name == "underset", a, b)
            }
            "sqrt" => self.root()?,
            "overline" | "underline" => {
                let body = self.group(true)?;
                self.lined(name == "underline", body)
            }
            "text" => {
                self.push();
                self.states.last_mut().expect("a state").set_font("rm");
                let text = self.braced_text()?;
                let chars: Res<Vec<Node>> = (text.chars())
                    .map(|c| {
                        let c = CharNode::new(&c.to_string(), self.state(), false)?;
                        Ok(node(Kind::Char(c)))
                    })
                    .collect();
                self.states.pop();
                hlist(chars?)
            }
            "operatorname" => {
                self.need("{")?;
                let mut items = self.tokens()?;
                self.need("}")?;
                self.push();
                self.states.last_mut().expect("a state").set_font("rm");
                for n in &mut items {
                    if let Kind::Char(c) = &mut n.kind {
                        c.font = "rm".into();
                        c.update()?;
                    }
                }
                let loc = self.s[..loc].chars().count();
                let next = loc + items.len() + 1 + "operatorname{}".len();
                self.operator(items, next)
            }
            "boldsymbol" => {
                self.need("{")?;
                let mut items = self.tokens()?;
                self.need("}")?;
                embolden(&mut items)?;
                hlist(items)
            }
            "substack" => {
                self.need("{")?;
                let mut rows = vec![];
                loop {
                    let row = self.tokens_of_row()?;
                    if !row.is_empty() {
                        rows.push(hlist(row));
                    }
                    if !self.eat(r"\\") {
                        break;
                    }
                }
                self.need("}")?;
                let width = rows.iter().map(Node::width).fold(0f64, f64::max);
                let gap = self.state().thickness() * 2.0;
                let mut stack = vec![];
                for row in rows {
                    if !stack.is_empty() {
                        stack.push(vbox(0.0, gap));
                    }
                    stack.push(centred(vec![row], width));
                }
                hlist(vec![vlist(stack)])
            }
            "left" => self.delimited()?,
            "right" | "middle" => {
                self.at = loc;
                return Ok(None);
            }
            _ if accent_symbol(name).is_some() => self.accent(name)?,
            _ if has(FUNCTIONS, name) => {
                self.push();
                self.states.last_mut().expect("a state").set_font("rm");
                let items: Res<Vec<Node>> = (name.chars())
                    .map(|c| {
                        let c = CharNode::new(&c.to_string(), self.state(), false)?;
                        Ok(node(Kind::Char(c)))
                    })
                    .collect();
                let loc = self.s[..loc].chars().count();
                let mut n = self.operator(items?, loc + name.len() + 1);
                n.list().function = Some(name.to_string());
                n
            }
            "%" | "$" | "{" | "}" | "[" | "]" | "_" | "|" => self.symbol(&self.s[loc..end], loc)?,
            _ if TEX.binary_search_by_key(&name, |(k, _)| k).is_ok() => {
                self.symbol(&self.s[loc..end], loc)?
            }
            _ => {
                self.at = loc;
                return Ok(None);
            }
        };
        Ok(Some(out))
    }

    fn tokens_of_row(&mut self) -> Res<Vec<Node>> {
        let mut out = vec![];
        loop {
            self.skip_white();
            if self.rest().is_empty()
                || self.rest().starts_with('}')
                || self.rest().starts_with(r"\\")
            {
                return Ok(out);
            }
            match self.token()? {
                Some(n) => out.extend(n),
                None => return Ok(out),
            }
        }
    }

    fn braces(&mut self, font: &str) -> Res<Node> {
        self.need("{")?;
        self.push();
        if !font.is_empty() {
            self.states.last_mut().expect("a state").set_font(font);
        }
        let items = self.tokens()?;
        self.need("}")?;
        self.states.pop();
        Ok(hlist(items))
    }

    fn braced_text(&mut self) -> Res<String> {
        self.need("{")?;
        let mut out = String::new();
        let mut depth = 1;
        while let Some(c) = self.rest().chars().next() {
            self.at += c.len_utf8();
            match c {
                '\\' if !self.rest().is_empty() => {
                    let e = self.rest().chars().next().expect("a character");
                    self.at += e.len_utf8();
                    out.push(match e {
                        't' => '\t',
                        'n' => '\n',
                        'f' => '\u{c}',
                        'r' => '\r',
                        e => e,
                    });
                }
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(out);
                    }
                }
                c => out.push(c),
            }
        }
        fail("Expected '}'")
    }

    fn accent(&mut self, name: &str) -> Res<Node> {
        let state = self.state().clone();
        let Some(sym) = self.placeable()? else {
            return fail("Expected a symbol");
        };
        let c = accent_symbol(name).expect("an accent");
        let width = sym.width();
        let row = if name.starts_with("wide") {
            vec![auto_width(c, width, &state)?]
        } else {
            let mut a = node(Kind::Char(CharNode::new(c, &state, true)?));
            if name == "mathring" {
                a.shrink();
                a.shrink();
            }
            vec![hbox(width / 4.0), a]
        };
        Ok(vlist(vec![
            centred(row, width),
            vbox(0.0, state.thickness() * 2.0),
            hlist(vec![sym]),
        ]))
    }

    fn fraction(
        &mut self,
        left: &str,
        right: &str,
        rule: f64,
        style: u32,
        mut num: Node,
        mut den: Node,
    ) -> Res<Node> {
        let state = self.state().clone();
        let thickness = state.thickness();
        let axis = AXIS_HEIGHT * state.size * state.dpi / 72.0;
        let mut x_height = state.x_height();
        for _ in 0..style {
            x_height *= SHRINK;
            num.shrink();
            den.shrink();
        }
        let width = num.width().max(den.width());
        let (num, den) = (centred(vec![num], width), centred(vec![den], width));
        let display = style == 0;
        let row = if rule != 0.0 {
            let (up, down, least) = if display {
                (NUM1 * x_height, DENOM1 * x_height, 3.0 * rule)
            } else {
                (NUM2 * x_height, DENOM2 * x_height, rule)
            };
            let delta = rule / 2.0;
            let over = ((up - num.depth()) - (axis + delta)).max(least);
            let under = ((axis - delta) - (den.height() - down)).max(least);
            let shift = den.height() + under + delta - axis;
            let mut v = vlist(vec![
                num,
                vbox(0.0, over),
                hrule(rule),
                vbox(0.0, under),
                den,
            ]);
            v.list().shift = shift;
            v
        } else {
            let (up, down, least) = if display {
                (NUM1 * x_height, DENOM1 * x_height, 7.0 * thickness)
            } else {
                (NUM3 * x_height, DENOM2 * x_height, 3.0 * thickness)
            };
            let clear = (up - num.depth()) - (den.height() - down);
            let mut v = vlist(vec![num, vbox(0.0, clear.max(least)), den]);
            v.list().shift = down;
            if clear < least {
                v.list().shift += (least - clear) / 2.0;
            }
            v
        };
        let out = hlist(vec![hbox(thickness), row, hbox(thickness)]);
        if left.is_empty() && right.is_empty() {
            return Ok(out);
        }
        let or_none = |x: &str| {
            if x.is_empty() {
                ".".into()
            } else {
                x.to_string()
            }
        };
        self.enclose(&or_none(left), vec![Middle::Node(out)], &or_none(right))
    }

    /// `overset` and `underset`.
    fn over(&mut self, under: bool, mut note: Node, body: Node) -> Node {
        let gap = self.state().thickness() * 3.0;
        note.shrink();
        let width = note.width().max(body.width());
        let (note, body) = (centred(vec![note], width), centred(vec![body], width));
        if under {
            let shift = body.depth() + note.height() + gap;
            let mut v = vlist(vec![body, vbox(0.0, gap), note]);
            v.list().shift = shift;
            v
        } else {
            vlist(vec![note, vbox(0.0, gap), body])
        }
    }

    /// `(height + size / (100 * 12))`, what a line above needs.
    fn line_room(&self) -> f64 {
        self.state().size * self.state().dpi / (100.0 * 12.0)
    }

    fn root(&mut self) -> Res<Node> {
        let mut root = vec![];
        if self.eat("[") {
            while !self.eat("]") {
                match self.token()? {
                    Some(n) => root.extend(n),
                    None => return fail(r"Expected \sqrt{value}"),
                }
            }
        }
        let body = self.group(true)?;
        let state = self.state().clone();
        let thickness = state.thickness();
        let height = body.height() - body.shift() + 5.0 * thickness;
        let depth = body.depth() + body.shift();
        let check = auto_height(r"\__sqrt__", height, depth, &state, None)?;
        let height = check.height() - check.shift();
        let depth = check.depth() + check.shift();
        let padded = hlist(vec![hbox(2.0 * thickness), body, hbox(2.0 * thickness)]);
        let mut right = vlist(vec![hrule(thickness), fill(), padded]);
        right.list().vpack(Some(height + self.line_room()), depth);
        let half = 0.5 * check.width();
        let root = if root.is_empty() {
            hbox(half)
        } else {
            let mut r = hlist(root);
            r.shrink();
            r.shrink();
            r
        };
        let mut root = vlist(vec![hlist(vec![root])]);
        root.list().shift = -height * 0.6;
        Ok(hlist(vec![root, kern(-half), check, right]))
    }

    fn lined(&mut self, under: bool, body: Node) -> Node {
        let thickness = self.state().thickness();
        if under {
            let height = body.height();
            let mut v = vlist(vec![
                hlist(vec![body]),
                kern(3.0 * thickness),
                hrule(thickness),
            ]);
            let delta = v.height() + v.depth() + thickness;
            v.list().height = height;
            v.list().depth = delta - height;
            return hlist(vec![v]);
        }
        let height = body.height() - body.shift() + 3.0 * thickness;
        let depth = body.depth() + body.shift();
        let mut right = vlist(vec![hrule(thickness), fill(), hlist(vec![body])]);
        right.list().vpack(Some(height + self.line_room()), depth);
        hlist(vec![right])
    }

    /// `\left( ... \right)`.
    fn delimited(&mut self) -> Res<Node> {
        let Some(left) = self.delimiter() else {
            return fail("Expected a delimiter");
        };
        let mut middle = vec![];
        loop {
            middle.extend(self.tokens()?.into_iter().map(Middle::Node));
            if !self.eat(r"\middle") {
                break;
            }
            match self.delimiter() {
                Some(d) => middle.push(Middle::Delimiter(d.to_string())),
                None => return fail("Expected a delimiter"),
            }
        }
        self.need(r"\right")?;
        match self.delimiter() {
            Some(right) => self.enclose(left, middle, right),
            None => fail("Expected a delimiter"),
        }
    }

    /// `_auto_sized_delimiter`.
    fn enclose(&mut self, left: &str, middle: Vec<Middle>, right: &str) -> Res<Node> {
        let state = self.state();
        let nodes = || {
            middle.iter().filter_map(|m| match m {
                Middle::Node(n) => Some(n),
                Middle::Delimiter(_) => None,
            })
        };
        let (mut height, mut depth, mut factor) = (0.0, 0.0, Some(1.0));
        if !middle.is_empty() {
            height = nodes().map(Node::height).fold(f64::NEG_INFINITY, f64::max);
            depth = nodes().map(Node::depth).fold(f64::NEG_INFINITY, f64::max);
            factor = None;
        }
        let mut parts = vec![];
        if left != "." {
            parts.push(auto_height(left, height, depth, state, factor)?);
        }
        for m in middle {
            match m {
                Middle::Node(n) => parts.push(n),
                Middle::Delimiter(d) if d != "." => {
                    parts.push(auto_height(&d, height, depth, state, factor)?);
                }
                Middle::Delimiter(_) => {}
            }
        }
        if right != "." {
            parts.push(auto_height(right, height, depth, state, factor)?);
        }
        Ok(hlist(parts))
    }

    fn apostrophes(&mut self) -> usize {
        self.skip_white();
        let rest = self.rest();
        let n = rest.len() - rest.trim_start_matches('\'').len();
        self.at += n;
        n
    }

    fn subsuper(&mut self) -> Res<Option<Node>> {
        let start = self.at;
        let nucleus = self.placeable()?;
        let (mut sub, mut sup) = (None, None);
        loop {
            self.skip_white();
            let op = self.rest().chars().next();
            let (Some('_' | '^'), op) = (op, op) else {
                break;
            };
            self.at += 1;
            let Some(arg) = self.placeable()? else {
                return fail("Expected a symbol");
            };
            let place = if op == Some('_') { &mut sub } else { &mut sup };
            if place.is_some() {
                let which = if op == Some('_') { "sub" } else { "super" };
                return fail(&format!("Double {which}script"));
            }
            *place = Some(arg);
        }
        let primes = self.apostrophes();
        if sub.is_none() && sup.is_none() && primes == 0 {
            if nucleus.is_none() {
                self.at = start;
            }
            return Ok(nucleus);
        }
        let nucleus = nucleus.unwrap_or_else(|| hbox(0.0));
        self.scripts(nucleus, sub, sup, primes).map(Some)
    }

    fn scripts(
        &mut self,
        mut nucleus: Node,
        mut sub: Option<Node>,
        mut sup: Option<Node>,
        primes: usize,
    ) -> Res<Node> {
        let state = self.state().clone();
        let rule = state.thickness();
        let x_height = state.x_height();
        if primes > 0 {
            let mut all = match sup {
                Some(n) if matches!(&n.kind, Kind::List(l) if !l.vertical) => n,
                Some(n) => hlist(vec![n]),
                None => hlist(vec![]),
            };
            for _ in 0..primes {
                let c = CharNode::new(r"\prime", &state, false)?;
                all.list().children.push(node(Kind::Char(c)));
            }
            all.list().kern();
            all.list().hpack(None);
            sup = Some(all);
        }
        let over_under = match &nucleus.kind {
            Kind::Char(c) => OVER_UNDER.contains(&c.c.as_str()),
            Kind::List(l) => (l.function.as_deref())
                .is_some_and(|f| matches!(f, "lim" | "liminf" | "limsup" | "sup" | "max" | "min")),
            _ => false,
        };
        let ending = |p: &mut Parser| {
            let there = std::mem::take(&mut p.space_after);
            there.then(|| p.space(0.16667))
        };
        if over_under {
            let mut width = nucleus.width();
            for n in [&mut sup, &mut sub].into_iter().flatten() {
                n.shrink();
                width = width.max(n.width());
            }
            let gap = rule * 3.0;
            let mut rows = vec![];
            if let Some(n) = sup {
                rows.extend([centred(vec![n], width), vbox(0.0, gap)]);
            }
            let depth = nucleus.depth();
            rows.push(centred(vec![nucleus], width));
            let mut shift = 0.0;
            if let Some(n) = sub {
                let n = centred(vec![n], width);
                shift = n.height() + gap + depth;
                rows.extend([vbox(0.0, gap), n]);
            }
            let mut v = vlist(rows);
            v.list().shift = shift;
            let mut row = vec![v];
            row.extend(ending(self));
            return Ok(hlist(row));
        }

        // the last character, for the slant and the size
        let (mut slanted, mut dropped) = (false, false);
        let (mut lc_height, mut lc_depth) = (nucleus.height(), nucleus.depth());
        let mut look = |n: &mut Node| {
            lc_height = n.height();
            lc_depth = n.depth();
            if let Kind::Char(c) = &mut n.kind {
                c.width = c.metrics.advance;
                slanted = c.slanted;
                dropped = DROP_SUB.contains(&c.c.as_str());
            }
        };
        let nucleus = if matches!(&nucleus.kind, Kind::List(l) if !l.vertical) {
            let mut children = std::mem::take(&mut nucleus.list().children);
            if let [.., a, b] = &children[..]
                && matches!((&a.kind, &b.kind), (Kind::Char(_), Kind::Kern(_)))
            {
                children.pop();
            }
            if let Some(last) = children.last_mut() {
                look(last);
            }
            hlist_as_is(children)
        } else {
            look(&mut nucleus);
            hlist(vec![nucleus])
        };
        let baseline = if dropped { lc_depth } else { 0.0 };
        let mut superkern = DELTA * x_height;
        let mut subkern = DELTA * x_height;
        if slanted {
            superkern += DELTA * x_height;
            superkern += DELTA_SLANTED * (lc_height - x_height * 2.0 / 3.0);
            if dropped {
                subkern = (3.0 * DELTA - DELTA_INTEGRAL) * lc_height;
                superkern = (3.0 * DELTA + DELTA_INTEGRAL) * lc_height;
            } else {
                subkern = 0.0;
            }
        }
        let (mut up, mut down) = (0.0, 0.0);
        if !nucleus.is_char_node() {
            let small = X_HEIGHT * (state.size * SHRINK) * state.dpi / 72.0;
            up = nucleus.height() - SUPDROP * small;
            down = nucleus.depth() + SUBDROP * small;
        }
        let script = |k: f64, n: Node| {
            let mut x = hlist(vec![kern(k), n]);
            x.shrink();
            x
        };
        let mut x;
        if let Some(sup) = sup {
            x = script(superkern, sup);
            if dropped {
                up = lc_height - SUBDROP * x_height;
            } else {
                up = up.max(SUP1 * x_height).max(x.depth() + x_height / 4.0);
            }
            if let Some(sub) = sub {
                let y = script(subkern, sub);
                if dropped {
                    down = baseline + SUBDROP * x_height;
                } else {
                    down = down.max(SUB2 * x_height);
                }
                let clear = 4.0 * rule - ((up - x.depth()) - (y.height() - down));
                if clear > 0.0 {
                    down += clear;
                    let clear = x_height * 4.0 / 5.0 - up + x.depth();
                    if clear > 0.0 {
                        up += clear;
                        down -= clear;
                    }
                }
                let gap = (up - x.depth()) - (y.height() - down);
                x = vlist(vec![x, kern(gap), y]);
                x.list().shift = down;
            } else {
                x.list().shift = -up;
            }
        } else {
            x = script(subkern, sub.expect("a subscript"));
            if dropped {
                down = baseline + SUBDROP * x_height;
            } else {
                down = down
                    .max(SUB1 * x_height)
                    .max(x.height() - x_height * 4.0 / 5.0);
            }
            x.list().shift = down;
        }
        if !dropped {
            x.list().width += SCRIPT_SPACE * x_height;
        }
        let mut row = vec![nucleus, x];
        row.extend(ending(self));
        Ok(hlist(row))
    }
}

/// `boldsymbol`.
fn embolden(items: &mut [Node]) -> Res<()> {
    for n in items {
        match &mut n.kind {
            Kind::List(l) if !l.vertical => {
                if let Some(Node {
                    kind: Kind::Char(c),
                    ..
                }) = l.children.get_mut(1)
                {
                    c.font = "bf".into();
                    c.update()?;
                }
            }
            Kind::Char(c) => {
                c.font = "bf".into();
                let letter = c.c.len() == 1 && c.c.as_bytes()[0].is_ascii_alphabetic();
                let greek = c.c.strip_prefix('\\').is_some_and(|n| {
                    unicode_index(&c.c).is_some_and(|i| (0x3B1..=0x3C9).contains(&i))
                        && !n.starts_with("var")
                });
                if letter || greek {
                    c.font = "bfit".into();
                }
                c.update()?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// The pieces of a text at its dollar signs: plain, formula, plain, ...
fn split(s: &str) -> Res<Vec<String>> {
    let mut out = vec![String::new()];
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        let last = out.last_mut().expect("a piece");
        match c {
            '\\' => {
                last.push(c);
                if let Some(c) = chars.next() {
                    last.push(c);
                }
            }
            '$' => out.push(String::new()),
            c => last.push(c),
        }
    }
    let empty = out.iter().skip(1).step_by(2).any(|m| m.trim().is_empty());
    if out.len() % 2 == 0 || empty {
        return fail("Expected end of text");
    }
    Ok(out)
}

/// `MathTextParser("path").parse(s, dpi, size)`, the size in points.
pub fn parse(s: &str, size: f64, dpi: f64) -> Res<Formula> {
    let base = State {
        font: "default".into(),
        class: "rm".into(),
        size,
        dpi,
    };
    let mut row = vec![];
    for (i, piece) in split(s)?.into_iter().enumerate() {
        if i % 2 == 0 {
            let text = piece.replace(r"\$", "$");
            let chars: Res<Vec<Node>> = (text.chars())
                .map(|c| {
                    rsympy_num::limit::tick();
                    Ok(node(Kind::Char(CharNode::new(
                        &c.to_string(),
                        &base,
                        false,
                    )?)))
                })
                .collect();
            row.push(hlist(chars?));
        } else {
            let mut state = base.clone();
            state.set_font("normal");
            let mut p = Parser {
                s: &piece,
                at: 0,
                states: vec![state],
                space_after: false,
                depth: 0,
            };
            let items = p.tokens()?;
            p.skip_white();
            if !p.rest().is_empty() {
                return fail("Expected end of text");
            }
            row.push(hlist(items));
        }
    }
    let mut all = hlist(row);
    let all = all.list();
    let mut ship = Ship {
        off_v: all.height,
        ..Ship::default()
    };
    ship.hlist(all);
    let mut out = ship.out;
    let (h, d) = (all.height.ceil(), all.depth.ceil());
    out.width = all.width.ceil();
    out.height = h + d;
    out.descent = d;
    for g in &mut out.glyphs {
        g.4 = h - g.4;
    }
    for r in &mut out.rects {
        r[1] = h - (r[1] + r[3]);
    }
    Ok(out)
}

impl Formula {
    /// The outlines of all glyphs and lines.
    pub fn outline(&self) -> Path {
        let mut path = Path::default();
        for (name, size, c, x, y) in &self.glyphs {
            let glyph = font::font(name).outline(*c, *size);
            path.extend(&glyph.transformed(Affine::translate(*x, *y)));
        }
        for [x, y, w, h] in &self.rects {
            path.extend(&Path::closed(vec![
                [*x, *y],
                [x + w, *y],
                [x + w, y + h],
                [*x, y + h],
            ]));
        }
        path
    }

    /// `(font, size, character, x, y)` of each glyph.
    pub fn glyphs(&self) -> &[(&'static str, f64, u32, f64, f64)] {
        &self.glyphs
    }
}
