//! `sympy.printing.dot` (`dotprint` and its helpers) and
//! `sympy.printing.tree`.

use super::{Obj, str_of};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;

/// `labelfunc`: what the label of a leaf is.
#[derive(Clone, Copy, PartialEq)]
pub enum LabelFunc {
    Str,
    Srepr,
}

/// `purestr(x, with_args=True)`: a string that follows
/// `obj = type(obj)(*obj.args)` exactly, and those of the arguments.
pub fn purestr(x: &Expr) -> (String, Vec<String>) {
    if x.args().is_empty() {
        return (super::repr::srepr(x), vec![]);
    }
    let args: Vec<String> = x.args().iter().map(|a| purestr(a).0).collect();
    (format!("{}({})", x.class_name(), args.join(", ")), args)
}

/// What `styleof(expr, styles)` gives.
pub type Styles<'a> = &'a dyn Fn(&Expr) -> Vec<(String, String)>;

/// `styleof(expr)` with the default styles.
pub fn styleof(e: &Expr) -> Vec<(String, String)> {
    // (Basic, {'color': 'blue', 'shape': 'ellipse'}),
    // (Expr,  {'color': 'black'})
    let color = if e.is_a(Tag::Expr) { "black" } else { "blue" };
    vec![
        ("color".into(), color.into()),
        ("shape".into(), "ellipse".into()),
    ]
}

/// `attrprint(d, delimiter)`: prints a dictionary of attributes.
pub fn attrprint(mut d: Vec<(String, String)>, delimiter: &str) -> String {
    d.sort();
    let items: Vec<String> = d.iter().map(|(k, v)| format!("\"{k}\"=\"{v}\"")).collect();
    items.join(delimiter)
}

/// `str(pos)`.
fn position(pos: &[i64]) -> String {
    match pos {
        [i] => format!("({i},)"),
        v => {
            let v: Vec<String> = v.iter().map(i64::to_string).collect();
            format!("({})", v.join(", "))
        }
    }
}

/// `dotnode(expr, styles, labelfunc, pos, repeat)`: string defining a node.
pub fn dotnode(
    e: &Expr,
    styles: Styles,
    labelfunc: LabelFunc,
    pos: &[i64],
    repeat: bool,
) -> String {
    let mut style = styles(e);
    let label = if !e.is_Atom() {
        e.class_name().to_string()
    } else if labelfunc == LabelFunc::Srepr {
        super::repr::srepr(e)
    } else {
        str_of(e)
    };
    style.retain(|(k, _)| k != "label");
    style.push(("label".into(), label));
    let mut name = purestr(e).0;
    if repeat {
        name += &format!("_{}", position(pos));
    }
    format!("\"{name}\" [{}];", attrprint(style, ", "))
}

/// `atom`: whether an expression is a leaf.
pub type Atom<'a> = &'a dyn Fn(&Expr) -> bool;

/// `dotedges(expr, atom, pos, repeat)`: strings for all expr->expr.arg pairs.
pub fn dotedges(e: &Expr, atom: Atom, pos: &[i64], repeat: bool) -> Vec<String> {
    if atom(e) {
        return vec![];
    }
    let (mut name, args) = purestr(e);
    if repeat {
        name += &format!("_{}", position(pos));
    }
    let edge = |(i, a): (usize, &String)| {
        let mut a = a.clone();
        if repeat {
            a += &format!("_{}", position(&[pos, &[i as i64]].concat()));
        }
        format!("\"{name}\" -> \"{a}\";")
    };
    args.iter().enumerate().map(edge).collect()
}

/// `dotprint(expr, styles, atom, maxdepth, repeat, labelfunc, **kwargs)`: DOT
/// description of a SymPy expression tree.
pub fn dotprint(
    e: &Expr,
    (styles, atom): (Styles, Atom),
    maxdepth: Option<i64>,
    repeat: bool,
    labelfunc: LabelFunc,
    kwargs: Vec<(String, Obj)>,
) -> String {
    let mut graphstyle: Vec<(String, String)> = vec![
        ("rankdir".into(), "TD".into()),
        ("ordering".into(), "out".into()),
    ];
    for (k, v) in kwargs {
        match graphstyle.iter_mut().find(|(name, _)| *name == k) {
            Some(x) => x.1 = v.to_string(),
            None => graphstyle.push((k, v.to_string())),
        }
    }
    let (mut nodes, mut edges) = (Vec::new(), Vec::new());
    let mut traverse = |e: &Expr, pos: &[i64]| {
        nodes.push(dotnode(e, styles, labelfunc, pos, repeat));
        if maxdepth.is_some_and(|d| d != 0 && pos.len() as i64 >= d) {
            return false;
        }
        edges.extend(dotedges(e, atom, pos, repeat));
        true
    };
    fn walk(
        e: &Expr,
        atom: Atom,
        pos: &mut Vec<i64>,
        visit: &mut impl FnMut(&Expr, &[i64]) -> bool,
    ) {
        if visit(e, pos) {
            for (i, a) in e.args().iter().enumerate().filter(|(_, a)| !atom(a)) {
                pos.push(i as i64);
                walk(a, atom, pos, visit);
                pos.pop();
            }
        }
    }
    walk(e, atom, &mut Vec::new(), &mut traverse);
    format!(
        "digraph{{\n\n# Graph style\n{}\n\n#########\n# Nodes #\n#########\n\n{}\n\n\
         #########\n# Edges #\n#########\n\n{}\n}}",
        attrprint(graphstyle, "\n"),
        nodes.join("\n"),
        edges.join("\n")
    )
}

// ===========================================================================

/// `pprint_nodes(subtrees)`: prettyprints systems of nodes.
pub fn pprint_nodes(subtrees: &[String]) -> String {
    let mut f = String::new();
    for (i, s) in subtrees.iter().enumerate() {
        let bar = if i + 1 < subtrees.len() { "| " } else { "  " };
        let mut lines = s.split('\n');
        f += &format!("+-{}\n", lines.next().unwrap_or(""));
        for a in lines.filter(|a| !a.is_empty()) {
            f += &format!("{bar}{a}\n");
        }
    }
    f
}

/// `tree(node, assumptions=False)`: a tree representation of `node`. (What
/// `assumptions=True` shows depends on which facts were asked for before.)
pub fn tree(o: &Obj, assumptions: bool) -> String {
    let Obj::Expr(e) = o else {
        raise(ErrorKind::AttributeError, "no attribute 'args'")
    };
    if assumptions {
        not_ported("tree with assumptions: the facts found so far");
    }
    let subtrees: Vec<String> = e
        .args()
        .iter()
        .map(|a| tree(&Obj::Expr(a.clone()), assumptions))
        .collect();
    format!(
        "{}: {}\n{}",
        e.class_name(),
        str_of(e),
        pprint_nodes(&subtrees)
    )
}
