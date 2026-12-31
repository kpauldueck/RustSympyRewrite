//! `sympy.printing.dot` (`dotprint` and its helpers) and
//! `sympy.printing.tree`.

use super::Obj;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use rsympy_num::InOrder;

/// How a graph looks: the options of `dotprint`.
pub struct Look<'a> {
    /// `styleof(expr, styles)`.
    pub style: &'a dyn Fn(&Expr) -> Vec<(String, String)>,
    /// `atom`: whether an argument is one (by default only what is no Basic).
    pub atom: &'a dyn Fn(&Expr) -> bool,
    /// `labelfunc`: what the label of a leaf is.
    pub label: &'a dyn Fn(&Expr) -> String,
    pub repeat: bool,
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
    d.in_order();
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
pub fn dotnode(e: &Expr, look: &Look, pos: &[i64]) -> String {
    let style = (look.style)(e);
    // (`Token.is_Atom`: a class without fields)
    let atom = e.is_Atom() || e.is_a(Tag::Token) && e.args().is_empty();
    let label = match atom {
        false => e.class_name().to_string(),
        true => (look.label)(e),
    };
    node_line(style, label, purestr(e).0, pos, look.repeat)
}

/// The line of a node with this style, label and name.
pub fn node_line(
    mut style: Vec<(String, String)>,
    label: String,
    mut name: String,
    pos: &[i64],
    repeat: bool,
) -> String {
    style.retain(|(k, _)| k != "label");
    style.push(("label".into(), label));
    if repeat {
        name += &format!("_{}", position(pos));
    }
    format!("\"{name}\" [{}];", attrprint(style, ", "))
}

/// `dotedges(expr, atom, pos, repeat)`: strings for all expr->expr.arg
/// pairs.
pub fn dotedges(e: &Expr, look: &Look, pos: &[i64]) -> Vec<String> {
    if (look.atom)(e) {
        return vec![];
    }
    let (mut name, args) = purestr(e);
    if look.repeat {
        name += &format!("_{}", position(pos));
    }
    let edge = |(i, a): (usize, &String)| {
        let mut a = a.clone();
        if look.repeat {
            a += &format!("_{}", position(&[pos, &[i as i64]].concat()));
        }
        format!("\"{name}\" -> \"{a}\";")
    };
    args.iter().enumerate().map(edge).collect()
}

/// `dotprint(expr, styles, atom, maxdepth, repeat, labelfunc, **kwargs)`:
/// DOT description of a SymPy expression tree.
pub fn dotprint(
    e: &Expr,
    maxdepth: Option<i64>,
    look: &Look,
    kwargs: Vec<(String, Obj)>,
) -> String {
    let (mut nodes, mut edges) = (Vec::new(), Vec::new());
    let mut traverse = |e: &Expr, pos: &[i64]| {
        nodes.push(dotnode(e, look, pos));
        if maxdepth.is_some_and(|d| d != 0 && pos.len() as i64 >= d) {
            return false;
        }
        edges.extend(dotedges(e, look, pos));
        true
    };
    type Visit<'a> = dyn FnMut(&Expr, &[i64]) -> bool + 'a;
    fn walk(e: &Expr, look: &Look, pos: &mut Vec<i64>, visit: &mut Visit) {
        if visit(e, pos) {
            for (i, a) in e.args().iter().enumerate() {
                if (look.atom)(a) {
                    continue;
                }
                pos.push(i as i64);
                walk(a, look, pos, visit);
                pos.pop();
            }
        }
    }
    walk(e, look, &mut Vec::new(), &mut traverse);
    graph(kwargs, &nodes, &edges)
}

/// The text of a graph with these lines, `kwargs` being its style.
pub fn graph(kwargs: Vec<(String, Obj)>, nodes: &[String], edges: &[String]) -> String {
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

/// `print_node(node, assumptions=False)`: the class and the text of `node`.
/// (What `assumptions=True` shows depends on which facts were asked for
/// before.)
pub fn print_node(o: &Obj, assumptions: bool) -> String {
    let Obj::Expr(e) = o else {
        not_ported("print_node of a Python object")
    };
    if assumptions {
        not_ported("tree with assumptions: the facts found so far");
    }
    let text = match e.as_mat() {
        Some(m) => super::matrices::matrix_str(m),
        None => crate::parsing::areas::text(e, "__str__")
            .unwrap_or_else(|| crate::tensor::printing::py_str(e)),
    };
    format!("{}: {text}\n", e.class_name())
}

/// `tree(node, assumptions=False)`: a tree representation of `node`.
pub fn tree(o: &Obj, assumptions: bool) -> String {
    let Obj::Expr(e) = o else {
        raise(ErrorKind::AttributeError, "no attribute 'args'")
    };
    let node = print_node(o, assumptions);
    let args = e.args().iter();
    let subtrees: Vec<String> = args
        .map(|a| tree(&Obj::Expr(a.clone()), assumptions))
        .collect();
    node + &pprint_nodes(&subtrees)
}
