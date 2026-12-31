//! `lark.parsers.earley_forest.ForestToParseTree` and
//! `lark.parse_tree_builder`: from the forest of all readings to a tree,
//! where `_ambig` holds the readings of a part.
//!
//! Lark walks the forest with a stack of its own because of cycles. This
//! grammar gives none (the generator checks), which leaves a plain recursion.

use rsympy_num::HashMap;
use rsympy_num::InOrder;
use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

use super::earley::{Forest, Label, Right};
use super::generated_lark::{ORIGINS, RULES};
use super::{Symbol, Token};

/// `lark.Tree`. The children can change, because trees are shared between
/// readings and Lark flattens nested `_ambig`s in place.
pub struct Tree {
    pub data: &'static str,
    pub children: RefCell<Vec<Node>>,
}

#[derive(Clone)]
pub enum Node {
    Token(Token),
    Tree(Rc<Tree>),
}

/// `repr(tree)`.
impl fmt::Debug for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Node::Token(t) => {
                let text = crate::parsing::pyrepr::str_repr(&t.text);
                write!(f, "Token('{}', {text})", t.kind())
            }
            Node::Tree(t) => {
                write!(f, "Tree('{}', ", t.data)?;
                f.debug_list()
                    .entries(t.children.borrow().iter())
                    .finish()?;
                f.write_str(")")
            }
        }
    }
}

impl Node {
    fn new(data: &'static str, children: Vec<Node>) -> Node {
        let children = RefCell::new(children);
        Node::Tree(Rc::new(Tree { data, children }))
    }

    /// The tree, if its name is `data`.
    fn named(&self, data: &str) -> Option<&Rc<Tree>> {
        match self {
            Node::Tree(t) if t.data == data => Some(t),
            _ => None,
        }
    }
}

/// `_collapse_ambig(children)`; what `expand_kids_by_data('_ambig')` does to
/// the children of a tree.
fn collapse_ambig(children: &[Node]) -> Vec<Node> {
    let mut out = Vec::new();
    for child in children {
        match child.named("_ambig") {
            Some(t) => out.extend(t.children.borrow().iter().cloned()),
            None => out.push(child.clone()),
        }
    }
    out
}

/// `_collapse_iambig(children)`: the children for each reading of the start
/// of a rule, if there are several.
fn collapse_iambig(children: &[Node]) -> Option<Vec<Vec<Node>>> {
    let (first, rest) = children.split_first()?;
    let iambig = first.named("_iambig")?;
    let mut result = Vec::new();
    for grandchild in iambig.children.borrow().iter() {
        let inter = grandchild.named("_inter").expect("an _inter tree");
        let inter = inter.children.borrow();
        let collapsed = collapse_iambig(&inter).unwrap_or_else(|| vec![inter.clone()]);
        result.extend(collapsed.into_iter().map(|mut child| {
            child.extend_from_slice(rest);
            child
        }));
    }
    Some(result)
}

/// The callback of a rule, for the children of one reading:
/// `AmbiguousIntermediateExpander`.
fn call_rule(rule: u16, children: &[Node]) -> Node {
    match collapse_iambig(children) {
        Some(all) => Node::new("_ambig", all.iter().map(|c| expand(rule, c)).collect()),
        None => expand(rule, children),
    }
}

/// `AmbiguousExpander`: a child with several readings gives as many trees.
fn expand(rule: u16, children: &[Node]) -> Node {
    let mut ambiguous = false;
    for child in children {
        if let Some(t) = child.named("_ambig") {
            ambiguous = true;
            let flat = collapse_ambig(&t.children.borrow());
            *t.children.borrow_mut() = flat;
        }
    }
    if !ambiguous {
        return build(rule, children);
    }
    // itertools.product: the last child changes fastest
    let mut product = vec![Vec::new()];
    for child in children {
        let ways = match child.named("_ambig") {
            Some(t) => t.children.borrow().clone(),
            None => vec![child.clone()],
        };
        product = product
            .iter()
            .flat_map(|head: &Vec<Node>| {
                ways.iter().map(|w| {
                    let mut row = head.clone();
                    row.push(w.clone());
                    row
                })
            })
            .collect();
    }
    Node::new("_ambig", product.iter().map(|c| build(rule, c)).collect())
}

/// `ChildFilter`: the children of rules whose name starts with `_` go in
/// place of them.
fn build(rule: u16, children: &[Node]) -> Node {
    let rule = &RULES[rule as usize];
    let mut filtered = Vec::new();
    for (sym, child) in rule.expansion.iter().zip(children) {
        match (sym, child) {
            (Symbol::Rule(o), Node::Tree(t)) if ORIGINS[*o as usize].starts_with('_') => {
                filtered.extend(t.children.borrow().iter().cloned());
            }
            _ => filtered.push(child.clone()),
        }
    }
    Node::new(ORIGINS[rule.origin as usize], filtered)
}

/// What a node of the forest becomes: a tree, or for the start of a rule the
/// children so far.
#[derive(Clone)]
enum Built {
    Node(Node),
    Children(Rc<Vec<Node>>),
}

pub(super) struct Builder<'a> {
    forest: &'a Forest,
    /// `_cache`: the results of packed nodes
    cache: HashMap<usize, Built>,
}

impl<'a> Builder<'a> {
    pub fn new(forest: &'a Forest) -> Self {
        let cache = HashMap::default();
        Builder { forest, cache }
    }

    pub fn tree(mut self) -> Node {
        match self.symbol(self.forest.root) {
            Built::Node(n) => n,
            Built::Children(_) => unreachable!("the root is a whole rule"),
        }
    }

    /// `transform_symbol_node` and `transform_intermediate_node`.
    fn symbol(&mut self, node: usize) -> Built {
        let node = &self.forest.nodes[node];
        // `SymbolNode.children`: sorted by `sort_key`
        let mut children = node.children.clone();
        children.in_order_by_key(|&p| RULES[self.forest.packed[p].rule as usize].order);
        let data: Vec<Built> = children.iter().map(|&p| self.packed(p)).collect();
        if let ([one], Label::Dotted(..)) = (&data[..], node.label) {
            return one.clone();
        }
        let trees: Vec<Node> = data
            .into_iter()
            .map(|b| match b {
                Built::Node(n) => n,
                Built::Children(c) => Node::new("_inter", c.to_vec()),
            })
            .collect();
        Built::Node(match node.label {
            Label::Dotted(..) => Node::new("_iambig", trees),
            Label::Origin(_) => match &collapse_ambig(&trees)[..] {
                [one] => one.clone(),
                all => Node::new("_ambig", all.to_vec()),
            },
        })
    }

    /// `transform_packed_node`.
    fn packed(&mut self, id: usize) -> Built {
        if let Some(b) = self.cache.get(&id) {
            return b.clone();
        }
        let forest = self.forest;
        let packed = &forest.packed[id];
        let mut children = Vec::new();
        match packed.left.map(|n| self.symbol(n)) {
            None => (),
            Some(Built::Children(c)) => children.extend(c.iter().cloned()),
            Some(Built::Node(n)) => children.push(n),
        }
        match &packed.right {
            Right::Token(t) => children.push(Node::Token(t.clone())),
            Right::Node(n) => match self.symbol(*n) {
                Built::Node(n) => children.push(n),
                Built::Children(_) => unreachable!("only a left node is the start of a rule"),
            },
        }
        let built = match forest.nodes[packed.parent].label {
            Label::Dotted(..) => Built::Children(Rc::new(children)),
            Label::Origin(_) => Built::Node(call_rule(packed.rule, &children)),
        };
        self.cache.insert(id, built.clone());
        built
    }
}
