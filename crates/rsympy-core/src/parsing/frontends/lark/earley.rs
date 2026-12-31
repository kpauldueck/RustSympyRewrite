//! `lark.parsers.earley` and `lark.parsers.xearley`: an Earley parser that
//! matches the terminals it expects at each character of the text.
//!
//! Left out because this grammar cannot reach them (the generator checks):
//! empty rules, and so the "held completions".

use rsympy_num::{HashMap, HashSet};
use std::collections::BTreeMap;

use super::generated_lark::{IGNORE, PREDICTIONS, RULES};
use super::grammar::Changes;
use super::{Symbol, Token};
use crate::error::{ErrorKind, raise};

/// The first origin of the grammar, `latex_string`.
const START: u16 = 0;

/// An `Item`: a rule, how much of it has been read, and where it started.
#[derive(Clone, Copy)]
struct Item {
    rule: u16,
    ptr: u16,
    start: usize,
    /// index in [`Forest::nodes`]
    node: Option<usize>,
}

impl Item {
    fn expect(&self) -> Option<Symbol> {
        RULES[self.rule as usize]
            .expansion
            .get(self.ptr as usize)
            .copied()
    }

    fn origin(&self) -> u16 {
        RULES[self.rule as usize].origin
    }

    fn is_solution(&self) -> bool {
        self.expect().is_none() && self.origin() == START
    }

    /// `item.s`
    fn label(&self) -> Label {
        match self.expect() {
            None => Label::Origin(self.origin()),
            Some(_) => Label::Dotted(self.rule, self.ptr),
        }
    }
}

/// An `OrderedSet` of items. Adding an item that is there keeps the old one,
/// and so its node.
#[derive(Default)]
struct ItemSet {
    items: Vec<Item>,
    seen: HashSet<(u16, u16, usize)>,
}

impl ItemSet {
    fn add(&mut self, item: Item) -> bool {
        let new = self.seen.insert((item.rule, item.ptr, item.start));
        if new {
            self.items.push(item);
        }
        new
    }
}

/// What a `SymbolNode` stands for: a whole rule, or the start of one (an
/// "intermediate" node).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Label {
    Origin(u16),
    Dotted(u16, u16),
}

/// A `SymbolNode`.
pub(super) struct SymbolNode {
    pub label: Label,
    /// its `PackedNode`s, indices in [`Forest::packed`]
    pub children: Vec<usize>,
}

/// A `PackedNode`: one way to read its parent.
pub(super) struct PackedNode {
    pub parent: usize,
    pub rule: u16,
    pub left: Option<usize>,
    pub right: Right,
}

#[derive(Clone, PartialEq)]
pub(super) enum Right {
    Node(usize),
    Token(Token),
}

/// The "shared packed parse forest": all readings of a text.
#[derive(Default)]
pub(super) struct Forest {
    pub nodes: Vec<SymbolNode>,
    pub packed: Vec<PackedNode>,
    pub root: usize,
}

/// `node_cache`: the nodes that end at one place, by label and start.
type NodeCache = HashMap<(Label, usize), usize>;

impl Forest {
    /// Advances `item` over `right`: `new_item` with its node, which gets
    /// this family.
    fn advance(&mut self, cache: &mut NodeCache, item: &Item, right: Right) -> Item {
        let mut new = Item {
            ptr: item.ptr + 1,
            ..*item
        };
        let label = new.label();
        let node = *cache.entry((label, new.start)).or_insert_with(|| {
            self.nodes.push(SymbolNode {
                label,
                children: Vec::new(),
            });
            self.nodes.len() - 1
        });
        new.node = Some(node);
        let same = |&p: &usize| self.packed[p].left == item.node && self.packed[p].right == right;
        if !self.nodes[node].children.iter().any(same) {
            self.nodes[node].children.push(self.packed.len());
            self.packed.push(PackedNode {
                parent: node,
                rule: item.rule,
                left: item.node,
                right,
            });
        }
        new
    }
}

/// `predict_and_complete(i, to_scan, columns, transitives, node_cache)`.
fn predict_and_complete(
    i: usize,
    to_scan: &mut ItemSet,
    columns: &mut [ItemSet],
    cache: &mut NodeCache,
    forest: &mut Forest,
    changes: &Changes,
) {
    let mut items = columns[i].items.clone();
    let mut add = |new: Item, column: &mut ItemSet, items: &mut Vec<Item>| {
        if let Some(Symbol::Terminal(_)) = new.expect() {
            to_scan.add(new);
        } else if column.add(new) {
            items.push(new);
        }
    };
    while let Some(item) = items.pop() {
        match item.expect() {
            None => {
                let done = Some(Symbol::Rule(item.origin()));
                let originators: Vec<Item> = columns[item.start]
                    .items
                    .iter()
                    .filter(|o| o.expect() == done)
                    .copied()
                    .collect();
                let node = item.node.expect("a completed item has a node");
                for originator in originators {
                    let new = forest.advance(cache, &originator, Right::Node(node));
                    add(new, &mut columns[i], &mut items);
                }
            }
            Some(Symbol::Rule(origin)) => {
                for &rule in PREDICTIONS[origin as usize]
                    .iter()
                    .filter(|r| changes.has(**r))
                {
                    let new = Item {
                        rule,
                        ptr: 0,
                        start: i,
                        node: None,
                    };
                    add(new, &mut columns[i], &mut items);
                }
            }
            Some(Symbol::Terminal(_)) => unreachable!("terminals wait in to_scan"),
        }
    }
}

/// `Parser.parse(text)`, up to the forest.
pub(super) fn parse(all: &str, changes: &Changes) -> Forest {
    let text: Vec<char> = all.chars().collect();
    let mut forest = Forest::default();
    let mut columns = vec![ItemSet::default()];
    let mut to_scan = ItemSet::default();
    let mut cache = NodeCache::default();
    for &rule in PREDICTIONS[START as usize]
        .iter()
        .filter(|r| changes.has(**r))
    {
        let item = Item {
            rule,
            ptr: 0,
            start: 0,
            node: None,
        };
        let terminal = matches!(item.expect(), Some(Symbol::Terminal(_)));
        let set = if terminal {
            &mut to_scan
        } else {
            &mut columns[0]
        };
        set.add(item);
    }

    // `delayed_matches`: by the place where they end, the items that a token
    // moves on, or (without a token) that wait until an ignored text is over
    let mut delayed: BTreeMap<usize, Vec<(Item, Option<Token>)>> = BTreeMap::new();
    for i in 0..text.len() {
        predict_and_complete(
            i,
            &mut to_scan,
            &mut columns,
            &mut cache,
            &mut forest,
            changes,
        );

        let mut found: HashMap<u16, Option<usize>> = HashMap::default();
        let mut ends = |t: u16| {
            *found
                .entry(t)
                .or_insert_with(|| changes.end(t, &text, all, i))
        };
        for item in &to_scan.items {
            let Some(Symbol::Terminal(terminal)) = item.expect() else {
                unreachable!("only items before a terminal are scanned")
            };
            if let Some(end) = ends(terminal) {
                let text = text[i..end].iter().collect::<String>().into();
                let token = Token { terminal, text };
                delayed.entry(end).or_default().push((*item, Some(token)));
            }
        }
        for &ignored in IGNORE {
            if let Some(end) = ends(ignored) {
                let solved = columns[i].items.iter().filter(|x| x.is_solution());
                let kept = to_scan.items.iter().chain(solved).map(|x| (*x, None));
                delayed.entry(end).or_default().extend(kept);
            }
        }

        let mut next_to_scan = ItemSet::default();
        let mut next_set = ItemSet::default();
        cache.clear();
        for (item, token) in delayed.remove(&(i + 1)).unwrap_or_default() {
            let new = match token {
                Some(token) => forest.advance(&mut cache, &item, Right::Token(token)),
                None => item,
            };
            match new.expect() {
                Some(Symbol::Terminal(_)) => next_to_scan.add(new),
                _ => next_set.add(new),
            };
        }
        if next_set.items.is_empty() && next_to_scan.items.is_empty() && delayed.is_empty() {
            raise(
                ErrorKind::UnexpectedCharacters,
                format!("No terminal matches '{}' at index {i}", text[i]),
            );
        }
        to_scan = next_to_scan;
        columns.push(next_set);
    }
    let last = text.len();
    predict_and_complete(
        last,
        &mut to_scan,
        &mut columns,
        &mut cache,
        &mut forest,
        changes,
    );

    let mut solutions = columns[last]
        .items
        .iter()
        .filter(|x| x.is_solution() && x.start == 0)
        .filter_map(|x| x.node);
    let Some(root) = solutions.next() else {
        raise(ErrorKind::UnexpectedEOF, "Unexpected end-of-input.");
    };
    if solutions.any(|n| n != root) {
        raise(
            ErrorKind::RuntimeError,
            "Earley should not generate multiple start symbol items!",
        );
    }
    forest.root = root;
    forest
}
