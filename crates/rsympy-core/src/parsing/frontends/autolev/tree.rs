//! The parse tree as the listener sees it: nodes are numbers, so that
//! annotations can be kept beside the tree, and know their parent. The
//! methods answer (and fail) as those of the ANTLR runtime's contexts and
//! of SymPy's generated `autolevparser.py` do.

use super::generated_autolev::ACCESSORS;
use crate::error::ErrorKind;
use crate::parsing::frontends::antlr;

/// What a piece of Python gives, or the class of the exception it raises.
pub(super) type Py<T> = Result<T, ErrorKind>;

/// A node, or Python's `None`.
pub(super) type N = Option<usize>;

struct Data {
    /// The grammar rule of a context; the token's name otherwise.
    name: &'static str,
    /// The context class without `Context`; `None` for a token.
    label: Option<&'static str>,
    parent: N,
    children: Vec<usize>,
    text: String,
}

pub(super) struct Tree(Vec<Data>);

impl Tree {
    pub(super) fn new(root: &antlr::Ctx) -> Tree {
        let mut t = Tree(Vec::new());
        t.add(root, None);
        t
    }

    fn add(&mut self, c: &antlr::Ctx, parent: N) -> usize {
        let id = self.0.len();
        self.0.push(Data {
            name: c.rule,
            label: Some(c.label),
            parent,
            children: Vec::new(),
            text: String::new(),
        });
        for child in &c.children {
            let n = match child {
                antlr::Node::Ctx(c) => self.add(c, Some(id)),
                antlr::Node::Token(t) | antlr::Node::Error(t) => {
                    self.0.push(Data {
                        name: t.name,
                        label: None,
                        parent: Some(id),
                        children: Vec::new(),
                        text: t.text.clone(),
                    });
                    self.0.len() - 1
                }
            };
            self.0[id].children.push(n);
        }
        // (the text of a context is that of its children, in one string)
        let text = self.0[id].children.iter().map(|&n| &*self.0[n].text);
        self.0[id].text = text.collect();
        id
    }

    pub(super) fn len(&self) -> usize {
        self.0.len()
    }

    /// The children of a context, in order; nothing for a token.
    pub(super) fn children(&self, n: usize) -> &[usize] {
        &self.0[n].children
    }

    /// The context class; `None` for a token.
    pub(super) fn label(&self, n: usize) -> Option<&'static str> {
        self.0[n].label
    }

    /// `n.parentCtx`
    pub(super) fn parent(&self, n: usize) -> N {
        self.0[n].parent
    }

    /// `n.getText()`
    pub(super) fn text(&self, n: N) -> Py<&str> {
        n.map(|n| &*self.0[n].text).ok_or(ErrorKind::AttributeError)
    }

    /// `n.getText().lower()` (the lexer gives ASCII only)
    pub(super) fn low(&self, n: N) -> Py<String> {
        Ok(self.text(n)?.to_ascii_lowercase())
    }

    /// `n.getChildCount()`
    pub(super) fn count(&self, n: N) -> Py<usize> {
        n.map(|n| self.0[n].children.len())
            .ok_or(ErrorKind::AttributeError)
    }

    /// `n.getChild(i)`
    pub(super) fn child(&self, n: N, i: usize) -> Py<N> {
        let d = &self.0[n.ok_or(ErrorKind::AttributeError)?];
        if d.label.is_some() && d.children.is_empty() {
            return Err(ErrorKind::TypeError); // len(None)
        }
        Ok(d.children.get(i).copied())
    }

    /// The rule of `n.getRuleIndex()`
    pub(super) fn rule(&self, n: N) -> Py<&'static str> {
        let d = &self.0[n.ok_or(ErrorKind::AttributeError)?];
        d.label.map(|_| d.name).ok_or(ErrorKind::AttributeError)
    }

    /// `n.method()`, for the contexts where it gives one child
    pub(super) fn get(&self, n: N, method: &str) -> Py<N> {
        if self.indexed(n, method)? {
            // a list of children, which has none of the methods of a node
            return Err(ErrorKind::AttributeError);
        }
        Ok(self.find(n, method, 0))
    }

    /// `n.method(i)`
    pub(super) fn nth(&self, n: N, method: &str, i: usize) -> Py<N> {
        if !self.indexed(n, method)? {
            return Err(ErrorKind::TypeError);
        }
        Ok(self.find(n, method, i))
    }

    fn indexed(&self, n: N, method: &str) -> Py<bool> {
        let label = n.and_then(|n| self.0[n].label);
        let label = label.ok_or(ErrorKind::AttributeError)?;
        ACCESSORS
            .binary_search_by(|a| (a.0, a.1).cmp(&(label, method)))
            .map(|i| ACCESSORS[i].2)
            .map_err(|_| ErrorKind::AttributeError)
    }

    /// The methods are named after rules (`expr`) and tokens (`ID`).
    fn find(&self, n: N, name: &str, i: usize) -> N {
        let token = name.starts_with(|c: char| c.is_ascii_uppercase());
        self.0[n?]
            .children
            .iter()
            .copied()
            .filter(|&c| self.0[c].name == name && self.0[c].label.is_none() == token)
            .nth(i)
    }
}
