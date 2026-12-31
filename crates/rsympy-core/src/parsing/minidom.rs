//! `xml.dom.minidom` (Python 3.13), as far as the MathML printers and those
//! who read their trees need it: `Document`, `Element` and `Text`, and the
//! `RawText` of `sympy.printing.mathml`, whose text is written without
//! escaping.
//!
//! What raises one of `xml.dom`'s own exceptions is `NotPortedYet`.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::error::{ErrorKind, not_ported, raise};

use super::areas::Area;
use super::eval::{Args, type_error, type_name};
use super::ext::PyObject;
use super::instance::int;
use super::pyobj::Obj;
use super::pyrepr::str_repr;

const DOCUMENT: &str = "xml.dom.minidom.Document";
const ELEMENT: &str = "xml.dom.minidom.Element";
const TEXT: &str = "xml.dom.minidom.Text";
const RAW_TEXT: &str = "sympy.printing.mathml.MathMLPrinterBase.__init__.<locals>.RawText";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Document,
    /// The `dom` of a MathML printer, whose `createTextNode` gives `RawText`.
    MathMlDocument,
    Element,
    Text,
    RawText,
}

/// A node of a document.
pub struct Node {
    kind: Kind,
    /// `tagName` or `data`.
    name: RefCell<String>,
    attributes: RefCell<Vec<(String, String)>>,
    children: RefCell<Vec<Dom>>,
    parent: RefCell<Option<Weak<Node>>>,
    owner: RefCell<Option<Weak<Node>>>,
}

/// A reference to a node.
#[derive(Clone)]
pub struct Dom(pub Rc<Node>);

/// `raise xml.dom.<name>`.
fn dom_error(name: &str) -> ! {
    not_ported(format!("raising xml.dom.{name}"))
}

/// The node, or what `node.nodeType` raises.
fn node_of(o: &Obj) -> Dom {
    match find(o) {
        Some(d) => d.clone(),
        None => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'nodeType'", type_name(o)),
        ),
    }
}

/// The node that this object is.
pub fn find(o: &Obj) -> Option<&Dom> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

fn string(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        o => not_ported(format!("a {} in an XML document", type_name(o))),
    }
}

/// `_write_data(writer, text, attr)`.
fn write_data(out: &mut String, text: &str, attr: bool) {
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' if attr => out.push_str("&quot;"),
            '\r' if attr => out.push_str("&#13;"),
            '\n' if attr => out.push_str("&#10;"),
            '\t' if attr => out.push_str("&#9;"),
            c => out.push(c),
        }
    }
}

impl Dom {
    pub fn new(kind: Kind, name: &str) -> Dom {
        Dom(Rc::new(Node {
            kind,
            name: RefCell::new(name.to_string()),
            attributes: RefCell::new(vec![]),
            children: RefCell::new(vec![]),
            parent: RefCell::new(None),
            owner: RefCell::new(None),
        }))
    }

    /// The node that the recorder wrote as `Xml_(kind, name, attributes,
    /// nodes)`.
    pub fn recorded(kind: &str, name: &Obj, attributes: &Obj, nodes: &Obj) -> Dom {
        let kind = match (kind, name) {
            ("Document", Obj::None) => Kind::Document,
            ("Document", _) => Kind::MathMlDocument,
            ("Element", _) => Kind::Element,
            ("Text", _) => Kind::Text,
            ("RawText", _) => Kind::RawText,
            _ => not_ported(format!("a minidom {kind}")),
        };
        let name = match kind {
            Kind::Document | Kind::MathMlDocument => String::new(),
            _ => string(name),
        };
        let node = Dom::new(kind, &name);
        let (Obj::Dict(attributes), Obj::List(nodes)) = (attributes, nodes) else {
            not_ported("this text of an XML node")
        };
        for (k, v) in attributes.borrow().iter() {
            node.set_attribute(&string(k), &string(v));
        }
        for x in nodes.borrow().iter() {
            node.append_child(&node_of(x));
        }
        if kind == Kind::Document || kind == Kind::MathMlDocument {
            node.own(&node);
        }
        node
    }

    /// Sets `ownerDocument` of all below.
    fn own(&self, document: &Dom) {
        for x in self.0.children.borrow().iter() {
            *x.0.owner.borrow_mut() = Some(Rc::downgrade(&document.0));
            x.own(document);
        }
    }

    /// As an answer that has this document as its owner.
    pub fn owned_by(self, document: &Dom) -> Dom {
        *self.0.owner.borrow_mut() = Some(Rc::downgrade(&document.0));
        self.own(document);
        self
    }

    pub fn obj(&self) -> Obj {
        Obj::Py(Rc::new(self.clone()))
    }

    fn is(&self, other: &Dom) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    fn no_attribute(&self, name: &str) -> ! {
        let class = PyObject::class(self).rsplit('.').next().expect("a name");
        raise(
            ErrorKind::AttributeError,
            format!("'{class}' object has no attribute '{name}'"),
        )
    }

    fn is_text(&self) -> bool {
        matches!(self.0.kind, Kind::Text | Kind::RawText)
    }

    fn is_document(&self) -> bool {
        matches!(self.0.kind, Kind::Document | Kind::MathMlDocument)
    }

    fn name(&self) -> String {
        self.0.name.borrow().clone()
    }

    /// `self.parentNode` or `self.ownerDocument`.
    fn reference(&self, to: &RefCell<Option<Weak<Node>>>) -> Option<Dom> {
        to.borrow().as_ref().map(|w| match w.upgrade() {
            Some(n) => Dom(n),
            // (Python would keep it)
            None => not_ported("a node above this one that nothing else holds"),
        })
    }

    fn parent(&self) -> Option<Dom> {
        self.reference(&self.0.parent)
    }

    /// `self.childNodes.index(child)`.
    fn position(&self, child: &Dom) -> Option<usize> {
        self.0.children.borrow().iter().position(|x| x.is(child))
    }

    /// Checks that `node` can be put into this one, and takes it from its
    /// parent.
    fn take_in(&self, node: &Dom) {
        let fits = match self.0.kind {
            Kind::Element => !node.is_document(),
            Kind::Document | Kind::MathMlDocument => node.0.kind == Kind::Element,
            Kind::Text | Kind::RawText => false,
        };
        if !fits {
            dom_error("HierarchyRequestErr");
        }
        // (minidom does not look for this)
        let mut above = Some(self.clone());
        while let Some(x) = above {
            if x.is(node) {
                not_ported("an XML node inside itself");
            }
            above =
                x.0.parent
                    .borrow()
                    .as_ref()
                    .and_then(Weak::upgrade)
                    .map(Dom);
        }
        node.detach();
    }

    /// `node.parentNode.removeChild(node)` if it has a parent.
    fn detach(&self) {
        let parent = self.0.parent.borrow().as_ref().and_then(Weak::upgrade);
        if let Some(p) = parent {
            Dom(p).remove_child(self);
        }
    }

    fn put(&self, index: usize, node: &Dom) {
        self.0.children.borrow_mut().insert(index, node.clone());
        *node.0.parent.borrow_mut() = Some(Rc::downgrade(&self.0));
    }

    /// `self.appendChild(node)`.
    pub fn append_child(&self, node: &Dom) {
        self.take_in(node);
        if self.is_document() && !self.0.children.borrow().is_empty() {
            // two document elements disallowed
            dom_error("HierarchyRequestErr");
        }
        let end = self.0.children.borrow().len();
        self.put(end, node);
    }

    /// `self.removeChild(child)`.
    fn remove_child(&self, child: &Dom) {
        match self.position(child) {
            Some(i) => {
                self.0.children.borrow_mut().remove(i);
                *child.0.parent.borrow_mut() = None;
            }
            None => dom_error("NotFoundErr"),
        }
    }

    /// `self.insertBefore(new, ref)`.
    fn insert_before(&self, new: &Dom, reference: Option<&Dom>) {
        self.take_in(new);
        match reference {
            None => self.append_child(new),
            Some(r) => match self.position(r) {
                Some(i) => self.put(i, new),
                None => dom_error("NotFoundErr"),
            },
        }
    }

    /// `self.replaceChild(new, old)`.
    fn replace_child(&self, new: &Dom, old: &Dom) -> Obj {
        if new.is(old) {
            return Obj::None;
        }
        self.take_in(new);
        let Some(i) = self.position(old) else {
            dom_error("NotFoundErr")
        };
        self.remove_child(old);
        self.put(i, new);
        old.obj()
    }

    /// `self.normalize()`.
    fn normalize(&self) {
        let old = std::mem::take(&mut *self.0.children.borrow_mut());
        let mut kept: Vec<Dom> = Vec::new();
        for child in old {
            if child.is_text() {
                let data = child.name();
                let last = kept.last().filter(|l| l.is_text());
                if !data.is_empty() && last.is_none() {
                    kept.push(child);
                    continue;
                }
                if let Some(last) = last {
                    last.0.name.borrow_mut().push_str(&data);
                }
                *child.0.parent.borrow_mut() = None;
                *child.0.owner.borrow_mut() = None;
            } else {
                child.normalize();
                kept.push(child);
            }
        }
        *self.0.children.borrow_mut() = kept;
    }

    /// `self.setAttribute(name, value)`.
    pub fn set_attribute(&self, name: &str, value: &str) {
        let mut attributes = self.0.attributes.borrow_mut();
        match attributes.iter_mut().find(|(k, _)| k == name) {
            Some(x) => x.1 = value.to_string(),
            None => attributes.push((name.to_string(), value.to_string())),
        }
    }

    fn get_attribute(&self, name: &str) -> Option<String> {
        let attributes = self.0.attributes.borrow();
        attributes
            .iter()
            .find(|(k, _)| k == name)
            .map(|x| x.1.clone())
    }

    /// `self.writexml(writer, indent, addindent, newl)`.
    fn write(&self, out: &mut String, indent: &str, add: &str, newl: &str) {
        let name = self.0.name.borrow();
        match self.0.kind {
            Kind::RawText => {
                if !name.is_empty() {
                    *out += &format!("{indent}{name}{newl}");
                }
            }
            Kind::Text => write_data(out, &format!("{indent}{name}{newl}"), false),
            Kind::Document | Kind::MathMlDocument => {
                *out += &format!("<?xml version=\"1.0\" ?>{newl}");
                for x in self.0.children.borrow().iter() {
                    x.write(out, indent, add, newl);
                }
            }
            Kind::Element => {
                *out += &format!("{indent}<{name}");
                for (k, v) in self.0.attributes.borrow().iter() {
                    *out += &format!(" {k}=\"");
                    write_data(out, v, true);
                    out.push('"');
                }
                let children = self.0.children.borrow();
                if children.is_empty() {
                    *out += &format!("/>{newl}");
                    return;
                }
                out.push('>');
                match &children[..] {
                    [x] if x.is_text() => x.write(out, "", "", ""),
                    v => {
                        *out += newl;
                        let deeper = format!("{indent}{add}");
                        for x in v {
                            x.write(out, &deeper, add, newl);
                        }
                        *out += indent;
                    }
                }
                *out += &format!("</{name}>{newl}");
            }
        }
    }

    /// `self.toxml()`.
    pub fn to_xml(&self) -> String {
        self.to_pretty_xml("", "")
    }

    /// `self.toprettyxml(indent, newl)`.
    pub fn to_pretty_xml(&self, indent: &str, newl: &str) -> String {
        let mut out = String::new();
        self.write(&mut out, "", indent, newl);
        out
    }

    /// `_get_elements_by_tagName_helper(self, name, rc)`.
    fn by_tag_name(&self, name: &str, rc: &mut Vec<Obj>) {
        for x in self.0.children.borrow().iter() {
            if x.0.kind == Kind::Element && (name == "*" || *x.0.name.borrow() == name) {
                rc.push(x.obj());
            }
            x.by_tag_name(name, rc);
        }
    }

    /// `self.cloneNode(deep)`, for all but documents.
    fn clone_node(&self, deep: bool) -> Dom {
        let new = Dom::new(self.0.kind, &self.name());
        *new.0.attributes.borrow_mut() = self.0.attributes.borrow().clone();
        *new.0.owner.borrow_mut() = self.0.owner.borrow().clone();
        if deep {
            for x in self.0.children.borrow().iter() {
                new.append_child(&x.clone_node(true));
            }
        }
        new
    }

    fn sibling(&self, step: isize) -> Obj {
        let next = self.parent().and_then(|p| {
            let i = p.position(self)?.checked_add_signed(step)?;
            p.0.children.borrow().get(i).cloned()
        });
        next.map_or(Obj::None, |x| x.obj())
    }

    /// `CharacterData.replaceData(offset, count, arg)` and what else changes
    /// a part of the data.
    fn splice(&self, offset: &Obj, count: usize, arg: &str) {
        let data: Vec<char> = self.0.name.borrow().chars().collect();
        let offset = self.offset(offset, data.len());
        let end = offset.saturating_add(count).min(data.len());
        let mut new: String = data[..offset].iter().collect();
        new.push_str(arg);
        new.extend(&data[end..]);
        *self.0.name.borrow_mut() = new;
    }

    fn offset(&self, offset: &Obj, len: usize) -> usize {
        match number(offset) {
            i if i < 0 || i >= len as i64 => dom_error("IndexSizeErr"),
            i => i as usize,
        }
    }

    fn text_method(&self, name: &str, args: &mut Args) -> Option<Obj> {
        let count = |o: &Obj| match number(o) {
            i if i < 0 => dom_error("IndexSizeErr"),
            i => i as usize,
        };
        Some(match name {
            "appendData" => {
                let [arg] = args.bind(["arg"], 1).map(|o| o.expect("required"));
                self.0.name.borrow_mut().push_str(&string(&arg));
                Obj::None
            }
            "insertData" => {
                let [at, arg] = args
                    .bind(["offset", "arg"], 2)
                    .map(|o| o.expect("required"));
                self.splice(&at, 0, &string(&arg));
                Obj::None
            }
            "deleteData" => {
                let [at, n] = args
                    .bind(["offset", "count"], 2)
                    .map(|o| o.expect("required"));
                self.splice(&at, count(&n), "");
                Obj::None
            }
            "replaceData" => {
                let [at, n, arg] = args
                    .bind(["offset", "count", "arg"], 3)
                    .map(|o| o.expect("required"));
                match count(&n) {
                    0 => _ = self.offset(&at, self.name().chars().count()),
                    n => self.splice(&at, n, &string(&arg)),
                }
                Obj::None
            }
            "substringData" => {
                let [at, n] = args
                    .bind(["offset", "count"], 2)
                    .map(|o| o.expect("required"));
                let data = self.name();
                let at = self.offset(&at, data.chars().count());
                let part: String = data.chars().skip(at).take(count(&n)).collect();
                Obj::str(&part)
            }
            _ => return None,
        })
    }

    fn element_method(&self, name: &str, args: &mut Args) -> Option<Obj> {
        let name_of = |args: &mut Args| {
            let [name] = args.bind(["name"], 1);
            string(&name.expect("required"))
        };
        Some(match name {
            "getAttribute" => {
                let [name] = args.bind(["attname"], 1);
                let name = string(&name.expect("required"));
                Obj::str(&self.get_attribute(&name).unwrap_or_default())
            }
            "setAttribute" => {
                let [name, value] = args
                    .bind(["attname", "value"], 2)
                    .map(|o| o.expect("required"));
                self.set_attribute(&string(&name), &string(&value));
                Obj::None
            }
            "hasAttribute" => Obj::Bool(self.get_attribute(&name_of(args)).is_some()),
            "removeAttribute" => {
                let name = name_of(args);
                if self.get_attribute(&name).is_none() {
                    dom_error("NotFoundErr");
                }
                self.0.attributes.borrow_mut().retain(|(k, _)| *k != name);
                Obj::None
            }
            "hasAttributes" => {
                let [] = args.bind([], 0);
                Obj::Bool(!self.0.attributes.borrow().is_empty())
            }
            _ => return None,
        })
    }

    fn document_method(&self, name: &str, args: &mut Args) -> Option<Obj> {
        let new = match name {
            "createElement" => {
                let [tag] = args.bind(["tagName"], 1);
                Dom::new(Kind::Element, &string(&tag.expect("required")))
            }
            "createTextNode" => {
                let [data] = args.bind(["data"], 1);
                let data = data.expect("required");
                let kind = match self.0.kind {
                    Kind::Document if !matches!(data, Obj::Str(_)) => {
                        type_error("node contents must be a string")
                    }
                    Kind::Document => Kind::Text,
                    _ => Kind::RawText,
                };
                Dom::new(kind, &string(&data))
            }
            _ => return None,
        };
        Some(new.owned_by(self).obj())
    }

    /// The methods of `Node`.
    fn node_method(&self, name: &str, args: &mut Args) -> Option<Obj> {
        Some(match name {
            "toxml" => {
                let [encoding, standalone] = args.bind(["encoding", "standalone"], 0);
                plain_output(&[encoding, standalone]);
                Obj::str(&self.to_xml())
            }
            "toprettyxml" => {
                let [indent, newl, encoding, standalone] =
                    args.bind(["indent", "newl", "encoding", "standalone"], 0);
                plain_output(&[encoding, standalone]);
                let indent = indent.map_or("\t".to_string(), |o| string(&o));
                let newl = newl.map_or("\n".to_string(), |o| string(&o));
                Obj::str(&self.to_pretty_xml(&indent, &newl))
            }
            "hasChildNodes" => {
                let [] = args.bind([], 0);
                Obj::Bool(!self.0.children.borrow().is_empty())
            }
            "isSameNode" => {
                let [other] = args.bind(["other"], 1);
                Obj::Bool(PyObject::eq(self, &other.expect("required")))
            }
            "cloneNode" if !self.is_document() => {
                let [deep] = args.bind(["deep"], 1);
                self.clone_node(deep.expect("required").truthy()).obj()
            }
            "normalize" => {
                let [] = args.bind([], 0);
                self.normalize();
                Obj::None
            }
            "getElementsByTagName" if !self.is_text() => {
                let [name] = args.bind(["name"], 1);
                let mut rc = vec![];
                self.by_tag_name(&string(&name.expect("required")), &mut rc);
                Obj::list(rc)
            }
            "appendChild" => {
                let [node] = args.bind(["node"], 1);
                let node = node_of(&node.expect("required"));
                self.append_child(&node);
                node.obj()
            }
            "removeChild" => {
                let [old] = args.bind(["oldChild"], 1);
                let old = node_of(&old.expect("required"));
                self.remove_child(&old);
                old.obj()
            }
            "insertBefore" => {
                let [new, before] = args.bind(["newChild", "refChild"], 2);
                let new = node_of(&new.expect("required"));
                let before = before.filter(|o| !matches!(o, Obj::None));
                self.insert_before(&new, before.map(|o| node_of(&o)).as_ref());
                new.obj()
            }
            "replaceChild" => {
                let [new, old] = args
                    .bind(["newChild", "oldChild"], 2)
                    .map(|o| node_of(&o.expect("required")));
                self.replace_child(&new, &old)
            }
            _ => return None,
        })
    }
}

fn number(o: &Obj) -> i64 {
    match o {
        Obj::Int(i) if let Some(i) = i.as_i64() => i,
        o => not_ported(format!("a {} as an offset", type_name(o))),
    }
}

/// `encoding=None, standalone=None`.
fn plain_output(given: &[Option<Obj>]) {
    if given.iter().flatten().any(|o| !matches!(o, Obj::None)) {
        not_ported("an XML document in an encoding");
    }
}

impl PyObject for Dom {
    fn class(&self) -> &'static str {
        match self.0.kind {
            Kind::Document | Kind::MathMlDocument => DOCUMENT,
            Kind::Element => ELEMENT,
            Kind::Text => TEXT,
            Kind::RawText => RAW_TEXT,
        }
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        let (kind, name) = match self.0.kind {
            Kind::Document => ("Document", "None".to_string()),
            Kind::MathMlDocument => ("Document", "'MathML'".to_string()),
            Kind::Element => ("Element", str_repr(&self.name())),
            Kind::Text => ("Text", str_repr(&self.name())),
            Kind::RawText => ("RawText", str_repr(&self.name())),
        };
        let attributes = self.0.attributes.borrow();
        let attributes = attributes
            .iter()
            .map(|(k, v)| format!("{}: {}", str_repr(k), str_repr(v)));
        let attributes: Vec<String> = attributes.collect();
        let children = self.0.children.borrow();
        let children: Vec<String> = children.iter().map(PyObject::text).collect();
        format!(
            "Xml_('{kind}', {name}, {{{}}}, [{}])",
            attributes.join(", "),
            children.join(", ")
        )
    }

    fn eq(&self, other: &Obj) -> bool {
        find(other).is_some_and(|o| o.is(self))
    }

    fn truthy(&self) -> bool {
        true
    }

    fn length(&self) -> usize {
        match self.is_text() {
            true => self.name().chars().count(),
            false => type_error(format!("object of type '{}' has no len()", self.class())),
        }
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        let or_none = |d: Option<Dom>| d.map_or(Obj::None, |d| d.obj());
        let text = |s: String| Obj::str(&s);
        let child = |i: fn(&[Dom]) -> Option<&Dom>| or_none(i(&self.0.children.borrow()).cloned());
        Some(match (self.0.kind, name) {
            (Kind::Element, "nodeName" | "tagName") => text(self.name()),
            (Kind::Text | Kind::RawText, "nodeName") => Obj::str("#text"),
            (_, "nodeName") => Obj::str("#document"),
            (Kind::Text | Kind::RawText, "nodeValue" | "data") => text(self.name()),
            (_, "nodeValue") => Obj::None,
            (Kind::Text | Kind::RawText, "length") => int(self.length() as i64),
            (Kind::Element, "nodeType") => int(1),
            (Kind::Text | Kind::RawText, "nodeType") => int(3),
            (_, "nodeType") => int(9),
            (Kind::Element, "attributes") => Obj::Py(Rc::new(NamedNodeMap(self.clone()))),
            (_, "attributes") => Obj::None,
            // (minidom's own is a list that changes the node)
            (_, "childNodes") => Obj::list(self.0.children.borrow().iter().map(Dom::obj).collect()),
            (_, "firstChild") => child(<[Dom]>::first),
            (_, "lastChild") => child(<[Dom]>::last),
            (_, "parentNode") => or_none(self.parent()),
            (_, "ownerDocument") => or_none(self.reference(&self.0.owner)),
            (_, "nextSibling") => self.sibling(1),
            (_, "previousSibling") => self.sibling(-1),
            (Kind::Document | Kind::MathMlDocument, "documentElement") => child(<[Dom]>::first),
            (Kind::Element, "localName") => {
                let name = self.name();
                Obj::str(name.split_once(':').map_or(&*name, |x| x.1))
            }
            (_, "localName" | "prefix" | "namespaceURI") => Obj::None,
            (_, "tagName" | "data" | "documentElement") => self.no_attribute(name),
            (_, "ELEMENT_NODE") => int(1),
            (_, "ATTRIBUTE_NODE") => int(2),
            (_, "TEXT_NODE") => int(3),
            (_, "DOCUMENT_NODE") => int(9),
            _ => return None,
        })
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        let own = match self.0.kind {
            Kind::Element => self.element_method(name, &mut args),
            Kind::Text | Kind::RawText => self.text_method(name, &mut args),
            _ => self.document_method(name, &mut args),
        };
        const OF_ONE_KIND: [&str; 12] = [
            "appendData",
            "createElement",
            "createTextNode",
            "deleteData",
            "getAttribute",
            "hasAttribute",
            "hasAttributes",
            "insertData",
            "removeAttribute",
            "replaceData",
            "setAttribute",
            "substringData",
        ];
        if own.is_none() && OF_ONE_KIND.contains(&name) {
            self.no_attribute(name);
        }
        own.or_else(|| self.node_method(name, &mut args))
            .unwrap_or_else(|| not_ported(format!("the member {name} of a {}", self.class())))
    }
}

/// `element.attributes`.
struct NamedNodeMap(Dom);

/// An item of it.
struct Attr(String, String);

impl PyObject for NamedNodeMap {
    fn class(&self) -> &'static str {
        "xml.dom.minidom.NamedNodeMap"
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of a NamedNodeMap")
    }

    fn eq(&self, other: &Obj) -> bool {
        // (they compare by the address of the element's dictionary)
        match other {
            Obj::Py(o) => o
                .as_any()
                .downcast_ref::<NamedNodeMap>()
                .is_some_and(|o| o.0.is(&self.0)),
            _ => false,
        }
    }

    fn length(&self) -> usize {
        self.0.0.attributes.borrow().len()
    }

    fn truthy(&self) -> bool {
        self.length() > 0
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        (name == "length").then(|| int(self.length() as i64))
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        let name = string(idx);
        match self.0.get_attribute(&name) {
            Some(v) => Obj::Py(Rc::new(Attr(name, v))),
            None => raise(ErrorKind::KeyError, str_repr(&name)),
        }
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        let attributes = self.0.0.attributes.borrow().clone();
        let mut all = |f: fn(&(String, String)) -> Obj| {
            let [] = args.bind([], 0);
            Obj::list(attributes.iter().map(f).collect())
        };
        match name {
            "keys" => all(|(k, _)| Obj::str(k)),
            "values" => all(|(k, v)| Obj::Py(Rc::new(Attr(k.clone(), v.clone())))),
            "items" => all(|(k, v)| Obj::tuple(vec![Obj::str(k), Obj::str(v)])),
            name => not_ported(format!("the member {name} of a NamedNodeMap")),
        }
    }
}

impl PyObject for Attr {
    fn class(&self) -> &'static str {
        "xml.dom.minidom.Attr"
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of an Attr")
    }

    fn eq(&self, _: &Obj) -> bool {
        not_ported("comparing an Attr")
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        match name {
            "name" | "nodeName" => Some(Obj::str(&self.0)),
            "value" | "nodeValue" => Some(Obj::str(&self.1)),
            _ => None,
        }
    }
}

/// `Document()`, `Element(tagName)` and `Text()`.
pub(super) const AREA: Area = Area {
    call: |target, mut args| {
        Ok(match target {
            DOCUMENT => {
                let [] = args.bind([], 0);
                Dom::new(Kind::Document, "").obj()
            }
            ELEMENT => {
                let [tag] = args.bind(["tagName"], 1);
                Dom::new(Kind::Element, &string(&tag.expect("required"))).obj()
            }
            TEXT => {
                let [] = args.bind([], 0);
                Dom::new(Kind::Text, "").obj()
            }
            _ => return Err(args),
        })
    },
    ..Area::NONE
};
