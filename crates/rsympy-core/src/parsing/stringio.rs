//! `io.StringIO`, the file in memory that SymPy's tests give to functions
//! that write.

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::error::not_ported;

use super::eval::{Args, type_error};
use super::ext::PyObject;
use super::pyobj::Obj;

pub const STRING_IO: &str = "_io.StringIO";

/// An `io.StringIO(text)` at some place.
pub struct StringIO {
    text: RefCell<Vec<char>>,
    at: Cell<usize>,
    closed: Cell<bool>,
    /// Whether it is a file of the disk instead, open for reading.
    file: bool,
}

/// The class of an open text file.
const TEXT_FILE: &str = "_io.TextIOWrapper";

impl StringIO {
    pub fn object(text: &str, at: usize) -> Obj {
        StringIO::with(text, at, false)
    }

    /// An open text file with this text.
    pub fn file(text: &str) -> Obj {
        StringIO::with(&text.replace("\r\n", "\n").replace('\r', "\n"), 0, true)
    }

    fn with(text: &str, at: usize, file: bool) -> Obj {
        Obj::Py(Rc::new(StringIO {
            text: RefCell::new(text.chars().collect()),
            at: Cell::new(at),
            closed: Cell::new(false),
            file,
        }))
    }

    /// The object that `StringIO_('text', at)` describes.
    pub fn read(text: &str) -> Option<Obj> {
        text.starts_with("StringIO_(")
            .then(|| crate::testing::parse_object(text))
    }

    pub fn of(o: &Obj) -> Option<&StringIO> {
        match o {
            Obj::Py(p) => p.as_any().downcast_ref(),
            _ => None,
        }
    }

    /// `f.write(s)`.
    pub fn write(&self, s: &str) {
        let mut text = self.text.borrow_mut();
        let at = self.at.get();
        if at > text.len() {
            text.resize(at, '\0');
        }
        let new: Vec<char> = s.chars().collect();
        let end = at + new.len();
        let old_end = end.min(text.len());
        text.splice(at..old_end, new);
        self.at.set(end);
    }

    /// `f.read(size)`, or up to the end of the line for `readline`.
    fn read_on(&self, size: Option<usize>, line: bool) -> String {
        let text = self.text.borrow();
        let rest = text.get(self.at.get()..).unwrap_or(&[]);
        let mut n = size.unwrap_or(rest.len()).min(rest.len());
        if line && let Some(i) = rest[..n].iter().position(|c| *c == '\n') {
            n = i + 1;
        }
        self.at.set(self.at.get() + n);
        rest[..n].iter().collect()
    }

    /// `f.getvalue()`.
    pub fn getvalue(&self) -> String {
        self.text.borrow().iter().collect()
    }
}

impl PyObject for StringIO {
    fn class(&self) -> &'static str {
        if self.file { TEXT_FILE } else { STRING_IO }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        if self.file {
            not_ported("the text of an open file");
        }
        let text = super::pyrepr::str_repr(&self.getvalue());
        format!("StringIO_({text}, {})", self.at.get())
    }

    fn eq(&self, other: &Obj) -> bool {
        StringIO::of(other).is_some_and(|o| std::ptr::eq(self, o))
    }

    fn truthy(&self) -> bool {
        true
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        if name == "close" {
            args.bind([], 0);
            self.closed.set(true);
            return Obj::None;
        }
        if self.closed.get() {
            super::core::stdlib::closed();
        }
        match name {
            "write" | "getvalue" if self.file => {
                not_ported(format!("{name}() of a file open for reading"))
            }
            "readlines" => {
                args.bind([], 0);
                Obj::list(self.iterate())
            }
            "read" | "readline" => {
                let [size] = args.bind(["size"], 0);
                let size = match size {
                    None | Some(Obj::None) => None,
                    // (a negative one reads all)
                    Some(Obj::Int(n)) => n.as_i64().and_then(|n| usize::try_from(n).ok()),
                    Some(_) => type_error("argument should be integer or None"),
                };
                Obj::str(&self.read_on(size, name == "readline"))
            }
            "seek" => match args.pos.as_slice() {
                [Obj::Int(at)] if args.kw.is_empty() && !at.is_negative() => {
                    let place = at.as_i64().and_then(|n| usize::try_from(n).ok());
                    self.at.set(place.expect("a place in a text"));
                    Obj::Int(at.clone())
                }
                _ => not_ported("StringIO.seek with these arguments"),
            },
            "write" => {
                let [s] = args.bind(["s"], 1);
                let Some(Obj::Str(s)) = s else {
                    type_error("string argument expected")
                };
                self.write(&s);
                Obj::Int((s.chars().count() as i64).into())
            }
            "getvalue" => {
                args.bind([], 0);
                Obj::str(&self.getvalue())
            }
            "tell" => {
                args.bind([], 0);
                Obj::Int((self.at.get() as i64).into())
            }
            "flush" => {
                args.bind([], 0);
                Obj::None
            }
            _ => not_ported(format!("StringIO.{name}")),
        }
    }

    fn iterate(&self) -> Vec<Obj> {
        if self.closed.get() {
            super::core::stdlib::closed();
        }
        let lines = std::iter::from_fn(|| Some(self.read_on(None, true)));
        let lines = lines.take_while(|l| !l.is_empty());
        lines.map(|l| Obj::str(&l)).collect()
    }
}
