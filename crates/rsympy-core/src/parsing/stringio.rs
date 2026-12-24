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
}

impl StringIO {
    pub fn object(text: &str, at: usize) -> Obj {
        Obj::Py(Rc::new(StringIO {
            text: RefCell::new(text.chars().collect()),
            at: Cell::new(at),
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

    /// `f.getvalue()`.
    pub fn getvalue(&self) -> String {
        self.text.borrow().iter().collect()
    }
}

impl PyObject for StringIO {
    fn class(&self) -> &'static str {
        STRING_IO
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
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
        match name {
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
            _ => not_ported(format!("StringIO.{name}")),
        }
    }
}
