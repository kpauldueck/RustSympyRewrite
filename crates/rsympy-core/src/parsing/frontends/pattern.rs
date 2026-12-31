//! Compiled `re` patterns as objects: what a `MathematicaParser` holds. They
//! are only ever looked at; the ported code matches by hand.

use std::rc::Rc;

use crate::parsing::instance::{Inst, int};
use crate::parsing::pyobj::Obj;

/// `type(re.compile(...))`
pub(crate) const PATTERN: &str = "re.Pattern";

/// The pattern with this text and these flags.
pub(crate) fn with_flags(text: &str, flags: i64) -> Obj {
    let args = vec![Obj::str(text), int(flags)];
    Obj::Inst(Inst::plain(PATTERN, args))
}

/// `re.compile(text)`: `re.UNICODE` is always there.
pub(super) fn pattern(text: &str) -> Obj {
    with_flags(text, 32)
}

/// `re.compile(text, re.VERBOSE)`
pub(super) fn verbose(text: &str) -> Obj {
    with_flags(text, 32 | 64)
}

/// `Pattern_('text', flags)`, as `oracle/suite/codec.py` writes one.
pub(crate) fn text(i: &Rc<Inst>) -> Option<String> {
    if !i.is(PATTERN) {
        return None;
    }
    let args = i.args();
    let (Obj::Str(text), Obj::Int(flags)) = (&args[0], &args[1]) else {
        unreachable!("a text and flags")
    };
    let text = crate::parsing::pyrepr::str_repr(text);
    Some(format!("Pattern_({text}, {flags})"))
}
