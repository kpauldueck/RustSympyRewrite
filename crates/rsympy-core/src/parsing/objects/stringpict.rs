//! `stringPict` and `prettyForm` of `sympy.printing.pretty.stringpict` as
//! objects: what a `_pretty` method of Python code makes and returns.
//!
//! The drawing is [`Pict`]'s. Its methods give `(text, baseline)` in Python.

use std::cell::Cell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::printing::pretty_symbology::Symbology;
use crate::printing::stringpict::{ATOM, Pict, splitlines};

use super::super::eval::{Args, type_error, type_name};
use super::super::instance::{Inst, Instance};
use super::super::protocol::ObjectArea;
use super::super::pyobj::Obj;

const PREFIX: &str = "sympy.printing.pretty.stringpict.";
const PRETTY_FORM: &str = "sympy.printing.pretty.stringpict.prettyForm";

pub(crate) const OBJECTS: ObjectArea = ObjectArea {
    prefix: PREFIX,
    method,
    property,
    class_method,
    class_value,
    ..ObjectArea::NONE
};

thread_local! {
    /// `pretty_use_unicode()`: as `pretty` sets it for the time it prints.
    static UNICODE: Cell<bool> = const { Cell::new(true) };
}

/// `f()` with `pretty_use_unicode(unicode)`.
pub(crate) fn with_unicode<T>(unicode: bool, f: impl FnOnce() -> T) -> T {
    struct Back(bool);
    impl Drop for Back {
        fn drop(&mut self) {
            UNICODE.set(self.0);
        }
    }
    let _back = Back(UNICODE.replace(unicode));
    f()
}

/// The characters to draw with now.
pub(crate) fn symbology() -> Symbology {
    Symbology {
        unicode: UNICODE.get(),
    }
}

fn int(n: i64) -> Obj {
    Obj::Int(n.into())
}

/// The picture as a `prettyForm`.
pub(crate) fn object(p: &Pict) -> Obj {
    let lines = p.picture.iter().map(|l| Obj::str(l)).collect();
    let mut attributes = vec![
        ("s", Obj::str(&p.s())),
        ("picture", Obj::list(lines)),
        ("baseline", int(p.baseline)),
        ("binding", int(i64::from(p.binding))),
        ("_unicode", Obj::str(&p.s())),
    ];
    if let Some(parts) = &p.func {
        attributes.push(("prettyFunc", object(&parts.0)));
        attributes.push(("prettyArgs", object(&parts.1)));
    }
    Obj::Inst(Instance::new(PRETTY_FORM, Obj::None, attributes))
}

fn is_picture(o: &Obj) -> bool {
    matches!(o, Obj::Inst(i) if i.path().starts_with(PREFIX))
}

fn number(o: &Obj) -> i64 {
    match o {
        Obj::Int(n) => n.as_i64().unwrap_or_else(|| not_ported("this number")),
        o => not_ported(format!("a {} as a baseline or binding", type_name(o))),
    }
}

/// The picture that the object is.
pub(crate) fn picture(o: &Obj) -> Pict {
    let Obj::Inst(i) = o else {
        not_ported(format!("a {} as a picture", type_name(o)));
    };
    if !is_picture(o) {
        not_ported(format!("a {} as a picture", type_name(o)));
    }
    read(i)
}

fn read(i: &Rc<Inst>) -> Pict {
    let text = |o: &Obj| match o {
        Obj::Str(s) => s.to_string(),
        o => not_ported(format!("a {} in a picture", type_name(o))),
    };
    let lines = match i.attr("picture") {
        Obj::List(v) => v.borrow().iter().map(text).collect(),
        o => not_ported(format!("a {} as the lines of a picture", type_name(&o))),
    };
    let func = match (i.find("prettyFunc"), i.find("prettyArgs")) {
        (Some(f), Some(a)) => Some(Box::new((picture(&f), picture(&a)))),
        _ => None,
    };
    let binding = match i.attr("binding") {
        // a stringPict's: see `bound`
        Obj::None => ATOM,
        n => u8::try_from(number(&n)).unwrap_or_else(|_| not_ported("this binding")),
    };
    Pict {
        made_from: Some(text(&i.attr("s"))),
        picture: lines,
        baseline: number(&i.attr("baseline")),
        binding,
        func,
    }
}

/// A picture or a string.
fn item(o: &Obj) -> Pict {
    match o {
        Obj::Str(s) => Pict::from(&**s),
        o => picture(o),
    }
}

/// A picture whose binding is compared with a number: that of a stringPict
/// is None.
fn bound(o: &Obj) -> Pict {
    if let Obj::Inst(i) = o
        && is_picture(o)
        && matches!(i.attr("binding"), Obj::None)
    {
        type_error("'>' not supported between instances of 'NoneType' and 'int'");
    }
    if matches!(o, Obj::Str(_)) {
        raise(
            ErrorKind::AttributeError,
            "'str' object has no attribute 'binding'",
        );
    }
    picture(o)
}

/// `(string, baseline)`
fn pair(p: &Pict) -> Obj {
    Obj::tuple(vec![Obj::str(&p.s()), int(p.baseline)])
}

/// `stringPict.stack(*args)`, where `stringPict.LINE` (`'line'`) is a line.
fn stack(args: &[Obj]) -> Pict {
    let is_line = |o: &Obj| matches!(o, Obj::Str(s) if &**s == "line");
    let widths = args.iter().filter(|o| !is_line(o)).map(|o| item(o).width());
    let Some(width) = widths.max() else {
        raise(ErrorKind::ValueError, "max() iterable argument is empty")
    };
    let line = || Pict::from(symbology().hobj("-", width));
    let all = args
        .iter()
        .map(|o| if is_line(o) { line() } else { item(o) });
    Pict::stack(all.collect())
}

fn next(args: &[Obj]) -> Pict {
    Pict::next(args.iter().map(item).collect())
}

fn method(owner: &str, name: &str, i: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let me = Obj::Inst(i.clone());
    let class = owner.strip_prefix(PREFIX)?;
    let sym = symbology();
    let with_me = |args: &mut Args, first: bool| {
        args.no_more_keywords();
        let mut v = std::mem::take(&mut args.pos);
        v.insert(if first { 0 } else { v.len() }, me.clone());
        v
    };
    // the operands of a method that takes any number of pictures
    let operands =
        |args: &mut Args| -> Vec<Pict> { with_me(args, true).iter().map(bound).collect() };
    Some(match (class, name) {
        (_, "__init__") => {
            let form = class == "prettyForm";
            let (s, baseline, binding, unicode) = if form {
                let [s, baseline, binding, unicode] =
                    args.bind(["s", "baseline", "binding", "unicode"], 1);
                (s, baseline, binding.unwrap_or(int(0)), unicode)
            } else {
                let [s, baseline] = args.bind(["s", "baseline"], 1);
                (s, baseline, Obj::None, None)
            };
            let s = s.expect("required");
            let Obj::Str(text) = &s else {
                raise(ErrorKind::AttributeError, "no attribute 'splitlines'")
            };
            let p = Pict::from(&**text);
            i.set("s", s.clone());
            i.set(
                "picture",
                Obj::list(p.picture.iter().map(|l| Obj::str(l)).collect()),
            );
            i.set("baseline", baseline.unwrap_or(int(0)));
            i.set("binding", binding);
            if form {
                if !matches!(unicode, None | Some(Obj::None)) {
                    crate::ctx::warn_deprecated();
                }
                i.set("_unicode", unicode.filter(Obj::truthy).unwrap_or(s));
            }
            Obj::None
        }
        (_, "height") => int(read(i).height()),
        (_, "width") => int(read(i).width() as i64),
        (_, "right") => pair(&next(&with_me(args, true))),
        (_, "left") => pair(&next(&with_me(args, false))),
        (_, "below") => {
            let p = stack(&with_me(args, true));
            pair(&p.base(read(i).baseline))
        }
        (_, "above") => {
            let p = stack(&with_me(args, false));
            let me = read(i);
            let lines = splitlines(&p.s()).len() as i64;
            pair(&p.base(lines - me.height() + me.baseline))
        }
        (_, "parens") => {
            let [left, right, nougly] = args.bind(["left", "right", "ifascii_nougly"], 0);
            let side = |o: Option<Obj>, default: &str| match o {
                None => default.to_string(),
                Some(Obj::None) => String::new(),
                Some(Obj::Str(s)) => s.to_string(),
                Some(o) => not_ported(format!("a {} as a parenthesis", type_name(&o))),
            };
            let nougly = nougly.is_some_and(|x| x.truthy());
            let (left, right) = (side(left, "("), side(right, ")"));
            pair(&read(i).brackets(sym, &left, &right, nougly))
        }
        (_, "leftslash") => {
            args.bind::<0>([], 0);
            let p = read(i);
            let height = p.baseline.max(p.height() - 1 - p.baseline) * 2 + 1;
            let line = |i: i64| {
                let blanks = |n: i64| " ".repeat(usize::try_from(n).expect("a width"));
                format!("{}{}{}", blanks(height - i - 1), sym.xobj1("/"), blanks(i))
            };
            let slash: Vec<String> = (0..height).map(line).collect();
            let slash = Pict::from(slash.join("\n")).base(height / 2);
            pair(&next(&[object(&slash), me]))
        }
        // (`above` gives a tuple, which has no baseline)
        (_, "root") => {
            args.bind(["n"], 0);
            raise(
                ErrorKind::AttributeError,
                "'tuple' object has no attribute 'baseline'",
            )
        }
        (_, "render") => {
            let mut wrap = true;
            let mut columns = None;
            let mut unicode = sym;
            let (mut has_wrap, mut has_columns) = (false, false);
            for (k, v) in std::mem::take(&mut args.kw) {
                match k.as_str() {
                    // `if kwargs["wrap_line"] is False`
                    "wrap_line" => {
                        has_wrap = true;
                        wrap = !matches!(v, Obj::Bool(false));
                    }
                    "num_columns" => {
                        has_columns = true;
                        columns = (!matches!(v, Obj::None)).then(|| number(&v));
                    }
                    "use_unicode" if v.truthy() => unicode.unicode = true,
                    _ => {}
                }
            }
            // (`kwargs["wrap_line"]`, then `kwargs["num_columns"]`)
            if !has_wrap {
                raise(ErrorKind::KeyError, "'wrap_line'");
            }
            if wrap && !has_columns {
                raise(ErrorKind::KeyError, "'num_columns'");
            }
            Obj::str(&read(i).render(unicode, wrap, columns))
        }
        (_, "terminal_width") => int(0),
        (_, "__str__") => Obj::str(&read(i).text()),
        ("stringPict", "__repr__") => {
            let p = read(i);
            Obj::str(&format!(
                "stringPict({},{})",
                crate::py::repr_str(&p.text()),
                p.baseline
            ))
        }
        ("prettyForm", "__repr__") => {
            let p = read(i);
            Obj::str(&format!(
                "prettyForm({},{},{})",
                crate::py::repr_str(&p.text()),
                p.baseline,
                p.binding
            ))
        }
        (_, "__eq__") => match &args.pos[..] {
            [Obj::Str(s)] => Obj::Bool(read(i).text() == **s),
            [o] if is_picture(o) => Obj::Bool(picture(o).picture == read(i).picture),
            _ => Obj::Bool(false),
        },
        (_, "__len__") => match i.attr("s") {
            Obj::Str(s) => int(s.chars().count() as i64),
            _ => return None,
        },
        (_, "__getitem__") => super::super::eval::subscript(&i.attr("picture"), args.pos.first()?),
        ("prettyForm", "__add__") => object(&Pict::add(sym, operands(args))),
        ("prettyForm", "__mul__") => object(&Pict::mul(sym, operands(args))),
        ("prettyForm", "__truediv__") => {
            let [den, slashed] = args.bind(["den", "slashed"], 1);
            if slashed.is_some_and(|x| x.truthy()) {
                raise(
                    ErrorKind::NotImplementedError,
                    "Can't do slashed fraction yet",
                );
            }
            object(&bound(&me).div(sym, &bound(&den.expect("required"))))
        }
        ("prettyForm", "__pow__") => {
            let [b] = args.bind(["b"], 1);
            object(&bound(&me).pow(sym, &bound(&b.expect("required"))))
        }
        _ => return None,
    })
}

fn property(_owner: &str, name: &str, i: &Rc<Inst>) -> Option<Obj> {
    (name == "unicode").then(|| {
        crate::ctx::warn_deprecated();
        i.attr("_unicode")
    })
}

fn class_method(_owner: &str, name: &str, _cls: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        // (no picture has the `__pretty__` that it asks for)
        "apply" => match &args.pos[..] {
            [_, o, ..] => raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute '__pretty__'", type_name(o)),
            ),
            _ => not_ported("prettyForm.apply without arguments"),
        },
        "next" => pair(&next(&args.pos)),
        "stack" => pair(&stack(&args.pos)),
        "equalLengths" => {
            let [lines] = args.bind(["lines"], 1);
            let lines: Vec<String> = super::items(&lines.expect("required"))
                .iter()
                .map(|l| match l {
                    Obj::Str(s) => s.to_string(),
                    l => not_ported(format!("a {} as a line", type_name(l))),
                })
                .collect();
            let p = Pict::from(lines.join("\n"));
            Obj::list(p.picture.iter().map(|l| Obj::str(l)).collect())
        }
        _ => return None,
    })
}

fn class_value(_owner: &str, name: &str) -> Option<Obj> {
    (name == "simpleFunctions").then(|| {
        let names = ["sin", "cos", "tan"];
        Obj::list(names.iter().map(|s| Obj::str(s)).collect())
    })
}
