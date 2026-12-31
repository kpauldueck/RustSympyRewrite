//! The helpers of SymPy's printers that Python code can call:
//! `sympy.printing.dot`, `conventions`, `gtk` and `pretty_symbology`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated_printing::Precedence;
use crate::printing::dot::{self, Look};
use crate::printing::precedence::{PREC_ADD, PREC_ATOM, PREC_MUL, by_entry, prec_traditional};
use crate::printing::{conventions, pretty_symbology, setting_from_py};

use super::super::eval::{self, Args, index, py_eq, sympify_expr, type_error, type_name};
use super::super::protocol::ObjectArea;
use super::super::pyobj::Obj;
use super::super::{dispatch, routes};
use super::stringpict;

pub(crate) const DOT: ObjectArea = ObjectArea {
    prefix: "sympy.printing.dot.",
    function: dot_function,
    ..ObjectArea::NONE
};

pub(crate) const SYMBOLOGY: ObjectArea = ObjectArea {
    prefix: "sympy.printing.pretty.pretty_symbology.",
    function: symbology,
    ..ObjectArea::NONE
};

pub(crate) const PRECEDENCE: ObjectArea = ObjectArea {
    prefix: "sympy.printing.precedence.",
    function: precedence,
    ..ObjectArea::NONE
};

/// The number a `precedence` is: an int, but for an `UnevaluatedExpr`.
pub(crate) fn number(p: f64) -> Obj {
    match p.fract() == 0.0 {
        true => Obj::Int((p as i64).into()),
        false => Obj::Float(p),
    }
}

/// `precedence_PolyElement(item)`.
fn of_poly_element(item: &Obj) -> Obj {
    let is = |name: &str| dispatch::attribute(item, name).truthy();
    if is("is_generator") {
        return number(f64::from(PREC_ATOM));
    }
    if is("is_ground") {
        let coeff = dispatch::attribute(item, "coeff");
        let c = dispatch::call(&coeff, vec![Obj::Int(1.into())], vec![]);
        let f = dispatch::object("sympy.printing.precedence.precedence", false);
        return dispatch::call(&f, vec![c], vec![]);
    }
    number(f64::from(match is("is_term") {
        true => PREC_MUL,
        false => PREC_ADD,
    }))
}

/// The functions of `sympy.printing.precedence` but `precedence` itself.
fn precedence(path: &str, args: &mut Args) -> Option<Obj> {
    if path.ends_with(".precedence_PolyElement") {
        let [item] = args.bind(["item"], 1);
        return Some(of_poly_element(&item.expect("required")));
    }
    let entry = match path.rsplit('.').next().expect("a name") {
        "precedence_traditional" => None,
        "precedence_Mul" => Some(Precedence::Mul),
        "precedence_Rational" => Some(Precedence::Rational),
        "precedence_Integer" => Some(Precedence::Integer),
        "precedence_Float" => Some(Precedence::Float),
        "precedence_UnevaluatedExpr" => Some(Precedence::UnevaluatedExpr),
        "precedence_FracElement" => Some(Precedence::FracElement),
        _ => return None,
    };
    let [item] = args.bind(["item"], 1);
    let item = item.expect("required");
    if matches!(entry, Some(Precedence::FracElement)) {
        // (`denom` of a domain is a method, which is not 1)
        if !matches!(item, Obj::Domain(_))
            && py_eq(&dispatch::attribute(&item, "denom"), &Obj::Int(1.into()))
        {
            return Some(of_poly_element(&dispatch::attribute(&item, "numer")));
        }
        return Some(number(f64::from(PREC_MUL)));
    }
    Some(match (&item, entry) {
        (Obj::Expr(e), None) => number(prec_traditional(e)),
        (Obj::Expr(e), Some(entry)) => number(by_entry(e, entry)),
        // no class of its MRO is in a table
        (Obj::Domain(_), None) => number(f64::from(PREC_ATOM)),
        (Obj::Bool(_), Some(Precedence::Float)) => number(f64::from(PREC_ATOM)),
        (Obj::Int(_) | Obj::Float(_), Some(Precedence::Float)) => {
            number(by_entry(&sympify_expr(&item), Precedence::Float))
        }
        _ => not_ported(format!("{path} of a {}", type_name(&item))),
    })
}

pub(crate) const CONVENTIONS: ObjectArea = ObjectArea {
    prefix: "sympy.printing.conventions.",
    function: |path, args| {
        (path == "sympy.printing.conventions.requires_partial").then(|| {
            let [e] = args.bind(["expr"], 1);
            match e.expect("required") {
                Obj::Int(_) => raise(
                    ErrorKind::AttributeError,
                    "'int' object has no attribute 'free_symbols'",
                ),
                e => Obj::Bool(conventions::requires_partial(&sympify_expr(&e))),
            }
        })
    },
    ..ObjectArea::NONE
};

pub(crate) const GTK: ObjectArea = ObjectArea {
    prefix: "sympy.printing.gtk.",
    function: |path, args| {
        (path == "sympy.printing.gtk.print_gtk").then(|| {
            args.bind(["x", "start_viewer"], 1);
            // (importing lxml, which is not there)
            raise(ErrorKind::ModuleNotFoundError, "No module named 'lxml'")
        })
    },
    ..ObjectArea::NONE
};

fn text(o: Option<Obj>) -> String {
    match o.expect("required") {
        Obj::Str(s) => s.to_string(),
        o => not_ported(format!("a {} as a string", type_name(&o))),
    }
}

/// `str(o)`.
fn str_of(o: &Obj) -> String {
    let f = dispatch::object("builtins.str", true);
    match dispatch::call(&f, vec![o.clone()], vec![]) {
        Obj::Str(s) => s.to_string(),
        _ => unreachable!("str() gives a string"),
    }
}

// ---------------------------------------------------------------------------
// sympy.printing.dot

/// The items of a dict.
fn pairs(o: &Obj) -> Vec<(Obj, Obj)> {
    match o {
        Obj::Dict(d) => d.borrow().to_vec(),
        o => not_ported(format!("a {} as a style", type_name(o))),
    }
}

/// The items of a dict whose keys are strings, as `"%s"` shows them.
fn attributes(d: &[(Obj, Obj)]) -> Vec<(String, String)> {
    let item = |(k, v): &(Obj, Obj)| match k {
        Obj::Str(k) => (k.to_string(), str_of(v)),
        k => (str_of(k), str_of(v)),
    };
    if d.len() > 1 && d.iter().any(|(k, _)| !matches!(k, Obj::Str(_))) {
        not_ported("sorting attributes that are no strings");
    }
    d.iter().map(item).collect()
}

/// `styleof(expr, styles)`: merges the styles of the classes that `expr` is
/// of, in order.
fn styleof(e: &Obj, styles: &Obj) -> Vec<(Obj, Obj)> {
    let mut style: Vec<(Obj, Obj)> = Vec::new();
    for item in dispatch::iterate(styles) {
        let [class, new] = &dispatch::iterate(&item)[..] else {
            raise(ErrorKind::ValueError, "not a class and its style")
        };
        if !routes::isinstance(e, class) {
            continue;
        }
        for (k, v) in pairs(new) {
            match style.iter_mut().find(|(x, _)| py_eq(x, &k)) {
                Some(x) => x.1 = v,
                None => style.push((k, v)),
            }
        }
    }
    style
}

/// The expression of a function of `sympy.printing.dot`.
fn dot_expr(o: Option<Obj>) -> Expr {
    match o.expect("required") {
        Obj::Expr(e) => e,
        o => not_ported(format!("a graph of a {}", type_name(&o))),
    }
}

/// A `pos`: a tuple of ints.
fn position(pos: Option<Obj>) -> Vec<i64> {
    let get = |o: &Obj| match o {
        Obj::Int(i) => i.as_i64().expect("a position"),
        o => not_ported(format!("a {} in a position", type_name(o))),
    };
    match pos {
        None => vec![],
        Some(Obj::Tuple(v)) => v.iter().map(get).collect(),
        Some(o) => not_ported(format!("a {} as a position", type_name(&o))),
    }
}

/// Runs `f` with what these options make of the graph.
fn with_look<T>(
    styles: Option<Obj>,
    atom: Option<Obj>,
    labelfunc: Option<Obj>,
    repeat: Option<Obj>,
    f: impl FnOnce(&Look) -> T,
) -> T {
    let call = |f: &Obj, e: &Expr| eval::call(f, vec![Obj::Expr(e.clone())], vec![]);
    f(&Look {
        style: &|e| match &styles {
            None => dot::styleof(e),
            Some(styles) => attributes(&styleof(&Obj::Expr(e.clone()), styles)),
        },
        atom: &|e| atom.as_ref().is_some_and(|f| call(f, e).truthy()),
        label: &|e| match &labelfunc {
            None => crate::printing::str_of(e),
            Some(f) => str_of(&call(f, e)),
        },
        repeat: repeat.is_none_or(|r| r.truthy()),
    })
}

/// The functions of `sympy.printing.dot` for an object that is no Basic,
/// such as a list.
fn dot_of_object(name: &str, args: &mut Args) -> Option<Obj> {
    let first = if name == "purestr" { "x" } else { "expr" };
    let o = match args.pos.first() {
        Some(o) => o.clone(),
        None => args.kw.iter().find(|(k, _)| k == first)?.1.clone(),
    };
    if matches!(o, Obj::Expr(_)) {
        return None;
    }
    Some(match name {
        "dotnode" => {
            let names = ["expr", "styles", "labelfunc", "pos", "repeat"];
            let [_, styles, labelfunc, pos, repeat] = args.bind(names, 1);
            let style = styles.map_or(vec![], |styles| attributes(&styleof(&o, &styles)));
            let label = match labelfunc {
                None => str_of(&o),
                Some(f) => str_of(&eval::call(&f, vec![o.clone()], vec![])),
            };
            let repeat = repeat.is_none_or(|r| r.truthy());
            let line = dot::node_line(style, label, str_of(&o), &position(pos), repeat);
            Obj::str(&line)
        }
        "dotedges" if args.pos.len() + args.kw.len() == 1 => Obj::list(vec![]),
        "purestr" => {
            let [_, with_args] = args.bind(["x", "with_args"], 1);
            let text = Obj::str(&str_of(&o));
            match with_args.is_some_and(|w| w.truthy()) {
                true => Obj::tuple(vec![text, Obj::tuple(vec![])]),
                false => text,
            }
        }
        "dotprint" if args.pos.len() + args.kw.len() == 1 => match &o {
            Obj::Entry(e) if eval::basic_class(e).is_some() => {
                raise(ErrorKind::TypeError, "'property' object is not iterable")
            }
            // (its `args` are tuples)
            Obj::Inst(i) if matches!(i.class.name(), "Vector" | "Dyadic") => {
                let text = str_of(&o);
                let node = dot::node_line(vec![], text.clone(), text, &[], true);
                Obj::str(&dot::graph(vec![], &[node], &[]))
            }
            Obj::Inst(i) if i.class.name() != "Cycle" => return None,
            _ => raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'args'", type_name(&o)),
            ),
        },
        _ => return None,
    })
}

fn dot_function(path: &str, args: &mut Args) -> Option<Obj> {
    let name = path.rsplit('.').next().expect("a name");
    if let Some(o) = dot_of_object(name, args) {
        return Some(o);
    }
    Some(match name {
        "styleof" => {
            let [e, styles] = args.bind(["expr", "styles"], 1);
            let e = e.expect("required");
            Obj::dict(match styles {
                Some(styles) => styleof(&e, &styles),
                None if !matches!(e, Obj::Expr(_)) => vec![],
                None => dot::styleof(&dot_expr(Some(e)))
                    .iter()
                    .map(|(k, v)| (Obj::str(k), Obj::str(v)))
                    .collect(),
            })
        }
        "attrprint" => {
            let [d, delimiter] = args.bind(["d", "delimiter"], 1);
            let delimiter = delimiter.map_or(", ".to_string(), |d| text(Some(d)));
            let d = attributes(&pairs(&d.expect("required")));
            Obj::str(&dot::attrprint(d, &delimiter))
        }
        "dotprint" => {
            const NAMES: [&str; 6] = ["expr", "styles", "atom", "maxdepth", "repeat", "labelfunc"];
            // (the others are the style of the graph)
            let given = std::mem::take(&mut args.kw);
            let (kw, kwargs): (Vec<_>, Vec<_>) = given
                .into_iter()
                .partition(|(k, _)| NAMES.contains(&k.as_str()));
            args.kw = kw;
            let [e, styles, atom, maxdepth, repeat, labelfunc] = args.bind(NAMES, 1);
            let kwargs = kwargs
                .iter()
                .map(|(k, v)| (k.clone(), setting_from_py(k, v)))
                .collect();
            let maxdepth = maxdepth.filter(|d| !matches!(d, Obj::None)).map(|d| {
                let d = index(&d).and_then(|i| i.as_i64());
                d.unwrap_or_else(|| not_ported("this maxdepth"))
            });
            let e = dot_expr(e);
            Obj::str(&with_look(styles, atom, labelfunc, repeat, |look| {
                dot::dotprint(&e, maxdepth, look, kwargs)
            }))
        }
        "dotnode" => {
            let names = ["expr", "styles", "labelfunc", "pos", "repeat"];
            let [e, styles, labelfunc, pos, repeat] = args.bind(names, 1);
            let (e, pos) = (dot_expr(e), position(pos));
            Obj::str(&with_look(styles, None, labelfunc, repeat, |look| {
                dot::dotnode(&e, look, &pos)
            }))
        }
        "dotedges" => {
            let [e, atom, pos, repeat] = args.bind(["expr", "atom", "pos", "repeat"], 1);
            let (e, pos) = (dot_expr(e), position(pos));
            let edges = with_look(None, atom, None, repeat, |look| {
                dot::dotedges(&e, look, &pos)
            });
            Obj::list(edges.iter().map(|s| Obj::str(s)).collect())
        }
        "purestr" => {
            let [e, with_args] = args.bind(["x", "with_args"], 1);
            let (s, v) = dot::purestr(&dot_expr(e));
            match with_args.is_some_and(|w| w.truthy()) {
                true => Obj::tuple(vec![
                    Obj::str(&s),
                    Obj::tuple(v.iter().map(|s| Obj::str(s)).collect()),
                ]),
                false => Obj::str(&s),
            }
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------

/// The functions of `sympy.printing.pretty.pretty_symbology`.
fn symbology(path: &str, args: &mut Args) -> Option<Obj> {
    let name = path.rsplit('.').next().expect("a name");
    let fill = |o: Option<Obj>| match o {
        None => ' ',
        o => match &text(o).chars().collect::<Vec<_>>()[..] {
            [c] => *c,
            _ => not_ported("a fillchar that is no character"),
        },
    };
    let number = |o: Option<Obj>| {
        let n = match o.expect("required") {
            Obj::Bool(b) => Some(usize::from(b)),
            o => index(&o).and_then(|i| usize::try_from(i.as_i64()?).ok()),
        };
        n.unwrap_or_else(|| not_ported("this width"))
    };
    let int = |n: usize| Obj::Int((n as i64).into());
    Some(match name {
        "center" => {
            let [s, width, c] = args.bind(["string", "width", "fillchar"], 2);
            let (s, c) = (text(s), fill(c));
            let (left, right) =
                pretty_symbology::center_pad(pretty_symbology::line_width(&s), number(width));
            let pad = |n: usize| c.to_string().repeat(n);
            Obj::str(&format!("{}{s}{}", pad(left), pad(right)))
        }
        "center_pad" => {
            let [w, target, c] = args.bind(["wstring", "wtarget", "fillchar"], 2);
            let c = fill(c).to_string();
            // (only the difference has to be a number)
            let (w, target) = (w.expect("required"), target.expect("required"));
            // `if wstring > wtarget` (a Relational of symbols raises TypeError)
            if dispatch::binary(">", &w, &target).truthy() {
                raise(ErrorKind::ValueError, "not enough space for string");
            }
            let delta = dispatch::binary("-", &target, &w);
            let delta = index(&delta);
            if delta.as_ref().is_some_and(|d| d.is_negative()) {
                raise(ErrorKind::ValueError, "not enough space for string");
            }
            let delta = delta.and_then(|d| d.as_usize());
            let (left, right) =
                pretty_symbology::center_pad(0, delta.unwrap_or_else(|| not_ported("this width")));
            Obj::tuple(vec![Obj::str(&c.repeat(left)), Obj::str(&c.repeat(right))])
        }
        "center_accent" => {
            let [s, accent] = args.bind(["string", "accent"], 2);
            Obj::str(&pretty_symbology::center_accent(&text(s), &text(accent)))
        }
        "pretty_symbol" => {
            let [name, bold] = args.bind(["symb_name", "bold_name"], 1);
            let bold = bold.is_some_and(|b| b.truthy());
            Obj::str(&stringpict::symbology().pretty_symbol(&text(name), bold))
        }
        "pretty_use_unicode" => {
            let [flag] = args.bind(["flag"], 0);
            let now = stringpict::symbology().unicode;
            match flag {
                None | Some(Obj::None) => {}
                Some(flag) if flag.truthy() == now => {}
                Some(_) => not_ported("another alphabet for all that is printed from now on"),
            }
            Obj::Bool(now)
        }
        // (all characters can be written, and that is what is so anyway)
        "pretty_try_use_unicode" => {
            args.bind::<0>([], 0);
            if !stringpict::symbology().unicode {
                not_ported("another alphabet for all that is printed from now on");
            }
            Obj::None
        }
        "is_combining" => {
            let [s] = args.bind(["sym"], 1);
            let s = text(s);
            match s.chars().count() {
                1 => Obj::Bool(pretty_symbology::line_width(&s) == 0),
                n => type_error(format!(
                    "ord() expected a character, but string of length {n} found"
                )),
            }
        }
        "line_width" => {
            let [s] = args.bind(["line"], 1);
            int(pretty_symbology::line_width(&text(s)))
        }
        "vobj" | "hobj" | "xobj" => {
            let second = match name {
                "vobj" => "height",
                "hobj" => "width",
                _ => "length",
            };
            let [s, n] = args.bind(["symb", second], 2);
            let n = match index(&n.expect("required")).and_then(|i| i.as_i64()) {
                Some(n) => usize::try_from(n).unwrap_or(0), // (none is an error, as below it)
                None => not_ported("this length"),
            };
            let (s, look) = (text(s), stringpict::symbology());
            match name {
                "vobj" => Obj::str(&look.vobj(&s, n)),
                "hobj" => Obj::str(&look.hobj(&s, n)),
                _ => match look.pieces(&s, n)[..] {
                    // (`return c1`)
                    [c] => Obj::str(c),
                    ref v => Obj::list(v.iter().map(|c| Obj::str(c)).collect()),
                },
            }
        }
        "xsym" => {
            let [s] = args.bind(["sym"], 1);
            Obj::str(stringpict::symbology().xsym(&text(s)))
        }
        "pretty_atom" => {
            let [s, default, printer] = args.bind(["atom_name", "default", "printer"], 1);
            let (s, look) = (text(s), stringpict::symbology());
            if !matches!(printer, None | Some(Obj::None)) && s == "ImaginaryUnit" {
                not_ported("pretty_atom with a printer");
            }
            match default {
                _ if look.unicode => Obj::str(look.atom_or(&s, "")),
                None | Some(Obj::None) => raise(ErrorKind::KeyError, "'only unicode'"),
                Some(o) => o,
            }
        }
        "annotated" => {
            let [letter] = args.bind(["letter"], 1);
            let letter = text(letter);
            if !matches!(&*letter, "F" | "G") {
                raise(ErrorKind::KeyError, format!("'{letter}'"));
            }
            let (a, b, c, d, picture) = stringpict::symbology().annotated(&letter);
            let mut v: Vec<Obj> = [a, b, c, d].map(|n| int(n as usize)).to_vec();
            v.push(Obj::str(picture));
            Obj::tuple(v)
        }
        "is_subscriptable_in_unicode" => {
            let [s] = args.bind(["subscript"], 1);
            // (the keys of `sub` of one character)
            let known = |c: char| "aeioruvxhklmnpst0123456789+-=()".contains(c);
            Obj::Bool(text(s).chars().all(known))
        }
        "xstr" => {
            crate::ctx::warn_deprecated();
            match &args.pos[..] {
                [] => Obj::str(""),
                [o] => Obj::str(&str_of(o)),
                _ => not_ported("xstr with more than one argument"),
            }
        }
        _ => return None,
    })
}
