//! Python's `pickle`, protocols 2 to 5, and `copy` for SymPy's objects:
//! how `copyreg` takes an object apart ([`reduce`]), the bytes that CPython
//! writes for it ([`dumps`]) and the machine that reads them ([`loads`]).
//!
//! `loads` makes only objects of SymPy and Python's plain values; it never
//! calls another function by name, as Python would.

use rsympy_num::HashMap;
use std::any::Any;
use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Expr, SymbolExtra};
use crate::parsing::anp::{self, ANP};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_name};
use crate::parsing::ext::PyObject;
use crate::parsing::instance::Instance;
use crate::parsing::members;
use crate::parsing::namespace::NsKind;
use crate::parsing::objects::ARRAY;
use crate::parsing::printers;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes_agca::DMF;

use super::required;

const DOMAIN_MATRIX: &str = "sympy.polys.matrices.domainmatrix.DomainMatrix";
const REGISTRY: &str = "sympy.core.singleton.SingletonRegistry";
const REBUILD_UNDEF: &str = "sympy.core.function._rebuild_undef";
const ARRAY_AGAIN: &str = "array._array_reconstructor";
const WARNING: &str = "sympy.utilities.exceptions.SymPyDeprecationWarning";

type Kw = Vec<(String, Obj)>;

/// What `obj.__reduce_ex__(protocol)` says.
struct Reduced {
    how: How,
    args: Vec<Obj>,
    /// The attributes that the new object is given; no state is `None`.
    state: Option<Obj>,
}

enum How {
    /// `cls.__new__(cls, *args, **kwargs)`.
    New(Obj, Kw),
    /// `function(*args)`.
    Call(Obj),
}

fn new(cls: Obj, args: Vec<Obj>) -> Reduced {
    let how = How::New(cls, vec![]);
    let state = None;
    Reduced { how, args, state }
}

fn call_of(f: &str, args: Vec<Obj>) -> Reduced {
    let how = How::Call(dispatch::object(f, false));
    let state = None;
    Reduced { how, args, state }
}

/// The attributes that every object of the class has, as a dict.
fn state_of(o: &Obj, names: &[&str]) -> Obj {
    let value = |n: &&str| (Obj::str(n), dispatch::attribute(o, n));
    Obj::dict(names.iter().map(value).collect())
}

fn facts<'a>(items: impl Iterator<Item = (&'a str, bool)>) -> Kw {
    items.map(|(k, v)| (k.to_string(), Obj::Bool(v))).collect()
}

fn reduce_symbol(e: &Expr, cls: Obj) -> Option<Reduced> {
    let d = e.symbol_data()?;
    let name = Obj::str(&d.name);
    if let Some(SymbolExtra::Pauli { i, label }) = d.extra.as_deref() {
        return Some(new(cls, vec![Obj::Int((*i).into()), Obj::str(label)]));
    }
    if d.extra.is_some() || !d.other_assumptions.is_empty() {
        not_ported(format!("pickling a {}", e.class_name()));
    }
    // (a Wild loses its conditions)
    let mut args = vec![name];
    args.extend(d.dummy_index.map(|i| Obj::Int(i.into())));
    let kw = facts(d.assumptions_orig.iter().map(|(k, v)| (k.name(), *v)));
    let how = How::New(cls, kw);
    let state = None;
    Some(Reduced { how, args, state })
}

fn reduce_expr(o: &Obj, e: &Expr) -> Reduced {
    let path = e.info().path;
    let cls = || dispatch::object(path, true);
    let owner = |name| members::owner(path, name);
    if let Some(name) = e.undef_data() {
        return new(
            Obj::UndefFunction(name.clone()),
            dispatch::iterate(&dispatch::attribute(o, "args")),
        );
    }
    if let Some(symbol) = reduce_symbol(e, cls()) {
        return symbol;
    }
    if let Some(q) = e.as_rational() {
        let parts = [q.numer(), q.denom()].map(|n| Obj::Int(n.clone()));
        let args = match path {
            "sympy.core.numbers.Integer" => parts[..1].to_vec(),
            "sympy.core.numbers.Rational" => parts.to_vec(),
            _ => vec![],
        };
        return new(cls(), args);
    }
    match path {
        "sympy.core.symbol.Str" => return new(cls(), vec![members::attribute(o, "name")]),
        "sympy.core.numbers.Float" => {
            let mpf = dispatch::iterate(&dispatch::attribute(o, "_mpf_"));
            let [sign, Obj::Int(man), exp, bc] = &*mpf else {
                not_ported("pickling a Float that is no number");
            };
            let man = Obj::str(&hex(man));
            let arg = Obj::tuple(vec![sign.clone(), man, exp.clone(), bc.clone()]);
            let precision = dispatch::attribute(o, "_prec");
            let how = How::New(cls(), vec![("precision".to_string(), precision)]);
            let state = None;
            return Reduced {
                how,
                args: vec![arg],
                state,
            };
        }
        "sympy.polys.polytools.Poly" | "sympy.polys.polytools.PurePoly" => {}
        _ if e.python().is_some() => {
            not_ported(format!("pickling a {}", e.class_name()));
        }
        _ => {}
    }
    // (`Singleton.__init__` gives a class these)
    if owner("_instance") == Some(path) {
        return new(cls(), vec![]);
    }
    if owner("__getstate__") != Some("sympy.core.basic.Basic") {
        not_ported(format!("pickling a {}", e.class_name()));
    }
    let args = match owner("__getnewargs__") {
        Some("sympy.core.basic.Basic" | "sympy.geometry.entity.GeometryEntity")
            if owner("__getnewargs_ex__").is_none() =>
        {
            dispatch::iterate(&dispatch::attribute(o, "args"))
        }
        Some("sympy.integrals.integrals.Integral") => {
            let mut args = vec![dispatch::attribute(o, "function")];
            let limits = dispatch::iterate(&dispatch::attribute(o, "limits"));
            args.extend(limits.iter().map(|l| Obj::tuple(dispatch::iterate(l))));
            args
        }
        // (the numbers with a name, whose class says all)
        Some(own) if own.starts_with("sympy.core.numbers.") => vec![],
        _ => not_ported(format!("pickling a {}", e.class_name())),
    };
    new(cls(), args)
}

/// `obj.__reduce_ex__(protocol)`, or what `copyreg` has for it; `None` for a value
/// that `pickle` writes itself.
fn reduce(o: &Obj, protocol: u8) -> Option<Reduced> {
    Some(match o {
        Obj::Expr(e) => reduce_expr(o, e),
        Obj::Entry(e) if e.target == "object:SingletonRegistry" => {
            new(dispatch::object(REGISTRY, true), vec![])
        }
        Obj::UndefFunction(f) => {
            if f.nargs.is_some() || f.imp.is_some() || f.args.is_some() || !f.methods.is_empty() {
                not_ported("pickling a Function with more than assumptions");
            }
            let mut kw = facts(
                f.kwargs
                    .items(false)
                    .into_iter()
                    .map(|(k, v)| (k.name(), v == Some(true))),
            );
            kw.extend(facts(f.attributes.iter().map(|(k, v)| (&**k, *v))));
            if kw.len() > 1 {
                not_ported("pickling a Function with several assumptions: their order");
            }
            let kw = kw.into_iter().map(|(k, v)| (Obj::str(&k), v)).collect();
            call_of(REBUILD_UNDEF, vec![Obj::str(&f.name), Obj::dict(kw)])
        }
        Obj::Matrix(m) => {
            let class = dispatch::attribute(o, "__class__");
            if !m.borrow().cls.is_mutable() {
                let args = dispatch::iterate(&dispatch::attribute(o, "args"));
                return Some(new(class, args));
            }
            let mut made = new(class, vec![]);
            made.state = Some(state_of(o, &["rows", "cols", "_rep"]));
            made
        }
        Obj::Domain(k) if k.is_alg() => {
            const HELD: [&str; 11] = [
                "orig_ext", "ext", "mod", "domain", "dom", "ngens", "symbols", "gens", "unit",
                "zero", "one",
            ];
            let value = |n: &str| (Obj::str(n), dispatch::attribute(o, n));
            let mut held: Vec<_> = HELD.into_iter().map(value).collect();
            // (these three only keep what was worked out before)
            held.extend([
                (Obj::str("_maximal_order"), Obj::None),
                (Obj::str("_discriminant"), Obj::None),
                (Obj::str("_nilradicals_mod_p"), Obj::dict(vec![])),
            ]);
            let mut made = new(dispatch::object(&type_path(o), true), vec![]);
            made.state = Some(Obj::dict(held));
            made
        }
        Obj::Printer(p) if p.python.is_none() && printers::is_plain(p.class) => {
            let mut made = new(dispatch::object(p.class, true), vec![]);
            made.state = Some(members::attribute(o, "__dict__"));
            made
        }
        Obj::Domain(_) => {
            let path = type_path(o);
            const PLAIN: [&str; 7] = [
                "sympy.polys.domains.integerring.IntegerRing",
                "sympy.polys.domains.rationalfield.RationalField",
                "sympy.polys.domains.pythonintegerring.PythonIntegerRing",
                "sympy.polys.domains.pythonrationalfield.PythonRationalField",
                "sympy.polys.domains.expressiondomain.ExpressionDomain",
                "sympy.polys.domains.expressionrawdomain.ExpressionRawDomain",
                "sympy.polys.domains.gaussiandomains.GaussianIntegerRing",
            ];
            if !PLAIN.contains(&&*path) {
                not_ported(format!("pickling a {path}"));
            }
            new(dispatch::object(&path, true), vec![])
        }
        Obj::Dmp(_) => {
            let args = ["to_list", "dom", "lev"].map(|n| match n {
                "to_list" => dispatch::method(o, n, vec![], vec![]),
                n => dispatch::attribute(o, n),
            });
            let state = ["_rep", "dom", "lev"]
                .map(Obj::str)
                .into_iter()
                .zip(args.clone());
            let mut made = new(dispatch::object(&type_path(o), true), args.to_vec());
            made.state = Some(Obj::tuple(vec![Obj::None, Obj::dict(state.collect())]));
            made
        }
        Obj::Elem(e) if e.0.is_qq() => {
            let parts = ["numerator", "denominator"].map(|n| dispatch::attribute(o, n));
            call_of(&type_path(o), parts.to_vec())
        }
        Obj::Order(_) => {
            let path = type_path(o);
            if !["LexOrder", "GradedLexOrder", "ReversedGradedLexOrder"]
                .iter()
                .any(|n| path.ends_with(&format!(".{n}")))
            {
                not_ported(format!("pickling a {path}"));
            }
            new(dispatch::object(&path, true), vec![])
        }
        Obj::Inst(i) if i.is(ARRAY) => reduce_array(i, protocol),
        Obj::Elem(e) if e.0.is_alg() => return reduce(&anp::of_element(o)?, protocol),
        Obj::Inst(i) => reduce_instance(o, i),
        Obj::Py(p) if p.as_any().is::<Registry>() => new(dispatch::object(REGISTRY, true), vec![]),
        Obj::Py(p) if p.class() == DOMAIN_MATRIX => {
            let rep = dispatch::attribute(o, "rep");
            let format = dispatch::attribute(&rep, "fmt");
            let items = if matches!(format, Obj::Str(s) if &*s == "sparse") {
                dispatch::call(&dispatch::object("builtins.dict", true), vec![rep], vec![])
            } else {
                dispatch::method(o, "to_list", vec![], vec![])
            };
            let rest = ["shape", "domain"].map(|n| dispatch::attribute(o, n));
            call_of(DOMAIN_MATRIX, std::iter::once(items).chain(rest).collect())
        }
        Obj::Py(p) if p.class() == ANP => {
            let parts = ["to_list", "mod_to_list"];
            let mut args = parts
                .map(|n| dispatch::method(o, n, vec![], vec![]))
                .to_vec();
            args.push(dispatch::attribute(o, "dom"));
            call_of(ANP, args)
        }
        Obj::Py(p) if p.class() == DMF => {
            let mut made = new(dispatch::object(DMF, true), vec![]);
            made.state = Some(state_of(o, &["num", "den", "lev", "dom"]));
            made
        }
        _ => return None,
    })
}

fn type_path(o: &Obj) -> String {
    members::path_of(o).unwrap_or_else(|| not_ported(format!("pickling a {}", type_name(o))))
}

/// `array.__reduce_ex__(protocol)`.
fn reduce_array(i: &Rc<Instance>, protocol: u8) -> Reduced {
    let code = i.get("typecode");
    let items = i.base();
    if protocol < 3 {
        return call_of(ARRAY, vec![code, items]);
    }
    // (the names that CPython has for how the machine writes numbers)
    let (format, size) = match &code {
        Obj::Str(s) if &**s == "L" => (10, 8),
        Obj::Str(s) if &**s == "i" => (8, 4),
        _ => not_ported("pickling an array of this kind"),
    };
    let number = |o: &Obj| match o {
        Obj::Int(n) => n
            .as_i64()
            .unwrap_or_else(|| not_ported("pickling a large number")),
        _ => not_ported("pickling an array of what is no int"),
    };
    let items = dispatch::iterate(&items);
    let bytes: Vec<u8> = items
        .iter()
        .flat_map(|o| number(o).to_le_bytes()[..size].to_vec())
        .collect();
    let class = dispatch::object(ARRAY, true);
    let args = vec![
        class,
        code,
        Obj::Int(format.into()),
        Obj::Bytes(bytes.into()),
    ];
    call_of(ARRAY_AGAIN, args)
}

/// `array._array_reconstructor(cls, typecode, format, items)`.
fn array_again(args: &[Obj]) -> Obj {
    let [_, code, Obj::Int(format), Obj::Bytes(items)] = args else {
        broken()
    };
    let items: Vec<Obj> = match format.as_i64() {
        Some(10) if items.len() % 8 == 0 => (items.chunks(8))
            .map(|c| i64::from_le_bytes(c.try_into().expect("eight")).into())
            .collect::<Vec<Int>>(),
        Some(8) if items.len() % 4 == 0 => (items.chunks(4))
            .map(|c| i64::from(i32::from_le_bytes(c.try_into().expect("four"))).into())
            .collect(),
        _ => not_ported("reading an array of this kind"),
    }
    .into_iter()
    .map(Obj::Int)
    .collect();
    if items
        .iter()
        .any(|n| matches!(n, Obj::Int(n) if n.is_negative()))
        && matches!(format.as_i64(), Some(10))
    {
        not_ported("reading an array of large numbers");
    }
    made_array(code, Obj::list(items))
}

fn made_array(code: &Obj, items: Obj) -> Obj {
    Obj::Inst(Instance::new(
        ARRAY,
        items,
        vec![("typecode", code.clone())],
    ))
}

fn reduce_instance(o: &Obj, i: &Rc<Instance>) -> Reduced {
    let path = i.path();
    let state = || {
        let held = i.attributes();
        let held: Vec<_> = held.into_iter().map(|(k, v)| (Obj::str(&k), v)).collect();
        (!held.is_empty()).then(|| Obj::dict(held))
    };
    if path == WARNING {
        let names = [
            "message",
            "deprecated_since_version",
            "active_deprecations_target",
        ];
        let args = names.map(|n| dispatch::attribute(o, n));
        return call_of(&format!("{WARNING}._new"), args.to_vec());
    }
    if members::inherits(path, "builtins.BaseException") {
        let mut made = call_of(path, i.args());
        made.state = state();
        return made;
    }
    let own = |name| members::owner(path, name).filter(|c| *c != "builtins.object");
    let args = match own("__getnewargs__") {
        None => vec![],
        Some(_) if path == "sympy.combinatorics.free_groups.FreeGroup" => {
            return new(i.class(), vec![i.get("symbols")]);
        }
        Some(_) if path == "sympy.polys.monomials.MonomialOps" => vec![i.get("ngens")],
        Some("sympy.core.basic.Basic" | "sympy.geometry.entity.GeometryEntity")
            if i.attributes().is_empty() =>
        {
            return new(i.class(), i.args());
        }
        Some("sympy.core.logic.Logic") => dispatch::iterate(&dispatch::attribute(o, "args")),
        Some(_) => not_ported(format!("pickling a {path}")),
    };
    let slots = match path {
        "sympy.polys.monomials.Monomial" => Some(["exponents", "gens"].as_slice()),
        _ => None,
    };
    let plain = [
        "__reduce__",
        "__reduce_ex__",
        "__getstate__",
        "__getnewargs_ex__",
    ];
    if slots.is_none() && plain.iter().any(|n| own(n).is_some())
        || !matches!(i.base(), Obj::None)
        || !path.starts_with("sympy.")
    {
        not_ported(format!("pickling a {path}"));
    }
    let mut made = new(i.class(), args);
    made.state = slots.map_or_else(state, |names| Some(state_of(o, names)));
    made
}

// ---------------------------------------------------------------------------
// the same object again

/// `copy.copy(S)`: another object of the class of `S`, with all that `S` has.
struct Registry;

impl PyObject for Registry {
    fn class(&self) -> &'static str {
        REGISTRY
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        not_ported("writing a copy of S")
    }

    fn eq(&self, _: &Obj) -> bool {
        not_ported("comparing a copy of S")
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        Some(members::attribute(
            &dispatch::object("sympy.S", false),
            name,
        ))
    }
}

/// `cls.__new__(cls, *args, **kwargs)`, ready for its state.
fn make(cls: &Obj, args: Vec<Obj>, kw: Kw, stateful: bool) -> Obj {
    let path = match cls {
        Obj::Entry(e) if e.kind == NsKind::Type => e.target,
        Obj::UndefFunction(_) => return dispatch::call(cls, args, kw),
        _ => not_ported("unpickling an object of a class of this kind"),
    };
    let safe = path.starts_with("sympy.");
    if !safe {
        not_ported(format!("unpickling a {path}"));
    }
    if path == REGISTRY {
        return Obj::Py(Rc::new(Registry));
    }
    let bare = stateful && args.is_empty() && kw.is_empty();
    let printer = printers::is_plain(path);
    if bare && !printer
        || path == "sympy.core.logic.Logic"
        || path == "sympy.polys.monomials.MonomialOps"
    {
        return Obj::Inst(Instance::bare(path));
    }
    dispatch::call(cls, args, kw)
}

/// `function(*args)`, for the functions that a pickle of SymPy's names.
fn apply(f: &Obj, args: Vec<Obj>) -> Obj {
    let Obj::Entry(e) = f else {
        not_ported("unpickling the call of another object");
    };
    if e.target == REBUILD_UNDEF {
        let mut args = Args {
            name: "_rebuild_undef".to_string(),
            pos: args,
            kw: vec![],
        };
        let [name, kw] = args.bind(["name", "kwargs"], 2).map(required);
        let function = dispatch::object("sympy.core.function.Function", true);
        return dispatch::call(&function, vec![name], keywords(&kw));
    }
    if let Some(class) = e.target.strip_suffix("._new")
        && class == WARNING
    {
        let mut args = Args {
            name: "_new".to_string(),
            pos: args,
            kw: vec![],
        };
        let names = [
            "message",
            "deprecated_since_version",
            "active_deprecations_target",
        ];
        let [message, version, target] = args.bind(names, 3).map(required);
        let kw = [(names[1], version), (names[2], target)];
        let kw = kw.map(|(k, v)| (k.to_string(), v)).to_vec();
        return dispatch::call(&dispatch::object(WARNING, true), vec![message], kw);
    }
    match (e.target, args.as_slice()) {
        (ARRAY_AGAIN, args) => return array_again(args),
        (ARRAY, [code, items @ Obj::List(_)]) => {
            return made_array(code, Obj::list(dispatch::iterate(items)));
        }
        _ => {}
    }
    let known = members::is_class(e.target) && e.target.starts_with("sympy.")
        || matches!(e.target, "builtins.set" | "builtins.frozenset");
    if !known {
        not_ported(format!("unpickling a call of {}", e.target));
    }
    dispatch::call(&dispatch::object(e.target, true), args, vec![])
}

fn keywords(kw: &Obj) -> Kw {
    let Obj::Dict(d) = kw else {
        not_ported("unpickling keywords that are no dict");
    };
    let name = |k: &Obj| match k {
        Obj::Str(s) => s.to_string(),
        _ => not_ported("unpickling keywords that are no text"),
    };
    d.borrow()
        .iter()
        .map(|(k, v)| (name(k), v.clone()))
        .collect()
}

/// `obj` with this state; a new object where what [`make`] gave was only its
/// place.
fn with_state(o: &Obj, state: &Obj) -> Obj {
    if let Obj::Dmp(_) = o {
        // (`DMP.__new__` was given all of it)
        return o.clone();
    }
    if let Obj::Printer(p) = o {
        let settings = dispatch::subscript(state, &Obj::str("_settings"));
        printers::set_attribute(p, "_settings", settings);
        return o.clone();
    }
    let Obj::Inst(i) = o else {
        if matches!(state, Obj::Dict(d) if d.borrow().is_empty()) {
            return o.clone();
        }
        not_ported(format!("unpickling the state of a {}", type_name(o)));
    };
    let mut state = keywords(state);
    let path = i.path();
    let mut take = |name: &str| {
        let at = state.iter().position(|(k, _)| k == name);
        at.map(|at| state.remove(at).1)
            .unwrap_or_else(|| not_ported(format!("unpickling a {path} without {name}")))
    };
    let class = dispatch::object(path, true);
    match path {
        "sympy.matrices.dense.MutableDenseMatrix" | "sympy.matrices.sparse.MutableSparseMatrix" => {
            let rep = take("_rep");
            let dense = dispatch::method(&rep, "to_Matrix", vec![], vec![]);
            dispatch::call(&class, vec![dense], vec![])
        }
        "sympy.polys.monomials.Monomial" => {
            dispatch::call(&class, vec![take("exponents"), take("gens")], vec![])
        }
        "sympy.polys.polyclasses.DMF" => {
            let parts = Obj::tuple(vec![take("num"), take("den")]);
            dispatch::call(&class, vec![parts, take("dom"), take("lev")], vec![])
        }
        "sympy.polys.domains.algebraicfield.AlgebraicField" => {
            dispatch::call(&class, vec![take("domain"), take("ext")], vec![])
        }
        _ => {
            for (k, v) in state {
                i.set(&k, v);
            }
            o.clone()
        }
    }
}

/// `copy.copy(obj)` and `copy.deepcopy(obj)` for an object that Python's
/// `copy` has no rule of its own for; `part` copies what it holds.
pub(in crate::parsing) fn copied(o: &Obj, part: &dyn Fn(&Obj) -> Obj) -> Obj {
    let Some(r) = reduce(o, 4) else {
        not_ported(format!("copying a {}", type_name(o)));
    };
    let args = r.args.iter().map(part).collect();
    let made = match r.how {
        How::New(cls, kw) => make(&cls, args, kw, r.state.is_some()),
        How::Call(f) => apply(&f, args),
    };
    match r.state {
        Some(state) => with_state(&made, &part(&state)),
        None => made,
    }
}

// ---------------------------------------------------------------------------
// writing

/// What the memo knows an object by.
#[derive(PartialEq, Eq, Hash)]
enum Key {
    Text(String),
    Named(&'static str),
    Expr(Expr),
    At(usize),
}

struct Pickler {
    protocol: u8,
    out: Vec<u8>,
    memo: HashMap<Key, usize>,
    /// How many objects the memo has, also those that never come again.
    count: usize,
    /// Where the frame at hand begins.
    frame: usize,
    /// The objects of [`Key::At`], which must not go before the answer does.
    kept: Vec<Obj>,
}

const FRAME: usize = 64 * 1024;

impl Pickler {
    fn new(protocol: u8) -> Pickler {
        let mut out = vec![0x80, protocol];
        if protocol >= 4 {
            out.extend([0; 9]);
        }
        let (memo, kept) = (HashMap::default(), vec![]);
        Pickler {
            protocol,
            out,
            memo,
            count: 0,
            frame: 2,
            kept,
        }
    }

    fn close_frame(&mut self) {
        let size = self.out.len() - self.frame - 9;
        let head = &mut self.out[self.frame..self.frame + 9];
        head[0] = 0x95;
        head[1..].copy_from_slice(&(size as u64).to_le_bytes());
    }

    fn finish(mut self) -> Vec<u8> {
        self.out.push(b'.');
        if self.protocol >= 4 {
            self.close_frame();
        }
        self.out
    }

    fn put(&mut self, key: Option<Key>) {
        let n = self.count;
        self.count += 1;
        if let Some(key) = key {
            self.memo.insert(key, n);
        }
        match n {
            _ if self.protocol >= 4 => self.out.push(0x94),
            0..256 => self.out.extend([b'q', n as u8]),
            _ => {
                self.out.push(b'r');
                self.out.extend((n as u32).to_le_bytes());
            }
        }
    }

    /// Writes where the object was before, if it was.
    fn seen(&mut self, key: &Key) -> bool {
        let Some(&n) = self.memo.get(key) else {
            return false;
        };
        if n < 256 {
            self.out.extend([b'h', n as u8]);
        } else {
            self.out.push(b'j');
            self.out.extend((n as u32).to_le_bytes());
        }
        true
    }

    /// A text; one with a key is the same object wherever it comes.
    fn text(&mut self, s: &str, shared: bool) {
        let key = Key::Text(s.to_string());
        if shared && self.seen(&key) {
            return;
        }
        if s.len() < 256 && self.protocol >= 4 {
            self.out.extend([0x8c, s.len() as u8]);
        } else if s.len() < FRAME {
            self.out.push(b'X');
            self.out.extend((s.len() as u32).to_le_bytes());
        } else {
            not_ported("pickling a long text");
        }
        self.out.extend(s.as_bytes());
        self.put(shared.then_some(key));
    }

    /// `module.qualname` in the form of protocols 2 and 3.
    fn line(&mut self, module: &str, name: &str) {
        let module = match module {
            "builtins" if self.protocol < 3 => "__builtin__",
            module => module,
        };
        self.out.extend(format!("c{module}\n{name}\n").as_bytes());
    }

    fn global(&mut self, target: &'static str) {
        if self.seen(&Key::Named(target)) {
            return;
        }
        let (mut module, _) = target.rsplit_once('.').expect("a dotted name");
        while members::is_class(module) {
            module = module.rsplit_once('.').expect("a module").0;
        }
        let name = &target[module.len() + 1..];
        if self.protocol >= 4 {
            // (the class `array` has texts of its own for its names)
            self.text(module, target != ARRAY);
            self.text(name, target != ARRAY);
            self.out.push(0x93);
        } else if let Some((class, name)) = name.split_once('.') {
            self.line("builtins", "getattr");
            not_ported(format!(
                "pickling {class}.{name} with protocol {}",
                self.protocol
            ));
        } else {
            self.line(module, name);
        }
        self.put(Some(Key::Named(target)));
    }

    fn int(&mut self, n: &Int) {
        let small = n.as_i64().filter(|n| i32::try_from(*n).is_ok());
        match small {
            Some(n @ 0..256) => self.out.extend([b'K', n as u8]),
            Some(n @ 256..65536) => {
                self.out.push(b'M');
                self.out.extend((n as u16).to_le_bytes());
            }
            Some(n) => {
                self.out.push(b'J');
                self.out.extend((n as i32).to_le_bytes());
            }
            None => {
                let bytes = twos_complement(n);
                if bytes.len() > 255 {
                    not_ported("pickling a large integer");
                }
                self.out.extend([0x8a, bytes.len() as u8]);
                self.out.extend(bytes);
            }
        }
    }

    /// A tuple; with a key if it can come again.
    fn tuple(&mut self, items: &[Obj], key: Option<Key>) {
        if items.is_empty() {
            return self.out.push(b')');
        }
        if items.len() > 3 {
            self.out.push(b'(');
        }
        items.iter().for_each(|x| self.save(x));
        self.out.push(match items.len() {
            1 => 0x85,
            2 => 0x86,
            3 => 0x87,
            _ => b't',
        });
        self.put(key);
    }

    fn dict(&mut self, items: &[(Obj, Obj)], key: Option<Key>) {
        self.out.push(b'}');
        self.put(key);
        if let [(k, v)] = items {
            self.save(k);
            self.save(v);
            return self.out.push(b's');
        }
        for part in items.chunks(1000) {
            self.out.push(b'(');
            for (k, v) in part {
                self.save(k);
                self.save(v);
            }
            self.out.push(b'u');
        }
    }

    fn list(&mut self, items: &[Obj], key: Option<Key>) {
        self.out.push(b']');
        self.put(key);
        if let [x] = items {
            self.save(x);
            return self.out.push(b'a');
        }
        for part in items.chunks(1000) {
            self.out.push(b'(');
            part.iter().for_each(|x| self.save(x));
            self.out.push(b'e');
        }
    }

    fn set(&mut self, o: &Obj, key: Key) {
        let items = dispatch::iterate(o);
        let frozen = matches!(o, Obj::FrozenSet(_));
        if self.protocol < 4 {
            self.global(if frozen {
                "builtins.frozenset"
            } else {
                "builtins.set"
            });
            self.list(&items, None);
            self.out.push(0x85);
            self.put(None);
            self.out.push(b'R');
            return self.put(Some(key));
        }
        if frozen {
            self.out.push(b'(');
            items.iter().for_each(|x| self.save(x));
            self.out.push(0x91);
            return self.put(Some(key));
        }
        self.out.push(0x8f);
        self.put(Some(key));
        for part in items.chunks(1000) {
            self.out.push(b'(');
            part.iter().for_each(|x| self.save(x));
            self.out.push(0x90);
        }
    }

    fn at(&mut self, o: &Obj, at: usize) -> Key {
        self.kept.push(o.clone());
        Key::At(at)
    }

    fn save(&mut self, o: &Obj) {
        self.value(o);
        if self.protocol >= 4 && self.out.len() - self.frame - 9 >= FRAME {
            self.close_frame();
            self.frame = self.out.len();
            self.out.extend([0; 9]);
        }
    }

    fn value(&mut self, o: &Obj) {
        let at = match o {
            Obj::Tuple(t) => Rc::as_ptr(t).addr(),
            Obj::List(l) => Rc::as_ptr(l).addr(),
            Obj::Dict(d) => Rc::as_ptr(d).addr(),
            Obj::Set(s) | Obj::FrozenSet(s) => Rc::as_ptr(s).addr(),
            Obj::Inst(i) => Rc::as_ptr(i).addr(),
            Obj::Matrix(m) => Rc::as_ptr(m).addr(),
            Obj::Dmp(d) => Rc::as_ptr(d).addr(),
            _ => 0,
        };
        let key = match o {
            // (SymPy's cache makes one object of two that are equal, but
            // for Floats)
            Obj::Expr(e) if !e.is_Float() => Some(Key::Expr(e.clone())),
            Obj::Entry(e) if e.target == "object:SingletonRegistry" => Some(Key::Named("S")),
            Obj::UndefFunction(f) => Some(Key::Text(format!("{}\n{:?}", f.name, f.kwargs))),
            Obj::Domain(_) | Obj::Order(_) => Some(Key::Text(format!("\n{}", type_path(o)))),
            _ if at != 0 => Some(self.at(o, at)),
            _ => None,
        };
        if key.as_ref().is_some_and(|k| self.seen(k)) {
            return;
        }
        match o {
            Obj::None => self.out.push(b'N'),
            Obj::Bool(b) => self.out.push(if *b { 0x88 } else { 0x89 }),
            Obj::Int(n) => self.int(n),
            Obj::Float(x) => {
                self.out.push(b'G');
                self.out.extend(x.to_be_bytes());
            }
            Obj::Str(s) => self.text(s, true),
            Obj::Bytes(b) if self.protocol >= 3 && b.len() < 256 => {
                self.out.extend([b'C', b.len() as u8]);
                self.out.extend(&**b);
                self.put(None);
            }
            Obj::Tuple(t) => self.tuple(t, key),
            Obj::List(l) => self.list(&l.borrow(), key),
            Obj::Dict(d) => self.dict(&d.borrow(), key),
            Obj::Set(_) | Obj::FrozenSet(_) => self.set(o, key.expect("made above")),
            Obj::Entry(e) if e.kind == NsKind::Type || e.target != "object:SingletonRegistry" => {
                self.global(e.target);
            }
            o => {
                let Some(r) = reduce(o, self.protocol) else {
                    not_ported(format!("pickling a {}", type_name(o)));
                };
                self.reduced(r, key);
            }
        }
    }

    fn reduced(&mut self, r: Reduced, key: Option<Key>) {
        // (the digits of a Float are a new text each time)
        match r.how {
            How::New(cls, kw) if kw.is_empty() => {
                self.save(&cls);
                self.tuple(&r.args, None);
                self.out.push(0x81);
            }
            How::New(cls, kw) => {
                let kw: Vec<_> = kw.into_iter().map(|(k, v)| (Obj::str(&k), v)).collect();
                if self.protocol >= 4 {
                    self.save(&cls);
                    self.tuple(&r.args, None);
                    self.dict(&kw, None);
                    self.out.push(0x92);
                } else {
                    self.partial(&cls, &r.args, &kw);
                }
            }
            How::Call(f) => {
                match &f {
                    Obj::Entry(e) if e.target.ends_with("._new") => self.class_method(e.target),
                    f => self.save(f),
                }
                self.tuple(&r.args, None);
                self.out.push(b'R');
            }
        }
        self.put(key);
        if let Some(state) = r.state {
            self.save(&state);
            self.out.push(b'b');
        }
    }

    /// `cls.name`, a class method: `getattr(cls, 'name')`.
    fn class_method(&mut self, target: &str) {
        let (class, name) = target.rsplit_once('.').expect("a dotted name");
        self.global("builtins.getattr");
        self.tuple(&[dispatch::object(class, true), Obj::str(name)], None);
        self.out.push(b'R');
        self.put(None);
    }

    /// `functools.partial(cls.__new__, cls, *args, **kwargs)()`.
    fn partial(&mut self, cls: &Obj, args: &[Obj], kw: &[(Obj, Obj)]) {
        let Obj::Entry(c) = cls else {
            not_ported("pickling an object of a class of this kind");
        };
        self.global("functools.partial");
        let new = crate::py::intern(&format!("{}.__new__", c.target));
        if !self.seen(&Key::Named(new)) {
            self.global("builtins.getattr");
            let (module, name) = c.target.rsplit_once('.').expect("a dotted name");
            self.line(module, name);
            self.text("__new__", true);
            self.out.push(0x86);
            self.out.push(b'R');
            self.put(Some(Key::Named(new)));
        }
        self.out.push(0x85);
        self.put(None);
        self.out.push(b'R');
        self.put(None);
        self.out.push(b'(');
        self.seen(&Key::Named(new));
        let all: Vec<Obj> = std::iter::once(cls).chain(args).cloned().collect();
        self.tuple(&all, None);
        self.dict(kw, None);
        self.out.push(b'N');
        self.out.push(b't');
        self.put(None);
        self.out.push(b'b');
        self.out.extend(b")R");
    }
}

/// The byte `i` of a number that is not negative, the lowest first.
fn byte(n: &Int, i: u64) -> u8 {
    (0..8).fold(0, |b, k| b | u8::from(n.bit(8 * i + k)) << k)
}

/// `hex(n)[2:]`.
fn hex(n: &Int) -> String {
    let digits = (0..n.bit_length().div_ceil(8)).rev();
    let digits: String = digits.map(|i| format!("{:02x}", byte(n, i))).collect();
    let short = digits.trim_start_matches('0');
    (if short.is_empty() { "0" } else { short }).to_string()
}

/// `n` as signed little-endian bytes, as few as it takes.
fn twos_complement(n: &Int) -> Vec<u8> {
    let len = n.bit_length() / 8 + 1;
    let all = &Int::from(256).pow(len) + n;
    let mut bytes: Vec<u8> = (0..len).map(|i| byte(&all, i)).collect();
    if let [.., a, 0xff] = &*bytes
        && a & 0x80 != 0
    {
        bytes.pop();
    }
    bytes
}

/// The number that [`twos_complement`] writes so.
fn signed(bytes: &[u8]) -> Int {
    let base = Int::from(256);
    let n = bytes.iter().rev().fold(Int::from(0), |n, b| {
        &(&n * &base) + &Int::from(i64::from(*b))
    });
    match bytes.last() {
        Some(b) if b & 0x80 != 0 => &n - &base.pow(bytes.len() as u64),
        _ => n,
    }
}

/// `pickle.dumps(obj, protocol)`.
fn dumps(o: &Obj, protocol: i64) -> Vec<u8> {
    let protocol = if protocol < 0 { 5 } else { protocol };
    if protocol > 5 {
        raise(ErrorKind::ValueError, "pickle protocol must be <= 5");
    }
    if protocol < 2 {
        let basic =
            matches!(o, Obj::Inst(i) if members::inherits(i.path(), "sympy.core.basic.Basic"));
        if basic || matches!(o, Obj::Expr(_)) {
            raise(
                ErrorKind::NotImplementedError,
                "Only pickle protocol 2 or higher is supported by SymPy",
            );
        }
        not_ported("pickling with protocol 0 or 1");
    }
    let mut p = Pickler::new(protocol as u8);
    p.save(o);
    p.finish()
}

// ---------------------------------------------------------------------------
// reading

#[derive(Clone)]
enum Value {
    Obj(Obj),
    Mark,
    /// `functools.partial(function, *args, **kwargs)`.
    Partial(Obj, Vec<Obj>, Kw),
}

struct Unpickler<'a> {
    bytes: &'a [u8],
    at: usize,
    stack: Vec<Value>,
    memo: HashMap<usize, Value>,
}

fn broken() -> ! {
    not_ported("reading a pickle that is not whole")
}

impl Unpickler<'_> {
    fn take(&mut self, n: usize) -> &[u8] {
        let part = self
            .at
            .checked_add(n)
            .and_then(|end| self.bytes.get(self.at..end));
        self.at += n;
        part.unwrap_or_else(|| broken())
    }

    /// A little-endian number of so many bytes.
    fn size(&mut self, n: usize) -> usize {
        let bytes = self.take(n);
        bytes.iter().rev().fold(0, |a, b| a << 8 | usize::from(*b))
    }

    fn line(&mut self) -> String {
        let end = self.bytes[self.at..].iter().position(|b| *b == b'\n');
        let n = end.unwrap_or_else(|| broken());
        let line = String::from_utf8_lossy(self.take(n)).to_string();
        self.at += 1;
        line
    }

    fn text(&mut self, n: usize) {
        let s = std::str::from_utf8(self.take(n)).unwrap_or_else(|_| broken());
        let s = Obj::str(s);
        self.push(s);
    }

    fn push(&mut self, o: Obj) {
        self.stack.push(Value::Obj(o));
    }

    fn pop(&mut self) -> Obj {
        match self.stack.pop() {
            Some(Value::Obj(o)) => o,
            _ => broken(),
        }
    }

    fn popped(&mut self, n: usize) -> Vec<Obj> {
        let mut items: Vec<_> = (0..n).map(|_| self.pop()).collect();
        items.reverse();
        items
    }

    fn after_mark(&mut self) -> Vec<Obj> {
        let mark = self.stack.iter().rposition(|v| matches!(v, Value::Mark));
        let mark = mark.unwrap_or_else(|| broken());
        let items = self.popped(self.stack.len() - mark - 1);
        self.stack.pop();
        items
    }

    fn remember(&mut self, n: usize) {
        let v = self.stack.last().cloned().unwrap_or_else(|| broken());
        self.memo.insert(n, v);
    }

    fn recall(&mut self, n: usize) {
        let v = self.memo.get(&n).cloned().unwrap_or_else(|| broken());
        self.stack.push(v);
    }

    fn global(&mut self, module: &str, name: &str) {
        let module = match module {
            "__builtin__" => "builtins",
            module => module,
        };
        let target = format!("{module}.{name}");
        let known = module.starts_with("sympy.")
            || matches!(
                &*target,
                "builtins.set"
                    | "builtins.frozenset"
                    | "builtins.getattr"
                    | "builtins.str"
                    | "functools.partial"
                    | ARRAY
                    | ARRAY_AGAIN
            );
        if !known {
            not_ported(format!("unpickling {target}"));
        }
        self.push(dispatch::object(&target, members::is_class(&target)));
    }

    /// Has the memo know another object that stands for this one.
    fn replace(&mut self, old: &Obj, new: &Obj) {
        for v in self.memo.values_mut() {
            let same = match (&*v, old) {
                (Value::Obj(Obj::Inst(a)), Obj::Inst(b)) => Rc::ptr_eq(a, b),
                (Value::Obj(Obj::Set(a)), Obj::Set(b)) => Rc::ptr_eq(a, b),
                _ => false,
            };
            if same {
                *v = Value::Obj(new.clone());
            }
        }
    }

    /// Adds to the list or dict below.
    fn add(&mut self, items: Vec<Obj>) {
        let Some(Value::Obj(o)) = self.stack.last_mut() else {
            broken();
        };
        match o {
            Obj::List(l) => l.borrow_mut().extend(items),
            Obj::Dict(_) => {
                for pair in items.chunks(2) {
                    let [k, v] = pair else { broken() };
                    dispatch::set_subscript(o, k, v);
                }
            }
            _ => not_ported(format!("unpickling more items for a {}", type_name(o))),
        }
    }

    fn reduce(&mut self) {
        let args = dispatch::iterate(&self.pop());
        let made = match self.stack.pop() {
            Some(Value::Partial(f, mut pos, kw)) => {
                pos.extend(args);
                let Obj::Entry(e) = &f else { broken() };
                match e.target.strip_suffix(".__new__") {
                    Some(_) if !pos.is_empty() => make(&pos.remove(0), pos, kw, false),
                    _ => not_ported(format!("unpickling a call of {}", e.target)),
                }
            }
            Some(Value::Obj(Obj::Entry(e))) if e.target == "functools.partial" => {
                let [f] = &*args else { broken() };
                return self.stack.push(Value::Partial(f.clone(), vec![], vec![]));
            }
            Some(Value::Obj(Obj::Entry(e))) if e.target == "builtins.getattr" => match &*args {
                [Obj::Entry(c), Obj::Str(n)] if matches!(&**n, "__new__" | "_new") => {
                    dispatch::object(&format!("{}.{n}", c.target), false)
                }
                _ => not_ported("unpickling a call of getattr"),
            },
            Some(Value::Obj(f)) => apply(&f, args),
            _ => broken(),
        };
        self.push(made);
    }

    fn build(&mut self) {
        let state = self.pop();
        let done = match self.stack.pop() {
            Some(Value::Partial(..)) => {
                let state = dispatch::iterate(&state);
                let [f, args, kw, _] = &*state else { broken() };
                Value::Partial(f.clone(), dispatch::iterate(args), keywords(kw))
            }
            Some(Value::Obj(o)) => {
                let done = with_state(&o, &state);
                self.replace(&o, &done);
                Value::Obj(done)
            }
            _ => broken(),
        };
        self.stack.push(done);
    }

    /// `cls.__new__(cls, *args, **kwargs)`; what comes next says whether it
    /// gets a state.
    fn make(&mut self, kw: Kw) {
        let args = dispatch::iterate(&self.pop());
        let cls = self.pop();
        let mut rest = self.bytes[self.at..].iter();
        let after = match rest.next() {
            Some(0x94) => rest.next(),
            Some(b'q') => rest.nth(1),
            Some(b'r') => rest.nth(4),
            other => other,
        };
        self.push(make(&cls, args, kw, after == Some(&b'}')));
    }

    fn run(mut self) -> Obj {
        loop {
            let op = self.take(1)[0];
            match op {
                0x80 => {
                    if self.take(1)[0] > 5 {
                        raise(ErrorKind::ValueError, "unsupported pickle protocol");
                    }
                }
                0x95 => {
                    self.take(8);
                }
                b'.' => return self.pop(),
                b'(' => self.stack.push(Value::Mark),
                b'0' => {
                    self.stack.pop();
                }
                b'1' => {
                    self.after_mark();
                }
                b'2' => {
                    let v = self.stack.last().cloned().unwrap_or_else(|| broken());
                    self.stack.push(v);
                }
                b'N' => self.push(Obj::None),
                0x88 => self.push(Obj::Bool(true)),
                0x89 => self.push(Obj::Bool(false)),
                b'K' | b'M' => {
                    let n = self.size(if op == b'K' { 1 } else { 2 });
                    self.push(Obj::Int((n as i64).into()));
                }
                b'J' => {
                    let n = self.size(4) as u32 as i32;
                    self.push(Obj::Int(i64::from(n).into()));
                }
                0x8a => {
                    let n = self.size(1);
                    let n = signed(self.take(n));
                    self.push(Obj::Int(n));
                }
                b'G' => {
                    let bytes = self.take(8).try_into().expect("eight");
                    self.push(Obj::Float(f64::from_be_bytes(bytes)));
                }
                0x8c | b'X' | 0x8d => {
                    let n = self.size(match op {
                        0x8c => 1,
                        b'X' => 4,
                        _ => 8,
                    });
                    self.text(n);
                }
                b'C' | b'B' => {
                    let n = self.size(if op == b'C' { 1 } else { 4 });
                    let bytes = Obj::Bytes(self.take(n).into());
                    self.push(bytes);
                }
                b')' => self.push(Obj::tuple(vec![])),
                0x85..=0x87 => {
                    let items = self.popped(usize::from(op - 0x84));
                    self.push(Obj::tuple(items));
                }
                b't' => {
                    let items = self.after_mark();
                    self.push(Obj::tuple(items));
                }
                b']' => self.push(Obj::list(vec![])),
                b'}' => self.push(Obj::dict(vec![])),
                b'a' | b's' => {
                    let items = self.popped(if op == b'a' { 1 } else { 2 });
                    self.add(items);
                }
                b'e' | b'u' => {
                    let items = self.after_mark();
                    self.add(items);
                }
                0x8f => self.push(Obj::Set(Rc::new(vec![]))),
                0x90 => {
                    let items = self.after_mark();
                    let old = self.pop();
                    let mut all = dispatch::iterate(&old);
                    all.extend(items);
                    let set = dispatch::object("builtins.set", true);
                    let set = apply(&set, vec![Obj::list(all)]);
                    self.replace(&old, &set);
                    self.push(set);
                }
                0x91 => {
                    let items = self.after_mark();
                    let frozen = dispatch::object("builtins.frozenset", true);
                    self.push(apply(&frozen, vec![Obj::list(items)]));
                }
                b'c' => {
                    let (module, name) = (self.line(), self.line());
                    self.global(&module, &name);
                }
                0x93 => {
                    let names = self.popped(2);
                    let [Obj::Str(module), Obj::Str(name)] = &*names else {
                        broken()
                    };
                    self.global(module, name);
                }
                0x94 => self.remember(self.memo.len()),
                b'q' | b'r' => {
                    let n = self.size(if op == b'q' { 1 } else { 4 });
                    self.remember(n);
                }
                b'h' | b'j' => {
                    let n = self.size(if op == b'h' { 1 } else { 4 });
                    self.recall(n);
                }
                0x81 => self.make(vec![]),
                0x92 => {
                    let kw = keywords(&self.pop());
                    self.make(kw);
                }
                b'R' => self.reduce(),
                b'b' => self.build(),
                op => not_ported(format!("reading a pickle with the opcode {op:#x}")),
            }
        }
    }
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "pickle.dumps" | "_pickle.dumps" => {
            let [obj, protocol, imports] = args.bind(["obj", "protocol", "fix_imports"], 1);
            if imports.is_some() {
                not_ported("pickle.dumps with fix_imports");
            }
            let protocol = match protocol {
                None | Some(Obj::None) => 4,
                Some(Obj::Int(n)) => n.as_i64().unwrap_or(6),
                Some(_) => not_ported("a pickle protocol that is no int"),
            };
            Obj::Bytes(dumps(&required(obj), protocol).into())
        }
        "pickle.loads" | "_pickle.loads" => {
            let [data] = args.bind(["data"], 1).map(required);
            let Obj::Bytes(bytes) = &data else {
                not_ported(format!("pickle.loads of a {}", type_name(&data)));
            };
            let (stack, memo) = (vec![], HashMap::default());
            Unpickler {
                bytes,
                at: 0,
                stack,
                memo,
            }
            .run()
        }
        "inspect.ismodule" => {
            let [o] = args.bind(["object"], 1).map(required);
            Obj::Bool(super::stdlib::is_module(&o))
        }
        _ => return Err(args),
    })
}
