//! SymPy's own tests, replayed.
//!
//! `oracle/suite/record.py` recorded every operation that the 12,000 test
//! functions of SymPy 1.14 ask SymPy for, and SymPy's answer
//! (`oracle/suite/events/`). This program performs each recorded operation
//! ("event") with rsympy and compares the answers. docs/PORTING.md explains
//! the recording, the buckets and how to work with the score.
//!
//! ```text
//! cargo test --release -p rsympy --test suite -- [options] [FILE ...]
//!   FILE               only the test files whose path starts with this
//!                      (core, core/tests/test_add.py)
//!   --quick            leave out the two LARGE files, as `cargo test` does
//!   --update           write the baseline and drop repaired ledger entries
//!   --accept-wrong     with --update: also add new wrong answers
//!   --top N            how many reasons to list (default 25)
//!   --wrong            print every wrong answer in full
//!   --test NAME        print what happens to each event of these tests
//!   --round-trip       only read every object written with its state
//!                      (`New_(...)`) and write it again: what differs
//!   --reason TEXT      list the events that stop at this reason
//! ```
//!
//! It fails when a file passes fewer tests or events than
//! `oracle/suite/baseline.json` says, when an event gives a wrong answer
//! that `oracle/suite/wrong.json` does not list, and when an entry there is
//! no longer wrong.
//!
//! Each event runs in a worker process, on its own state (`ctx::reset`),
//! so a crash or an endless loop costs one event: the worker is started
//! again behind it.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::panic::AssertUnwindSafe;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::rc::Rc;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use rsympy::core::assumptions::set_global_assumptions;
use rsympy::core::expr::Expr;
use rsympy::core::kind::Kind;
use rsympy::core::matrices::simp::with_dotprodsimp;
use rsympy::core::parsing::alike::{alike, alike_unordered};
use rsympy::core::parsing::{self, Obj, dispatch, ext, instance, matobj, pyrepr};
use rsympy::core::{ErrorKind, catch, ctx, testing};
use rsympy::num::Int;
use serde_json::{Value as Json, json};

/// Seconds an event may take: what SymPy gets for the slowest recordings.
const LIMIT: u64 = 90;
/// Stack of the thread the events run on.
const STACK: usize = 512 << 20;
/// Address space of a worker, in KiB (`ulimit -v`).
const MEMORY: u64 = 6 << 20;
/// How many events a worker is given at once.
const BLOCK: usize = 4000;
/// Recordings that are too large for git (they are in .gitignore): loops
/// over hundreds of thousands of numbers. `./ci.sh suite-record` makes them,
/// and only `./ci.sh suite` replays them.
const LARGE: [&str; 2] = [
    "external/tests/test_ntheory.py",
    "ntheory/tests/test_primetest.py",
];

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../oracle/suite")
}

// ---------------------------------------------------------------------------
// recordings

/// One test file's recording.
struct Shard {
    file: String,
    /// One JSON text for each different event.
    events: Vec<String>,
    tests: Vec<Json>,
}

fn open(path: &Path) -> flate2::read::GzDecoder<std::fs::File> {
    let file = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    flate2::read::GzDecoder::new(file)
}

/// Whether the recording is finished (`verify.py` ran on it).
fn verified(path: &Path) -> bool {
    let mut head = String::new();
    BufReader::new(open(path)).read_line(&mut head).is_ok()
        && serde_json::from_str::<Json>(&head).is_ok_and(|h| h["verified"] == json!(true))
}

fn load(path: &Path) -> Shard {
    let mut text = String::new();
    open(path)
        .read_to_string(&mut text)
        .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mut lines = text.lines().map(str::to_string);
    let head: Json = serde_json::from_str(&lines.next().expect("a header")).expect("JSON");
    let n = head["events"].as_u64().expect("events") as usize;
    let events: Vec<String> = lines.by_ref().take(n).collect();
    let tests = lines
        .map(|l| serde_json::from_str(&l).expect("JSON"))
        .collect();
    Shard {
        file: head["file"].as_str().expect("file").to_string(),
        events,
        tests,
    }
}

fn shard_paths() -> Vec<(String, PathBuf)> {
    fn walk(dir: &Path, root: &Path, out: &mut Vec<(String, PathBuf)>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for e in entries {
            let p = e.expect("a directory entry").path();
            if p.is_dir() {
                walk(&p, root, out);
            } else if let Some(rel) = p.to_string_lossy().strip_suffix(".jsonl.gz") {
                let rel = Path::new(rel).strip_prefix(root).expect("below the root");
                out.push((format!("{}.py", rel.display()), p.clone()));
            }
        }
    }
    // RSYMPY_SUITE_EVENTS: recordings kept somewhere else
    let root = std::env::var_os("RSYMPY_SUITE_EVENTS")
        .map_or_else(|| suite_dir().join("events"), PathBuf::from);
    let mut out = Vec::new();
    walk(&root, &root, &mut out);
    out.sort();
    out
}

// ---------------------------------------------------------------------------
// one event

/// What rsympy did with an event.
#[derive(Clone, Debug, PartialEq)]
enum Outcome {
    Pass,
    Wrong(String),
    NotPorted(String),
    /// Labelled by the recorder: `unencodable`, `unstable`, `unportable`.
    Label(String, String),
}

impl Outcome {
    fn write(&self) -> String {
        json!(match self {
            Outcome::Pass => vec!["P"],
            Outcome::Wrong(m) => vec!["W", m],
            Outcome::NotPorted(m) => vec!["N", m],
            Outcome::Label(a, b) => vec!["L", a, b],
        })
        .to_string()
    }

    fn read(line: &str) -> Option<Outcome> {
        let v: Vec<String> = serde_json::from_str(line).ok()?;
        let v: Vec<&str> = v.iter().map(String::as_str).collect();
        Some(match v[..] {
            ["P"] => Outcome::Pass,
            ["W", m] => Outcome::Wrong(m.to_string()),
            ["N", m] => Outcome::NotPorted(m.to_string()),
            ["L", a, b] => Outcome::Label(a.to_string(), b.to_string()),
            _ => return None,
        })
    }
}

fn unported(what: impl std::fmt::Display) -> ! {
    rsympy::core::error::not_ported(what.to_string())
}

thread_local! {
    /// The place in the source of the last panic.
    static PANICKED_AT: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

const SUBS_SET: &str = "sympy.series.gruntz.SubsSet";

/// The object of a recorded value. Making it is no Python call.
fn decode(j: &Json) -> Obj {
    ctx::without_warnings(|| decode_value(j))
}

fn decode_value(j: &Json) -> Obj {
    let (tag, v) = j
        .as_object()
        .and_then(|o| o.iter().next())
        .expect("a tagged value");
    let text = || v.as_str().expect("text");
    let items = || v.as_array().expect("a list").iter().map(decode).collect();
    match tag.as_str() {
        "expr" => {
            let text = text();
            if text.contains("_(") || instance::is_instance(text) {
                return testing::parse_object(text);
            }
            // Function('f'), not applied
            if let Some(f) = text
                .starts_with("Function(")
                .then(|| testing::parse_function(text))
                .flatten()
            {
                return Obj::UndefFunction(f);
            }
            if text.starts_with("Basic(") || text.starts_with("Subs(") {
                // (which may hold a Python number, or a function class)
                return testing::parse_object(text);
            }
            Obj::Expr(testing::parse(text))
        }
        "bool" => Obj::Bool(v.as_bool().expect("bool")),
        "none" => Obj::None,
        "int" => Obj::Int(text().parse().expect("an int")),
        "float" => Obj::Float(float(text())),
        "complex" => Obj::Complex(
            float(v[0].as_str().expect("text")),
            float(v[1].as_str().expect("text")),
        ),
        "str" => Obj::str(text()),
        "file" => Obj::TextFile(Rc::new(std::cell::RefCell::new(text().to_string()))),
        "tuple" => Obj::tuple(items()),
        "list" => Obj::list(items()),
        "set" => Obj::Set(Rc::new(items())),
        "dict" => Obj::Dict(Rc::new(std::cell::RefCell::new(
            v.as_array()
                .expect("pairs")
                .iter()
                .map(|kv| (decode(&kv[0]), decode(&kv[1])))
                .collect(),
        ))),
        "slice" => Obj::Slice(Rc::new((decode(&v[0]), decode(&v[1]), decode(&v[2])))),
        "global" if text().ends_with("Kind") && kind_from(text()).is_some() => {
            Obj::Kind(Rc::new(kind_from(text()).expect("one")))
        }
        "obj"
            if v[0].as_str().expect("a type").starts_with("sympy.")
                && kind_from(v[1].as_str().expect("text")).is_some() =>
        {
            Obj::Kind(Rc::new(
                kind_from(v[1].as_str().expect("text")).expect("one"),
            ))
        }
        "class" => dispatch::object(text(), true),
        "global" => dispatch::object(text(), false),
        "fset" => Obj::FrozenSet(Rc::new(items())),
        "bytes" => unported("bytes"),
        "obj" if v[0] == SUBS_SET => {
            let text = v[1].as_str().expect("text");
            Obj::SubsSet(Rc::new(testing::parse_subs_set(text)))
        }
        "obj"
            if v[0]
                .as_str()
                .expect("a type")
                .starts_with("sympy.matrices.")
                && v[1].as_str().expect("text").starts_with("Mutable") =>
        {
            matobj::wrap(testing::parse_matrix(v[1].as_str().expect("text")))
        }
        "obj" if v[0] == "mpmath" => testing::parse_object(v[1].as_str().expect("text")),
        "obj" if v[0] == "builtins.range" => range(v[1].as_str().expect("text")),
        "obj" => ext::read_object(v[0].as_str().expect("a type"), v[1].as_str().expect("text"))
            // (its value at 53 bits is what tells here)
            .or_else(|| (v[1] == "mpmath_('pi')").then(|| testing::parse_object(MPMATH_PI)))
            .or_else(|| printer(v))
            .or_else(|| testing::parse_obj(v[1].as_str()?))
            .unwrap_or_else(|| match v[1].as_str().expect("a text") {
                text if instance::is_instance(text)
                    || [
                        "PyFunction_(",
                        "Closure_(",
                        "Method_(",
                        "mpmatrix_(",
                        "Pattern_(",
                        "Keys_(",
                        "Values_(",
                        "ItemsView_(",
                        "Callable_(",
                    ]
                    .iter()
                    .any(|p| text.starts_with(p)) =>
                {
                    testing::parse_object(text)
                }
                text if instance::is_instance(text) => testing::parse_object(text),
                _ => unported(format!("objects of {}", v[0].as_str().expect("a type"))),
            }),
        _ => panic!("unknown value tag {tag}"),
    }
}

/// `mpmath.pi + 0`.
const MPMATH_PI: &str = "mpf_((0, 884279719003555, -48, 50))";

/// The dict that the attribute `name` of an object is, in the object's text.
fn attribute<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    let mark = format!("'{name}': {{");
    dict_from(&text[text.find(&mark)? + mark.len() - 1..])
}

/// The first dict in the text.
fn dict_from(text: &str) -> Option<&str> {
    let start = text.find('{')?;
    let (mut depth, mut quote, mut escaped) = (0, None, false);
    let end = text[start..].char_indices().find_map(|(i, c)| {
        match (quote, c) {
            (Some(_), _) if escaped => escaped = false,
            (Some(_), '\\') => escaped = true,
            (Some(q), c) if q == c => quote = None,
            (Some(_), _) => {}
            (None, '\'' | '"') => quote = Some(c),
            (None, '{') => depth += 1,
            (None, '}') => depth -= 1,
            _ => {}
        }
        (depth == 0).then_some(start + i + 1)
    })?;
    Some(&text[start..end])
}

/// The text of the class in that of an object of a class derived in Python:
/// `New_(1, PyClass_(...), ...)`.
fn python_class(text: &str) -> Option<&str> {
    let start = text.find("PyClass_(")?;
    let (mut depth, mut quote, mut escaped) = (0, None, false);
    let end = text[start..].char_indices().find_map(|(i, c)| {
        match (quote, c) {
            (Some(_), _) if escaped => escaped = false,
            (Some(_), '\\') => escaped = true,
            (Some(q), c) if q == c => quote = None,
            (Some(_), _) => {}
            (None, '\'' | '"') => quote = Some(c),
            (None, '(') => depth += 1,
            (None, ')') => {
                depth -= 1;
                return (depth == 0).then_some(start + i + 1);
            }
            _ => {}
        }
        None
    })?;
    Some(&text[start..end])
}

/// A recorded code printer, by its settings and what printing has changed:
/// what else it holds follows from the settings.
fn printer(v: &Json) -> Option<Obj> {
    let target = v[0].as_str().expect("a type");
    let text = v[1].as_str().expect("text");
    // (an object of a class that the test derives)
    let derived = target.starts_with("test.") && text.contains("'_settings': {");
    let known = target.starts_with("sympy.printing.")
        || target.starts_with("sympy.physics.vector.printing.") && target.ends_with("Printer");
    if !known && !derived {
        return None;
    }
    let settings = attribute(text, "_settings")?;
    if settings.contains("New_(") || settings.contains("Ref_(") {
        return None;
    }
    // (the constructor takes these out of the settings)
    if let Some(aliases) = attribute(text, "type_aliases") {
        const DEFAULT: [&str; 5] = ["real", "float64", "complex", "complex128", "integer"];
        const FORTRAN: &str = "sympy.printing.fortran.FCodePrinter";
        let fortran = target == FORTRAN || derived && python_class(text)?.contains(FORTRAN);
        let integer = if fortran { "int32" } else { "intc" };
        let default = |n: &str| DEFAULT.contains(&n) || n == integer;
        let mut names = aliases.split("'text': '").skip(1);
        if !names.all(|n| default(n.split('\'').next().unwrap_or_default())) {
            return None;
        }
    }
    // (what it is without being given)
    let settings = settings.replace(", 'dereference': Set_([])", "");
    let settings = parsing::parse_expr_with(&settings, None, &[], None, true);
    if let Obj::Dict(d) = &settings {
        // (what `LatexPrinter` works out from the others)
        const MADE: [&str; 4] = [
            "mul_symbol_latex",
            "mul_symbol_latex_numbers",
            "imaginary_unit_latex",
            "diff_operator_latex",
        ];
        let made = |k: &Obj| matches!(k, Obj::Str(s) if MADE.contains(&&**s));
        d.borrow_mut().retain(|(k, _)| !made(k));
    }
    let class = match derived {
        true => testing::parse_object(python_class(text)?),
        false => dispatch::object(target, true),
    };
    let Obj::Printer(p) = dispatch::call(&class, vec![settings], vec![]) else {
        return None;
    };
    if let Some(mangled) = attribute(text, "mangled_symbols") {
        if mangled.contains("New_(") || mangled.contains("Ref_(") {
            return None;
        }
        let Obj::Dict(d) = parsing::parse_expr_with(mangled, None, &[], None, true) else {
            return None;
        };
        let pair = |(k, v): &(Obj, Obj)| Some((k.as_expr()?.clone(), v.as_expr()?.clone()));
        *p.mangled.borrow_mut() = d.borrow().iter().map(pair).collect::<Option<_>>()?;
    }
    const MODULES: &str = "'module_imports': New_(";
    if let Some((_, rest)) = text.split_once(MODULES)
        && let Some(modules) = dict_from(rest)
    {
        let Obj::Dict(d) = testing::parse_object(modules) else {
            return None;
        };
        p.module_imports().swap(&d);
    }
    for name in ["headers", "libraries", "macros"] {
        if let Some((_, words)) = text.split_once(&format!("'{name}': Set_([")) {
            let words = words.split("])").next().unwrap_or_default().split('\'');
            let words: Vec<Obj> = words.skip(1).step_by(2).map(Obj::str).collect();
            if !words.is_empty() {
                p.set(name, Obj::Set(Rc::new(words)));
            }
        }
    }
    // (what tests set, for older versions of the printers)
    for name in ["_not_c", "_not_r"] {
        if text.contains(&format!("'{name}': Set_([])")) {
            p.set(name, Obj::Set(Rc::default()));
        }
    }
    // (the only one whose words are its own, not the class's)
    if target == "sympy.printing.codeprinter.CodePrinter"
        && let Some((_, words)) = text.split_once("'reserved_words': Set_([")
    {
        let words = words.split("])").next().unwrap_or_default().split('\'');
        let words = words.skip(1).step_by(2).map(String::from);
        *p.reserved.borrow_mut() = words.collect();
    }
    p.printed.set(text.contains("'_not_supported': "));
    Some(Obj::Printer(p))
}

/// `hash(a) == hash(b)`. Equal objects have to have the same hash value here
/// too; others are taken to have different ones.
fn same_hash(a: &Obj, b: &Obj) -> bool {
    use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
    let hasher = BuildHasherDefault::<DefaultHasher>::default();
    match (a, b) {
        // (the hash of a polygon here says nothing about the order of its vertices)
        (Obj::Expr(a), Obj::Expr(b)) if matches!(a.class_name(), "Polygon" | "Triangle") => a == b,
        (Obj::Expr(a), Obj::Expr(b)) => hasher.hash_one(a) == hasher.hash_one(b),
        // GaussianElement.__hash__: hash((self.x, self.y))
        (Obj::Elem(_), Obj::Tuple(_)) => {
            let parts = ["x", "y"].map(|name| dispatch::attribute(a, name));
            dispatch::binary("==", &Obj::tuple(parts.to_vec()), b).truthy()
        }
        _ => dispatch::binary("==", a, b).truthy(),
    }
}

/// `range(start, stop)`, as the `Range` that `sympify` makes of it.
fn range(text: &str) -> Obj {
    let ends = text
        .strip_prefix("range(")
        .and_then(|t| t.strip_suffix(')'))
        .expect("a range");
    let v: Vec<i64> = ends
        .split(", ")
        .map(|n| n.parse().expect("an integer"))
        .collect();
    Obj::PyRange(v[0], v[1], v.get(2).copied().unwrap_or(1))
}

/// How codec.py writes `VectorKind()`: it has no form of its own there.
const VECTOR_KIND: &str =
    "New_(1, 'sympy.vector.kind.VectorKind', None, {'element_kind': sympy.core.NumberKind})";

/// A `Kind` as codec.py writes it, if `text` is one.
fn kind_from(text: &str) -> Option<Kind> {
    match text {
        VECTOR_KIND => return Some(Kind::Vector(Box::new(Kind::Number))),
        "sympy.core.NumberKind" => return Some(Kind::Number),
        "sympy.core.UndefinedKind" => return Some(Kind::Undefined),
        "sympy.core.BooleanKind" => return Some(Kind::Boolean),
        _ => {}
    }
    let (name, args) = text.strip_suffix(')')?.split_once("Kind_(")?;
    let one = || Some(Box::new(kind_from(args)?));
    match name {
        "Matrix" => Some(Kind::Matrix(one()?)),
        "Array" => Some(Kind::Array(one()?)),
        "Set" if args == "None" => Some(Kind::Set(None)),
        "Set" => Some(Kind::Set(Some(one()?))),
        "Tuple" => {
            let mut parts = Vec::new();
            let (mut depth, mut start) = (0, 0);
            for (i, c) in args.char_indices() {
                match c {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    ',' if depth == 0 => {
                        parts.push(&args[start..i]);
                        start = i + 1;
                    }
                    _ => {}
                }
            }
            parts.push(&args[start..]);
            parts
                .into_iter()
                .filter(|p| !p.is_empty())
                .map(|p| kind_from(p.trim()))
                .collect::<Option<Vec<Kind>>>()
                .map(Kind::Tuple)
        }
        _ => None,
    }
}

/// The inverse of [`kind_from`].
fn kind_text(k: &Kind) -> String {
    match k {
        // (written as objects: `Kind::to_obj`)
        Kind::Ket | Kind::Bra | Kind::Operator => format!("sympy.physics.quantum.kind.{k}"),
        Kind::Number | Kind::Undefined | Kind::Boolean => format!("sympy.core.{k}"),
        Kind::Matrix(k) => format!("MatrixKind_({})", kind_text(k)),
        Kind::Array(k) => format!("ArrayKind_({})", kind_text(k)),
        Kind::Vector(_) => VECTOR_KIND.to_string(),
        Kind::Set(None) => "SetKind_(None)".to_string(),
        Kind::Set(Some(k)) => format!("SetKind_({})", kind_text(k)),
        Kind::Tuple(v) => {
            let v: Vec<String> = v.iter().map(kind_text).collect();
            format!("TupleKind_({})", v.join(", "))
        }
    }
}

fn float(text: &str) -> f64 {
    text.parse().expect("a float")
}

/// `{key: value}`, without the copy that `json!` makes of the value.
fn entry(key: &str, value: Json) -> Json {
    Json::Object([(key.to_string(), value)].into_iter().collect())
}

/// The recorded form of an object (`encode` in oracle/suite/codec.py).
fn encode(o: &Obj) -> Json {
    let items = |v: &[Obj]| v.iter().map(encode).collect::<Vec<_>>();
    match o {
        Obj::None => json!({"none": null}),
        Obj::Bool(b) => json!({"bool": b}),
        Obj::Int(i) => json!({"int": i.to_string()}),
        Obj::Float(x) => json!({"float": pyrepr::float_repr(*x)}),
        Obj::Complex(re, im) => {
            json!({"complex": [pyrepr::float_repr(*re), pyrepr::float_repr(*im)]})
        }
        Obj::Str(s) => json!({"str": &**s}),
        Obj::Ellipsis => json!({"global": "builtins.Ellipsis"}),
        Obj::Tuple(t) => entry("tuple", Json::Array(items(t))),
        Obj::List(l) => entry("list", Json::Array(items(&l.borrow()))),
        Obj::Set(v) => {
            let mut v = items(v);
            v.sort_by_cached_key(set_key);
            json!({ "set": v })
        }
        Obj::FrozenSet(v) => {
            let mut v = items(v);
            v.sort_by_key(Json::to_string);
            json!({ "fset": v })
        }
        Obj::Dict(d) => {
            let pairs: Vec<Json> = d
                .borrow()
                .iter()
                .map(|(k, v)| json!([encode(k), encode(v)]))
                .collect();
            json!({ "dict": pairs })
        }
        Obj::Expr(e) => entry("expr", Json::String(testing::encode(e))),
        Obj::Py(o) => json!({"obj": [o.class(), o.text()]}),
        Obj::Inst(_) if let Some(path) = rsympy_core::physics::units::module_path(o) => {
            json!({"global": path})
        }
        Obj::Inst(i) if instance::is_basic(i) => json!({ "expr": instance::encode(o) }),
        Obj::Inst(i) => json!({"obj": [instance::type_path(i), instance::encode(o)]}),
        // list.append
        Obj::Method(m) if matches!(m.0, Obj::List(_)) => {
            json!({"obj": ["builtins.builtin_function_or_method", instance::encode(o)]})
        }
        Obj::MadeClass(_) => json!({"obj": ["builtins.type", instance::encode(o)]}),
        Obj::Run(p) => {
            let text = instance::encode(o);
            let kind = if p.class().is_some() && !text.starts_with("Closure_(") {
                "builtins.type"
            } else {
                "builtins.function"
            };
            json!({ "obj": [kind, text] })
        }
        Obj::Method(_) => json!({"obj": ["builtins.method", instance::encode(o)]}),
        Obj::Lambda(_) => json!({"obj": ["builtins.function", instance::encode(o)]}),
        Obj::Matrix(m) => {
            let m = m.borrow();
            let module = if m.cls.is_sparse() { "sparse" } else { "dense" };
            let class = format!("sympy.matrices.{module}.{}", m.cls.name());
            json!({"obj": [class, testing::encode_matrix(&m)]})
        }
        Obj::Kind(k) => {
            let class = match &**k {
                Kind::Matrix(_) => "sympy.matrices.kind.MatrixKind",
                Kind::Array(_) => "sympy.tensor.array.ndim_array.ArrayKind",
                Kind::Vector(_) => "sympy.vector.kind.VectorKind",
                Kind::Tuple(_) => "sympy.core.containers.TupleKind",
                Kind::Set(_) => "sympy.sets.sets.SetKind",
                k => return json!({"global": kind_text(k)}),
            };
            json!({"obj": [class, kind_text(k)]})
        }
        Obj::UndefFunction(f) => json!({"expr": testing::encode_function(f)}),
        Obj::SubsSet(s) => json!({"obj": [SUBS_SET, testing::encode_subs_set(s)]}),
        Obj::Entry(e) if e.target.starts_with("mpmath.") => {
            json!({"obj": ["mpmath", instance::encode(o)]})
        }
        Obj::Entry(e) => {
            let name = match e.target {
                "object:SingletonRegistry" => "sympy.S",
                "object:NotImplementedType" => "builtins.NotImplemented",
                "object:AssumptionKeys" => "sympy.Q",
                t => t,
            };
            json!({ if o.is_type() { "class" } else { "global" }: name })
        }
        Obj::Printer(p) => {
            let settings: Vec<Json> = p
                .settings()
                .iter()
                .map(|(k, v)| json!([k, encode(v)]))
                .collect();
            let expr = |e: &Expr| encode(&Obj::Expr(e.clone()));
            let mangled = p.mangled.borrow();
            let mangled: Vec<Json> = mangled
                .iter()
                .map(|(k, v)| json!([expr(k), expr(v)]))
                .collect();
            let class = match &p.python {
                Some(c) => format!("test.{}", c.name),
                None => p.class.to_string(),
            };
            let modules = encode(&Obj::Dict(p.module_imports()));
            let reserved = json!(*p.reserved.borrow());
            json!({"obj": [class, settings, mangled, modules, reserved]})
        }
        Obj::Order(k) => json!({"global": format!("sympy.{}", k.name())}),
        Obj::Slice(s) => json!({"slice": [encode(&s.0), encode(&s.1), encode(&s.2)]}),
        // (inside another value: what it gives first)
        Obj::Iter(it) => {
            let first: Vec<Json> = (0..50)
                .map_while(|_| it.next())
                .map(|x| encode(&x))
                .collect();
            json!({"iter": first, "done": first.len() < 50})
        }
        o => match testing::encode_obj(o) {
            Some((kind, text)) => json!({"obj": [kind, text]}),
            None => unported(format!("the answer {o:?}")),
        },
    }
}

const KEY: &str = "dummy_index=";
/// A `ReferenceFrame`'s running count, which is treated the same way.
const FRAME_KEY: &str = "Count_(";

/// The number `text` starts with, and its length.
fn leading_number(text: &str) -> (u64, usize) {
    let end = text
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(text.len());
    (text[..end].parse().expect("an index"), end)
}

/// The indices of the Dummies in an event's inputs.
fn input_numbers(ev: &Json, key: &str) -> HashSet<u64> {
    let text = json!([ev["f"], ev["a"], ev["k"]]).to_string();
    text.match_indices(key)
        .map(|(i, _)| leading_number(&text[i + key.len()..]).0)
        .collect()
}

/// Numbers the Dummies an answer brings in as the recorder does: from
/// 1000000, in the order they appear.
fn renumber(text: &str, key: &str, inputs: &HashSet<u64>) -> String {
    const NEW: u64 = 1_000_000;
    let mut seen: Vec<u64> = Vec::new();
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find(key) {
        let (head, tail) = rest.split_at(i + key.len());
        out.push_str(head);
        let (n, end) = leading_number(tail);
        if inputs.contains(&n) {
            out.push_str(&tail[..end]);
        } else {
            let at = seen.iter().position(|x| *x == n).unwrap_or_else(|| {
                seen.push(n);
                seen.len() - 1
            });
            out.push_str(&(NEW + at as u64).to_string());
        }
        rest = &tail[end..];
    }
    out.push_str(rest);
    out
}

/// [`renumber`]s the Dummies and the counts of the frames.
fn number_all(text: &str, ev: &Json) -> String {
    let text = renumber(text, KEY, &input_numbers(ev, KEY));
    let text = renumber(&text, FRAME_KEY, &input_numbers(ev, FRAME_KEY));
    number_hashes(&text, ev)
}

/// The places of the digits in names like `result_5397460570204848505`, which
/// codegen.py makes from `hash(expr)`, or of the numbers that the recorder
/// wrote for them.
fn hash_names(text: &str) -> Vec<std::ops::Range<usize>> {
    let mut found: Vec<_> = ["result_", "out_"]
        .iter()
        .flat_map(|key| {
            text.match_indices(key)
                .map(move |(i, _)| (i, i + key.len()))
        })
        .filter(|(i, _)| {
            let before = text[..*i].chars().next_back();
            !before.is_some_and(|c| c.is_alphanumeric() || c == '_')
        })
        .map(|(_, at)| {
            let digits = text[at..].bytes().take_while(u8::is_ascii_digit).count();
            at..at + digits
        })
        .filter(|r| !r.is_empty())
        .collect();
    found.sort_by_key(|r| r.start);
    found
}

/// Numbers the hash values in the names of an answer as the recorder does:
/// after those of the inputs, in the order they appear.
fn number_hashes(text: &str, ev: &Json) -> String {
    let names = hash_names(text);
    if names.is_empty() {
        return text.to_string();
    }
    let inputs = json!([ev["f"], ev["a"], ev["k"]]).to_string();
    let known = hash_names(&inputs).into_iter();
    let known = known.filter_map(|r| inputs[r].parse::<usize>().ok()).max();
    let mut seen: Vec<&str> = Vec::new();
    let mut out = String::with_capacity(text.len());
    let mut done = 0;
    for r in names.into_iter().filter(|r| r.len() >= 10) {
        let digits = &text[r.clone()];
        let at = seen.iter().position(|x| *x == digits).unwrap_or_else(|| {
            seen.push(digits);
            seen.len() - 1
        });
        out.push_str(&text[done..r.start]);
        out.push_str(&(known.unwrap_or(0) + at + 1).to_string());
        done = r.end;
    }
    out.push_str(&text[done..]);
    out
}

/// The key that sorts the items of a set: the text without the numbers of its
/// objects (`_set_key` in oracle/suite/codec.py).
fn set_key(item: &Json) -> (String, String) {
    const MARKS: [&str; 9] = [
        "dummy_index=",
        "New_(",
        "Class_(",
        "Shared_(",
        "Ref_(",
        "Count_(",
        "PyFunc_(",
        "PyClass_(",
        "Closure_(",
    ];
    let text = item.to_string();
    let mut key = String::with_capacity(text.len());
    let mut rest = text.as_str();
    while let Some(i) = rest.find(['=', '(']) {
        let (head, tail) = rest.split_at(i + 1);
        key.push_str(head);
        rest = tail;
        if MARKS.iter().any(|m| head.ends_with(m)) {
            rest = rest.strip_prefix('-').unwrap_or(rest);
            rest = rest.trim_start_matches(|c: char| c.is_ascii_digit());
        }
    }
    key.push_str(rest);
    (key, text)
}

thread_local! {
    /// Whether the event says (`u`) that SymPy fills its dicts in an order
    /// that hangs on hash values.
    static ANY_ORDER: Cell<bool> = const { Cell::new(false) };
}

/// Whether two recorded values are the same: the same text, or the same
/// objects (a Float has more than one spelling of its digits).
fn same(got: &Json, want: &Json) -> bool {
    if got == want {
        return true;
    }
    if let (Some(x), Some(y)) = (got.get("iter"), want.get("iter")) {
        return got["done"] == want["done"]
            && got.get("error") == want.get("error")
            && same(&json!({ "list": x }), &json!({ "list": y }));
    }
    // (a view of a dict can be a list of its items here, a generator its
    // items)
    if let Some(y) = want.get("obj")
        && got.get("obj").is_none()
        && y[0].as_str().is_some_and(|c| {
            c.starts_with("builtins.dict_")
                || c == "builtins.generator" && got.get("iter").is_some()
        })
    {
        let view = || {
            instance::forget();
            let view = testing::parse_object(y[1].as_str().expect("a text"));
            instance::begin_answer();
            encode(&view)
        };
        return catch(view).is_ok_and(|y| same(got, &y));
    }
    // (an object of a class that a test defines, which is an Expr in SymPy)
    if let (Some(x), Some(Json::String(y))) = (got.get("obj"), want.get("expr"))
        && x[0].as_str().is_some_and(|c| c.starts_with("test."))
    {
        return x[1].as_str().is_some_and(|x| same_text(x, y));
    }
    if let (Some(x), Some(y)) = (got.get("obj"), want.get("obj"))
        && !x[1].is_string()
    {
        return catch(|| printer(y)).is_ok_and(|y| y.is_some_and(|y| encode(&y)["obj"] == *x));
    }
    match (
        got.as_object().and_then(|o| o.iter().next()),
        want.as_object().and_then(|o| o.iter().next()),
    ) {
        (Some((a, x)), Some((b, y))) if a == b && a == "obj" => {
            let text = |v: &Json| v[1].as_str().expect("a text").to_string();
            x[0] == y[0] && same_text(&text(x), &text(y))
        }
        (Some((a, x)), Some((b, y))) if a == b => match (x, y) {
            // (sorted by their text, and a class has more than one spelling)
            (Json::Array(x), Json::Array(y))
                if a == "set" || a == "fset" || a == "dict" && ANY_ORDER.get() =>
            {
                let mut rest: Vec<&Json> = y.iter().collect();
                x.len() == y.len()
                    && x.iter().all(|p| {
                        let at = rest.iter().position(|q| same(p, q));
                        at.map(|i| rest.swap_remove(i)).is_some()
                    })
            }
            (Json::Array(x), Json::Array(y)) => {
                if a == "obj" {
                    let text = |v: &[Json]| v[1].as_str().unwrap_or_default().to_string();
                    return x[0] == y[0] && same_text(&text(x), &text(y));
                }
                x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same(p, q))
            }
            (Json::String(x), Json::String(y))
                if a == "expr" && x.contains("New_(") && !by_args(x) =>
            {
                // (equal nodes may be one object or several, which only the
                // text shows)
                let read = |text: &str| {
                    catch(|| {
                        instance::forget();
                        let e = testing::parse_object(text);
                        testing::number_objects(&testing::with_sorted_terms(|| {
                            testing::encode_object(&e)
                        }))
                    })
                };
                same_text(x, y) || matches!((read(x), read(y)), (Ok(x), Ok(y)) if x == y)
            }
            (Json::String(x), Json::String(y)) if a == "expr" => {
                // (an object, or a function: no expression by itself)
                same_expr(x, y).unwrap_or_else(|| same_text(x, y))
            }
            _ => false,
        },
        // a dict's [key, value]
        (None, None) => match (got.as_array(), want.as_array()) {
            (Some(x), Some(y)) => x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same(p, q)),
            _ => false,
        },
        _ => false,
    }
}

/// [`same`] for the texts of two expressions; `None` if one is none.
fn same_expr(x: &str, y: &str) -> Option<bool> {
    let read = |text: &str| {
        instance::forget();
        catch(|| testing::parse(text)).ok()
    };
    let (x, y) = (read(x)?, read(y)?);
    let text = |e| testing::number_objects(&testing::encode(e));
    Some(x == y && testing::with_sorted_terms(|| text(&x) == text(&y)))
}

/// Whether an object in this text is one of `sympy.diffgeom`, whose args tell
/// all, but for attributes that refer to the object itself: only the args are
/// written.
fn by_args(text: &str) -> bool {
    text.contains("'sympy.diffgeom.")
}

/// [`same`] for the texts of two objects.
fn same_text(x: &str, y: &str) -> bool {
    let read = |text: &str| {
        instance::forget();
        catch(|| {
            let o = testing::parse_obj(text)?;
            let text = testing::with_sorted_terms(|| testing::encode_obj(&o));
            text.map(|(kind, t)| (kind, testing::number_objects(&t)))
        })
    };
    if let (Ok(Some(p)), Ok(Some(q))) = (read(x), read(y))
        && (p == q || !instance::is_instance(x))
    {
        return p == q;
    }
    let read = |text: &str| {
        instance::forget();
        testing::parse_object(text)
    };
    // (written again, since a function has more than one spelling)
    let rewritten = |text: &str| {
        let o = read(text);
        instance::begin_answer();
        testing::with_sorted_terms(|| encode(&o))
    };
    same_but_floats(x, y)
        || instance::is_instance(x)
            && catch(|| (rewritten(x), rewritten(y))).is_ok_and(|(p, q)| p == q)
        || (instance::is_instance(x) || x.starts_with("Function("))
            && catch(|| {
                let (x, y) = (read(x), read(y));
                if ANY_ORDER.get() {
                    alike_unordered(&x, &y)
                } else {
                    alike(&x, &y)
                }
            })
            .unwrap_or(false)
}

/// Whether two texts with objects in them are the same but for how the digits
/// of a Float are written.
fn same_but_floats(x: &str, y: &str) -> bool {
    fn split(t: &str) -> (Vec<&str>, Vec<&str>) {
        let (mut rest, mut between, mut floats) = (t, Vec::new(), Vec::new());
        while let Some(i) = rest.find("Float('") {
            let end = i + rest[i..].find(')').expect("a closed call") + 1;
            between.push(&rest[..i]);
            floats.push(&rest[i..end]);
            rest = &rest[end..];
        }
        between.push(rest);
        (between, floats)
    }
    let ((a, p), (b, q)) = (split(x), split(y));
    a == b
        && p.iter()
            .zip(&q)
            .all(|(p, q)| p == q || testing::parse(p) == testing::parse(q))
}

/// An event's keyword arguments in the order they were given, which
/// `Symbol('x', real=True, zero=True)` keeps (a [`Json`] object sorts them).
struct Keywords(Vec<(String, Json)>);

impl<'de> serde::Deserialize<'de> for Keywords {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Keywords, D::Error> {
        /// The entries of the object itself, or of the one under its key `k`.
        struct Entries {
            of_k: bool,
        }

        impl<'de> serde::de::Visitor<'de> for Entries {
            type Value = Keywords;

            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("an event")
            }

            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> Result<Keywords, A::Error> {
                let mut out = Vec::new();
                while let Some(key) = map.next_key::<String>()? {
                    if !self.of_k {
                        out.push((key, map.next_value()?));
                    } else if key == "k" {
                        out = map.next_value::<Inner>()?.0;
                    } else {
                        map.next_value::<serde::de::IgnoredAny>()?;
                    }
                }
                Ok(Keywords(out))
            }
        }

        struct Inner(Vec<(String, Json)>);

        impl<'de> serde::Deserialize<'de> for Inner {
            fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Inner, D::Error> {
                d.deserialize_map(Entries { of_k: false })
                    .map(|k| Inner(k.0))
            }
        }

        d.deserialize_map(Entries { of_k: true })
    }
}

/// The settings of `sympy.polys.polyconfig` the test had changed.
fn configure_polys(settings: Option<&Json>) {
    for (key, v) in settings.and_then(Json::as_object).into_iter().flatten() {
        let text = v.as_str().map_or_else(|| v.to_string(), str::to_string);
        if !rsympy::core::polys::configure(key, &text) {
            unported("polys configuration settings");
        }
    }
}

/// Performs an event and returns rsympy's answer.
fn perform(ev: &Json, keywords: &[(String, Json)]) -> Json {
    let name = ev["n"].as_str().expect("n");
    let op = ev["o"].as_str().expect("o");
    if let Some(want) = ev.get("p") {
        // what it prints on the screen
        let mut silent = ev.clone();
        silent.as_object_mut().expect("an event").remove("p");
        let (answer, printed) = ctx::capture_output(|| perform(&silent, keywords));
        return match want.as_str() == Some(&printed) {
            true => answer,
            false => json!({"answer": answer, "printed": printed}),
        };
    }
    let func = ev.get("f").map(decode);
    let args: Vec<Obj> = ev["a"].as_array().expect("a").iter().map(decode).collect();
    let kwargs: Vec<(String, Obj)> = keywords
        .iter()
        .map(|(k, v)| (k.clone(), decode(v)))
        .collect();
    let member = || name.rsplit('.').next().expect("a name");
    // the object after a change, if it cannot change in place
    let changed: std::cell::RefCell<Option<Obj>> = std::cell::RefCell::default();
    let some_items = || {
        // one item more than the test took, to see that there are more
        let taken = ev["r"].get("iter").and_then(Json::as_array).map(Vec::len);
        Obj::list(dispatch::iterate_some(&args[0], taken.map_or(usize::MAX, |n| n + 1)).0)
    };
    let run = || match op {
        "call" if name == "builtins.iter" && ev["r"].get("iter").is_some() => some_items(),
        "call" => dispatch::call(func.as_ref().expect("f"), args.clone(), kwargs.clone()),
        "method" => dispatch::method(&args[0], member(), args[1..].to_vec(), kwargs.clone()),
        "getattr" => dispatch::attribute(&args[0], member()),
        "getitem" => dispatch::subscript(&args[0], &args[1]),
        "setitem" => match dispatch::with_item(&args[0], &args[1], &args[2]) {
            Some(new) => {
                changed.replace(Some(new));
                Obj::None
            }
            None => dispatch::set_subscript(&args[0], &args[1], &args[2]),
        },
        "cmp" if let Some(sign) = name.strip_prefix("hash ") => {
            Obj::Bool(same_hash(&args[0], &args[1]) == (sign == "=="))
        }
        "op" | "cmp" => dispatch::binary(name, &args[0], &args[1]),
        "unary" => dispatch::unary(name, &args[0]),
        "bool" => Obj::Bool(args[0].truthy()),
        "iter" => some_items(),
        _ => unported(format!("the operation {op} {name}")),
    };
    let flag = |k: &str| ev["c"].get(k).and_then(Json::as_bool);
    for (k, what) in [
        ("printer", "global settings of the printers"),
        ("tensor_data", "component data of tensors"),
    ] {
        if ev["c"].get(k).is_some() {
            unported(what);
        }
    }
    ctx::seterr(flag("seterr").unwrap_or(false));
    ctx::set_mp_prec(ev["c"].get("mp_prec").and_then(Json::as_i64));
    for (attribute, value) in ev["c"]
        .get("class")
        .and_then(Json::as_object)
        .into_iter()
        .flatten()
    {
        let value = value.as_str().unwrap_or_default();
        if !ctx::set_class_attribute(attribute, value) {
            unported("attributes set on a class");
        }
    }
    configure_polys(ev["c"].get("polys"));
    let facts = match ev["c"].get("assuming") {
        None => Vec::new(),
        Some(Json::Bool(_)) => unported("facts set with assuming()"),
        Some(facts) => match decode(facts) {
            Obj::Set(v) => v
                .iter()
                .map(|f| match f {
                    Obj::Expr(e) => e.clone(),
                    f => unported(format!("the fact {f:?}")),
                })
                .collect(),
            f => panic!("not a set of facts: {f:?}"),
        },
    };
    set_global_assumptions(facts);
    if let Some(n) = ev["c"].get("dummy_count").and_then(Json::as_u64) {
        ctx::set_dummy_count(n);
    }
    let answer = ctx::with_evaluate(flag("evaluate").unwrap_or(true), || {
        ctx::with_distribute(flag("distribute").unwrap_or(true), || {
            ctx::with_exp_is_pow(flag("exp_is_pow").unwrap_or(false), || {
                with_dotprodsimp(flag("dotprodsimp"), run)
            })
        })
    });
    match (ev.get("w").is_some(), ctx::warned()) {
        (true, false) => unported("SymPyDeprecationWarning"),
        (false, true) => return json!({"answer": encode(&answer), "deprecated": true}),
        _ => {}
    }
    let taken = ev["r"].get("iter").and_then(Json::as_array);
    let answer = match (&answer, taken) {
        // One more than the test took if that was all, to see whether it goes
        // on. (If the test stopped before the end, SymPy did not compute the
        // next item, which can take very long.)
        // (the item after the last one raised in SymPy)
        (Obj::Iter(it), Some(taken)) if ev["r"].get("error").is_some() => {
            let items = (0..taken.len()).map_while(|_| it.next()).collect();
            let items = encode(&Obj::list(items))["list"].clone();
            return match catch(|| it.next()) {
                Err(e) if e.kind == ErrorKind::NotPortedYet => unported(&e.message),
                Err(e) => json!({"iter": items, "done": false, "error": e.kind.python_name()}),
                Ok(o) => json!({"iter": items, "done": o.is_none()}),
            };
        }
        (Obj::Iter(it), Some(taken)) => {
            let more = usize::from(ev["r"]["done"] == json!(true));
            let n = taken.len() + more;
            // (a generator may go on to change what it gave)
            let items = (0..n).map_while(|_| it.next().map(|x| encode(&x)));
            let mut answer = json!({"list": items.collect::<Vec<_>>()});
            if ev["r"].get("error").is_some()
                && let Err(e) = catch(|| it.next())
            {
                if e.kind == ErrorKind::NotPortedYet {
                    unported(e.message);
                }
                answer["error"] = json!(e.kind.python_name());
            }
            answer
        }
        // (nothing is recorded for a statement)
        _ if ev.get("r").is_none() => json!({"none": null}),
        _ => encode(&answer),
    };
    // An operation that changes its object: `m` is the object afterwards.
    if let Some(m) = ev.get("m") {
        // (the numbers of new Dummies and frames go on from the answer)
        let after = changed.take().unwrap_or_else(|| args[0].clone());
        let both = number_all(&json!([answer, encode(&after)]).to_string(), ev);
        let both: Json = serde_json::from_str(&both).expect("JSON");
        let after = testing::number_objects(&both[1].to_string());
        let after: Json = serde_json::from_str(&after).expect("JSON");
        let m: Json = serde_json::from_str(&testing::number_objects(&m.to_string())).expect("JSON");
        if !same(&after, &m) {
            return json!({"answer": answer, "object afterwards": after});
        }
    }
    // `ma`: the lists and dicts among the arguments that it changes.
    for (at, want) in ev.get("ma").and_then(Json::as_object).into_iter().flatten() {
        // (a keyword argument is compared below)
        let Ok(i) = at.parse::<usize>() else {
            continue;
        };
        let after = testing::number_objects(&encode(&args[i]).to_string());
        let after = number_all(&after, ev);
        let after: Json = serde_json::from_str(&after).expect("JSON");
        let want = testing::number_objects(&want.to_string());
        let want: Json = serde_json::from_str(&want).expect("JSON");
        if !same(&after, &want) {
            if same(&after, &encode(&decode(&ev["a"][i]))) {
                unported(format!("changing the argument {at} of {name}"));
            }
            return json!({"answer": answer, "argument afterwards": after});
        }
    }
    // The keyword arguments among them: a `log_warn=warns.append`.
    for (k, given) in &kwargs {
        let before = &ev["k"][k];
        if let Some(after) = appended(given, before)
            && !same(&after, ev["ma"].get(k).unwrap_or(before))
        {
            return json!({"answer": answer, "argument afterwards": after});
        }
    }
    // What the test took from a generator, against rsympy's list.
    let Some(taken) = taken else {
        return answer;
    };
    let Some(items) = answer.get("list").and_then(Json::as_array) else {
        return answer;
    };
    let mut out = json!({
        "iter": items[..taken.len().min(items.len())],
        "done": ev["r"]["done"] == json!(true) && items.len() == taken.len(),
    });
    if let Some(e) = answer.get("error") {
        out["error"] = e.clone();
    }
    out
}

/// `warns.append` after the call that it was given to, for the one written as
/// `before`. What that call added is in the order of the texts, as in the
/// recording: SymPy warns about the items of a set.
fn appended(given: &Obj, before: &Json) -> Option<Json> {
    let list = |o: &Obj| match o {
        Obj::Method(m) => match &m.0 {
            Obj::List(v) => Some(v.borrow().clone()),
            _ => None,
        },
        _ => None,
    };
    let mut items = list(given)?;
    let old = list(&decode(before))?.len();
    items[old..].sort_by_cached_key(|o| format!("{o:?}"));
    let method = (Obj::list(items), "append".to_string());
    Some(encode(&Obj::Method(Rc::new(method))))
}

/// Before which events the test had called `halt_ordering()` of
/// `sympy.multipledispatch` and not `restart_ordering()` yet: what tells it
/// is a variable of that module, and in no recorded argument.
fn halted(events: &[String]) -> Vec<bool> {
    let calls = |ev: &str, name: &str| {
        ev.contains(&format!(
            "\"n\":\"sympy.multipledispatch.dispatcher.{name}\""
        ))
    };
    let mut now = false;
    let mut before = |ev: &String| {
        let was = now;
        now = calls(ev, "halt_ordering") || now && !calls(ev, "restart_ordering");
        was
    };
    events.iter().map(&mut before).collect()
}

fn replay(line: &str, halted: bool) -> Outcome {
    let ev: Json = serde_json::from_str(line).expect("JSON");
    if let Some(x) = ev.get("x") {
        let part = |i: usize| x[i].as_str().expect("text").to_string();
        return Outcome::Label(part(0), part(1));
    }
    let keywords = match ev.get("k") {
        Some(_) => {
            let Keywords(v) = serde_json::from_str(line).expect("JSON");
            v
        }
        None => Vec::new(),
    };
    ctx::reset();
    instance::forget();
    if halted {
        let halt = "sympy.multipledispatch.dispatcher.halt_ordering";
        dispatch::call(&dispatch::object(halt, false), vec![], vec![]);
    }
    ANY_ORDER.set(ev.get("u").is_some());
    testing::whole_numbers(line.contains("'sympy.core.numbers.AlgebraicNumber', ("));
    let nothing = json!({"none": null});
    let want = ev.get("r").unwrap_or(&nothing);
    let got = match std::panic::catch_unwind(AssertUnwindSafe(|| catch(|| perform(&ev, &keywords))))
    {
        Ok(Ok(v)) => v,
        Ok(Err(e)) if e.kind == ErrorKind::NotPortedYet => return Outcome::NotPorted(e.message),
        // a generator that raises: rsympy gives no items before the error
        Ok(Err(e)) if want["error"] == json!(e.kind.python_name()) => return Outcome::Pass,
        Ok(Err(e)) => json!({"error": e.kind.python_name(), "message": clip(&e.message, 300)}),
        Err(payload) => {
            let msg = payload
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| payload.downcast_ref::<&str>().copied())
                .unwrap_or("?");
            let at = PANICKED_AT.with(|p| p.borrow_mut().take());
            let at = at.unwrap_or_default();
            return Outcome::Wrong(format!("Rust panic: {msg} at {at}"));
        }
    };
    if got.get("set").is_some() && want.get("fset").is_some() {
        return Outcome::NotPorted("answers that are a frozenset".to_string());
    }
    let got = testing::number_objects(&number_all(&got.to_string(), &ev));
    let got: Json = serde_json::from_str(&got).expect("JSON");
    match std::panic::catch_unwind(AssertUnwindSafe(|| {
        testing::diffgeom_by_args(|| same(&got, want))
    })) {
        Ok(true) => Outcome::Pass,
        _ => Outcome::Wrong(got.to_string()),
    }
}

/// Importing `sympy.physics.quantum.dagger` renames the class `adjoint` to
/// `Dagger` for the whole Python process, which only the tests of that
/// package do: there, printing one is not what SymPy alone prints.
fn renames_adjoint(path: &str, event: &str) -> bool {
    path.contains("physics/quantum")
        && event.contains("adjoint(")
        && ["\"builtins.str\"", "\"builtins.repr\"", "\"sympy.printing"]
            .iter()
            .any(|n| event.contains(&format!("\"n\":{n}")))
}

// ---------------------------------------------------------------------------
// workers

/// The CPU time this process has used, in milliseconds: an event's limit is
/// on that, so that a busy machine does not change what passes. (Real time
/// where `/proc` does not tell.)
fn cpu_millis() -> u64 {
    static CLOCK: std::sync::LazyLock<Instant> = std::sync::LazyLock::new(Instant::now);
    let read = || {
        let stat = std::fs::read_to_string("/proc/self/stat").ok()?;
        // after `pid (name) `: field 3 on; utime and stime are 14 and 15,
        // in ticks of 1/100 s
        let mut fields = stat.rsplit(") ").next()?.split(' ').skip(11);
        let mut ticks = || fields.next()?.parse::<u64>().ok();
        Some((ticks()? + ticks()?) * 10)
    };
    read().unwrap_or_else(|| CLOCK.elapsed().as_millis() as u64)
}

/// The answers of the worker process that are not written yet.
static ANSWERS: Mutex<Vec<u8>> = Mutex::new(Vec::new());

fn flush(mut answers: std::sync::MutexGuard<Vec<u8>>) {
    let mut out = std::io::stdout().lock();
    out.write_all(&answers).expect("the parent reads");
    out.flush().expect("the parent reads");
    answers.clear();
}

/// `RSYMPY_TRACE=1` (with `RUST_BACKTRACE=1`) shows where each error is
/// raised.
fn traced() -> bool {
    std::env::var_os("RSYMPY_TRACE").is_some()
}

/// The worker process: reads lines `start end careful path` and answers with
/// one line for each of these events of the shard, then `done`. An event over
/// [`LIMIT`] ends the process with the line `timeout`. The answers are
/// written in blocks, or one by one if `careful` is 1.
fn worker() {
    // how many events have started and ended: odd while one runs
    static COUNT: AtomicU64 = AtomicU64::new(0);
    if !traced() {
        std::panic::set_hook(Box::new(|p| {
            let at = p.location().map(ToString::to_string);
            PANICKED_AT.with(|v| *v.borrow_mut() = at);
        }));
    }
    std::thread::spawn(|| {
        let clock = Instant::now();
        let mut seen = 0;
        let (mut cpu, mut real) = (0, 0);
        loop {
            std::thread::sleep(Duration::from_millis(100));
            let n = COUNT.load(Ordering::Relaxed);
            let (cpu_now, real_now) = (cpu_millis(), clock.elapsed().as_millis() as u64);
            if n != seen || n.is_multiple_of(2) {
                (seen, cpu, real) = (n, cpu_now, real_now);
                continue;
            }
            if cpu_now > cpu + LIMIT * 1000 || real_now > real + 6 * LIMIT * 1000 {
                let mut answers = ANSWERS.lock().expect("the answers");
                // (still the same event)
                if COUNT.load(Ordering::Relaxed) == n {
                    answers.extend(b"timeout\n");
                    flush(answers);
                    std::process::exit(3);
                }
            }
        }
    });
    let main = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            rsympy::core::limit_stack(STACK);
            let mut kept: Option<(String, Shard, bool, Vec<bool>)> = None;
            for line in std::io::stdin().lines() {
                let line = line.expect("stdin");
                let [start, end, careful, path] = line
                    .splitn(4, ' ')
                    .collect::<Vec<_>>()
                    .try_into()
                    .expect("start end careful path");
                let number = |s: &str| s.parse::<usize>().expect("a number");
                if kept.as_ref().is_none_or(|(p, ..)| p != path) {
                    let shard = load(Path::new(path));
                    // importing sympy.physics.quantum renames `adjoint`
                    let quantum = shard
                        .events
                        .iter()
                        .any(|ev| ev.contains("sympy.physics.quantum."));
                    let halts = halted(&shard.events);
                    kept = Some((path.to_string(), shard, quantum, halts));
                }
                let (_, shard, quantum, halts) = kept.as_ref().expect("it is loaded");
                // (like verify.py, one process for all events of a file)
                ctx::reset_modules();
                // (what `verify.py` keeps between the events of a file)
                rsympy::core::polys::rootoftools::clear_cache();
                let range = number(start)..number(end);
                for (ev, halted) in shard.events[range.clone()].iter().zip(&halts[range]) {
                    COUNT.fetch_add(1, Ordering::Relaxed);
                    let r = match renames_adjoint(path, ev) && !quantum {
                        true => Outcome::NotPorted(
                            "printing adjoint after sympy.physics.quantum renamed it".to_string(),
                        ),
                        false => ctx::with_adjoint_is_dagger(*quantum, || replay(ev, *halted)),
                    };
                    let mut answers = ANSWERS.lock().expect("the answers");
                    COUNT.fetch_add(1, Ordering::Relaxed);
                    answers.extend(r.write().as_bytes());
                    answers.push(b'\n');
                    if careful == "1" || answers.len() > 1 << 14 {
                        flush(answers);
                    }
                }
                let mut answers = ANSWERS.lock().expect("the answers");
                answers.extend(b"done\n");
                flush(answers);
            }
        })
        .expect("a thread");
    main.join().expect("the worker thread");
}

/// A directory for the files that the events write.
fn scratch() -> PathBuf {
    let dir = std::env::temp_dir().join(format!("rsympy-suite-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for temporary files");
    dir
}

struct Worker {
    child: std::process::Child,
    out: std::io::Lines<BufReader<std::process::ChildStdout>>,
}

impl Worker {
    fn start() -> Worker {
        let exe = std::env::current_exe().expect("this program");
        let mut child = Command::new("sh")
            .args(["-c", &format!("ulimit -v {MEMORY}; exec \"$0\" --worker")])
            .arg(exe)
            // (`codegen(..., to_files=True)` writes to the current directory)
            .current_dir(scratch())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(if traced() {
                Stdio::inherit()
            } else {
                Stdio::null()
            })
            .spawn()
            .expect("sh");
        let out = BufReader::new(child.stdout.take().expect("piped")).lines();
        Worker { child, out }
    }

    /// The outcomes of the events `from..to` of a shard.
    fn run(&mut self, path: &Path, from: usize, to: usize) -> Vec<Outcome> {
        let mut out = Vec::with_capacity(to - from);
        // (after a crash, which loses the answers that are not written, the
        // events that may be the one are done one by one)
        let mut careful = 0;
        while out.len() < to - from {
            let stdin = self.child.stdin.as_mut().expect("piped");
            let start = from + out.len();
            writeln!(stdin, "{start} {to} {careful} {}", path.display()).expect("it reads");
            let crash = "the process crashed (stack or memory)";
            let why = loop {
                match self.out.next() {
                    Some(Ok(l)) if l == "done" => break None,
                    Some(Ok(l)) if l == "timeout" => {
                        break Some(format!("no answer after {LIMIT} s"));
                    }
                    Some(Ok(l)) => out.push(Outcome::read(&l).expect("an outcome")),
                    _ => break Some(crash.to_string()),
                }
            };
            if let Some(why) = why {
                if why != crash || careful == 1 {
                    out.push(Outcome::Wrong(why));
                    careful = 0;
                } else {
                    careful = 1;
                }
                let _ = self.child.kill();
                let _ = self.child.wait();
                *self = Worker::start();
            }
        }
        out
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

// ---------------------------------------------------------------------------
// the score

const TEST_BUCKETS: [&str; 13] = [
    "pass",
    "wrong",
    "not_ported",
    "unencodable",
    "unstable",
    "unportable",
    "no_events",
    "xfail",
    "xpass",
    "skipped",
    "needs_dependency",
    "timeout",
    "sympy_fails",
];
const EVENT_BUCKETS: [&str; 6] = [
    "pass",
    "wrong",
    "not_ported",
    "unencodable",
    "unstable",
    "unportable",
];

fn event_bucket(o: &Outcome) -> &str {
    match o {
        Outcome::Pass => "pass",
        Outcome::Wrong(_) => "wrong",
        Outcome::NotPorted(_) => "not_ported",
        Outcome::Label(l, _) => l,
    }
}

/// The one bucket a test function belongs to. SymPy's own outcome comes
/// first (a test it skips has nothing to compare); then the worst of its
/// events. `pass` means every event was compared and matched.
fn test_bucket(test: &Json, outcomes: &[Outcome]) -> &'static str {
    let own = test["o"].as_str().expect("o");
    if own != "passed" {
        return TEST_BUCKETS
            .into_iter()
            .find(|b| *b == own)
            .unwrap_or_else(|| panic!("unknown outcome {own}"));
    }
    let events = events_of(test);
    if events.is_empty() {
        return "no_events";
    }
    let has: HashSet<&str> = events.iter().map(|i| event_bucket(&outcomes[*i])).collect();
    // unportable last: whatever else is in the way counts first
    TEST_BUCKETS[1..6]
        .iter()
        .find(|b| has.contains(**b))
        .copied()
        .unwrap_or("pass")
}

fn events_of(test: &Json) -> Vec<usize> {
    test.get("e")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
        .map(|i| i.as_u64().expect("an index") as usize)
        .collect()
}

type Counts = BTreeMap<&'static str, usize>;

/// Everything about one replayed file.
struct Report {
    shard: Shard,
    outcomes: Vec<Outcome>,
}

/// A stable short name of an event, for the ledger: FNV-1a of its input.
fn event_id(line: &str) -> String {
    let ev: Json = serde_json::from_str(line).expect("JSON");
    let input: BTreeMap<&String, &Json> = ev
        .as_object()
        .expect("an object")
        .iter()
        .filter(|(k, _)| !matches!(k.as_str(), "r" | "m" | "ma" | "w" | "p"))
        .collect();
    let text = serde_json::to_string(&input).expect("JSON");
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in text.bytes() {
        h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
    }
    format!("{h:016x}")
}

/// The start of a long text. RSYMPY_SUITE_FULL=1 keeps the whole of it.
fn clip(s: &str, n: usize) -> String {
    if std::env::var_os("RSYMPY_SUITE_FULL").is_some() || s.chars().count() <= n {
        return s.to_string();
    }
    let head: String = s.chars().take(n).collect();
    format!("{head}...")
}

/// An event for people: `op name(args) = result`.
fn show(line: &str, limit: usize) -> String {
    let ev: Json = serde_json::from_str(line).expect("JSON");
    fn v(j: &Json) -> String {
        match j.as_object().and_then(|o| o.iter().next()) {
            Some((_, Json::String(s))) => s.clone(),
            Some((t, _)) if t == "none" => "None".into(),
            Some((t, Json::Array(a))) => {
                let inner: Vec<String> = a.iter().map(v).collect();
                format!("{t}[{}]", inner.join(", "))
            }
            Some((_, x)) => x.to_string(),
            None => j
                .as_array()
                .map(|a| a.iter().map(v).collect::<Vec<_>>().join(": "))
                .unwrap_or_else(|| j.to_string()),
        }
    }
    let args: Vec<String> = ev["a"]
        .as_array()
        .into_iter()
        .flatten()
        .map(v)
        .chain(
            ev.get("k")
                .and_then(Json::as_object)
                .into_iter()
                .flatten()
                .map(|(k, x)| format!("{k}={}", v(x))),
        )
        .collect();
    let ctx = ev
        .get("c")
        .map(|c| format!(" with {c}"))
        .unwrap_or_default();
    clip(
        &format!(
            "{} {}({}){ctx} = {}",
            ev["o"].as_str().expect("o"),
            ev["n"].as_str().expect("n"),
            args.join(", "),
            if ev["r"].is_null() {
                String::new()
            } else {
                v(&ev["r"])
            }
        ),
        limit,
    )
}

struct Options {
    files: Vec<String>,
    quick: bool,
    update: bool,
    accept_wrong: bool,
    wrong: bool,
    top: usize,
    test: Option<String>,
    reason: Option<String>,
    dump: Option<PathBuf>,
}

fn options() -> Options {
    let mut o = Options {
        files: Vec::new(),
        quick: false,
        update: false,
        accept_wrong: false,
        wrong: false,
        top: 25,
        test: None,
        reason: None,
        dump: None,
    };
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut value = || args.next().unwrap_or_else(|| panic!("{a} needs a value"));
        match a.as_str() {
            "--quick" => o.quick = true,
            "--update" => o.update = true,
            "--accept-wrong" => o.accept_wrong = true,
            "--wrong" => o.wrong = true,
            "--top" => o.top = value().parse().expect("a number"),
            "--test" => o.test = Some(value()),
            "--reason" => o.reason = Some(value()),
            "--dump" => o.dump = Some(value().into()),
            // cargo test's own arguments
            _ if a.starts_with('-') => {}
            _ => o.files.push(a),
        }
    }
    o
}

fn main() -> ExitCode {
    rsympy::install();
    if std::env::args().any(|a| a == "--worker") {
        worker();
        return ExitCode::SUCCESS;
    }
    if std::env::args().any(|a| a == "--list") {
        return ExitCode::SUCCESS; // cargo test -- --list
    }
    self_test();
    let mut opts = options();
    // A plain `cargo test` replays what is in git, in some 10 seconds;
    // `./ci.sh suite` sets RSYMPY_SUITE=all.
    let everything = std::env::var_os("RSYMPY_SUITE").is_some_and(|v| v == "all");
    opts.quick |= opts.files.is_empty() && !everything;
    let paths: Vec<(String, PathBuf)> = shard_paths()
        .into_iter()
        .filter(|(f, _)| {
            if opts.quick && opts.files.is_empty() {
                !LARGE.contains(&f.as_str())
            } else {
                opts.files.is_empty() || opts.files.iter().any(|w| f.starts_with(w.as_str()))
            }
        })
        .collect();
    let (paths, unfinished): (Vec<_>, Vec<_>) = paths.into_iter().partition(|(_, p)| verified(p));
    if !unfinished.is_empty() {
        println!("{} unfinished recordings left out", unfinished.len());
    }
    if paths.is_empty() {
        println!("no recordings here; make them with ./ci.sh suite-record");
        return ExitCode::FAILURE;
    }
    if std::env::args().any(|a| a == "--round-trip") {
        return round_trip(&paths);
    }
    let start = Instant::now();
    let reports = run_all(&paths);
    print_details(&reports, &opts);
    print_tables(&reports, &opts);
    println!("replayed in {:.0} s", start.elapsed().as_secs_f64());
    gate(&reports, &opts, opts.files.is_empty())
}

/// Numbers what `New_`, `Ref_`, `Shared_` and `Class_` number from 1 in the
/// order they appear.
fn renumber_objects(text: &str) -> String {
    let mut seen: Vec<u64> = Vec::new();
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find("_(") {
        let (head, tail) = rest.split_at(i + 2);
        out.push_str(head);
        rest = tail;
        if ["New_(", "Ref_(", "Shared_(", "Class_("]
            .iter()
            .any(|k| head.ends_with(k))
        {
            let (n, end) = leading_number(tail);
            let at = seen.iter().position(|x| *x == n).unwrap_or_else(|| {
                seen.push(n);
                seen.len() - 1
            });
            out.push_str(&(at + 1).to_string());
            rest = &tail[end..];
        }
    }
    out.push_str(rest);
    out
}

/// Reads each text with `New_` in it and writes it again.
fn round_trip(paths: &[(String, PathBuf)]) -> ExitCode {
    fn texts(j: &Json, out: &mut Vec<String>) {
        match j {
            Json::Object(o) => o.iter().for_each(|(_, v)| texts(v, out)),
            Json::Array(a) => a.iter().for_each(|v| texts(v, out)),
            Json::String(s) if s.starts_with("New_(") || s.contains(" New_(") => {
                out.push(s.clone());
            }
            _ => {}
        }
    }
    let paths = paths.to_vec();
    let work = move || {
        std::panic::set_hook(Box::new(|_| {}));
        let (mut good, mut bad) = (0, 0);
        let mut missing: BTreeMap<String, usize> = BTreeMap::new();
        for (file, path) in &paths {
            let mut all = Vec::new();
            for line in load(path).events {
                texts(&serde_json::from_str(&line).expect("JSON"), &mut all);
            }
            all.sort();
            all.dedup();
            for t in all {
                ctx::reset();
                let again = std::panic::catch_unwind(AssertUnwindSafe(|| {
                    catch(|| instance::encode(&testing::parse_object(&t)))
                }));
                match again {
                    Ok(Ok(a)) if same_text(&renumber_objects(&a), &renumber_objects(&t)) => {
                        good += 1;
                    }
                    Ok(Err(e)) if e.kind == ErrorKind::NotPortedYet => {
                        *missing.entry(e.message).or_default() += 1;
                    }
                    other => {
                        bad += 1;
                        if bad <= 5 {
                            println!("{file}\n  {}\n  {:?}", clip(&t, 3000), other.ok());
                        }
                    }
                }
            }
        }
        println!("{good} texts come back the same, {bad} differ");
        for (what, n) in missing {
            println!("{n:7}  {}", clip(&what, 100));
        }
        bad == 0
    };
    let ok = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(work)
        .expect("a thread")
        .join()
        .expect("the thread");
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn run_all(paths: &[(String, PathBuf)]) -> Vec<Report> {
    let jobs = std::env::var("RSYMPY_SUITE_JOBS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(2, |n| n.get()));
    // Reading the shards, the big ones first.
    let size = |i: &usize| std::fs::metadata(&paths[*i].1).map_or(0, |m| m.len());
    let mut order: Vec<usize> = (0..paths.len()).collect();
    order.sort_by_key(|i| std::cmp::Reverse(size(i)));
    let next = AtomicUsize::new(0);
    let shards: Vec<Mutex<Option<Shard>>> = paths.iter().map(|_| Mutex::new(None)).collect();
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| {
                while let Some(i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                    *shards[*i].lock().expect("a shard") = Some(load(&paths[*i].1));
                }
            });
        }
    });
    let shards: Vec<Shard> = shards
        .into_iter()
        .map(|m| m.into_inner().expect("a shard").expect("it is loaded"))
        .collect();
    // The work, in blocks of events, so that no worker is left with a big
    // shard at the end. (A worker that goes on with the shard it has does
    // not read it again.)
    let blocks: Vec<(usize, usize, usize)> = order
        .iter()
        .flat_map(|i| {
            let n = shards[*i].events.len();
            (0..n)
                .step_by(BLOCK)
                .map(move |from| (*i, from, n.min(from + BLOCK)))
        })
        .collect();
    let next = AtomicUsize::new(0);
    let results = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..jobs.min(blocks.len()) {
            s.spawn(|| {
                let mut worker = Worker::start();
                while let Some((i, from, to)) = blocks.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let outcomes = worker.run(&paths[*i].1, *from, *to);
                    let mut results = results.lock().expect("the results");
                    results.push((*i, *from, outcomes));
                }
            });
        }
    });
    let mut results = results.into_inner().expect("the results");
    results.sort_by_key(|(i, from, _)| (*i, *from));
    let mut reports: Vec<Report> = shards
        .into_iter()
        .map(|shard| Report {
            outcomes: Vec::with_capacity(shard.events.len()),
            shard,
        })
        .collect();
    for (i, _, outcomes) in results {
        reports[i].outcomes.extend(outcomes);
    }
    reports
}

fn count<K: Ord>(map: &mut BTreeMap<K, usize>, k: K) {
    *map.entry(k).or_default() += 1;
}

fn ranked<K: Ord>(map: BTreeMap<K, usize>) -> Vec<(K, usize)> {
    let mut v: Vec<_> = map.into_iter().collect();
    v.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    v
}

fn print_details(reports: &[Report], opts: &Options) {
    if let Some(name) = &opts.test {
        for r in reports {
            for t in &r.shard.tests {
                let id = format!("{}::{}", r.shard.file, t["t"].as_str().expect("t"));
                if !id.ends_with(name.as_str()) {
                    continue;
                }
                println!("{id}: {} {}", test_bucket(t, &r.outcomes), t["why"]);
                for i in events_of(t) {
                    println!("  {}", show(&r.shard.events[i], 300));
                    if r.outcomes[i] != Outcome::Pass {
                        println!("      -> {}", clip(&format!("{:?}", r.outcomes[i]), 300));
                    }
                }
            }
        }
    }
    if let Some(path) = &opts.dump {
        // one JSON line for each test: its bucket, and its events that are
        // not passed with what they wait for
        let mut out = String::new();
        for r in reports {
            for t in &r.shard.tests {
                let waits: Vec<Json> = events_of(t)
                    .into_iter()
                    .filter(|i| r.outcomes[*i] != Outcome::Pass)
                    .map(|i| {
                        let why = match &r.outcomes[i] {
                            Outcome::NotPorted(m) | Outcome::Label(_, m) | Outcome::Wrong(m) => m,
                            o => &format!("{o:?}"),
                        };
                        json!([why, show(&r.shard.events[i], 1 << 20)])
                    })
                    .collect();
                let line = json!({
                    "file": r.shard.file,
                    "test": t["t"],
                    "bucket": test_bucket(t, &r.outcomes),
                    "waits": waits,
                });
                out.push_str(&line.to_string());
                out.push('\n');
            }
        }
        std::fs::write(path, out).expect("the dump is written");
    }
    if let Some(reason) = &opts.reason {
        for r in reports {
            for (e, o) in r.shard.events.iter().zip(&r.outcomes) {
                if let Outcome::NotPorted(m) | Outcome::Label(_, m) = o
                    && m.contains(reason.as_str())
                {
                    println!("{}: {}\n      -> {m}", r.shard.file, show(e, 300));
                }
            }
        }
    }
    if opts.wrong {
        for r in reports {
            for (e, o) in r.shard.events.iter().zip(&r.outcomes) {
                if let Outcome::Wrong(m) = o {
                    println!(
                        "WRONG {} {}\n   {}\n   got {}",
                        r.shard.file,
                        event_id(e),
                        show(e, 1 << 20),
                        clip(m, 1 << 20)
                    );
                }
            }
        }
    }
}

fn table(title: &str, buckets: &[&str], rows: &BTreeMap<String, Counts>) {
    let mut total = Counts::new();
    println!("\n{title}");
    print!("{:18}{:>8}", "", "total");
    for b in buckets {
        print!("{:>width$}", b, width = b.len().max(6) + 2);
    }
    println!();
    let line = |name: &str, c: &Counts| {
        let sum: usize = c.values().sum();
        print!("{name:18}{sum:>8}");
        for b in buckets {
            let n = c.get(b).copied().unwrap_or(0);
            let text = if n == 0 {
                "-".to_string()
            } else {
                n.to_string()
            };
            print!("{text:>width$}", width = b.len().max(6) + 2);
        }
        println!();
    };
    for (name, c) in rows {
        line(name, c);
        for (b, n) in c {
            *total.entry(b).or_default() += n;
        }
    }
    line("all", &total);
}

fn package(file: &str) -> String {
    file.split('/').next().expect("a path").to_string()
}

fn print_tables(reports: &[Report], opts: &Options) {
    let mut tests: BTreeMap<String, Counts> = BTreeMap::new();
    let mut events: BTreeMap<String, Counts> = BTreeMap::new();
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut tests_by_reason: BTreeMap<String, usize> = BTreeMap::new();
    let mut only: BTreeMap<String, usize> = BTreeMap::new();
    let mut labels: BTreeMap<(String, String), usize> = BTreeMap::new();
    let mut xfail = (0, 0);
    for r in reports {
        let pkg = package(&r.shard.file);
        let row = tests.entry(pkg.clone()).or_default();
        for t in &r.shard.tests {
            let bucket = test_bucket(t, &r.outcomes);
            count(row, bucket);
            let evs = events_of(t);
            if bucket == "xfail" {
                xfail.1 += 1;
                if !evs.is_empty() && evs.iter().all(|i| r.outcomes[*i] == Outcome::Pass) {
                    xfail.0 += 1;
                }
            }
            let why: BTreeSet<&String> = evs
                .iter()
                .filter_map(|i| match &r.outcomes[*i] {
                    Outcome::NotPorted(m) => Some(m),
                    _ => None,
                })
                .collect();
            if bucket == "not_ported" {
                for m in &why {
                    count(&mut tests_by_reason, (*m).clone());
                }
                if why.len() == 1 {
                    count(&mut only, why.first().expect("one").to_string());
                }
            }
        }
        let row = events.entry(pkg).or_default();
        for o in &r.outcomes {
            let b = event_bucket(o);
            let b = EVENT_BUCKETS
                .into_iter()
                .find(|x| *x == b)
                .unwrap_or_else(|| panic!("unknown label {b}"));
            count(row, b);
            match o {
                Outcome::NotPorted(m) => count(&mut reasons, m.clone()),
                Outcome::Label(l, m) => count(&mut labels, (l.clone(), m.clone())),
                _ => {}
            }
        }
    }
    table("Test functions", &TEST_BUCKETS, &tests);
    println!(
        "(xfail: tests SymPy itself expects to fail; {} of {} have every event matching)",
        xfail.0, xfail.1
    );
    table("Events (each once per test file)", &EVENT_BUCKETS, &events);
    println!("\nNot ported: tests stopped, tests stopped by nothing else, events, reason");
    for (m, n) in ranked(tests_by_reason).into_iter().take(opts.top) {
        println!(
            "{n:>6}{:>6}{:>8}  {}",
            only.get(&m).copied().unwrap_or(0),
            reasons.get(&m).copied().unwrap_or(0),
            clip(&m, 110)
        );
    }
    for label in ["unencodable", "unstable", "unportable"] {
        println!("\nEvents that are {label}, by reason");
        let these: BTreeMap<String, usize> = labels
            .iter()
            .filter(|((l, _), _)| l == label)
            .map(|((_, m), n)| (m.clone(), *n))
            .collect();
        for (m, n) in ranked(these).into_iter().take(opts.top) {
            println!("{n:>8}  {}", clip(&m, 120));
        }
    }
    println!();
}

// ---------------------------------------------------------------------------
// the gate

fn read_json(name: &str) -> Json {
    match std::fs::read_to_string(suite_dir().join(name)) {
        Ok(t) => serde_json::from_str(&t).unwrap_or_else(|e| panic!("{name}: {e}")),
        Err(_) => json!({}),
    }
}

fn write_json(name: &str, v: &Json) {
    let text = serde_json::to_string_pretty(v).expect("JSON");
    std::fs::write(suite_dir().join(name), text + "\n").expect("writing");
}

/// Compares the replayed files with `baseline.json` (`{file: [tests,
/// events]}` that pass) and `wrong.json` (`{file: {event id: what}}`).
fn gate(reports: &[Report], opts: &Options, complete: bool) -> ExitCode {
    let mut baseline = read_json("baseline.json");
    let mut ledger = read_json("wrong.json");
    let mut problems = Vec::new();
    let mut better = 0;
    let mut known = 0;
    if complete {
        let there: HashSet<&str> = reports.iter().map(|r| r.shard.file.as_str()).collect();
        for file in baseline.as_object().into_iter().flatten().map(|(f, _)| f) {
            if there.contains(file.as_str()) {
                continue;
            }
            if LARGE.contains(&file.as_str()) {
                println!(
                    "NOT REPLAYED: {file} ({} tests and {} events pass in the baseline); \
                     ./ci.sh suite does, once ./ci.sh suite-record {file} has made \
                     its recording",
                    baseline[file][0], baseline[file][1]
                );
            } else {
                problems.push(format!("{file} is in the baseline but has no recording"));
            }
        }
    }
    for r in reports {
        let file = &r.shard.file;
        let tests = r
            .shard
            .tests
            .iter()
            .filter(|t| test_bucket(t, &r.outcomes) == "pass")
            .count();
        let events = r.outcomes.iter().filter(|o| **o == Outcome::Pass).count();
        let old = |i: usize| baseline[file][i].as_u64().unwrap_or(0) as usize;
        if tests < old(0) || events < old(1) {
            problems.push(format!(
                "{file}: {tests} tests and {events} events pass, the baseline has {} and {}",
                old(0),
                old(1)
            ));
        } else if (tests, events) != (old(0), old(1)) {
            better += 1;
        }
        if opts.update && events > 0 {
            baseline[file] = json!([tests.max(old(0)), events.max(old(1))]);
        }

        let mut listed: BTreeSet<String> = ledger[file]
            .as_object()
            .into_iter()
            .flatten()
            .map(|(k, _)| k.clone())
            .collect();
        for (i, (e, o)) in r.shard.events.iter().zip(&r.outcomes).enumerate() {
            let Outcome::Wrong(got) = o else { continue };
            let id = event_id(e);
            if listed.remove(&id) {
                known += 1;
                continue;
            }
            let test = r.shard.tests.iter().find(|t| events_of(t).contains(&i));
            let test = test.map_or("?", |t| t["t"].as_str().expect("t"));
            let what = format!("{test}: {}; got {}", show(e, 200), clip(got, 120));
            if opts.update && opts.accept_wrong {
                ledger[file][&id] = json!(what);
            } else {
                problems.push(format!("new wrong answer in {file}: {what}"));
            }
        }
        for id in listed {
            if opts.update {
                let entries = ledger[file].as_object_mut().expect("entries");
                entries.remove(&id);
                if entries.is_empty() {
                    ledger.as_object_mut().expect("files").remove(file);
                }
            } else {
                problems.push(format!(
                    "{file}: the ledger entry {id} is not wrong any more; run with --update"
                ));
            }
        }
    }
    println!("{known} known wrong answers (oracle/suite/wrong.json)");
    if opts.update {
        if let Some(o) = ledger.as_object_mut() {
            o.retain(|_, v| !v.is_null());
        }
        write_json("baseline.json", &baseline);
        write_json("wrong.json", &ledger);
    } else if better > 0 {
        println!("{better} files pass more than the baseline says; run with --update to keep it");
    }
    if problems.is_empty() {
        println!("suite: ok");
        return ExitCode::SUCCESS;
    }
    for p in problems.iter().take(60) {
        println!("FAILED {p}");
    }
    println!("suite: {} problems", problems.len());
    ExitCode::FAILURE
}

/// The comparison itself, on made-up events: right answers pass, and a
/// changed answer, exception, type or order does not.
fn self_test() {
    let check = |line: &str, want: &str| {
        let got = replay(line, false);
        assert_eq!(event_bucket(&got), want, "self-test: {line}: {got:?}");
    };
    let add = |r: &str| {
        format!(
            r#"{{"o":"op","n":"+","a":[{{"expr":"Symbol('x')"}},{{"expr":"Symbol('x')"}}],"r":{r}}}"#
        )
    };
    check(&add(r#"{"expr":"Mul(Integer(2), Symbol('x'))"}"#), "pass");
    check(&add(r#"{"expr":"Mul(Symbol('x'), Integer(2))"}"#), "wrong");
    check(&add(r#"{"expr":"Mul(Integer(3), Symbol('x'))"}"#), "wrong");
    check(&add(r#"{"error":"TypeError"}"#), "wrong");
    check(&add(r#"{"str":"2*x"}"#), "wrong");
    let div = |r: &str| {
        format!(r#"{{"o":"op","n":"//","a":[{{"expr":"Integer(1)"}},{{"int":"2"}}],"r":{r}}}"#)
    };
    check(&div(r#"{"expr":"Integer(0)"}"#), "pass");
    check(&div(r#"{"int":"0"}"#), "wrong");
    let kw = r#"{"o":"call","n":"Symbol","f":{"class":"sympy.core.symbol.Symbol"},"a":[{"str":"x"}],"k":{"zero":{"bool":true},"real":{"bool":true}},"r":{"expr":"Symbol('x', zero=True, real=True)"}}"#;
    check(kw, "pass");
    check(
        r#"{"o":"call","n":"no.such","f":{"global":"no.such"},"a":[],"r":{"int":"1"}}"#,
        "not_ported",
    );
    assert_eq!(
        renumber(
            "a dummy_index=7) dummy_index=1000009) dummy_index=1000004)",
            KEY,
            &HashSet::from([7])
        ),
        "a dummy_index=7) dummy_index=1000000) dummy_index=1000001)"
    );
    assert!(same(
        &json!({"int": Int::from(1).to_string()}),
        &json!({"int": "1"})
    ));
}
