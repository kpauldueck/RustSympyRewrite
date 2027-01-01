//! Answers lines of SymPy code, for the comparison on random problems
//! (`oracle/fuzz.py`).
//!
//! Each line on stdin is a JSON string of code, read as `sympify` reads it,
//! behind lines that import what it names.
//! For each, one line on stdout: the object `{"repr", "str", "latex",
//! "pretty"}` of the answer, where a text that could not be made is an
//! `{"error": class}`, `{"unported": message}` or `{"panic": message}`, or
//! one of these for the whole answer. `"timeout"` ends the process, as a
//! crash does; the caller starts it again behind that line.
//!
//! A line that is a JSON list is a session: `["import", "class ... as X"]`,
//! `["import", "*"]`, `["orders", "any"]` (an answer may depend on the order of
//! a set), `["packages", "numpy"]` (the package is there), `["value", name, value]` (as `oracle/suite/codec.py`
//! writes it), `["missing", name]` and `["run", statement]`, answered by a list with one
//! item for each of its statements: null, or the answer of an expression,
//! with what was printed under "printed".
//!
//! With `RSYMPY_ASK_TIMES=1`, stderr gets the nanoseconds of each line; with
//! `RSYMPY_ASK_TIMES=steps`, those of each step of a session as it ends, and
//! `end`.

use std::cell::RefCell;
use std::panic::AssertUnwindSafe;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use rsympy::core::error::SympyError;
use rsympy::core::parsing::pyrun::{Ready, Session, make_ready};
use rsympy::core::parsing::{Obj, import_from, instance, namespace, object_at};
use rsympy::core::printing::latex::latex_obj;
use rsympy::core::printing::pretty::{PrettySettings, pretty};
use rsympy::core::printing::repr::{ReprSettings, srepr_obj};
use rsympy::core::printing::{obj_from_py, str::sstr_obj};
use rsympy::core::{ErrorKind, catch, ctx, polys, testing};
use rsympy::raw::{LatexSettings, StrSettings, SympifyOptions, sympify_str_with};
use serde_json::{Value as Json, json};

#[path = "../tests/common/decode.rs"]
#[allow(dead_code)]
mod decode;

/// Seconds of real time for one line or statement, unless set in `RSYMPY_ASK_LIMIT`.
const LIMIT: u64 = 20;

fn failure(e: &SympyError) -> Json {
    match e.kind {
        ErrorKind::NotPortedYet => json!({"unported": e.message}),
        // (to look into a difference)
        kind if std::env::var_os("RSYMPY_ASK_MESSAGES").is_some() => {
            json!({"error": format!("{}: {}", kind.python_name(), e.message)})
        }
        kind => json!({"error": kind.python_name()}),
    }
}

/// The number of the line or statement that runs, from 1 (0: none).
static LINE: AtomicU64 = AtomicU64::new(0);

/// Another line or statement begins, with its own time.
fn next() {
    static LAST: AtomicU64 = AtomicU64::new(0);
    LINE.store(LAST.fetch_add(1, Ordering::Relaxed) + 1, Ordering::Relaxed);
}

/// What `f` gives, or how it failed.
fn attempt<T>(f: impl FnOnce() -> T) -> Result<T, Json> {
    match std::panic::catch_unwind(AssertUnwindSafe(|| catch(f))) {
        Ok(Ok(v)) => Ok(v),
        Ok(Err(e)) => Err(failure(&e)),
        Err(payload) => {
            let msg = payload
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| payload.downcast_ref::<&str>().copied())
                .unwrap_or("?");
            Err(json!({"panic": msg}))
        }
    }
}

fn text(f: impl FnOnce() -> String) -> Json {
    attempt(f).map_or_else(|e| e, |s| json!(testing::number_objects(&s)))
}

/// `srepr(o, order="none")`.
fn repr(o: &Obj) -> String {
    let settings = ReprSettings {
        order: Some("none".into()),
        ..ReprSettings::default()
    };
    srepr_obj(&obj_from_py(o), settings)
}

/// `ordered` of `fuzz.py`: `o` with a list, ordered by the text of the items,
/// for every set in it.
fn ordered(o: &Obj) -> Obj {
    let all = |v: &[Obj]| v.iter().map(ordered).collect::<Vec<_>>();
    let set = |name: &str, v: &[Obj]| {
        let mut items = all(v);
        items.sort_by_cached_key(repr);
        items.insert(0, Obj::Str(name.into()));
        Obj::List(Rc::new(RefCell::new(items)))
    };
    match o {
        Obj::Set(v) => set("set", &v.to_vec()),
        Obj::FrozenSet(v) => set("frozenset", &v.to_vec()),
        Obj::Tuple(v) => Obj::Tuple(Rc::new(all(v))),
        Obj::List(v) => Obj::List(Rc::new(RefCell::new(all(&v.borrow())))),
        Obj::Dict(v) => {
            let v = v.borrow();
            let pairs = v.iter().map(|(k, v)| (k.clone(), ordered(v)));
            Obj::Dict(Rc::new(RefCell::new(pairs.collect())))
        }
        o => o.clone(),
    }
}

fn fresh() {
    rsympy::core::parsing::matplotlib::install(false);
    rsympy::core::parsing::scipy::install(false);
    rsympy::core::parsing::numpy::install(false);
    ctx::reset();
    instance::forget();
    polys::rootoftools::clear_cache();
}

/// The name and object of `class sympy.core.mul.Mul as Mul` (or `function
/// ...`) or `int 3 as int_3` (or `float ...`).
fn import(line: &str) -> (&str, Obj) {
    let [kind, path, _, name] = line.split(' ').collect::<Vec<_>>()[..] else {
        panic!("`{line}` imports nothing");
    };
    let object = match kind {
        "int" => Obj::Int(path.parse().expect("an int")),
        "float" => Obj::Float(path.parse().expect("a float")),
        "sympy" => match path.rsplit_once('.') {
            None => namespace::default_global_obj(path).expect("a name of sympy"),
            Some((module, name)) => import_from(&format!("sympy.{module}"), name),
        },
        kind => object_at(path, kind == "class"),
    };
    (name, object)
}

fn texts(o: &Obj) -> Json {
    json!({
        "repr": text(|| repr(&ordered(o))),
        "str": text(|| sstr_obj(&obj_from_py(o), StrSettings::default())),
        "latex": text(|| latex_obj(&obj_from_py(o), LatexSettings::default())),
        "pretty": text(|| pretty(&obj_from_py(o), PrettySettings::default())),
    })
}

/// `f()`, a step of a session.
fn timed<T>(f: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let v = f();
    if std::env::var("RSYMPY_ASK_TIMES").is_ok_and(|s| s == "steps") {
        eprintln!("{}", start.elapsed().as_nanos());
    }
    v
}

fn session(steps: &[Json]) -> Vec<Json> {
    fresh();
    let mut out = vec![];
    let mut session = Session::default();
    for step in steps {
        let [Some(kind), Some(code)] = [step[0].as_str(), step[1].as_str()] else {
            panic!("a step begins with two strings");
        };
        next();
        match (kind, code) {
            ("import", "*") => session.import_all(),
            ("orders", "any") => ctx::allow_any_set_order(),
            ("packages", "numpy") => rsympy::core::parsing::numpy::install(true),
            ("packages", "scipy") => rsympy::core::parsing::scipy::install(true),
            ("packages", "matplotlib") => rsympy::core::parsing::matplotlib::install(true),
            ("missing", name) => session.missing(name, format!("no {name} here")),
            // `["value", name, what codec.py writes for it, [module, name there]]`
            ("value", name)
                if let [Some(module), Some(there)] = [step[3][0].as_str(), step[3][1].as_str()]
                    && attempt(|| session.import_from(module, there, name)) == Ok(true) => {}
            ("value", name) => match attempt(|| {
                // (each text numbers its objects from 1)
                instance::forget_numbers();
                decode::decode(&step[2])
            }) {
                Ok(o) => session.bind(name, o),
                Err(e) => {
                    let why = e["unported"].as_str().map(str::to_string);
                    session.missing(name, why.unwrap_or_else(|| format!("reading {name}")));
                }
            },
            ("import", line) => {
                let (name, object) = import(line);
                session.bind(name, object);
            }
            _ => out.push(timed(|| match attempt(|| session.run(code)) {
                Err(e) => e,
                Ok(Err(e)) => failure(&e),
                Ok(Ok((None | Some(Obj::None), printed))) if printed.is_empty() => Json::Null,
                Ok(Ok((v, printed))) => {
                    let mut a = match &v {
                        None | Some(Obj::None) => json!({}),
                        Some(o) => texts(o),
                    };
                    if !printed.is_empty() {
                        a["printed"] = json!(testing::number_objects(&printed));
                    }
                    a
                }
            })),
        }
    }
    out
}

fn answer(code: &str) -> Json {
    fresh();
    // lines `class sympy.core.mul.Mul as Mul` (or `function ...`) and
    // `int 3 as int_3` (or `float ...`) come first
    let mut lines: Vec<&str> = code.split('\n').collect();
    let code = lines.pop().expect("one line");
    let mut options = SympifyOptions::default();
    for line in lines {
        let (name, object) = match attempt(|| import(line)) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let locals = options.locals.get_or_insert_default();
        locals.insert(name.to_string(), object);
    }
    let o: Obj = match attempt(|| sympify_str_with(code, options)) {
        Ok(o) => o,
        Err(e) => return e,
    };
    texts(&o)
}

fn main() {
    let limit = std::env::var("RSYMPY_ASK_LIMIT").map_or(LIMIT, |s| s.parse().expect("seconds"));
    std::panic::set_hook(Box::new(|_| {}));
    rsympy::raw::install();
    // (WebAssembly has no threads: there the calculation looks at the clock)
    #[cfg(target_family = "wasm")]
    answers(rsympy::core::stack_left(), Some(Duration::from_secs(limit)));
    #[cfg(not(target_family = "wasm"))]
    on_threads(limit);
}

/// The answers on a thread with a large stack, while another one looks at the
/// clock.
#[cfg(not(target_family = "wasm"))]
fn on_threads(limit: u64) {
    std::thread::spawn(move || {
        // (the ticks that the line has had)
        let (mut line, mut ticks) = (0, 0);
        loop {
            std::thread::sleep(Duration::from_millis(100));
            let now = LINE.load(Ordering::Relaxed);
            ticks = if now == line { ticks + 1 } else { 0 };
            line = now;
            if line != 0 && ticks > limit * 10 {
                println!("\"timeout\"");
                std::process::exit(3);
            }
        }
    });
    let main = std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| answers(512 << 20, None))
        .expect("a thread");
    main.join().expect("the thread");
}

/// An answer for each line, on a stack of so many bytes.
fn answers(stack: usize, limit: Option<Duration>) {
    rsympy::core::limit_stack(stack);
    // (to compare the two ways that the interpreter runs code)
    match std::env::var("RSYMPY_CODE_READY").as_deref() {
        Ok("never") => make_ready(Ready::Never),
        Ok("always") => make_ready(Ready::Always),
        _ => {}
    }
    ctx::set_fixes(std::env::var_os("RSYMPY_ASK_FIXES").is_some());
    let times = std::env::var("RSYMPY_ASK_TIMES").ok();
    for line in std::io::stdin().lines() {
        let code: Json = serde_json::from_str(&line.expect("stdin")).expect("JSON");
        next();
        let start = Instant::now();
        rsympy::core::set_deadline(limit.map(|l| start + l));
        // (these modules rename the class `adjoint`)
        let dagger = code.to_string().contains("sympy.physics.quantum");
        let (a, _) = ctx::with_adjoint_is_dagger(dagger, || {
            // (what the code prints)
            ctx::capture_output(|| match &code {
                Json::Array(steps) => json!(session(steps)),
                code => answer(code.as_str().expect("a string or a list")),
            })
        });
        LINE.store(0, Ordering::Relaxed);
        if limit.is_some_and(|l| start.elapsed() >= l) {
            println!("\"timeout\"");
            std::process::exit(3);
        }
        match times.as_deref() {
            None => {}
            Some("steps") => eprintln!("end"),
            Some(_) => eprintln!("{}", start.elapsed().as_nanos()),
        }
        println!("{a}");
    }
}
