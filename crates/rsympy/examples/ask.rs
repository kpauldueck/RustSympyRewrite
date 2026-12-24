//! Answers lines of SymPy code, for the comparison on random problems
//! (`oracle/fuzz.py`).
//!
//! Each line on stdin is a JSON string of code, read as `sympify` reads it,
//! behind lines that import what it names.
//! For each, one line on stdout: the object `{"repr", "str", "latex",
//! "pretty"}` of the answer, where a text that could not be made is an
//! `{"error": class}`, `{"unported": message}` or `{"panic": message}`, or
//! one of these for the whole answer. `"printed"` has what the code printed. `"timeout"` ends the process, as a
//! crash does; the caller starts it again behind that line.

use std::cell::RefCell;
use std::panic::AssertUnwindSafe;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use rsympy::core::parsing::{Obj, dispatch, instance, pyrun};
use rsympy::core::printing::latex::latex_obj;
use rsympy::core::printing::pretty::{PrettySettings, pretty};
use rsympy::core::printing::repr::{ReprSettings, srepr_obj};
use rsympy::core::printing::{obj_from_py, str::sstr_obj};
use rsympy::core::{ErrorKind, catch, ctx, polys, testing};
use rsympy::{LatexSettings, StrSettings, SympifyOptions, sympify_str_with};
use serde_json::{Value as Json, json};

/// Seconds of real time for one line, unless set in `RSYMPY_ASK_LIMIT`.
const LIMIT: u64 = 20;

/// What `f` gives, or how it failed.
fn attempt<T>(f: impl FnOnce() -> T) -> Result<T, Json> {
    match std::panic::catch_unwind(AssertUnwindSafe(|| catch(f))) {
        Ok(Ok(v)) => Ok(v),
        Ok(Err(e)) if e.kind == ErrorKind::NotPortedYet => Err(json!({"unported": e.message})),
        Ok(Err(e)) => Err(json!({"error": e.kind.python_name()})),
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
        Obj::Set(v) => set("set", v),
        Obj::FrozenSet(v) => set("frozenset", v),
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

fn answer(code: &str) -> Json {
    ctx::reset();
    instance::forget();
    polys::rootoftools::clear_cache();
    // lines `class sympy.core.mul.Mul as Mul` (or `function ...`) and
    // `int 3 as int_3` (or `float ...`) come first
    let mut lines: Vec<&str> = code.split('\n').collect();
    let code = lines.pop().expect("one line");
    let mut options = SympifyOptions::default();
    for line in lines {
        let [kind, path, _, name] = line.split(' ').collect::<Vec<_>>()[..] else {
            panic!("`{line}` imports nothing");
        };
        let locals = options.locals.get_or_insert_default();
        let object = match kind {
            "int" => Obj::Int(path.parse().expect("an int")),
            "float" => Obj::Float(path.parse().expect("a float")),
            kind => dispatch::object(path, kind == "class"),
        };
        locals.insert(name.to_string(), object);
    }
    let (o, printed) = match attempt(|| pyrun::printed(|| sympify_str_with(code, options))) {
        Ok(o) => o,
        Err(e) => return e,
    };
    json!({
        "repr": text(|| repr(&ordered(&o))),
        "str": text(|| sstr_obj(&obj_from_py(&o), StrSettings::default())),
        "latex": text(|| latex_obj(&obj_from_py(&o), LatexSettings::default())),
        "pretty": text(|| pretty(&obj_from_py(&o), PrettySettings::default())),
        "printed": printed,
    })
}

fn main() {
    // the line that runs, from 1 (0: none), and the ticks it has had
    static LINE: AtomicU64 = AtomicU64::new(0);
    let limit = std::env::var("RSYMPY_ASK_LIMIT").map_or(LIMIT, |s| s.parse().expect("seconds"));
    std::panic::set_hook(Box::new(|_| {}));
    rsympy::install();
    std::thread::spawn(move || {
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
        .spawn(|| {
            for (i, line) in std::io::stdin().lines().enumerate() {
                let code: String = serde_json::from_str(&line.expect("stdin")).expect("JSON");
                LINE.store(i as u64 + 1, Ordering::Relaxed);
                // (these modules rename the class `adjoint`)
                let dagger = code.contains("sympy.physics.quantum.");
                let a = ctx::with_adjoint_is_dagger(dagger, || answer(&code));
                LINE.store(0, Ordering::Relaxed);
                println!("{a}");
            }
        })
        .expect("a thread");
    main.join().expect("the thread");
}
