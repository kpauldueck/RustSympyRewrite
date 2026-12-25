//! `oracle/diff/solvers_solve_more.json`: the solvers on everyday problems,
//! against SymPy's answers (see `oracle/gen_diff_solve_more.py`).
//!
//! `RSYMPY_SOLVE_MORE=file` replays another file of vectors, and
//! `RSYMPY_SOLVE_MORE_OUT=file` writes each vector's outcome and time.

use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

use rsympy_core::parsing::{
    Obj, STANDARD_TRANSFORMATIONS, dispatch, namespace::Namespace, parse_expr_ns,
};
use rsympy_core::printing::repr::srepr;
use rsympy_core::{ErrorKind, catch, ctx};

/// How many vectors wait for code that is not ported. Only ever lower it.
const NOT_PORTED: usize = 2;

// must be the same as in the generator
const SYMBOLS: [(&str, &str); 9] = [
    ("p", "Symbol('p', positive=True)"),
    ("q", "Symbol('q', positive=True)"),
    ("r", "Symbol('r', real=True)"),
    ("s", "Symbol('s', real=True)"),
    ("k", "Symbol('k', integer=True)"),
    ("n", "Symbol('n', integer=True, positive=True)"),
    ("m", "Symbol('m', negative=True)"),
    ("nn", "Symbol('nn', nonnegative=True)"),
    ("f", "Function('f')"),
];
const PLAIN: [&str; 11] = ["x", "y", "z", "t", "u", "v", "w", "a", "b", "c", "d"];

/// The generator's `text(v)`.
fn text(o: &Obj) -> String {
    let all = |v: &[Obj]| v.iter().map(text).collect::<Vec<_>>();
    match o {
        Obj::Expr(e) => srepr(e),
        Obj::None => "None".into(),
        Obj::Bool(b) => if *b { "True" } else { "False" }.into(),
        Obj::Int(i) => i.to_string(),
        Obj::Str(s) => format!("'{s}'"),
        Obj::List(v) => format!("[{}]", all(&v.borrow()).join(", ")),
        Obj::Tuple(v) => format!("({})", all(v).join(", ")),
        Obj::Set(v) | Obj::FrozenSet(v) => {
            let mut v = all(&v.to_vec());
            v.sort();
            format!("{{{}}}", v.join(", "))
        }
        Obj::Dict(d) => {
            let items = d.borrow();
            let items = items
                .iter()
                .map(|(k, v)| format!("{}: {}", text(k), text(v)));
            format!("{{{}}}", items.collect::<Vec<_>>().join(", "))
        }
        Obj::Matrix(m) => {
            let m = m.borrow();
            let row = |i: usize| {
                let row: Vec<_> = (0..m.cols()).map(|j| srepr(&m.get(i, j))).collect();
                format!("[{}]", row.join(", "))
            };
            format!(
                "[{}]",
                (0..m.rows()).map(row).collect::<Vec<_>>().join(", ")
            )
        }
        o => format!("no text for {o:?}"),
    }
}

/// The generator's `numbered(text)`.
fn numbered(text: &str) -> String {
    const KEY: &str = "dummy_index=";
    let mut seen = HashMap::new();
    let mut parts = text.split(KEY);
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let end = part
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(part.len());
        let next = seen.len();
        let n = *seen.entry(&part[..end]).or_insert(next);
        out += &format!("{KEY}{n}{}", &part[end..]);
    }
    out
}

struct Outcome {
    code: String,
    want: String,
    /// The answer, or what is not ported.
    got: Result<String, String>,
    seconds: f64,
}

fn replay(vectors: Vec<(String, String)>) -> Vec<Outcome> {
    rsympy_solvers::install();
    let plain = |s: &str| parse_expr_ns(s, &mut Namespace::new(), &STANDARD_TRANSFORMATIONS, true);
    let mut locals: Vec<(String, Obj)> = SYMBOLS
        .iter()
        .map(|(n, code)| (n.to_string(), plain(code)))
        .collect();
    for n in PLAIN {
        locals.push((n.into(), plain(&format!("Symbol('{n}')"))));
    }
    let unrad = dispatch::object("sympy.solvers.solvers.unrad", false);
    locals.push(("unrad".into(), unrad));
    let one = |(code, want): (String, String)| {
        ctx::reset();
        let start = Instant::now();
        let run = || {
            let mut ns = Namespace::new();
            for (k, v) in &locals {
                ns.local.insert(k.clone(), v.clone());
            }
            let v = parse_expr_ns(&code, &mut ns, &STANDARD_TRANSFORMATIONS, true);
            numbered(&text(&v))
        };
        let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| catch(run)));
        let got = match got {
            Ok(Ok(v)) => Ok(v),
            Ok(Err(e)) if e.kind == ErrorKind::NotPortedYet => Err(e.message),
            Ok(Err(e)) => Ok(e.kind.python_name().to_string()),
            Err(_) => Ok("(a crash)".to_string()),
        };
        let seconds = start.elapsed().as_secs_f64();
        Outcome {
            code,
            want,
            got,
            seconds,
        }
    };
    vectors.into_iter().map(one).collect()
}

#[test]
fn matches_sympy() {
    let path = std::env::var("RSYMPY_SOLVE_MORE").unwrap_or_else(|_| {
        concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../oracle/diff/solvers_solve_more.json"
        )
        .into()
    });
    let vectors: Vec<(String, String)> =
        serde_json::from_str(&std::fs::read_to_string(path).expect("the vectors")).expect("JSON");
    const THREADS: usize = 4;
    let part = |i: usize| {
        let mine = vectors.iter().skip(i).step_by(THREADS).cloned().collect();
        // (the solvers call each other more deeply than a test's thread allows)
        let big = std::thread::Builder::new().stack_size(256 << 20);
        big.spawn(move || replay(mine)).expect("a thread")
    };
    let threads: Vec<_> = (0..THREADS).map(part).collect();
    let outcomes: Vec<Outcome> = threads
        .into_iter()
        .flat_map(|t| t.join().expect("no crash outside a vector"))
        .collect();

    if let Ok(file) = std::env::var("RSYMPY_SOLVE_MORE_OUT") {
        let line = |o: &Outcome| {
            let (kind, got) = match &o.got {
                Ok(v) if *v == o.want => ("ok", v),
                Ok(v) => ("wrong", v),
                Err(e) => ("not ported", e),
            };
            serde_json::json!([kind, o.seconds, o.code, o.want, got]).to_string() + "\n"
        };
        std::fs::write(file, outcomes.iter().map(line).collect::<String>()).expect("written");
    }
    let mut missing: BTreeMap<&str, usize> = BTreeMap::new();
    let mut wrong = Vec::new();
    for o in &outcomes {
        match &o.got {
            Err(e) => *missing.entry(e).or_default() += 1,
            Ok(v) if *v != o.want => {
                wrong.push(format!("{}\n    want {}\n    got  {v}", o.code, o.want));
            }
            Ok(_) => {}
        }
    }
    let waiting: usize = missing.values().sum();
    println!("{} vectors, {waiting} not ported:", outcomes.len());
    for (what, n) in &missing {
        println!("{n:6} {what}");
    }
    assert!(
        wrong.is_empty(),
        "{} wrong answers:\n{}",
        wrong.len(),
        wrong[..wrong.len().min(60)].join("\n")
    );
    assert!(waiting <= NOT_PORTED, "{waiting} vectors are not ported");
}
