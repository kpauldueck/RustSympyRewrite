//! Differential tests of `sympy.solvers.solvers` against SymPy: replays
//! `oracle/diff/solvers_solve.json` (see `oracle/gen_diff_solve.py`).

use std::collections::BTreeMap;

use rsympy_core::parsing::{
    Obj, STANDARD_TRANSFORMATIONS, dispatch, namespace::Namespace, parse_expr_ns,
};
use rsympy_core::printing::repr::srepr;
use rsympy_core::{ErrorKind, Expr, catch, ctx};
use rsympy_solvers::{exprs, solvers};

/// How many vectors must at least give an answer. The others wait for polys,
/// matrices and simplify; raise the number when those arrive.
const ANSWERED: usize = 4220;

// must be the same as in the generator
const SYMBOLS: [(&str, &str); 8] = [
    ("p", "Symbol('p', positive=True)"),
    ("r", "Symbol('r', real=True)"),
    ("k", "Symbol('k', integer=True)"),
    ("m", "Symbol('m', negative=True)"),
    ("i", "Symbol('i', imaginary=True)"),
    ("nz", "Symbol('nz', nonzero=True)"),
    ("f", "Function('f')"),
    ("g", "Function('g')"),
];
const PRIVATE: [&str; 8] = [
    "_invert",
    "denoms",
    "_simple_dens",
    "_ispow",
    "unrad",
    "_vsolve",
    "_solve",
    "_tsolve",
];

/// The generator's `text(v)`.
fn text(o: &Obj) -> String {
    let all = |v: &[Obj]| v.iter().map(text).collect::<Vec<_>>();
    match o {
        Obj::Expr(e) => srepr(e),
        Obj::None => "None".into(),
        Obj::Bool(b) => if *b { "True" } else { "False" }.into(),
        Obj::Int(i) => i.to_string(),
        Obj::List(v) => format!("[{}]", all(&v.borrow()).join(", ")),
        Obj::Tuple(v) => format!("({})", all(v).join(", ")),
        Obj::Set(v) => {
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
        o => panic!("no text for {o:?}"),
    }
}

fn expr(o: &Obj) -> Expr {
    rsympy_core::parsing::eval::sympify_expr(o)
}

fn items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::List(v) => v.borrow().clone(),
        Obj::Tuple(v) => v.to_vec(),
        _ => panic!("no sequence"),
    }
}

fn run(op: &str, code: &str, locals: &[(String, Obj)]) -> String {
    let mut ns = Namespace::new();
    for (k, v) in locals {
        ns.local.insert(k.clone(), v.clone());
    }
    let v = parse_expr_ns(code, &mut ns, &STANDARD_TRANSFORMATIONS, true);
    let rows = |v: &Obj| -> Vec<Vec<Expr>> {
        let row = |r: &Obj| items(r).iter().map(expr).collect();
        items(v).iter().map(row).collect()
    };
    let fuzzy = |b: Option<bool>| b.map_or(Obj::None, Obj::Bool);
    let v = match op {
        "eval" => v,
        "is_constant" => {
            let args = items(&v);
            let wrt: Vec<Expr> = items(&args[1]).iter().map(expr).collect();
            fuzzy(exprs::is_constant(&expr(&args[0]), &wrt, true))
        }
        "equals" => {
            let args = items(&v);
            fuzzy(exprs::equals(&expr(&args[0]), &expr(&args[1])))
        }
        "det_perm" => Obj::Expr(solvers::det_perm(&rows(&v))),
        "det_minor" => Obj::Expr(solvers::det_minor(&rows(&v))),
        "det_quick" => Obj::Expr(solvers::det_quick(&rows(&v), None)),
        "inv_quick" => {
            let inv = solvers::inv_quick(&rows(&v));
            let row = |r: Vec<Expr>| Obj::list(r.into_iter().map(Obj::Expr).collect());
            Obj::list(inv.into_iter().map(row).collect())
        }
        op => panic!("no such op: {op}"),
    };
    text(&v)
}

#[test]
fn matches_sympy() {
    rsympy_solvers::install();
    let path = std::env::var("RSYMPY_SOLVE_VECTORS").unwrap_or_else(|_| {
        concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../oracle/diff/solvers_solve.json"
        )
        .into()
    });
    let vectors: Vec<(String, String, String)> =
        serde_json::from_str(&std::fs::read_to_string(path).expect("the vectors")).expect("JSON");
    let plain = |s: &str| parse_expr_ns(s, &mut Namespace::new(), &STANDARD_TRANSFORMATIONS, true);
    let mut locals: Vec<(String, Obj)> = SYMBOLS
        .iter()
        .map(|(n, code)| (n.to_string(), plain(code)))
        .collect();
    for n in ["x", "y", "z", "a", "b", "c", "d"] {
        locals.push((n.into(), plain(&format!("Symbol('{n}')"))));
    }
    for n in PRIVATE {
        let target = format!("sympy.solvers.solvers.{n}");
        locals.push((n.into(), dispatch::object(&target, false)));
    }

    let mut answered = 0;
    let mut wrong = Vec::new();
    let mut missing: BTreeMap<String, usize> = BTreeMap::new();
    let prec = rsympy_mpf::ctx::prec();
    for (op, code, want) in &vectors {
        let got = match catch(|| run(op, code, &locals)) {
            Ok(v) => v,
            Err(e) if e.kind == ErrorKind::NotPortedYet => {
                *missing.entry(e.to_string()).or_default() += 1;
                continue;
            }
            Err(e) => format!("{:?}", e.kind),
        };
        answered += 1;
        if got != *want {
            wrong.push(format!("{op} {code}\n    want {want}\n    got  {got}"));
        }
        assert_eq!(rsympy_mpf::ctx::prec(), prec, "precision after {code}");
    }
    assert!(ctx::evaluate());
    let mut missing: Vec<_> = missing.into_iter().collect();
    missing.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    println!("{answered} of {} answered; missing:", vectors.len());
    for (what, n) in missing.iter().take(40) {
        println!("{n:6} {what}");
    }
    assert!(
        wrong.is_empty(),
        "{} wrong answers:\n{}",
        wrong.len(),
        wrong[..wrong.len().min(60)].join("\n")
    );
    assert!(answered >= ANSWERED, "only {answered} vectors answered");
}
