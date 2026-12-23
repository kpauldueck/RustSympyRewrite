//! Evaluates each line of stdin as SymPy code and prints the answer.
use rsympy_core::catch;
use rsympy_core::parsing::{Obj, STANDARD_TRANSFORMATIONS, namespace::Namespace, parse_expr_ns};
fn main() {
    let t = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(|| {
            rsympy_solvers::install();
            let mut ns = Namespace::new();
            for l in std::io::stdin().lines() {
                let l = l.unwrap();
                if l.trim().is_empty() {
                    continue;
                }
                let t = std::time::Instant::now();
                let (name, code) = match l.split_once(":=") {
                    Some((n, c)) => (Some(n.trim().to_string()), c.to_string()),
                    None => (None, l.clone()),
                };
                match catch(|| parse_expr_ns(&code, &mut ns, &STANDARD_TRANSFORMATIONS, true)) {
                    Ok(v) => match name {
                        Some(n) => {
                            ns.local.insert(n, v);
                        }
                        None => println!("{l}\n   = {} [{:?}]", show(&v), t.elapsed()),
                    },
                    Err(e) => println!("{l}\n   ! {e} [{:?}]", t.elapsed()),
                }
            }
        })
        .unwrap();
    t.join().unwrap();
}
fn show(o: &Obj) -> String {
    match o {
        Obj::Expr(e) => e.to_string(),
        Obj::List(v) => format!(
            "[{}]",
            v.borrow().iter().map(show).collect::<Vec<_>>().join(", ")
        ),
        Obj::Tuple(v) => format!("({})", v.iter().map(show).collect::<Vec<_>>().join(", ")),
        Obj::Dict(d) => format!(
            "{{{}}}",
            d.borrow()
                .iter()
                .map(|(k, v)| format!("{}: {}", show(k), show(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        o => format!("{o:?}"),
    }
}
