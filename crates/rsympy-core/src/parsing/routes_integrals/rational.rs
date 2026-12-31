//! Names of the rational area: `rationaltools` and `heurisch`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::integrals::heurisch::{self, HeurischOptions, Mapping};
use crate::integrals::rationaltools::{self as rt, Quotient};
use crate::parsing::eval::{Args, new_set, sympify_expr};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr, expr_items, exprs, flag, given, pair, small, sympified};
use crate::polys::Poly;
use crate::symbol::symbol;

use super::Method;

pub(super) const METHODS: &[Method] = &[];

fn poly(o: Option<Obj>, what: &str) -> Poly {
    let e = basic(o, what);
    match Poly::of(&e) {
        Some(p) => p.clone(),
        None => not_ported(format!("{what} of what is no Poly")),
    }
}

/// `heurisch`'s arguments, which are `heurisch_wrapper`'s too.
fn heurisch_args(args: &mut Args) -> (Expr, Expr, HeurischOptions) {
    let [
        f,
        x,
        rewrite,
        hints,
        mappings,
        retries,
        offset,
        unnecessary,
        force,
    ] = args.bind(
        [
            "f",
            "x",
            "rewrite",
            "hints",
            "mappings",
            "retries",
            "degree_offset",
            "unnecessary_permutations",
            "_try_heurisch",
        ],
        2,
    );
    let d = HeurischOptions::default();
    let mapping = |o: &Obj| -> Mapping {
        items(o)
            .iter()
            .map(|p| match expr_items(p, "a mapping").as_slice() {
                [a, b] => (a.clone(), b.clone()),
                _ => not_ported("a mapping that is no pair"),
            })
            .collect()
    };
    let int = |o: Option<Obj>, default| o.map_or(default, |o| small(&o, "an option of heurisch"));
    let o = HeurischOptions {
        rewrite: flag(rewrite, false),
        hints: given(hints).map(|o| expr_items(&o, "hints")),
        mappings: given(mappings).map(|o| items(&o).iter().map(mapping).collect()),
        retries: int(retries, d.retries),
        degree_offset: int(offset, d.degree_offset),
        unnecessary_permutations: given(unnecessary).map(|o| mapping(&o)),
        // (`is not True`)
        try_heurisch: matches!(force, Some(Obj::Bool(true))),
    };
    (sympified(f), basic(x, "heurisch"), o)
}

fn items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::List(v) => v.borrow().clone(),
        Obj::Tuple(v) => v.to_vec(),
        _ => not_ported("a mapping of this type"),
    }
}

fn optional(e: Option<Expr>) -> Obj {
    e.map_or(Obj::None, expr)
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.integrals.heurisch.") {
        return Ok(match name {
            "components" => {
                let [f, x] = args.bind(["f", "x"], 2);
                let found = heurisch::components(&basic(f, name), &basic(x, name));
                new_set(exprs(found))
            }
            "heurisch" => {
                let (f, x, o) = heurisch_args(&mut args);
                optional(heurisch::heurisch_with(&f, &x, &o))
            }
            "heurisch_wrapper" => {
                let (f, x, o) = heurisch_args(&mut args);
                optional(heurisch::heurisch_wrapper_with(&f, &x, &o))
            }
            _ => return Err(args),
        });
    }
    let Some(name) = target.strip_prefix("sympy.integrals.rationaltools.") else {
        return Err(args);
    };
    Ok(match name {
        "ratint" => {
            // (other flags than `symbol` and `real` are ignored)
            args.kw
                .retain(|(k, _)| ["f", "x", "symbol", "real"].contains(&k.as_str()));
            let [f, x, sym, real] = args.bind(["f", "x", "symbol", "real"], 2);
            if let Some(o) = &sym
                && !matches!(o, Obj::Str(_))
                && !matches!(o, Obj::Expr(e) if e.is_Symbol())
            {
                not_ported("ratint with this symbol");
            }
            let f = match f {
                Some(Obj::Tuple(t)) => match &t[..] {
                    [p, q] => Quotient::Pair(sympify_expr(p), sympify_expr(q)),
                    _ => raise(ErrorKind::ValueError, "too many values to unpack"),
                },
                f => Quotient::Expr(basic(f, name)),
            };
            let real = given(real).map(|r| r.truthy());
            expr(rt::ratint_with(&f, &basic(x, name), real))
        }
        "ratint_ratpart" => {
            let [f, g, x] = args.bind(["f", "g", "x"], 3);
            let (a, b) = rt::ratint_ratpart(&sympified(f), &sympified(g), &basic(x, name));
            pair(a, b)
        }
        "ratint_logpart" => {
            let [f, g, x, t] = args.bind(["f", "g", "x", "t"], 3);
            let t = given(t).map(|t| match t {
                Obj::Str(t) => symbol(&t),
                t => basic(Some(t), name),
            });
            let found =
                rt::ratint_logpart(&sympified(f), &sympified(g), &basic(x, name), t.as_ref());
            let pairs = found.iter().map(|(h, q)| pair(h.expr(), q.expr()));
            Obj::list(pairs.collect())
        }
        "log_to_atan" => {
            let [f, g] = args.bind(["f", "g"], 2);
            expr(rt::log_to_atan(&poly(f, name), &poly(g, name)))
        }
        "log_to_real" => {
            let [h, q, x, t] = args.bind(["h", "q", "x", "t"], 4);
            optional(rt::log_to_real(
                &poly(h, name),
                &poly(q, name),
                &basic(x, name),
                &basic(t, name),
            ))
        }
        "_get_real_roots" => {
            let [f, _x] = args.bind(["f", "x"], 2);
            match rt::get_real_roots(&poly(f, name)) {
                None => Obj::None,
                Some(r) => crate::parsing::routes::dict(
                    r.into_iter().map(|(k, n)| (k, Obj::Int(n.into()))),
                    Obj::Expr,
                ),
            }
        }
        _ => return Err(args),
    })
}

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
