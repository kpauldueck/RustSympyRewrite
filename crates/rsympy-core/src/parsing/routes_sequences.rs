//! Routes of `series.sequences`, `series_class`, `fourier`, `formal` and of
//! `sympy.discrete`: see [`super::routes`].

use rsympy_num::Int;

use crate::discrete::convolutions::{self, Options};
use crate::discrete::{Number, recurrences, transforms};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;

use super::eval::{Args, index, is_plain, sympify_expr, type_error, type_name};
use super::pyobj::Obj;
use super::routes::{as_int, expr, exprs, given, small};

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.discrete.convolutions.") {
        return call_convolution(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.discrete.transforms.") {
        return call_transform(name, args);
    }
    match target {
        "sympy.discrete.recurrences.linrec" => Ok(linrec(args)),
        _ => Err(args),
    }
}

// ---------------------------------------------------------------------------
// sympy.discrete

/// The items of a coefficient list. An object that is not iterable is a
/// `TypeError`; only lists are routed otherwise, because SymPy's algorithms
/// extend the argument's own type.
fn coefficients(o: Option<Obj>) -> Vec<Obj> {
    match o.expect("required") {
        Obj::List(l) => l.borrow().clone(),
        Obj::Int(_) | Obj::Float(_) | Obj::None | Obj::Bool(_) => {
            type_error("Expected a sequence of coefficients")
        }
        Obj::Expr(e) if is_plain(&e) => type_error("Expected a sequence of coefficients"),
        o => not_ported(format!("coefficients in a {}", type_name(&o))),
    }
}

fn sympified(o: Option<Obj>) -> Vec<Expr> {
    coefficients(o).iter().map(sympify_expr).collect()
}

fn ints(o: Option<Obj>) -> Vec<Int> {
    coefficients(o).iter().map(as_int).collect()
}

/// The items as they are, ints apart from SymPy's numbers.
fn numbers(o: Option<Obj>) -> Vec<Number> {
    coefficients(o)
        .iter()
        .map(|o| match o {
            Obj::Int(i) => Number::Int(i.clone()),
            o => Number::Expr(sympify_expr(o)),
        })
        .collect()
}

fn expr_list(v: Vec<Expr>) -> Obj {
    Obj::list(exprs(v))
}

fn int_list(v: Vec<Int>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Int).collect())
}

fn call_convolution(name: &str, mut args: Args) -> Result<Obj, Args> {
    let f = match name {
        "convolution" => {
            let [a, b, cycle, dps, prime, dyadic, subset] =
                args.bind(["a", "b", "cycle", "dps", "prime", "dyadic", "subset"], 2);
            let set = |o: Option<Obj>| o.is_some_and(|o| o.truthy());
            let options = Options {
                cycle: cycle.map_or(Int::ZERO, |c| as_int(&c)),
                dps: given(dps).map(|d| small(&d, "convolution's dps")),
                prime: given(prime).map(|p| as_int(&p)),
                dyadic: set(dyadic),
                subset: set(subset),
            };
            let out = convolutions::convolution(&numbers(a), &numbers(b), &options);
            let object = |n| match n {
                Number::Int(i) => Obj::Int(i),
                Number::Expr(e) => expr(e),
            };
            return Ok(Obj::list(out.into_iter().map(object).collect()));
        }
        "convolution_fft" => {
            let [a, b, dps] = args.bind(["a", "b", "dps"], 2);
            let dps = given(dps).map(|d| small(&d, "convolution_fft's dps"));
            let (a, b) = (sympified(a), sympified(b));
            return Ok(expr_list(convolutions::convolution_fft(&a, &b, dps)));
        }
        "convolution_ntt" => {
            let [a, b, prime] = args.bind(["a", "b", "prime"], 3);
            let p = as_int(&prime.expect("required"));
            let (a, b) = (ints(a), ints(b));
            return Ok(int_list(convolutions::convolution_ntt(&a, &b, &p)));
        }
        "convolution_int" => {
            let [a, b] = args.bind(["a", "b"], 2);
            return Ok(int_list(convolutions::convolution_int(&ints(a), &ints(b))));
        }
        "convolution_fwht" => convolutions::convolution_fwht,
        "convolution_subset" => convolutions::convolution_subset,
        "covering_product" => convolutions::covering_product,
        "intersecting_product" => convolutions::intersecting_product,
        _ => return Err(args),
    };
    let [a, b] = args.bind(["a", "b"], 2);
    // (`convolution_subset` alone checks this; the others fail on `len`)
    Ok(expr_list(f(&sympified(a), &sympified(b))))
}

fn call_transform(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "fft" | "ifft" => {
            let [seq, dps] = args.bind(["seq", "dps"], 1);
            let seq = sympified(seq);
            let dps = given(dps).map(|d| small(&d, "fft's dps"));
            let f = if name == "fft" {
                transforms::fft
            } else {
                transforms::ifft
            };
            expr_list(f(&seq, dps))
        }
        "ntt" | "intt" => {
            let [seq, prime] = args.bind(["seq", "prime"], 2);
            let seq = coefficients(seq);
            let p = as_int(&prime.expect("required"));
            let f = if name == "ntt" {
                transforms::ntt
            } else {
                transforms::intt
            };
            // (the primality of the modulus is checked before the items)
            f(&[], &p);
            int_list(f(&seq.iter().map(as_int).collect::<Vec<_>>(), &p))
        }
        "fwht" | "ifwht" => {
            let [seq] = args.bind(["seq"], 1);
            let f = if name == "fwht" {
                transforms::fwht
            } else {
                transforms::ifwht
            };
            expr_list(f(&sympified(seq)))
        }
        "mobius_transform" | "inverse_mobius_transform" => {
            let [seq, subset] = args.bind(["seq", "subset"], 1);
            let subset = subset.is_none_or(|o| o.truthy());
            let f = if name == "mobius_transform" {
                transforms::mobius_transform
            } else {
                transforms::inverse_mobius_transform
            };
            expr_list(f(&sympified(seq), subset))
        }
        _ => return Err(args),
    })
}

fn linrec(mut args: Args) -> Obj {
    let [coeffs, init, n] = args.bind(["coeffs", "init", "n"], 3);
    if !coeffs.as_ref().expect("required").truthy() {
        return expr(crate::numbers::s::zero());
    }
    let items = |o: Option<Obj>| match o {
        Some(Obj::Tuple(t)) => t.iter().map(sympify_expr).collect(),
        o => sympified(o),
    };
    let (c, b): (Vec<Expr>, Vec<Expr>) = (items(coeffs), items(init));
    let n = as_int(&n.expect("required"));
    if n.is_negative() {
        raise(
            ErrorKind::ValueError,
            "Point of evaluation of recurrence must be a non-negative integer",
        );
    }
    let Some(n) = index(&Obj::Int(n)).and_then(|n| n.as_usize()) else {
        not_ported("linrec with an index this large")
    };
    expr(recurrences::linrec(&c, &b, n as u64))
}

// ---------------------------------------------------------------------------
// methods and attributes

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[];

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
