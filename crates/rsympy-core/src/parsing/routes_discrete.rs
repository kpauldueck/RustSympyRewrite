//! Routes for `sympy.discrete` (see [`super::routes`]).

use rsympy_num::Int;

use crate::Expr;
use crate::discrete::{convolutions as conv, recurrences, transforms};
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::{ClassId as C, Tag};

use super::ast::Kind;
use super::eval::{Args, binop, is_plain, sympify_expr, type_error, type_name};
use super::pyobj::Obj;
use super::routes::{as_int, flag, given};

/// `list(o)` for what `iterable(o)` accepts; `None` for the rest.
fn iterable(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::List(l) => Some(l.borrow().clone()),
        Obj::Tuple(t) => Some(t.to_vec()),
        Obj::Expr(e) if e.is_cls(C::Tuple) => {
            Some(e.args().iter().cloned().map(Obj::Expr).collect())
        }
        Obj::Expr(e) if is_plain(e) => None,
        Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) => None,
        Obj::Str(_) | Obj::Dict(_) => None,
        _ => not_ported(format!("a {} as a sequence", type_name(o))),
    }
}

fn sequence(o: &Option<Obj>) -> Vec<Obj> {
    iterable(o.as_ref().expect("required"))
        .unwrap_or_else(|| type_error("Expected a sequence of coefficients"))
}

/// `[sympify(arg) for arg in seq]`.
fn sympified(seq: &[Obj]) -> Vec<Expr> {
    seq.iter().map(sympify_expr).collect()
}

fn as_ints(seq: &[Obj]) -> Vec<Int> {
    seq.iter().map(as_int).collect()
}

fn exprs(v: Vec<Expr>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Expr).collect())
}

fn ints(v: Vec<Int>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Int).collect())
}

fn digits(dps: Option<Obj>) -> Option<i64> {
    given(dps).map(|d| match &d {
        Obj::Int(i) => match i.as_i64() {
            Some(i) if (-(1 << 20)..1 << 20).contains(&i) => i,
            _ => not_ported("a discrete transform with this dps"),
        },
        _ => not_ported("a discrete transform with this dps"),
    })
}

/// `a[:]`, for the functions that then do `a += [0]*n`: that is a
/// `TypeError` for all but lists.
fn slice(o: &Obj) -> Result<Vec<Obj>, ()> {
    match o {
        Obj::List(l) => Ok(l.borrow().clone()),
        Obj::Tuple(_) | Obj::Str(_) => Err(()),
        Obj::Expr(e) if e.is_cls(C::Tuple) => Err(()),
        o if iterable(o).is_none() && !matches!(o, Obj::Dict(_)) => {
            type_error(format!("'{}' object is not subscriptable", type_name(o)))
        }
        _ => not_ported(format!("a {} as a sequence", type_name(o))),
    }
}

/// `a, b = a[:], b[:]` and the paddings.
fn slices(a: &Obj, b: &Obj) -> (Vec<Obj>, Vec<Obj>) {
    match (slice(a), slice(b)) {
        (Ok(a), Ok(b)) => (a, b),
        _ => type_error("can only concatenate tuple (not \"list\") to tuple"),
    }
}

fn convolution_ntt(a: &Obj, b: &Obj, prime: &Obj) -> Vec<Int> {
    let (sa, sb) = (slice(a), slice(b));
    let p = as_int(prime);
    let (Ok(a), Ok(b)) = (sa, sb) else {
        type_error("can only concatenate tuple (not \"list\") to tuple");
    };
    conv::convolution_ntt((|| as_ints(&a), a.len()), (|| as_ints(&b), b.len()), &p)
}

fn convolution_fft(a: &Obj, b: &Obj, dps: Option<i64>) -> Vec<Expr> {
    let (a, b) = slices(a, b);
    conv::convolution_fft(&sympified(&a), &sympified(&b), dps)
}

/// The functions that start with `if not a or not b: return []` and pad
/// their slices.
fn padded_product(f: fn(&[Expr], &[Expr]) -> Vec<Expr>, a: &Obj, b: &Obj) -> Vec<Expr> {
    if !a.truthy() || !b.truthy() {
        return vec![];
    }
    let (a, b) = slices(a, b);
    f(&sympified(&a), &sympified(&b))
}

fn convolution_subset(a: &Obj, b: &Obj) -> Vec<Expr> {
    if !a.truthy() || !b.truthy() {
        return vec![];
    }
    let (Some(a), Some(b)) = (iterable(a), iterable(b)) else {
        type_error("Expected a sequence of coefficients for convolution");
    };
    conv::convolution_subset(&sympified(&a), &sympified(&b))
}

/// `loop(a)` in `convolution`: integer numerators over one denominator,
/// for a sequence of Python ints and fractions (a SymPy `Integer` is
/// neither).
fn over_denominator(a: &Obj) -> Option<(Vec<Int>, Int)> {
    let items = match a {
        Obj::Str(s) if s.is_empty() => vec![],
        Obj::Str(_) => return None,
        a => iterable(a)
            .unwrap_or_else(|| type_error(format!("'{}' object is not iterable", type_name(a)))),
    };
    let mut den = Int::ONE;
    let mut bools = false;
    let mut parts = vec![];
    for i in &items {
        match i {
            Obj::Int(i) => parts.push((i.clone(), Int::ONE)),
            Obj::Bool(b) => {
                bools = true;
                parts.push((Int::from(i64::from(*b)), Int::ONE));
            }
            Obj::Expr(e) if e.is_a(Tag::Rational) => {
                let (p, q) = (e.p(), e.q());
                if q.is_one() {
                    return None;
                }
                den = den.lcm(&q);
                parts.push((p, q));
            }
            _ => return None,
        }
    }
    if bools && !den.is_one() {
        raise(
            ErrorKind::AttributeError,
            "'bool' object has no attribute 'p'",
        );
    }
    let scaled = parts.iter().map(|(p, q)| p * &den.div_exact(q)).collect();
    Some((scaled, den))
}

/// `sum(items)`.
fn sum<'a>(items: impl Iterator<Item = &'a Obj>) -> Obj {
    items.fold(Obj::Int(Int::ZERO), |s, x| binop(Kind::Add, &s, x))
}

/// `convolution(a, b)` of two lists of SymPy objects.
pub(crate) fn plain_convolution(a: Vec<Expr>, b: Vec<Expr>) -> Vec<Expr> {
    let args = Args {
        name: "convolution".to_string(),
        pos: vec![exprs(a), exprs(b)],
        kw: vec![],
    };
    let answer = convolution(args);
    iterable(&answer)
        .expect("a list")
        .iter()
        .map(sympify_expr)
        .collect()
}

/// `convolution(a, b, cycle, dps, prime, dyadic, subset)`.
fn convolution(mut args: Args) -> Obj {
    let names = ["a", "b", "cycle", "dps", "prime", "dyadic", "subset"];
    let [a, b, cycle, dps, prime, dyadic, subset] = args.bind(names, 2);
    let (a, b) = (&a.expect("required"), &b.expect("required"));
    let c = cycle.map_or(Int::ZERO, |c| as_int(&c));
    if c.is_negative() {
        raise(
            ErrorKind::ValueError,
            "The length for cyclic convolution must be non-negative",
        );
    }
    let (dyadic, subset) = (flag(dyadic, false), flag(subset, false));
    let (dps, prime) = (given(dps), given(prime));
    let hints = [dps.is_some(), prime.is_some(), dyadic, subset];
    if hints.iter().filter(|h| **h).count() > 1 {
        type_error("Ambiguity in determining the type of convolution");
    }
    // [sum(ls[i::c]) for i in range(c)]
    let cyclic = |ls: Vec<Obj>| {
        if c.is_zero() {
            return ls;
        }
        let Some(c) = c.as_usize().filter(|c| *c < 1 << 24) else {
            not_ported("a convolution with a very long cycle");
        };
        (0..c).map(|i| sum(ls.iter().skip(i).step_by(c))).collect()
    };
    let objs = |v: Vec<Expr>| v.into_iter().map(Obj::Expr).collect::<Vec<_>>();

    if let Some(prime) = prime {
        let ls = convolution_ntt(a, b, &prime);
        let mut ls = cyclic(ls.into_iter().map(Obj::Int).collect());
        if !c.is_zero() {
            for x in &mut ls {
                *x = binop(Kind::Mod, x, &prime);
            }
        }
        return Obj::list(ls);
    }
    let ls = if dyadic {
        objs(padded_product(conv::convolution_fwht, a, b))
    } else if subset {
        objs(convolution_subset(a, b))
    } else if let Some((ia, ma)) = over_denominator(a)
        && let Some((ib, mb)) = over_denominator(b)
    {
        let den = &ma * &mb;
        conv::convolution_int(&ia, &ib)
            .into_iter()
            .map(|i| {
                if den.is_one() {
                    Obj::Int(i)
                } else {
                    Obj::Expr(Expr::rational(i, den.clone()))
                }
            })
            .collect()
    } else {
        objs(convolution_fft(a, b, digits(dps)))
    };
    Obj::list(cyclic(ls))
}

/// Calls the function `sympy.discrete.<name>`.
pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "transforms.fft" | "transforms.ifft" => {
            let [seq, dps] = args.bind(["seq", "dps"], 1);
            let seq = sympified(&sequence(&seq));
            exprs(transforms::fourier_transform(
                &seq,
                digits(dps),
                name.ends_with("ifft"),
            ))
        }
        "transforms.ntt" | "transforms.intt" => {
            let [seq, prime] = args.bind(["seq", "prime"], 2);
            let seq = sequence(&seq);
            let p = as_int(&prime.expect("required"));
            let inverse = name.ends_with("intt");
            ints(transforms::number_theoretic_transform(
                || as_ints(&seq),
                &p,
                inverse,
            ))
        }
        "transforms.fwht" | "transforms.ifwht" => {
            let [seq] = args.bind(["seq"], 1);
            let seq = sympified(&sequence(&seq));
            exprs(transforms::walsh_hadamard_transform(
                &seq,
                name.ends_with("ifwht"),
            ))
        }
        "transforms.mobius_transform" | "transforms.inverse_mobius_transform" => {
            let [seq, subset] = args.bind(["seq", "subset"], 1);
            let (seq, subset) = (sympified(&sequence(&seq)), flag(subset, true));
            exprs(if name.contains("inverse") {
                transforms::inverse_mobius_transform(&seq, subset)
            } else {
                transforms::mobius_transform(&seq, subset)
            })
        }
        "convolutions.convolution" => convolution(args),
        "convolutions.convolution_fft" => {
            let [a, b, dps] = args.bind(["a", "b", "dps"], 2);
            let (a, b) = (a.expect("required"), b.expect("required"));
            exprs(convolution_fft(&a, &b, digits(dps)))
        }
        "convolutions.convolution_ntt" => {
            let [a, b, p] = args.bind(["a", "b", "prime"], 3);
            let [a, b, p] = [a, b, p].map(|o| o.expect("required"));
            ints(convolution_ntt(&a, &b, &p))
        }
        "convolutions.convolution_int" => {
            // `int` of each coefficient
            let int = Obj::from_entry(super::namespace::builtin("int").expect("a builtin"));
            let int = |x| super::eval::call(&int, vec![x], vec![]);
            let [a, b] = args.bind(["a", "b"], 2).map(|o| {
                let seq: Vec<Obj> = sequence(&o).iter().cloned().map(int).collect();
                as_ints(&seq)
            });
            ints(conv::convolution_int(&a, &b))
        }
        "convolutions.convolution_fwht"
        | "convolutions.convolution_subset"
        | "convolutions.covering_product"
        | "convolutions.intersecting_product" => {
            let [a, b] = args.bind(["a", "b"], 2).map(|o| o.expect("required"));
            exprs(match name {
                "convolutions.convolution_subset" => convolution_subset(&a, &b),
                "convolutions.convolution_fwht" => padded_product(conv::convolution_fwht, &a, &b),
                "convolutions.covering_product" => padded_product(conv::covering_product, &a, &b),
                _ => padded_product(conv::intersecting_product, &a, &b),
            })
        }
        "recurrences.linrec" => {
            let [coeffs, init, n] = args.bind(["coeffs", "init", "n"], 3);
            if !coeffs.as_ref().expect("required").truthy() {
                return Ok(Obj::Expr(crate::numbers::s::zero()));
            }
            let (coeffs, init) = (sequence(&coeffs), sequence(&init));
            let n = as_int(&n.expect("required"));
            if n.is_negative() {
                raise(ErrorKind::ValueError, "n must be a non-negative integer");
            }
            Obj::Expr(recurrences::linrec(
                &sympified(&coeffs),
                &sympified(&init),
                &n,
            ))
        }
        "recurrences.linrec_coeffs" => {
            let [c, n] = args.bind(["c", "n"], 2);
            let c = sympified(&sequence(&c));
            let n = match n {
                Some(Obj::Int(n)) => n,
                // n < k, or [0]*n
                Some(Obj::None | Obj::Str(_) | Obj::List(_) | Obj::Tuple(_)) => {
                    type_error("'<' not supported between this object and 'int'")
                }
                Some(Obj::Expr(n)) if n.is_cls(C::Rational) || n.is_cls(C::Half) => {
                    type_error("can't multiply sequence by non-int of type 'Rational'")
                }
                Some(Obj::Expr(ref n)) if let Some(n) = n.as_int() => n.clone(),
                _ => not_ported("linrec_coeffs with this n"),
            };
            exprs(recurrences::linrec_coeffs(&c, &n))
        }
        _ => return Err(args),
    })
}
