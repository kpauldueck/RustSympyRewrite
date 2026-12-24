//! `sympy.polys.orderings` as objects, and `sympy.polys.distributedmodules`.
//!
//! The orders that SymPy has names for are [`Obj::Order`]; those that code
//! makes (`InverseOrder(O)`, `ProductOrder((O, L), ...)`) are [`Instance`]s,
//! and [`order_of`] is the [`Order`] that the algorithms use.

use rsympy_poly::{Dom, El, Order};

use super::areas::Area;
use super::ast::Kind;
use super::eval::{self, Args, sympify_expr, type_error, type_name};
use super::instance::Instance;
use super::polyobj::{convert, elem, monom_obj, own_domain};
use super::pyobj::Obj;
use super::pyrun::Closure;
use super::routes::{flag, given};
use super::routes_domains::items;
use super::routes_poly::{int, small};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::polys::distributedmodules::{self as dm, NormalForm, Sdm, Term};
use crate::polys::options::{Options, formatted};

const MODULE: &str = "sympy.polys.orderings.";
const LEX: &str = "sympy.polys.orderings.LexOrder";
const GRLEX: &str = "sympy.polys.orderings.GradedLexOrder";
const GREVLEX: &str = "sympy.polys.orderings.ReversedGradedLexOrder";
const INVERSE: &str = "sympy.polys.orderings.InverseOrder";
const PRODUCT: &str = "sympy.polys.orderings.ProductOrder";
const GETTER: &str = "sympy.polys.orderings._ItemGetter";

/// A product of an order for the index in front of a monomial and one for the
/// rest.
pub(super) const MODULE_ORDER: &str = "sympy.polys.agca.modules.ModuleOrder";

const ORDERS: [&str; 6] = [LEX, GRLEX, GREVLEX, INVERSE, PRODUCT, MODULE_ORDER];

/// Whether objects of this class are modelled here.
pub(super) fn known(path: &str) -> bool {
    ORDERS.contains(&path) || path == GETTER
}

fn getter(seq: Vec<Obj>) -> Obj {
    let seq = vec![("seq", Obj::tuple(seq))];
    Obj::Inst(Instance::new(GETTER, Obj::None, seq))
}

/// The class of an order, and what it is made of: `O` or `args`.
fn parts(o: &Obj) -> Option<(&'static str, Obj)> {
    Some(match o {
        Obj::Order(Order::Lex) => (LEX, Obj::None),
        Obj::Order(Order::Grlex) => (GRLEX, Obj::None),
        Obj::Order(Order::Grevlex) => (GREVLEX, Obj::None),
        Obj::Order(Order::Inverse(o)) => (INVERSE, Obj::Order((**o).clone())),
        Obj::Order(Order::Product(v)) => {
            let pair = |(o, ix): &(Order, Vec<usize>)| {
                let seq = ix.iter().map(|i| int(*i as i64)).collect();
                Obj::tuple(vec![Obj::Order(o.clone()), getter(seq)])
            };
            (PRODUCT, Obj::tuple(v.iter().map(pair).collect()))
        }
        Obj::Inst(i) => {
            let path = i.path();
            let class = ORDERS.into_iter().find(|c| *c == path)?;
            let what = match class {
                INVERSE => i.get("O"),
                PRODUCT | MODULE_ORDER => i.get("args"),
                _ => Obj::None,
            };
            (class, what)
        }
        _ => return None,
    })
}

/// The pairs `(O, L)` of a `ProductOrder`.
fn pairs(args: &Obj) -> Vec<(Obj, Obj)> {
    let pair = |o: &Obj| match items(o).as_deref() {
        Some([o, l]) => (o.clone(), l.clone()),
        Some(_) => raise(ErrorKind::ValueError, "a pair expected"),
        None => type_error("cannot unpack this argument of ProductOrder"),
    };
    items(args).unwrap_or_default().iter().map(pair).collect()
}

/// A `MonomialOrder` as the algorithms take it; `None` for what is none, or
/// a product with other callables than SymPy's `_ItemGetter`.
pub(crate) fn order_of(o: &Obj) -> Option<Order> {
    if let Obj::Order(o) = o {
        return Some(o.clone());
    }
    let (class, what) = parts(o)?;
    Some(match class {
        LEX => Order::Lex,
        GRLEX => Order::Grlex,
        GREVLEX => Order::Grevlex,
        INVERSE => Order::Inverse(Box::new(order_of(&what)?)),
        _ => Order::Product(
            pairs(&what)
                .iter()
                .map(|(o, l)| {
                    let Obj::Inst(l) = l else { return None };
                    if !l.is(GETTER) {
                        return None;
                    }
                    let seq = items(&l.get("seq"))?;
                    let seq = seq.iter().map(|i| match i {
                        Obj::Int(i) => i.as_usize(),
                        _ => None,
                    });
                    Some((order_of(o)?, seq.collect::<Option<Vec<usize>>>()?))
                })
                .collect::<Option<Vec<_>>>()?,
        ),
    })
}

fn order_arg(o: &Obj) -> Order {
    order_of(o).unwrap_or_else(|| not_ported(format!("a {} for a monomial order", type_name(o))))
}

/// `O(monomial)`.
fn key(o: &Obj, m: &Obj) -> Obj {
    let Some((class, what)) = parts(o) else {
        type_error(format!("'{}' object is not callable", type_name(o)));
    };
    let list = || match m {
        Obj::Int(_) | Obj::None => type_error(format!("'{}' object is not iterable", type_name(m))),
        m => items(m).unwrap_or_else(|| not_ported("a monomial of this type")),
    };
    let sum = || {
        list()
            .iter()
            .fold(int(0), |a, b| eval::binop(Kind::Add, &a, b))
    };
    match class {
        LEX => m.clone(),
        GRLEX => Obj::tuple(vec![sum(), m.clone()]),
        GREVLEX => {
            let back = list().iter().rev().map(neg).collect();
            Obj::tuple(vec![sum(), Obj::tuple(back)])
        }
        INVERSE => inverse(&key(&what, m)),
        _ => {
            let part = |(o, l): &(Obj, Obj)| match l {
                Obj::Inst(l) if l.is(GETTER) => {
                    let seq = items(&l.get("seq")).unwrap_or_default();
                    let m = seq.iter().map(|i| eval::subscript(m, i)).collect();
                    key(o, &Obj::tuple(m))
                }
                Obj::Entry(f) if f.target == "sympy.polys.agca.modules._subs0" => {
                    key(o, &eval::subscript(m, &int(0)))
                }
                Obj::Entry(f) if f.target == "sympy.polys.agca.modules._subs1" => {
                    key(o, &Obj::tuple(list().split_off(1)))
                }
                Obj::None => type_error("'NoneType' object is not callable"),
                l => key(o, &eval::call(l, vec![m.clone()], vec![])),
            };
            Obj::tuple(pairs(&what).iter().map(part).collect())
        }
    }
}

fn neg(o: &Obj) -> Obj {
    eval::unary(Kind::USub, o)
}

/// `inv(l)` in `InverseOrder.__call__`.
fn inverse(l: &Obj) -> Obj {
    match items(l) {
        Some(v) => Obj::tuple(v.iter().map(inverse).collect()),
        None => neg(l),
    }
}

/// `O.is_global`.
fn is_global(o: &Obj) -> Option<bool> {
    let Some((class, what)) = parts(o) else {
        not_ported("is_global of this object")
    };
    match class {
        INVERSE => is_global(&what).map(|g| !g),
        PRODUCT | MODULE_ORDER => {
            let v: Vec<_> = pairs(&what).iter().map(|p| is_global(&p.0)).collect();
            [true, false]
                .into_iter()
                .find(|g| v.iter().all(|x| *x == Some(*g)))
        }
        _ => Some(true),
    }
}

/// `str(O)` and `repr(O)`.
pub(super) fn order_text(o: &Obj, repr: bool) -> Option<String> {
    let (class, what) = parts(o)?;
    let name = class.rsplit('.').next().unwrap_or(class);
    Some(match class {
        PRODUCT | MODULE_ORDER => {
            let part = |p: &(Obj, Obj)| {
                order_text(&p.0, repr)
                    .unwrap_or_else(|| not_ported("the text of this ProductOrder"))
            };
            let v: Vec<String> = pairs(&what).iter().map(part).collect();
            format!("{name}({})", v.join(", "))
        }
        _ if repr => format!("{name}()"),
        LEX => "lex".into(),
        GRLEX => "grlex".into(),
        GREVLEX => "grevlex".into(),
        _ => {
            let t = order_text(&what, false);
            format!(
                "i{}",
                t.unwrap_or_else(|| not_ported("the text of this InverseOrder"))
            )
        }
    })
}

/// `monomial_key(order, gens)`.
pub(super) fn monomial_key(order: Obj, gens: Option<Obj>) -> Obj {
    let o = match &order {
        Obj::Expr(e) if e.is_Symbol() => Obj::str(&e.to_string()),
        _ => order,
    };
    let o = match o {
        Obj::None => Obj::Order(Order::Lex),
        Obj::Str(t) => Obj::Order(Order::from_name(&t)),
        o => o,
    };
    if order_of(&o).is_none() && parts(&o).is_none() && !o.callable() {
        if let Obj::Expr(e) = &o
            && !e.is_Number()
        {
            not_ported("a monomial order that is an expression");
        }
        raise(
            ErrorKind::ValueError,
            formatted(
                "monomial ordering specification must be a string or a callable, got",
                &o,
            ),
        );
    }
    match gens {
        Some(gens) => {
            let captured = vec![("gens".to_string(), gens), ("order".to_string(), o)];
            Closure::object("sympy.polys.orderings", BY_GENERATORS, 0, captured)
        }
        None => o,
    }
}

const BY_GENERATORS: &str = "monomial_key.<locals>._order";

/// `_order(expr)`, the function that [`monomial_key`] returns for generators.
pub(super) fn call_closure(f: &Closure, x: &Obj) -> Option<Obj> {
    if (f.module.as_str(), f.name.as_str()) != ("sympy.polys.orderings", BY_GENERATORS) {
        return None;
    }
    let get = |name: &str| {
        let captured = f.captured.borrow();
        let found = captured.iter().find(|(k, _)| k == name);
        found.expect("it is captured").1.clone()
    };
    let gens = super::dispatch::iterate(&get("gens"));
    let poly = super::dispatch::method(x, "as_poly", gens, vec![]);
    let degrees = super::dispatch::method(&poly, "degree_list", vec![], vec![]);
    Some(eval::call(&get("order"), vec![degrees], vec![]))
}

/// The [`Instance`] of an order that SymPy has no name for.
pub(super) fn instance_of(o: &Order) -> Obj {
    match parts(&Obj::Order(o.clone())) {
        Some((PRODUCT, what)) => product(items(&what).unwrap_or_default()),
        Some((INVERSE, what)) => Obj::Inst(Instance::new(INVERSE, Obj::None, vec![("O", what)])),
        _ => Obj::Order(o.clone()),
    }
}

/// `build_product_order(arg, gens)`.
pub(super) fn build_product_order(arg: &Obj, gens: &Obj) -> Obj {
    let gens = eval_items(gens);
    let pair = |expr: &Obj| {
        let expr = eval_items(expr);
        let Some((name, var)) = expr.split_first() else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        let order = monomial_key(name.clone(), None);
        let at = |g: &Obj| {
            // (the last of two equal generators counts)
            let at = gens.iter().rposition(|h| eval::py_eq(h, g));
            int(at.unwrap_or_else(|| raise(ErrorKind::KeyError, "no such generator")) as i64)
        };
        Obj::tuple(vec![order, getter(var.iter().map(at).collect())])
    };
    let args = eval_items(arg).iter().map(pair).collect();
    product(args)
}

fn product(args: Vec<Obj>) -> Obj {
    let args = vec![("args", Obj::tuple(args))];
    Obj::Inst(Instance::new(PRODUCT, Obj::None, args))
}

fn eval_items(o: &Obj) -> Vec<Obj> {
    items(o).unwrap_or_else(|| not_ported(format!("a {} for a sequence", type_name(o))))
}

fn orderings(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "LexOrder" | "GradedLexOrder" | "ReversedGradedLexOrder" => {
            args.bind::<0>([], 0);
            Obj::Inst(Instance::new(&format!("{MODULE}{name}"), Obj::None, vec![]))
        }
        "InverseOrder" => {
            let [o] = args.bind(["O"], 1);
            let o = vec![("O", o.expect("required"))];
            Obj::Inst(Instance::new(INVERSE, Obj::None, o))
        }
        "ProductOrder" => {
            args.no_more_keywords();
            product(args.pos)
        }
        "_ItemGetter" => {
            let [seq] = args.bind(["seq"], 1);
            getter(eval_items(&seq.expect("required")))
        }
        "monomial_key" => {
            let [order, gens] = args.bind(["order", "gens"], 0);
            monomial_key(order.unwrap_or(Obj::None), given(gens))
        }
        "build_product_order" => {
            let [arg, gens] = args.bind(["arg", "gens"], 2);
            build_product_order(&arg.expect("required"), &gens.expect("required"))
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// distributedmodules

/// A tuple of Python ints.
fn monom(o: &Obj) -> Vec<i64> {
    let Obj::Tuple(v) = o else {
        not_ported(format!("a {} for a monomial", type_name(o)))
    };
    let one = |o: &Obj| match o {
        Obj::Int(n) => n
            .as_i64()
            .unwrap_or_else(|| not_ported("an exponent past 64 bits")),
        _ => not_ported("an exponent that is no int"),
    };
    v.iter().map(one).collect()
}

fn domain(o: &Obj) -> Dom {
    match o {
        Obj::Domain(k) => k.clone(),
        o => not_ported(format!("a {} for a domain", type_name(o))),
    }
}

/// A coefficient that is an element of `k`.
fn coeff(k: &Dom, c: &Obj) -> El {
    match own_domain(c) {
        Some((k0, a)) if k0 == *k => a,
        None if k.is_exraw() && matches!(c, Obj::Expr(_)) => convert(k, c),
        _ => not_ported("an sdm with coefficients of another type than its domain's"),
    }
}

/// The terms, with the coefficients as they are.
fn terms(f: &Obj) -> Vec<(Vec<i64>, Obj)> {
    let Obj::List(f) = f else {
        not_ported(format!("a {} for an sdm", type_name(f)))
    };
    let term = |t: &Obj| match t {
        Obj::Tuple(t) if t.len() == 2 => (monom(&t[0]), t[1].clone()),
        _ => not_ported("an sdm with terms of this type"),
    };
    f.borrow().iter().map(term).collect()
}

pub(super) fn sdm(k: &Dom, f: &Obj) -> Sdm {
    let v = terms(f).into_iter();
    v.map(|(m, c)| (m, coeff(k, &c))).collect()
}

fn sdms(k: &Dom, g: &Obj) -> Vec<Sdm> {
    eval_items(g).iter().map(|f| sdm(k, f)).collect()
}

fn term_obj(m: &[i64], c: Obj) -> Obj {
    Obj::tuple(vec![monom_obj(m), c])
}

pub(super) fn sdm_obj(k: &Dom, f: Sdm) -> Obj {
    Obj::list(
        f.into_iter()
            .map(|(m, c)| term_obj(&m, elem(k, c)))
            .collect(),
    )
}

fn sdms_obj(k: &Dom, v: Vec<Sdm>) -> Obj {
    Obj::list(v.into_iter().map(|f| sdm_obj(k, f)).collect())
}

fn untyped(f: Vec<(Vec<i64>, Obj)>) -> Obj {
    Obj::list(f.into_iter().map(|(m, c)| term_obj(&m, c)).collect())
}

/// `phantom`, a pair.
fn phantom(o: &Obj) -> (Obj, Obj) {
    match items(o).as_deref() {
        Some([a, b]) => (a.clone(), b.clone()),
        _ => not_ported("a phantom of this type"),
    }
}

fn normal_form(name: &str) -> Option<NormalForm> {
    Some(match name {
        "sdm_nf_mora" => NormalForm::Mora,
        "sdm_nf_buchberger" => NormalForm::Buchberger,
        "sdm_nf_buchberger_reduced" => NormalForm::BuchbergerReduced,
        _ => return None,
    })
}

const SDM: &str = "sympy.polys.distributedmodules.";

fn modules(name: &str, mut args: Args) -> Result<Obj, Args> {
    fn all<const N: usize>(v: [Option<Obj>; N]) -> [Obj; N] {
        v.map(|o| o.expect("required"))
    }
    Ok(match name {
        "sdm_monomial_mul" => {
            let [m, x] = all(args.bind(["M", "X"], 2));
            monom_obj(&dm::sdm_monomial_mul(&monom(&m), &monom(&x)))
        }
        "sdm_monomial_deg" => {
            let [m] = all(args.bind(["M"], 1));
            int(dm::sdm_monomial_deg(&monom(&m)))
        }
        "sdm_monomial_lcm" => {
            let [a, b] = all(args.bind(["A", "B"], 2));
            monom_obj(&dm::sdm_monomial_lcm(&monom(&a), &monom(&b)))
        }
        "sdm_monomial_divides" => {
            let [a, b] = all(args.bind(["A", "B"], 2));
            Obj::Bool(dm::sdm_monomial_divides(&monom(&a), &monom(&b)))
        }
        "sdm_LC" => {
            let [f, k] = all(args.bind(["f", "K"], 2));
            match terms(&f).into_iter().next() {
                Some((_, c)) => c,
                None => {
                    let k = domain(&k);
                    elem(&k, k.zero())
                }
            }
        }
        "sdm_LM" | "sdm_LT" => {
            let [f] = all(args.bind(["f"], 1));
            let Some((m, c)) = terms(&f).into_iter().next() else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            match name {
                "sdm_LM" => monom_obj(&m),
                _ => term_obj(&m, c),
            }
        }
        "sdm_to_dict" => {
            let [f] = all(args.bind(["f"], 1));
            let mut d = rsympy_num::PyDict::new();
            for (m, c) in terms(&f) {
                d.insert(m, c);
            }
            super::routes::dict(d.iter().map(|(m, c)| (m, c.clone())), |m| monom_obj(m))
        }
        "sdm_from_dict" => {
            let [d, o] = all(args.bind(["d", "O"], 2));
            let Obj::Dict(d) = &d else {
                not_ported("sdm_from_dict of this object")
            };
            let mut f: Vec<_> = (d.borrow().iter())
                .map(|(m, c)| (monom(m), c.clone()))
                .collect();
            dm::sdm_sort(&mut f, &order_arg(&o));
            f.retain(|t| t.1.truthy());
            untyped(f)
        }
        "sdm_sort" => {
            let [f, o] = all(args.bind(["f", "O"], 2));
            let mut f = terms(&f);
            dm::sdm_sort(&mut f, &order_arg(&o));
            untyped(f)
        }
        "sdm_strip" => {
            let [f] = all(args.bind(["f"], 1));
            let mut f = terms(&f);
            f.retain(|t| t.1.truthy());
            untyped(f)
        }
        "sdm_add" => {
            let [f, g, o, k] = all(args.bind(["f", "g", "O", "K"], 4));
            let k = domain(&k);
            sdm_obj(
                &k,
                dm::sdm_add(&sdm(&k, &f), &sdm(&k, &g), &order_arg(&o), &k),
            )
        }
        "sdm_mul_term" => {
            let [f, term, _, k] = all(args.bind(["f", "term", "O", "K"], 4));
            let k = domain(&k);
            let (x, c) = phantom(&term);
            sdm_obj(
                &k,
                dm::sdm_mul_term(&sdm(&k, &f), &monom(&x), &coeff(&k, &c), &k),
            )
        }
        "sdm_zero" => {
            args.bind::<0>([], 0);
            Obj::list(vec![])
        }
        "sdm_deg" => {
            let [f] = all(args.bind(["f"], 1));
            int(dm::sdm_deg(&terms(&f)))
        }
        "sdm_ecart" => {
            let [f] = all(args.bind(["f"], 1));
            int(dm::sdm_ecart(&terms(&f)))
        }
        "sdm_from_vector" => {
            let named = |args: &mut Args, i: usize, n: &str| match args.pos.get(i) {
                Some(o) => o.clone(),
                None => args
                    .take(n)
                    .unwrap_or_else(|| type_error("sdm_from_vector() misses an argument")),
            };
            let vec = named(&mut args, 0, "vec");
            let o = order_arg(&named(&mut args, 1, "O"));
            let k = domain(&named(&mut args, 2, "K"));
            if args.pos.len() > 3 {
                type_error("sdm_from_vector() takes 3 positional arguments");
            }
            let vec: Vec<Expr> = eval_items(&vec).iter().map(sympify_expr).collect();
            let opt = Options::build(&[], &args.kw);
            sdm_obj(&k, dm::sdm_from_vector(&vec, &o, &k, &opt))
        }
        "sdm_to_vector" => {
            let [f, gens, k, n] = args.bind(["f", "gens", "K", "n"], 3);
            let (f, k) = (f.expect("required"), domain(&k.expect("required")));
            let gens = gens.expect("required");
            let f: Vec<Term> = terms(&f)
                .into_iter()
                .map(|(m, c)| (m, convert(&k, &c)))
                .collect();
            let gens = if f.is_empty() {
                vec![]
            } else {
                let given = vec![
                    ("gens".to_string(), gens),
                    ("domain".to_string(), Obj::Domain(k.clone())),
                ];
                Options::build(&[], &given).gens
            };
            let n = given(n).map(|n| small(&n).max(0) as usize);
            let v = dm::sdm_to_vector(&f, &gens, &k, n);
            Obj::list(v.into_iter().map(Obj::Expr).collect())
        }
        "sdm_spoly" => {
            let [f, g, o, k, ph] = args.bind(["f", "g", "O", "K", "phantom"], 4);
            let [f, g, o, k] = all([f, g, o, k]);
            let (k, o) = (domain(&k), order_arg(&o));
            let (f, g) = (sdm(&k, &f), sdm(&k, &g));
            let Some(ph) = given(ph) else {
                return Ok(sdm_obj(&k, dm::sdm_spoly(&f, &g, &o, &k)));
            };
            let (a, b) = phantom(&ph);
            let (a, b) = (sdm(&k, &a), sdm(&k, &b));
            match dm::sdm_spoly_phantom(&f, &g, &o, &k, (&a, &b)) {
                Some((a, b)) => Obj::tuple(vec![sdm_obj(&k, a), sdm_obj(&k, b)]),
                None => Obj::list(vec![]),
            }
        }
        _ if let Some(nf) = normal_form(name) => {
            let reduced = nf == NormalForm::BuchbergerReduced;
            let ph = match reduced {
                true => None,
                false => args.take("phantom"),
            };
            let (ph, [f, g, o, k]) = if args.pos.len() == 5 && !reduced {
                let [f, g, o, k, ph] = all(args.bind(["f", "G", "O", "K", "phantom"], 5));
                (Some(ph), [f, g, o, k])
            } else {
                (ph, all(args.bind(["f", "G", "O", "K"], 4)))
            };
            let (k, o) = (domain(&k), order_arg(&o));
            let (f, g) = (sdm(&k, &f), sdms(&k, &g));
            let Some(ph) = given(ph) else {
                return Ok(sdm_obj(&k, nf.apply(&f, &g, &o, &k)));
            };
            let (a, b) = phantom(&ph);
            let (a, b) = (sdm(&k, &a), sdms(&k, &b));
            let (h, hp) = nf.apply_phantom(&f, &g, &o, &k, (&a, &b));
            Obj::tuple(vec![sdm_obj(&k, h), sdm_obj(&k, hp)])
        }
        "sdm_groebner" => {
            let [g, nf, o, k, extended] = args.bind(["G", "NF", "O", "K", "extended"], 4);
            let [g, nf, o, k] = all([g, nf, o, k]);
            let (k, o) = (domain(&k), order_arg(&o));
            let nf = match &nf {
                Obj::Entry(e) => e.target.strip_prefix(SDM).and_then(normal_form),
                _ => None,
            };
            let nf = nf.unwrap_or_else(|| not_ported("sdm_groebner with this normal form"));
            let g = sdms(&k, &g);
            if flag(extended, false) {
                let (s, c) = dm::sdm_groebner_extended(&g, nf, &o, &k);
                Obj::tuple(vec![sdms_obj(&k, s), sdms_obj(&k, c)])
            } else {
                sdms_obj(&k, dm::sdm_groebner(&g, nf, &o, &k))
            }
        }
        _ => return Err(args),
    })
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix(MODULE) {
        return orderings(name, args);
    }
    if let Some(name) = target.strip_prefix(SDM) {
        return modules(name, args);
    }
    if target == MODULE_ORDER {
        let [o1, o2, top] = args.bind(["o1", "o2", "TOP"], 3);
        let top = top.expect("required").truthy();
        return Ok(super::routes_modules::module_order(
            o1.expect("required"),
            o2.expect("required"),
            top,
        ));
    }
    Err(args)
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let (class, what) = parts(o)?;
    Some(match name {
        "alias" => match class {
            LEX | GRLEX | GREVLEX => Obj::str(&order_text(o, false)?),
            _ => Obj::None,
        },
        "is_global" => is_global(o).map_or(Obj::None, Obj::Bool),
        "is_default" => Obj::Bool(class == LEX),
        "O" if class == INVERSE => what,
        "args" if [PRODUCT, MODULE_ORDER].contains(&class) => what,
        _ if name.starts_with("__") => return None,
        _ => raise(
            ErrorKind::AttributeError,
            format!("a monomial order has no attribute '{name}'"),
        ),
    })
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    if let (Obj::Inst(x), Obj::Inst(y)) = (a, b)
        && x.is(GETTER)
        && y.is(GETTER)
    {
        return Some(eval::py_eq(&x.get("seq"), &y.get("seq")));
    }
    let x = match (parts(a), parts(b)) {
        (None, None) => return None,
        (Some(x), Some(y)) if x.0 == y.0 => {
            // (None: what an order made of nothing holds)
            return Some(eval::py_eq(&x.1, &y.1));
        }
        (Some(_), Some(_)) => return Some(false),
        (Some(_), None) => b,
        (None, Some(_)) => a,
    };
    match x {
        // (whose own `==` may know better)
        Obj::Py(_) | Obj::Lambda(_) => None,
        _ => Some(false),
    }
}

/// `monomial_key(order)` for the algorithms.
pub(crate) fn order_option(o: &Obj) -> Order {
    let o = monomial_key(o.clone(), None);
    order_of(&o).unwrap_or_else(|| not_ported(format!("the monomial order {o:?}")))
}

pub(super) static AREA: Area = Area {
    call,
    attribute,
    eq,
    call_object: |o, args| {
        if let Obj::Inst(i) = o
            && i.is(GETTER)
        {
            not_ported("calling an _ItemGetter");
        }
        if parts(o).is_none() {
            return Err(args);
        }
        let mut args = args;
        let [m] = args.bind(["monomial"], 1);
        Ok(key(o, &m.expect("required")))
    },
    ..Area::NONE
};
