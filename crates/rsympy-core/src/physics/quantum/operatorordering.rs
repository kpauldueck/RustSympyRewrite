//! `sympy.physics.quantum.operatorordering`: products of bosonic and
//! fermionic operators with the creation operators first.

use super::boson::is_annihilation;
use super::operator::flag;
use super::{Module, Options, construct, is, option};
use crate::add::add;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::sympify_expr;
use crate::printing::str::sstr;

pub(super) static MODULE: Module = Module {
    name: "operatorordering",
    function: |name, a| {
        let ordering = match name {
            "normal_ordered_form" => Ordering::form(&a.kw, a.pos.get(1), a.pos.get(2)),
            "normal_order" => Ordering {
                form: false,
                independent: false,
                limit: limit(&a.kw, a.pos.get(1)),
            },
            _ => return None,
        };
        let e = sympify_expr(&a.pos[0]);
        Some(Obj::Expr(ordering.apply(&e, 0)))
    },
    ..Module::NONE
};

fn limit(options: &Options, pos: Option<&Obj>) -> i64 {
    match pos.or(option(options, "recursive_limit")) {
        None => 10,
        Some(o) => crate::parsing::eval::index(o)
            .and_then(|i| i.as_i64())
            .unwrap_or_else(|| not_ported("this recursive_limit")),
    }
}

fn is_boson(e: &Expr) -> bool {
    is(e, "boson.BosonOp")
}

fn is_fermion(e: &Expr) -> bool {
    is(e, "fermion.FermionOp")
}

/// `_expand_powers(factors)`: `x**3` as `x, x, x`.
fn expand_powers(product: &Expr) -> Vec<Expr> {
    let mut out = vec![];
    for f in product.args() {
        match f.is_Pow().then(|| f.arg(1).as_int().cloned()).flatten() {
            Some(n) if n > rsympy_num::Int::ZERO => {
                let n = n.as_i64().unwrap_or_else(|| not_ported("a huge exponent"));
                out.extend((0..n).map(|_| f.arg(0).clone()));
            }
            _ => out.push(f.clone()),
        }
    }
    out
}

struct Ordering {
    /// `normal_ordered_form` (an equal expression), or `normal_order`.
    form: bool,
    independent: bool,
    limit: i64,
}

impl Ordering {
    fn form(options: &Options, independent: Option<&Obj>, limit_: Option<&Obj>) -> Ordering {
        Ordering {
            form: true,
            independent: independent.map_or_else(|| flag(options, "independent"), Obj::truthy),
            limit: limit(options, limit_),
        }
    }

    /// `normal_ordered_form` or `normal_order`.
    fn apply(&self, e: &Expr, depth: i64) -> Expr {
        if depth > self.limit {
            crate::warnings::warn(
                crate::error::ErrorKind::UserWarning,
                "Too many recursions, aborting",
            );
            return e.clone();
        }
        if e.is_Add() {
            let term = |t: &Expr| {
                if t.is_Mul() {
                    self.factor(t, depth)
                } else {
                    t.clone()
                }
            };
            add(e.args().iter().map(term).collect())
        } else if e.is_Mul() {
            self.factor(e, depth)
        } else {
            e.clone()
        }
    }

    /// `_normal_ordered_form_factor` or `_normal_order_factor`.
    fn factor(&self, product: &Expr, depth: i64) -> Expr {
        let factors = expand_powers(product);
        let new = if self.form {
            self.form_factors(&factors)
        } else {
            order_factors(&factors)
        };
        if new == factors {
            product.clone()
        } else {
            let e = mul(new).expand(true, &Hints::default());
            self.apply(&e, depth + 1)
        }
    }

    fn form_factors(&self, factors: &[Expr]) -> Vec<Expr> {
        let mut new = vec![];
        let mut n = 0;
        while n + 1 < factors.len() {
            let (current, next) = (&factors[n], &factors[n + 1]);
            let known = |f: &Expr| is_fermion(f) || is_boson(f);
            if !(known(current) && known(next)) {
                new.push(current.clone());
                n += 1;
                continue;
            }
            let (a, b) = (is_annihilation(current), is_annihilation(next));
            if (a, sstr(current.arg(0))) <= (b, sstr(next.arg(0))) {
                new.push(current.clone());
                n += 1;
                continue;
            }
            n += 2;
            let both = |f: fn(&Expr) -> bool| f(current) && f(next);
            // [a, b] or {a, b}: 1 for the same name
            let bracket = |cls: C| {
                if current.arg(0) == next.arg(0) {
                    s::one()
                } else if self.independent {
                    s::zero()
                } else {
                    construct(cls, &[current.clone(), next.clone()])
                }
            };
            let swapped = || ops::mul(next, current);
            let minus = || ops::mul(&ops::neg(next), current);
            if a && !b {
                if both(is_boson) {
                    new.push(ops::add(&swapped(), &bracket(C::Commutator)));
                } else if both(is_fermion) {
                    new.push(ops::add(&minus(), &bracket(C::AntiCommutator)));
                }
                // (a boson and a fermion are dropped)
            } else if a == b && both(is_fermion) {
                new.push(minus());
            } else {
                new.push(swapped());
            }
        }
        if n + 1 == factors.len() {
            new.push(factors[n].clone());
        }
        new
    }
}

/// The loop of `_normal_order_factor`.
fn order_factors(factors: &[Expr]) -> Vec<Expr> {
    let mut new = vec![];
    let mut n = 0;
    while n + 1 < factors.len() {
        let (f, g) = (&factors[n], &factors[n + 1]);
        // fermions pick up a sign
        let swap = if is_boson(f) && is_annihilation(f) {
            (is_boson(g) && !is_annihilation(g)).then_some(false)
        } else if is_fermion(f) && is_annihilation(f) {
            (is_fermion(g) && !is_annihilation(g)).then_some(true)
        } else {
            None
        };
        match swap {
            Some(negative) => {
                let left = if negative { ops::neg(g) } else { g.clone() };
                new.push(ops::mul(&left, f));
                n += 1;
            }
            None => new.push(f.clone()),
        }
        n += 1;
    }
    if n + 1 == factors.len() {
        new.push(factors[n].clone());
    }
    new
}
