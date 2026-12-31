//! `sympy.simplify.combsimp`.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::factorials::{binomial, factorial};
use crate::functions::{HintValue, Hints};
use crate::generated::ClassId as C;
use crate::mul::{as_powers_dict, mul};
use crate::numbers::s;
use crate::py::PyDict;
use crate::rewrite::rewrite;
use crate::simptools::count_ops;
use crate::traversal::bottom_up;

use super::gammasimp::{gammasimp, gammasimp_};

/// `combsimp(expr)`.
pub fn combsimp(expr: &Expr) -> Expr {
    let mut hints = Hints::default();
    hints.set("piecewise", HintValue::Bool(false));
    let expr = rewrite(expr, &[], "gamma", true, &hints);
    if expr
        .preorder()
        .iter()
        .any(|node| node.is_cls(C::Gamma) && node.arg(0).is_integer() != Some(true))
    {
        return gammasimp(&expr);
    }
    gamma_as_comb(&gammasimp_(&expr, true))
}

/// `_gamma_as_comb(expr)`: the gammas as factorials and binomials.
fn gamma_as_comb(expr: &Expr) -> Expr {
    let expr = expr.rewrite("factorial");
    bottom_up(&expr, &binomials, false)
}

fn binomials(rv: &Expr) -> Expr {
    if !rv.is_Mul() {
        return rv.clone();
    }
    let mut rvd: PyDict<Expr, Expr> = as_powers_dict(rv)
        .iter()
        .map(|(k, v)| (k.clone(), v.to_expr()))
        .collect();
    let mut nd: [Vec<Expr>; 2] = [vec![], vec![]]; // numerator, denominator
    let powers: Vec<(Expr, Expr)> = rvd.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    for (k, n) in powers {
        if !k.is_cls(C::Factorial) || !n.is_Integer() {
            continue;
        }
        let Some(count) = n.p().as_i64().filter(|n| n.abs() < 1 << 20) else {
            not_ported("combsimp of a power this large");
        };
        nd[usize::from(count <= 0)].extend(vec![k.arg(0).clone(); count.unsigned_abs() as usize]);
        rvd.insert(k, s::zero());
    }
    if nd[0].is_empty() || nd[1].is_empty() {
        return rv.clone();
    }

    let mut hit = false;
    for m in 0..2 {
        let mut i = 0;
        while i < nd[m].len() {
            let ai = nd[m][i].clone();
            let pair = (i + 1..nd[m].len()).find_map(|j| {
                let sum = &ai + &nd[m][j];
                let at = nd[1 - m].iter().position(|e| *e == sum)?;
                Some((j, sum, at))
            });
            let Some((j, sum, at)) = pair else {
                i += 1;
                continue;
            };
            hit = true;
            nd[1 - m].remove(at);
            let aj = nd[m].remove(j);
            nd[m].remove(i);
            let k = if count_ops(&ai) < count_ops(&aj) {
                ai
            } else {
                aj
            };
            let b = binomial(&sum, &k);
            let old = rvd.get(&b).cloned().unwrap_or_else(s::zero);
            rvd.insert(b, if m == 0 { old - 1 } else { old + 1 });
        }
    }
    if !hit {
        return rv.clone();
    }
    let factorials = |v: &[Expr]| v.iter().map(factorial).collect::<Vec<_>>();
    let mut args: Vec<Expr> = rvd.iter().map(|(k, v)| k.pow(v)).collect();
    args.extend(factorials(&nd[0]));
    mul(args) / mul(factorials(&nd[1]))
}
