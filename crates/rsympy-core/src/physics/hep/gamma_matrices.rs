//! `physics/hep/gamma_matrices.py`: products of gamma matrices as tensors.
//!
//! A product without free indices becomes a 4x4 matrix, so the functions
//! work on Python values.

use std::collections::BTreeMap;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_strict};
use crate::physics::pyval::{Py, V, args, f};
use crate::symbol::symbol;
use crate::tensor::tensor::{self as t, IndexTypeOptions};

/// `LorentzIndex`.
fn lorentz_index() -> Expr {
    t::tensor_index_type(
        &symbol("LorentzIndex"),
        IndexTypeOptions {
            dim: Some(Expr::integer(4)),
            dummy_name: Some(symbol("L")),
            ..IndexTypeOptions::default()
        },
    )
}

/// `GammaMatrix`.
fn gamma_matrix() -> Expr {
    t::tensor_head(
        &symbol("GammaMatrix"),
        &[lorentz_index()],
        Some(&t::no_symmetry(1)),
        Some(&Expr::py_none()),
    )
}

/// The functions by their names in the module.
pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    let one = |args: &mut Args, name: &'static str| {
        let [x] = args.bind([name], 1);
        V(x.expect("required"))
    };
    let r = match name {
        "extract_type_tens" => {
            let [e, component] = args.bind(["expression", "component"], 2);
            let e = V(e.expect("required"));
            let component = V(component.expect("required"));
            let (a, b) = extract_type_tens(&e, &component);
            return Ok(Obj::tuple(vec![a.0, b.0]));
        }
        "simplify_gpgp" => {
            let [ex, sort] = args.bind(["ex", "sort"], 1);
            let sort = sort.is_none_or(|o| o.truthy());
            simplify_gpgp(V(ex.expect("required")), sort)
        }
        "simplify_gamma_expression" => simplify_gamma_expression(&one(&mut args, "expression")),
        "gamma_trace" => gamma_trace(one(&mut args, "t")),
        "_simplify_single_line" => simplify_single_line(&one(&mut args, "expression")),
        "_trace_single_line" => trace_single_line(one(&mut args, "t")),
        "_gamma_trace1" => {
            args.no_more_keywords();
            let a: Vec<V> = args.pos.iter().cloned().map(V).collect();
            gamma_trace1(&a)
        }
        "kahane_simplify" => kahane_simplify(one(&mut args, "expression")),
        _ => return Err(args),
    };
    Ok(r.0)
}

/// The expression, if it is of the class.
fn is(e: &V, cls: C) -> bool {
    matches!(&e.0, Obj::Expr(e) if e.is_cls(cls))
}

/// `isinstance(e, Tensor)`.
fn is_tensor(e: &V) -> bool {
    matches!(&e.0, Obj::Expr(e) if t::is_tensor(e))
}

fn one() -> V {
    V(s::one().py())
}

/// `extract_type_tens(expression, component)`.
fn extract_type_tens(expression: &V, component: &V) -> (V, V) {
    let sp = if is_tensor(expression) {
        vec![expression.clone()]
    } else if is(expression, C::TensMul) {
        expression.attr("args").items()
    } else {
        raise(ErrorKind::ValueError, "wrong type");
    };
    let mut new_expr = one();
    let mut residual_expr = one();
    for i in sp {
        if is_tensor(&i) && i.attr("component") == *component {
            new_expr = new_expr * i;
        } else {
            residual_expr = residual_expr * i;
        }
    }
    (new_expr, residual_expr)
}

/// `simplify_gamma_expression(expression)`.
fn simplify_gamma_expression(expression: &V) -> V {
    let (extracted_expr, residual_expr) = extract_type_tens(expression, &V(gamma_matrix().py()));
    simplify_single_line(&extracted_expr) * residual_expr
}

/// `simplify_gpgp(ex, sort)`.
fn simplify_gpgp(mut ex: V, sort: bool) -> V {
    if sort {
        ex = ex.m("sorted_components", vec![]);
    }
    loop {
        let t = simplify_gpgp_once(&ex);
        if t == ex {
            return t;
        }
        ex = t;
    }
}

/// `simplify_gpgp._simplify_gpgp(ex)`.
fn simplify_gpgp_once(ex: &V) -> V {
    let gamma = gamma_matrix();
    let components: Vec<Expr> = (ex.attr("components").items().iter())
        .map(V::expr)
        .collect();
    let mut a: Vec<(usize, usize)> = vec![];
    let mut comp_map = vec![];
    for (i, comp) in components.iter().enumerate() {
        comp_map.extend(vec![i; comp.arg(1).args().len()]);
    }
    let dum = t::dum(&ex.expr());
    for (i, component) in components.iter().enumerate() {
        if *component != gamma {
            continue;
        }
        for &(d0, d1) in &dum {
            let p_pos1 = if comp_map[d0] == i {
                comp_map[d1]
            } else if comp_map[d1] == i {
                comp_map[d0]
            } else {
                continue;
            };
            let comp1 = &components[p_pos1];
            if t::head_comm(comp1) == 0 && comp1.arg(1).args().len() == 1 {
                a.push((i, p_pos1));
            }
        }
    }
    if a.is_empty() {
        return ex.clone();
    }
    let mut elim: Vec<usize> = vec![];
    let mut tv: Vec<V> = vec![];
    let mut hit = true;
    let mut coeff = one();
    let mut ta: Vec<V> = vec![];
    while hit {
        hit = false;
        for i in 0..a.len() - 1 {
            let (ai, next) = (a[i], a[i + 1]);
            if elim.contains(&ai.0) || ai.0 + 1 != next.0 || components[ai.1] != components[next.1]
            {
                continue;
            }
            elim.extend([ai.0, ai.1, next.0, next.1]);
            if ta.is_empty() {
                ta = ex.m("split", vec![]).items();
            }
            hit = true;
            if i == 0 {
                coeff = ex.attr("coeff");
            }
            let mu = t::tensor_index("mu", &lorentz_index(), true);
            let p = &components[ai.1];
            let up = t::call_head(p, std::slice::from_ref(&mu));
            let mut tx = ops::mul(&up, &t::call_head(p, &[t::neg_index(&mu)]));
            if a.len() == 2 {
                tx = ops::mul(&tx, &Expr::integer(4)); // eye(4)
            }
            tv.push(V(tx.py()));
            break;
        }
    }
    if tv.is_empty() {
        return ex.clone();
    }
    let kept = ta
        .into_iter()
        .enumerate()
        .filter(|(j, _)| !elim.contains(j));
    let mut a: Vec<V> = kept.map(|(_, x)| x).collect();
    a.extend(tv);
    tensor_mul(&a) * coeff
}

/// `tensor_mul(*a)`.
fn tensor_mul(a: &[V]) -> V {
    let a: Vec<Expr> = a.iter().map(V::expr).collect();
    V(t::tensor_mul(&a).py())
}

/// `TensAdd(*args)`.
fn tens_add(args: &[V]) -> V {
    let args = args.iter().map(|x| sympify_strict(&x.0)).collect();
    V(t::tens_add(args).py())
}

/// `gamma_trace(t)`.
fn gamma_trace(t: V) -> V {
    if is(&t, C::TensAdd) {
        let args = t.attr("args").items();
        return tens_add(&args.into_iter().map(gamma_trace).collect::<Vec<_>>());
    }
    trace_single_line(simplify_single_line(&t))
}

/// `_simplify_single_line(expression)`.
fn simplify_single_line(expression: &V) -> V {
    let (mut t1, t2) = extract_type_tens(expression, &V(gamma_matrix().py()));
    if t1 != 1 {
        t1 = kahane_simplify(t1);
    }
    t1 * t2
}

/// `_trace_single_line(t)`.
fn trace_single_line(t: V) -> V {
    let t = t.m("expand", vec![]);
    if is(&t, C::TensAdd) {
        let term = |x: V| trace_single_line1(&x) * x.attr("coeff");
        let a: Vec<V> = t.attr("args").items().into_iter().map(term).collect();
        tens_add(&a)
    } else if is_tensor(&t) || is(&t, C::TensMul) {
        t.attr("coeff") * trace_single_line1(&t)
    } else {
        let trace = dispatch::object("sympy.matrices.expressions.trace.trace", false);
        V(dispatch::call(&trace, vec![t.0], vec![]))
    }
}

/// `_trace_single_line._trace_single_line1(t)`.
fn trace_single_line1(t: &V) -> V {
    let t = t.m("sorted_components", vec![]);
    let components = t.attr("components").items();
    let ncomps = components.len();
    if ncomps == 0 {
        not_ported("_trace_single_line: a product without tensors (SymPy's UnboundLocalError)");
    }
    let g = t::metric(&lorentz_index());
    let gamma = gamma_matrix();
    // gamma matrices are in a[i:j]
    let first = components.iter().position(|c| *c == gamma);
    let i = first.unwrap_or(ncomps - 1);
    let from = i + usize::from(first.is_some());
    let j = (from..ncomps)
        .find(|&j| components[j] != gamma)
        .unwrap_or(ncomps);
    let num_g = j - i;
    if num_g == 0 {
        return if t.attr("coeff").truthy() {
            t.attr("nocoeff")
        } else {
            t
        };
    }
    let a = || t.m("split", vec![]).items();
    let index = |x: &V| x.m("get_indices", vec![]).at(0);
    let metric = |i: &V, j: &V| V(t::call_head(&g, &[i.expr(), j.expr()]).py());
    if num_g % 2 == 1 {
        V(t::from_data(&s::zero(), &[], vec![], vec![]).py())
    } else if num_g > 4 {
        // find the open matrix indices and connect them:
        let a = a();
        let ind1 = index(&a[i]);
        let ind2 = index(&a[i + 1]);
        let aa = [&a[..i], &a[i + 2..]].concat();
        let t1 = tensor_mul(&aa) * metric(&ind1, &ind2);
        let mut args = vec![t1.m("contract_metric", args![g])];
        let mut sign = 1;
        for k in i + 2..j {
            sign = -sign;
            let ind2 = index(&a[k]);
            let aa = [&a[..i], &a[i + 1..k], &a[k + 1..]].concat();
            let t2 = sign * tensor_mul(&aa) * metric(&ind1, &ind2);
            let t2 = t2.m("contract_metric", args![g]);
            args.push(simplify_gpgp(t2, false));
        }
        trace_single_line(tens_add(&args))
    } else {
        let a = a();
        let t1 = gamma_trace1(&a[i..j]);
        let t2 = tensor_mul(&[&a[..i], &a[j..]].concat());
        let t3 = t1 * t2;
        if !t3.truthy() {
            return t3;
        }
        t3.m("contract_metric", args![g])
    }
}

/// `_gamma_trace1(*a)`.
fn gamma_trace1(a: &[V]) -> V {
    let gctr = 4; // specific for d=4
    if a.is_empty() {
        return V::int(gctr);
    }
    if a.len() % 2 == 1 {
        return V(s::zero().py());
    }
    if a.len() != 2 && a.len() != 4 {
        return V(Obj::None);
    }
    let metric = t::metric(&lorentz_index());
    let ind: Vec<V> = (a.iter())
        .map(|x| x.m("get_indices", vec![]).at(0))
        .collect();
    let g = |i: usize, j: usize| V(t::call_head(&metric, &[ind[i].expr(), ind[j].expr()]).py());
    if a.len() == 2 {
        return gctr * g(0, 1);
    }
    gctr * (g(0, 1) * g(2, 3) - g(0, 2) * g(1, 3) + g(0, 3) * g(1, 2))
}

/// `kahane_simplify(expression)`.
fn kahane_simplify(expression: V) -> V {
    if is(&expression, C::Mul) {
        return expression;
    }
    if is(&expression, C::TensAdd) {
        let args = expression.attr("args").items();
        return tens_add(&args.into_iter().map(kahane_simplify).collect::<Vec<_>>());
    }
    if is_tensor(&expression) {
        return expression;
    }
    if !is(&expression, C::TensMul) {
        raise(ErrorKind::AssertionError, "");
    }
    let gamma = gamma_matrix();
    for g in expression.attr("args").items() {
        if g.attr("component") != gamma {
            raise(ErrorKind::AssertionError, "");
        }
    }
    let e = expression.expr();
    let free = t::free(&e);
    let index_types = t::index_types(&e);
    let lorentz = lorentz_index();
    let mut dum = t::dum(&e);
    dum.retain(|d| index_types[d.0] == lorentz);
    dum.sort_unstable();
    // no contractions in `expression`, just return it.
    let Some(first_dum_pos) = dum.iter().map(|d| d.0.min(d.1)).min() else {
        return expression;
    };
    let total_number = free.len() + dum.len() * 2;
    let number_of_contractions = dum.len();
    let mut free_pos: Vec<Option<Expr>> = vec![None; total_number];
    for (index, i) in &free {
        free_pos[*i] = Some(index.clone());
    }
    let prefix: Vec<Expr> = (free_pos[..first_dum_pos].iter())
        .map(|i| i.clone().expect("only free indices before the first dummy"))
        .collect();
    let first = first_dum_pos as i64;
    let total = total_number as i64;
    // the free index at a position, if there is one
    let free_at = |i: i64| usize::try_from(i).ok().and_then(|i| free_pos[i].as_ref());

    // The graph described in Kahane's paper: to every index one or two linked
    // ones. Negative ones are gamma matrices inserted between consecutive
    // dummy indices.
    let mut links: BTreeMap<i64, Vec<i64>> = (first..total).map(|i| (i, vec![])).collect();
    let link = |links: &mut BTreeMap<i64, Vec<i64>>, a: i64, b: i64| {
        links.get_mut(&a).expect("an index of the graph").push(b);
    };
    let mut cum_sign: i64 = -1;
    let mut cum_sign_list = vec![0; total_number];
    let mut block_free_count = 0;
    let mut resulting_coeff = s::one();
    let mut resulting_indices: Vec<Vec<Expr>> = vec![vec![]];
    let mut connected_components = 1;

    // links among consecutive indices
    for i in first..total {
        if free_at(i).is_some() {
            block_free_count += 1;
            // if previous index was free as well, draw an arch in `links`.
            if block_free_count > 1 {
                link(&mut links, i - 1, i);
                link(&mut links, i, i - 1);
            }
        } else {
            cum_sign *= if block_free_count % 2 == 1 { 1 } else { -1 };
            if block_free_count == 0 && i != first && cum_sign == -1 {
                links.insert(-1 - i, vec![-i]);
                links.insert(-i, vec![-1 - i]);
            }
            let to = i - cum_sign;
            if links.contains_key(&to) {
                if i != first {
                    link(&mut links, i, to);
                }
                if block_free_count != 0 && to < total && free_at(to).is_some() {
                    link(&mut links, to, i);
                }
            }
            block_free_count = 0;
        }
        cum_sign_list[i as usize] = cum_sign;
    }

    // links among the contracted indices
    for &(p1, p2) in &dum {
        let (pos1, pos2) = (p1 as i64, p2 as i64);
        // Kahane's upper links
        link(&mut links, pos1, pos2);
        link(&mut links, pos2, pos1);
        // Kahane's lower links
        let mut linkpos1 = pos1 + cum_sign_list[p1];
        let mut linkpos2 = pos2 + cum_sign_list[p2];
        if linkpos1 >= total || linkpos2 >= total || linkpos1 < first || linkpos2 < first {
            continue;
        }
        // relink to the "virtual" indices of the previous loop
        if links.contains_key(&(-1 - linkpos1)) {
            linkpos1 = -1 - linkpos1;
        }
        if links.contains_key(&(-1 - linkpos2)) {
            linkpos2 = -1 - linkpos2;
        }
        // move only if not next to free index:
        if linkpos1 >= 0 && free_at(linkpos1).is_none() {
            linkpos1 = pos1;
        }
        if linkpos2 >= 0 && free_at(linkpos2).is_none() {
            linkpos2 = pos2;
        }
        if !links[&linkpos1].contains(&linkpos2) {
            link(&mut links, linkpos1, linkpos2);
        }
        if !links[&linkpos2].contains(&linkpos1) {
            link(&mut links, linkpos2, linkpos1);
        }
    }

    // walk through the graph from the first dummy index
    let remove = |v: &mut Vec<i64>, x: i64| {
        if let Some(at) = v.iter().position(|y| *y == x) {
            v.remove(at);
        }
    };
    let mut pointer = first;
    let mut previous_pointer = 0;
    while let Some(mut next_ones) = links.remove(&pointer) {
        remove(&mut next_ones, previous_pointer);
        previous_pointer = pointer;
        match next_ones.first() {
            Some(&next) => pointer = next,
            None => break,
        }
        if pointer == previous_pointer {
            break;
        }
        if let Some(index) = free_at(pointer) {
            for ri in &mut resulting_indices {
                ri.push(index.clone());
            }
        }
    }

    // the remaining connected components: each gives the anticommutator of
    // its free indices, or a factor of two if there are none
    while let Some((&start, _)) = links.first_key_value() {
        connected_components += 1;
        let mut pointer = start;
        let mut previous_pointer = pointer;
        let mut prepend_indices: Vec<Expr> = vec![];
        while let Some(mut next_ones) = links.remove(&pointer) {
            if next_ones.len() > 1 {
                remove(&mut next_ones, previous_pointer);
            }
            previous_pointer = pointer;
            if let Some(&next) = next_ones.first() {
                pointer = next;
            }
            if pointer >= first
                && let Some(index) = free_at(pointer)
            {
                prepend_indices.insert(0, index.clone());
            }
        }
        if prepend_indices.is_empty() {
            resulting_coeff = ops::mul(&resulting_coeff, &Expr::integer(2));
        } else {
            let expr1 = prepend_indices;
            let expr2: Vec<Expr> = expr1.iter().rev().cloned().collect();
            resulting_indices = (resulting_indices.iter())
                .flat_map(|ri| [[&expr1[..], ri].concat(), [&expr2[..], ri].concat()])
                .collect();
        }
    }

    // sign correction and power of two factor, as described in Kahane's paper:
    if (number_of_contractions + 1).abs_diff(connected_components) % 2 == 1 {
        resulting_coeff = ops::neg(&resulting_coeff);
    }
    let power = ops::pow(
        &Expr::integer(2),
        &Expr::integer(number_of_contractions as i64),
    );
    resulting_coeff = ops::mul(&resulting_coeff, &power);

    let mut resulting_expr = s::zero();
    for ri in resulting_indices {
        let product = (prefix.iter().chain(&ri)).fold(s::one(), |product, j| {
            ops::mul(&product, &t::call_head(&gamma, std::slice::from_ref(j)))
        });
        resulting_expr = ops::add(&resulting_expr, &product);
    }
    let t = V(ops::mul(&resulting_coeff, &resulting_expr).py());
    if is(&t, C::TensAdd) || is(&t, C::TensMul) {
        t
    } else {
        f("eye", args![4]) * t
    }
}
