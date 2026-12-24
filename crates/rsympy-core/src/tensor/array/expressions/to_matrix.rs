//! `from_array_to_matrix`: finds the matrix expressions in array
//! expressions.

use std::collections::BTreeMap;

use super::editor::{Editor, Index, split_multiple_contractions};
use super::*;
use crate::basic::Pattern;

fn is_unit(shape: &[Expr]) -> bool {
    shape.len() == 2 && shape.iter().all(is_one)
}

fn has_one(shape: &[Expr]) -> bool {
    shape.iter().any(is_one)
}

fn trace(e: &Expr) -> Expr {
    mat::others::trace_normalize(&mat::trace_node(e))
}

/// `convert_array_to_matrix(expr)`.
pub fn convert_array_to_matrix(e: &Expr) -> Expr {
    remove_trivial_dims(&array2matrix(e)).0
}

// ---------------------------------------------------------------------------
// _a2m_...: matrices where all args are, arrays where one is not

/// `_a2m_tensor_product(*args)`.
pub fn product(args: Vec<Expr>) -> Expr {
    let (mut arrays, scalars): (Vec<Expr>, Vec<Expr>) = args
        .into_iter()
        .partition(|a| mat::is_matrix(a) || is_array_expr(a) || is_codegen(a));
    let scalar = crate::mul::mul(scalars);
    if arrays.is_empty() {
        return scalar;
    }
    if !is_one(&scalar) {
        if is_codegen(&arrays[0]) {
            arrays.insert(0, scalar);
        } else {
            arrays[0] = ops::mul(&arrays[0], &scalar);
        }
    }
    tensor_product(arrays)
}

/// `_a2m_add(*args)`.
fn add(args: Vec<Expr>) -> Expr {
    if args.iter().any(is_codegen) {
        array_add(args)
    } else {
        mat::doit(&mat::matadd::mat_add(args))
    }
}

/// `_a2m_transpose(arg)`.
fn transpose(e: &Expr) -> Expr {
    if is_codegen(e) {
        permute_dims(e, &[1, 0])
    } else {
        mat::doit(&mat::transpose_node(e))
    }
}

// ---------------------------------------------------------------------------
// _array2matrix

/// `_array2matrix(expr)`.
pub fn array2matrix(e: &Expr) -> Expr {
    match e.cls() {
        C::ZeroArray if e.args().len() == 2 => mat::special::zero_matrix(e.arg(0), e.arg(1)),
        C::ArrayTensorProduct => product(e.args().iter().map(array2matrix).collect()),
        C::ArrayContraction => contraction_to_matrix(e),
        C::ArrayDiagonal => {
            let d = diagonal(&array2matrix(e.arg(0)), &groups(e));
            let mut d = identify_hadamard_products(&d);
            if d.is_cls(C::ArrayDiagonal) {
                d = diagonal_to_contraction(&d);
            }
            if d == *e { e.clone() } else { array2matrix(&d) }
        }
        C::PermuteDims => permutation_to_matrix(e),
        C::ArrayAdd => add(e.args().iter().map(array2matrix).collect()),
        C::ArrayElementwiseApplyFunc => elementwise_to_matrix(e),
        C::ArrayElement => {
            let x = array2matrix(e.arg(0));
            let indices = e.arg(1).args();
            if mat::is_matrix(&x) {
                let [i, j] = indices else {
                    raise(
                        ErrorKind::TypeError,
                        "MatrixElement.__new__() takes 4 positional arguments",
                    )
                };
                return mat::matrix_element(&x, i, j);
            }
            array_element(&x, indices)
        }
        _ => e.clone(),
    }
}

fn contraction_to_matrix(e: &Expr) -> Expr {
    let e = flatten_contraction_of_diagonal(e);
    let e = identify_removable_identity_matrices(&e);
    let e = split_multiple_contractions(&e);
    let e = identify_hadamard_products(&e);
    if !e.is_cls(C::ArrayContraction) {
        return array2matrix(&e);
    }
    let x = e.arg(0);
    let mut contracted = groups(&e);
    let side = |i: i64| is_one(&at(&dims(x), i));
    let alone = |i: i64| contracted == [vec![i]];
    if contracted == [vec![0], vec![1]] || alone(0) && side(1) || alone(1) && side(0) {
        let shape = dims(x);
        let m = array2matrix(x);
        if mat::is_matrix(&m) {
            let ones = |r: Expr, c: Expr| mat::special::one_matrix(vec![r, c], false);
            let left = ops::mul(&ones(s::one(), at(&shape, 0)), &m);
            return ops::mul(&left, &ones(at(&shape, 1), s::one()));
        }
        // (`subexpr` is the new one from here on)
        return contraction_to_matrix_of(&e, &m, contracted);
    }
    let x = x.clone();
    if contracted.is_empty() {
        contracted = vec![];
    }
    contraction_to_matrix_of(&e, &x, contracted)
}

fn contraction_to_matrix_of(e: &Expr, x: &Expr, contracted: Groups) -> Expr {
    if x.is_cls(C::ArrayTensorProduct) {
        let mut new = contraction(&array2matrix(x), &contracted);
        let contracted = contraction_indices(&new);
        if subranks(&new).iter().any(|i| *i > 2) {
            // the products of one addend of each factor
            let terms: Vec<Vec<Expr>> =
                e.arg(0)
                    .args()
                    .iter()
                    .fold(vec![vec![]], |acc: Vec<Vec<Expr>>, i| {
                        let choices = if i.is_cls(C::ArrayAdd) {
                            i.args().to_vec()
                        } else {
                            vec![i.clone()]
                        };
                        acc.iter()
                            .flat_map(|head| {
                                choices.iter().map(move |c| {
                                    let mut v = head.clone();
                                    v.push(c.clone());
                                    v
                                })
                            })
                            .collect()
                    });
            let addends = array_add(terms.into_iter().map(product).collect());
            new = contraction(&addends, &contracted);
        }
        if new.is_cls(C::ArrayAdd) {
            return array2matrix(&new);
        }
        if !new.is_cls(C::ArrayContraction) {
            raise(ErrorKind::AssertionError, "");
        }
        return recognize_products(&contracted, new.arg(0).args().to_vec());
    }
    if is_codegen(x) {
        not_ported("convert_array_to_matrix, where it answers None");
    }
    let m = array2matrix(x);
    let contracted = groups(e);
    if mat::is_matrix(&m) {
        if contracted != [vec![0, 1]] {
            raise(ErrorKind::AssertionError, "");
        }
        return mat::trace_node(&m);
    }
    contraction(&m, &contracted)
}

/// `_support_function_tp1_recognize(contraction_indices, args)`.
pub fn recognize_products(contracted: &Groups, args: Vec<Expr>) -> Expr {
    if contracted.is_empty() {
        return product(args);
    }
    let mut editor = Editor::new(&contraction(&tensor_product(args), contracted));
    editor.track_start();
    'again: loop {
        for i in 0..editor.args.len() {
            if !editor.args[i].is_matrix() {
                continue;
            }
            let a = editor.args[i].clone();
            let (first, second) = (a.indices[0], a.indices[1]);
            let frequency = |i: Index| editor.count_with(i);
            if first.is_some() && frequency(first) == 1 && first == second {
                editor.args[i].element = Some(trace(a.element()));
                editor.args[i].indices = vec![];
                continue 'again;
            }
            let scan: Vec<i64> = [first, second]
                .into_iter()
                .filter(|i| frequency(*i) == 2)
                .flatten()
                .collect();
            let Some((candidate, transposed, found)) = candidate(&scan, &editor, i + 1) else {
                continue;
            };
            editor.track_merge(a.id, candidate);
            let other = editor.get(candidate).clone();
            editor.remove(candidate);
            // _insert_candidate_into_editor
            let t = |yes: bool, e: &Expr| {
                if yes {
                    mat::transpose_node(e)
                } else {
                    e.clone()
                }
            };
            let first_found = Some(found) == first;
            let new = ops::mul(
                &t(first_found, a.element()),
                &t(transposed, other.element()),
            );
            let other_index = other.indices[usize::from(!transposed)];
            let mine = if first_found { second } else { first };
            let mut new = editor.arg(new, vec![mine, other_index]);
            if mine == other_index && mine.is_some() {
                // This is a trace:
                new.element = Some(trace(new.element()));
                new.indices = vec![];
            }
            editor.args[i] = new;
            continue 'again;
        }
        break;
    }
    editor.refresh_indices();
    editor.to_array_contraction()
}

/// `_get_candidate_for_matmul_from_contraction(scan_indices, remaining_args)`:
/// the factor, whether to transpose it, and the common index.
fn candidate(scan: &[i64], editor: &Editor, from: usize) -> Option<(usize, bool, i64)> {
    let mut candidate = None;
    let mut transposed = false;
    let mut index = None;
    for a in &editor.args[from..] {
        if !a.is_matrix() {
            continue;
        }
        for i in scan {
            if index.is_some_and(|j| j != *i) {
                // A candidate index has already been selected, check
                // repetitions only for that index:
                continue;
            }
            if !a.indices.contains(&Some(*i)) {
                continue;
            }
            if a.indices.iter().all(|j| *j == Some(*i)) || candidate.is_some() {
                // Index repeated twice in this one, or more than twice
                candidate = None;
                break;
            }
            candidate = Some(a.id);
            index = Some(*i);
            transposed = a.indices[1] == Some(*i);
        }
    }
    candidate.map(|c| (c, transposed, index.expect("set with it")))
}

fn permutation_to_matrix(e: &Expr) -> Expr {
    let (x, p) = (e.arg(0), permutation(e));
    if p == [1, 0] {
        return transpose(&array2matrix(x));
    }
    if x.is_cls(C::ArrayTensorProduct) {
        let inverse = af_invert(&p.iter().map(|i| *i as i64).collect::<Vec<_>>());
        let ranks = subranks(x);
        let start = cumulative(&ranks);
        let mut scalars = Vec::new();
        let mut args = Vec::new();
        let mut new: Vec<i64> = Vec::new();
        for (k, a) in x.args().iter().enumerate() {
            let pos: Vec<i64> = inverse[start[k] as usize..start[k + 1] as usize]
                .iter()
                .map(|i| *i as i64)
                .collect();
            let a = array2matrix(a);
            if pos.is_empty() {
                scalars.push(a);
            } else if pos.windows(2).all(|w| w[0] <= w[1]) {
                args.push(a);
                new.extend(pos);
            } else if pos.len() == 2 {
                args.push(transpose(&a));
                new.extend(pos.iter().rev());
            } else {
                raise(ErrorKind::NotImplementedError, "");
            }
        }
        scalars.extend(args);
        return permute_dims(&product(scalars), &af_invert(&new));
    }
    if x.is_cls(C::ArrayContraction) {
        let lines = array2matrix(x);
        if !lines.is_cls(C::ArrayTensorProduct) {
            return permute_dims(&lines, p);
        }
        // TODO: this assumes that all arguments are matrices, it may not be
        // the case:
        let n = lines.args().len();
        let q = crate::combinatorics::perm::mul(&crate::combinatorics::perm::identity(2 * n), p);
        let mut args = Vec::new();
        for i in 0..n {
            let (p1, p2) = (q[2 * i], q[2 * i + 1]);
            if p1 / 2 != p2 / 2 {
                return permute_dims(&lines, &q);
            }
            let a = at(lines.args(), p1 as i64 / 2);
            args.push(if p1 > p2 { transpose(&a) } else { a });
        }
        return product(args);
    }
    e.clone()
}

fn elementwise_to_matrix(e: &Expr) -> Expr {
    let f = e.arg(0);
    let x = array2matrix(e.arg(1));
    if !mat::is_matrix(&x) {
        return elementwise(f, &x);
    }
    if !is_unit(&dims(&x)) && f.is_cls(C::Lambda) {
        let d = f.arg(0).arg(0);
        let wild = |name| symbol::wild_with(name, vec![Pattern::Expr(d.clone())], vec![], &[]);
        let w = wild("w");
        let p = wild("p");
        let pattern = ops::mul(&w, &ops::pow(d, &p));
        if let Some(m) = f.arg(1).match_(&pattern) {
            let get = |k: &Expr| m.get(k).expect("matched").clone();
            return ops::mul(&get(&w), &mat::hadamard::hadamard_power_new(&x, &get(&p)));
        }
    }
    mat::others::elementwise(f, &x)
}

/// `_array_diag2contr_diagmatrix(expr)`: diagonals with a vector as
/// contractions with a `DiagMatrix`.
pub fn diagonal_to_contraction(e: &Expr) -> Expr {
    let x = match e.cls() {
        C::ArrayDiagonal | C::ArrayContraction | C::PermuteDims | C::Reshape => e.arg(0),
        // (a tensor product under a function is not looked into)
        C::ArrayElementwiseApplyFunc if e.arg(1).is_cls(C::ArrayTensorProduct) => {
            attribute_error(e, "diagonal_indices")
        }
        C::ArrayElementwiseApplyFunc
        | C::ElementwiseApplyFunction
        | C::Derivative
        | C::ArrayDerivative => return e.clone(),
        _ => attribute_error(e, "expr"),
    };
    if !x.is_cls(C::ArrayTensorProduct) {
        return e.clone();
    }
    if !e.is_cls(C::ArrayDiagonal) {
        attribute_error(e, "diagonal_indices");
    }
    let mut args = x.args().to_vec();
    let mut replaced = vec![false; args.len()];
    let m = mapping(&args.iter().map(get_subrank).collect::<Vec<_>>());
    let mut diagonals: Vec<Option<Vec<i64>>> = groups(e).into_iter().map(Some).collect();
    // the pairs of (arg, axis of it) to contract
    let mut pairs: Vec<[(usize, usize); 2]> = Vec::new();
    let links: Vec<Vec<(usize, usize)>> = diagonals
        .iter()
        .flatten()
        .map(|g| g.iter().map(|j| mapped(&m, *j)).collect())
        .collect();
    for (i, link) in links.iter().enumerate() {
        let [(a, ai), (b, bi)] = *link.as_slice() else {
            continue;
        };
        let (arg1, arg2) = (args[a].clone(), args[b].clone());
        if get_rank(&arg1) != 2 || get_rank(&arg2) != 2 {
            if replaced[a] || replaced[b] {
                diagonals[i] = None;
            }
            continue;
        }
        let mut join = |v: &Expr, own: (usize, usize), other: (usize, usize)| -> bool {
            let shape = dims(v);
            let length = at(&shape, 1 - own.1 as i64);
            if !is_one(&length) {
                return false;
            }
            args.push(if is_one(&shape[own.1]) {
                v.clone()
            } else {
                mat::others::diag_matrix(v)
            });
            pairs.push([other, (args.len() - 1, own.1)]);
            diagonals[i] = None;
            args[own.0] = one_array(vec![length]);
            replaced[own.0] = true;
            true
        };
        if !join(&arg1, (a, ai), (b, bi)) {
            join(&arg2, (b, bi), (a, ai));
        }
    }
    let start = cumulative(&args.iter().map(get_rank).collect::<Vec<_>>());
    let contracted: Groups = pairs
        .iter()
        .map(|p| p.iter().map(|(a, b)| start[*a] + *b as i64).collect())
        .collect();
    let diagonals: Groups = diagonals.into_iter().flatten().collect();
    diagonal(&contraction(&tensor_product(args), &contracted), &diagonals)
}

// ---------------------------------------------------------------------------
// _remove_trivial_dims

fn drop_removed_axes(n: usize, removed: &[i64]) -> Vec<i64> {
    // list(accumulate([1 if i in removed else 0 for i in range(n)]))
    (0..n as i64)
        .map(|i| (0..=i).filter(|j| removed.contains(j)).count() as i64)
        .collect()
}

/// `_remove_trivial_dims(expr)`: the expression without its axes of length
/// one, and which these are.
pub fn remove_trivial_dims(e: &Expr) -> (Expr, Vec<i64>) {
    match e.cls() {
        C::ArrayTensorProduct => trivial_product(e),
        C::ArrayAdd => {
            let (args, removed): (Vec<Expr>, Vec<Vec<i64>>) =
                e.args().iter().map(remove_trivial_dims).unzip();
            let shape = get_shape(&args[0]);
            if args.iter().any(|a| get_shape(a) != shape) {
                return (e.clone(), vec![]);
            }
            (add(args), removed.into_iter().next().expect("an addend"))
        }
        C::PermuteDims => {
            let (x, removed) = remove_trivial_dims(e.arg(0));
            let p: Vec<i64> = permutation(e).iter().map(|i| *i as i64).collect();
            let inverse: Vec<i64> = af_invert(&p).into_iter().map(|i| i as i64).collect();
            let shift = drop_removed_axes(p.len(), &removed);
            let mut premoved: Vec<i64> = removed.iter().map(|i| at(&inverse, *i)).collect();
            let p2: Vec<usize> = p
                .iter()
                .filter(|e| !removed.contains(e))
                .map(|e| (e - at(&shift, *e)) as usize)
                .collect();
            // TODO: check if subremoved should be permuted as well...
            let mut new = permute_dims(&x, &p2);
            premoved.sort_unstable();
            if new != *e {
                let (x, removed2) = remove_trivial_dims(&array2matrix(&new));
                new = x;
                premoved = combine_removed(&premoved, &removed2);
            }
            (new, premoved)
        }
        C::ArrayContraction => trivial_contraction(e),
        C::ArrayDiagonal => trivial_diagonal(e),
        C::ElementwiseApplyFunction => {
            let (x, mut removed) = remove_trivial_dims(e.arg(1));
            if is_unit(&known(shape(&x))) {
                removed.extend([0, 1]);
                return (lambda::call(e.arg(0), &[x]), removed);
            }
            (mat::others::elementwise(e.arg(0), &x), vec![])
        }
        C::ArrayElementwiseApplyFunc => {
            let (x, removed) = remove_trivial_dims(e.arg(1));
            (elementwise(e.arg(0), &x), removed)
        }
        _ => (e.clone(), vec![]),
    }
}

/// Recognize expressions like `[x, y]` with shape `(k, 1, k, 1)` as `x*y.T`:
/// contractions over trivial dimensions.
fn trivial_product(e: &Expr) -> (Expr, Vec<i64>) {
    let mut removed: Vec<i64> = Vec::new();
    let mut new: Vec<Expr> = Vec::new();
    let start = cumulative(&e.args().iter().map(get_rank).collect::<Vec<_>>());
    // the length of the last vector, and where its axes begin
    let mut pending: Option<(Expr, i64)> = None;
    for (i, a) in e.args().iter().enumerate() {
        let current = start[i]..start[i + 1];
        if a.is_cls(C::OneArray) {
            removed.extend(current);
            continue;
        }
        if !mat::is_matrix(a) {
            let (a, more) = remove_trivial_dims(a);
            removed.extend(more);
            new.push(a);
            continue;
        }
        let sh = dims(a);
        if is_unit(&sh) {
            if mat::is_identity(a) == Some(true) {
                // Ignore identity matrices of shape (1, 1) - they are
                // equivalent to scalar 1.
                removed.extend(current);
                continue;
            }
            let (a, _) = remove_trivial_dims(a);
            // Matrix is equivalent to scalar:
            match new.last_mut() {
                Some(last) if has_one(&dims(last)) => {
                    let sh = dims(last);
                    *last = if sh.len() == 1 {
                        raise(ErrorKind::IndexError, "tuple index out of range")
                    } else if is_one(&sh[1]) {
                        ops::mul(last, &a)
                    } else {
                        ops::mul(&a, last)
                    };
                    removed.extend(current);
                }
                _ => new.push(a),
            }
        } else if has_one(&sh) {
            let k = sh.iter().find(|i| !is_one(i)).expect("no unit").clone();
            match &pending {
                Some((p, first)) if *p == k => {
                    let mut prev = new.last().expect("the vector").clone();
                    let psh = known(shape(&prev));
                    let mut d1 = *first;
                    if is_one(&at(&psh, 0)) {
                        prev = transpose(&prev);
                    } else {
                        d1 += 1;
                    }
                    let mut d2 = start[i];
                    let mut a = a.clone();
                    if is_one(&sh[1]) {
                        d2 += 1;
                        a = transpose(&a);
                    }
                    *new.last_mut().expect("the vector") = ops::mul(&prev, &a);
                    pending = None;
                    removed.extend([d1, d2]);
                }
                _ => {
                    new.push(a.clone());
                    pending = Some((k, start[i]));
                }
            }
        } else {
            new.push(a.clone());
            pending = None;
        }
    }
    let mut x = product(new);
    removed.sort_unstable();
    for step in [trivial_matrices, kronecker_broadcast] {
        if x.is_cls(C::ArrayTensorProduct) {
            let (y, more) = step(&x);
            x = y;
            removed = combine_removed(&removed, &more);
        }
    }
    (x, removed)
}

/// `_find_trivial_matrices_rewrite(expr)`: matrices of shape `(1, 1)` go
/// into a product they fit in: `a` and `b*b.T` are `b*a*b.T`.
fn trivial_matrices(e: &Expr) -> (Expr, Vec<i64>) {
    let mut trivial = Vec::new();
    let mut place: Option<(usize, Expr, Expr)> = None;
    let mut removed = Vec::new();
    let mut counter = 0;
    let mut args: Vec<Option<Expr>> = e.args().iter().cloned().map(Some).collect();
    for (i, a) in e.args().iter().enumerate() {
        if mat::is_matrix(a) {
            if is_unit(&dims(a)) {
                trivial.push(a.clone());
                args[i] = None;
                removed.extend([counter, counter + 1]);
            } else if place.is_none() && a.is_cls(C::MatMul) {
                let v = a.args();
                let at = v
                    .iter()
                    .position(|e| mat::is_matrix(e) && is_one(&mat::cols(e)));
                if let Some(j) = at {
                    let part = |v: &[Expr]| mat::matmul::mat_mul(v.to_vec());
                    place = Some((i, part(&v[..=j]), part(&v[j + 1..])));
                }
            }
        }
        counter += get_rank(a);
    }
    let Some((i, first, second)) = place else {
        return (e.clone(), vec![]);
    };
    let middle = mat::matmul::mat_mul(trivial);
    let all = ops::mul(&ops::mul(&first, &middle), &second);
    args[i] = Some(all.doit(&Default::default()));
    (
        tensor_product(args.into_iter().flatten().collect()),
        removed,
    )
}

/// `_find_trivial_kronecker_products_broadcast(expr)`.
fn kronecker_broadcast(e: &Expr) -> (Expr, Vec<i64>) {
    let mut new: Vec<Expr> = Vec::new();
    let mut removed: Vec<i64> = Vec::new();
    let mut count = 0;
    for a in e.args() {
        count += get_rank(a);
        let shape = dims(a);
        let current = count - shape.len() as i64..count;
        let last = new.last().map(|l| (l.clone(), dims(l)));
        match last {
            Some((l, sh))
                if is_unit(&shape) && !has_one(&sh) && mat::is_matrix(&l) && mat::is_matrix(a) =>
            {
                // KroneckerProduct object allows the trick of broadcasting:
                *new.last_mut().expect("one") =
                    mat::kronecker::kronecker_product_new(vec![l, a.clone()]);
                removed.extend(current);
            }
            Some((l, sh)) if !has_one(&shape) && is_unit(&sh) => {
                // Broadcast:
                *new.last_mut().expect("one") =
                    mat::kronecker::kronecker_product_new(vec![l, a.clone()]);
                if current.is_empty() {
                    raise(ErrorKind::ValueError, "min() iterable argument is empty");
                }
                let before: Vec<i64> = (0..current.start)
                    .filter(|i| !removed.contains(i))
                    .collect();
                removed.extend(&before[before.len().saturating_sub(2)..]);
            }
            _ => new.push(a.clone()),
        }
    }
    (tensor_product(new), removed)
}

fn trivial_contraction(e: &Expr) -> (Expr, Vec<i64>) {
    let (new, removed0) = contraction_to_diagonal_multiple_identity(e);
    if new != *e {
        let (new, removed1) = remove_trivial_dims(&array2matrix(&new));
        return (new, combine_removed(&removed0, &removed1));
    }
    let (e, removed1) = remove_identity_matrices(e);
    if !e.is_cls(C::ArrayContraction) {
        let (x, removed2) = remove_trivial_dims(&e);
        return (x, combine_removed(&removed1, &removed2));
    }
    let (new, removed2) = remove_trivial_dims(e.arg(0));
    let shifts = drop_removed_axes(get_rank(e.arg(0)).max(0) as usize, &removed2);
    let contracted = groups(&e);
    let new_groups: Groups = contracted
        .iter()
        .map(|g| {
            g.iter()
                .filter(|j| !removed2.contains(j))
                .map(|j| j - at(&shifts, *j))
                .collect()
        })
        // Remove possible empty tuples "()":
        .filter(|g: &Vec<i64>| !g.is_empty())
        .collect();
    let taken = contracted.concat();
    let rest: Vec<i64> = removed2
        .into_iter()
        .filter(|i| !taken.contains(i))
        .collect();
    // Shift removed2:
    let rest = no_none(push_up(&contracted, &[rest]).remove(0));
    (
        contraction(&new, &new_groups),
        combine_removed(&removed1, &rest),
    )
}

fn trivial_diagonal(e: &Expr) -> (Expr, Vec<i64>) {
    let (new, mut removed) = remove_trivial_dims(e.arg(0));
    let rank = get_rank(e.arg(0));
    let mut shifts = vec![0];
    shifts.extend(drop_removed_axes(rank.max(0) as usize, &removed));
    let old = groups(e);
    let left: Groups = old
        .iter()
        .map(|g| g.iter().filter(|j| !removed.contains(j)).copied().collect())
        .collect();
    for (o, n) in old.iter().zip(&left) {
        if n.len() == 1 {
            removed.retain(|i| !o.contains(i));
        }
    }
    let mut removed = no_none(diagonal_up(&old, &removed, rank));
    removed.sort_unstable();
    removed.dedup();
    // If there are single axes to diagonalize remaining, it means that their
    // corresponding dimension has been removed, they no longer need
    // diagonalization:
    let new_groups: Groups = left
        .iter()
        .filter(|g| !g.is_empty())
        .map(|g| g.iter().map(|j| j - at(&shifts, *j)).collect())
        .collect();
    let new = if new_groups.is_empty() {
        new
    } else {
        diagonal_with(&new, &new_groups, true)
    };
    if new.is_cls(C::ArrayDiagonal) {
        let (new, removed2) = remove_diagonalized_identity_matrices(&new);
        return (new, combine_removed(&removed, &removed2));
    }
    (new, removed)
}

/// `_remove_diagonalized_identity_matrices(expr)`.
fn remove_diagonalized_identity_matrices(e: &Expr) -> (Expr, Vec<i64>) {
    let mut editor = Editor::new(e);
    let ids: Vec<usize> = editor.args.iter().map(|a| a.id).collect();
    let mut removed = Vec::new();
    for id in &ids {
        let a = editor.get(*id).clone();
        if !a.is_identity()
            || !a.indices.contains(&None)
            || !a.indices.iter().flatten().any(|i| *i < 0)
        {
            continue;
        }
        let diag = a.indices.iter().flatten().next().expect("one").to_owned();
        let mut others = ids
            .iter()
            .filter(|j| *j != id)
            .filter(|j| {
                let i = editor.position(**j);
                editor.args[i].indices.contains(&Some(diag))
            })
            .copied();
        let Some(other) = others.next() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        if others.next().is_some() {
            not_ported("the first of a set of _ArgE objects");
        }
        let o = editor.get(other).clone();
        if !o.is_matrix() || !has_one(&dims(o.element())) {
            continue;
        }
        let Some(none) = o.indices.iter().position(Option::is_none) else {
            continue;
        };
        editor.get(*id).element = None;
        editor.get(other).element = Some(mat::others::diag_matrix(o.element()));
        removed.push(editor.absolute_range(other).start + none as i64);
    }
    editor.drop_removed();
    let removed = diagonal_up(&groups(e), &removed, get_rank(e.arg(0)));
    (editor.to_array_contraction(), no_none(removed))
}

/// `_combine_removed(dim, removed1, removed2)`: the axes removed by one step
/// and those removed from what was left.
pub fn combine_removed(removed1: &[i64], removed2: &[i64]) -> Vec<i64> {
    let sorted = |v: &[i64]| {
        let mut v = v.to_vec();
        v.sort_unstable();
        v
    };
    let (a, b) = (sorted(removed1), sorted(removed2));
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::new();
    while j < b.len() {
        if i < a.len() && a[i] <= i as i64 + b[j] {
            out.push(a[i]);
            i += 1;
        } else {
            out.push(i as i64 + b[j]);
            j += 1;
        }
    }
    out.extend(&a[i..]);
    out
}

// ---------------------------------------------------------------------------
// steps on contractions

/// `identify_hadamard_products(expr)`.
pub fn identify_hadamard_products(e: &Expr) -> Expr {
    let mut editor = Editor::new(e);
    let mut by_axes: Vec<(Vec<i64>, Vec<usize>)> = Vec::new();
    let mut count: BTreeMap<Index, usize> = BTreeMap::new();
    for a in &editor.args {
        for i in &a.indices {
            *count.entry(*i).or_default() += 1;
        }
        if a.indices.contains(&None) {
            continue;
        }
        // frozenset(indices)
        let mut k: Vec<i64> = a.indices.iter().flatten().copied().collect();
        k.sort_unstable();
        k.dedup();
        match by_axes.iter_mut().find(|(j, _)| *j == k) {
            Some((_, v)) => v.push(a.id),
            None => by_axes.push((k, vec![a.id])),
        }
    }
    let in_order = |indices: &[Index]| {
        let v: Vec<i64> = indices
            .iter()
            .map(|i| {
                let i = i.expect("no free axis");
                if i >= 0 { i } else { -1 - i }
            })
            .collect();
        v.windows(2).all(|w| w[0] <= w[1])
    };
    for (k, v) in &by_axes {
        let mut make_trace = false;
        let mut first = s::one();
        if k.len() == 1
            && k[0] >= 0
            && by_axes.iter().filter(|(j, _)| j.contains(&k[0])).count() == 1
        {
            // This is a trace: the arguments are fully contracted with only
            // one index, and the index isn't used anywhere else:
            make_trace = true;
        } else if k.len() != 2 {
            // Hadamard product only defined for matrices:
            continue;
        }
        if v.len() == 1 {
            // Hadamard product with a single argument makes no sense:
            continue;
        }
        let v: Vec<_> = v.iter().map(|id| editor.get(*id).clone()).collect();
        let mut factors = &v[..];
        // Check if expression is a trace:
        if k.iter().all(|j| *j >= 0 && count[&Some(*j)] == v.len()) {
            make_trace = true;
            first = v[0].element().clone();
            if !in_order(&v[0].indices) {
                first = t(&first);
            }
            factors = &v[1..];
        }
        // This is a Hadamard product:
        let hp = factors
            .iter()
            .map(|a| {
                if in_order(&a.indices) {
                    a.element().clone()
                } else {
                    mat::transpose_node(a.element())
                }
            })
            .collect();
        let mut hp = mat::hadamard::hadamard_product(hp);
        let mut indices = v[0].indices.clone();
        if !in_order(&factors[0].indices) {
            indices.reverse();
        }
        if make_trace {
            hp = trace(&ops::mul(&first, &t(&hp)));
            indices = vec![];
        }
        let hp = editor.arg(hp, indices);
        editor.insert_after(v[0].id, hp);
        for a in v {
            editor.remove(a.id);
        }
    }
    editor.to_array_contraction()
}

/// `e.T`.
fn t(e: &Expr) -> Expr {
    if !mat::is_matrix(e) {
        attribute_error(e, "T");
    }
    mat::transpose_method(e)
}

/// `identify_removable_identity_matrices(expr)`.
pub fn identify_removable_identity_matrices(e: &Expr) -> Expr {
    let mut editor = Editor::new(e);
    'again: loop {
        for i in 0..editor.args.len() {
            let a = editor.args[i].clone();
            if a.is_identity() {
                match (a.indices[0], a.indices[1]) {
                    // Free identity matrix, will be cleared by
                    // _remove_trivial_dims:
                    (None, None) => {}
                    (None, Some(ind)) | (Some(ind), None) => {
                        if editor.count_with(Some(ind)) == 1 {
                            // Identity matrix contracted only on one index
                            // with itself: SymPy puts a OneArray where an
                            // _ArgE should be
                            raise(
                                ErrorKind::AttributeError,
                                "'OneArray' object has no attribute 'element'",
                            );
                        }
                    }
                    (Some(j), Some(k)) => {
                        // (alone, it is a trace: it will be recognized
                        // somewhere else)
                        if j == k && editor.count_with(Some(j)) > 1 {
                            editor.remove(a.id);
                            continue 'again;
                        }
                    }
                }
                continue;
            }
            if mat::asks::diagonal(a.element()) != Some(true) || a.indices.contains(&None) {
                continue;
            }
            let [j, k] = a.indices[..] else {
                not_ported("a diagonal array that is no matrix");
            };
            if j == k && editor.count_with(j) == 3 {
                // A_ai B_bi D_ii ==> A_ai D_ij B_bj
                let new = editor.new_index();
                let others: Vec<usize> = editor
                    .args
                    .iter()
                    .map(|b| b.id)
                    .filter(|b| *b != a.id)
                    .collect();
                for i in &mut editor.get(others[1]).indices {
                    if *i == j {
                        *i = Some(new);
                    }
                }
                editor.args[i].indices = vec![j, Some(new)];
                continue 'again;
            }
        }
        break;
    }
    editor.to_array_contraction()
}

/// `remove_identity_matrices(expr)`.
pub fn remove_identity_matrices(e: &Expr) -> (Expr, Vec<i64>) {
    let mut editor = Editor::new(e);
    let mut removed: Vec<i64> = Vec::new();
    let mut moved: Vec<(i64, i64)> = Vec::new();
    let free_map: Vec<(usize, i64)> = editor
        .args
        .iter()
        .map(|a| (a.id, editor.absolute_free_range(a.id).start))
        .collect();
    let free_start = |id: usize| free_map.iter().find(|x| x.0 == id).expect("there").1;
    let mut pairs: Vec<(i64, i64, Vec<Index>)> = Vec::new();
    // (the last one is asked about all the pairs)
    let mut last_non_identity = 0;
    for ind in 0..editor.contractions {
        let args: Vec<_> = editor
            .args
            .iter()
            .filter(|a| a.indices.contains(&Some(ind)))
            .cloned()
            .collect();
        let (identities, others): (Vec<_>, Vec<_>) =
            args.into_iter().partition(|a| a.is_identity());
        // If the contraction involves a non-identity matrix and multiple
        // identity matrices:
        if others.len() != 1 || identities.is_empty() {
            continue;
        }
        let other = &others[0];
        last_non_identity = other.id;
        // Check that all identity matrices have at least one free index
        // (otherwise they would be contractions to some other elements)
        if identities.iter().any(|a| !a.indices.contains(&None)) {
            continue;
        }
        // Mark the identity matrices for removal:
        for a in &identities {
            editor.get(a.id).element = None;
            let start = free_start(a.id);
            removed.extend(start..start + a.free() as i64);
        }
        let last = removed.pop().expect("a free axis");
        pairs.push((last, ind, other.indices.clone()));
        // Remove the indices from the non-identity matrix, as the
        // contraction no longer exists:
        for i in &mut editor.get(other.id).indices {
            *i = i.filter(|i| *i != ind);
        }
    }
    removed.sort_unstable();

    let rank = get_rank(e);
    let shifts = drop_removed_axes(rank.max(0) as usize, &removed);
    for (last, ind, indices) in &pairs {
        let mut at = indices
            .iter()
            .enumerate()
            .filter(|(_, i)| **i == Some(*ind));
        let (Some((i, _)), None) = (at.next(), at.next()) else {
            raise(ErrorKind::AssertionError, "");
        };
        let j = free_start(last_non_identity) + i as i64;
        match moved.iter_mut().find(|(k, _)| *k == j) {
            Some(x) => x.1 = *last,
            None => moved.push((j, *last)),
        }
    }

    editor.drop_removed();
    let new = editor.to_array_contraction();
    let mut p = Vec::new();
    let mut counter = 0;
    let mut counter2 = 0;
    for j in 0..rank {
        if removed.contains(&j) {
            continue;
        }
        if let Some((_, target)) = moved.iter().find(|(k, _)| *k == counter2) {
            p.push(target - at(&shifts, *target));
        } else {
            while moved.iter().any(|(_, t)| *t == counter) {
                counter += 1;
            }
            p.push(counter);
            counter += 1;
        }
        counter2 += 1;
    }
    (permute_dims(&new, &af_invert(&p)), removed)
}

/// `_array_contraction_to_diagonal_multiple_identity(expr)`.
pub fn contraction_to_diagonal_multiple_identity(e: &Expr) -> (Expr, Vec<i64>) {
    let mut editor = Editor::new(e);
    editor.track_start();
    let mut removed: Vec<i64> = Vec::new();
    let mut diagonals = 0;
    for i in 0..editor.contractions {
        let (identities, args): (Vec<_>, Vec<_>) = editor
            .args
            .iter()
            .filter(|a| a.indices.contains(&Some(i)))
            .cloned()
            .partition(|a| a.is_identity());
        if identities.is_empty() || args.len() + identities.len() < 3 {
            continue;
        }
        let new = -1 - diagonals;
        diagonals += 1;
        let first = &identities[0];
        if !first.indices.contains(&None) {
            continue;
        }
        let free = editor.absolute_free_range(first.id).start;
        let track = editor.track.as_mut().expect("started");
        track.last_mut().expect("the diagonals").push(free);
        editor.get(first.id).element = None;
        for a in &identities[1..] {
            editor.get(a.id).element = None;
            removed.extend(editor.absolute_free_range(a.id));
        }
        for a in &args {
            for j in &mut editor.get(a.id).indices {
                if *j == Some(i) {
                    *j = Some(new);
                }
            }
        }
    }
    let mut track = editor.track.take().expect("started");
    let mut kept = editor.args.iter().map(|a| a.element.is_some());
    track.retain(|_| kept.next().unwrap_or(true));
    // Renumber permutation array form in order to deal with deleted
    // positions:
    let mut all = track.concat();
    all.sort_unstable();
    all.dedup();
    for i in track.iter_mut().flatten() {
        *i = all.binary_search(i).expect("there") as i64;
    }
    editor.track = Some(track);
    editor.drop_removed();
    (editor.to_array_contraction(), removed)
}
