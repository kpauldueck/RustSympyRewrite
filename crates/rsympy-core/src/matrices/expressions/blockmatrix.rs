//! `blockmatrix.py`.

use super::*;
use crate::basic::Pattern;
use crate::error::catch_kind;
use std::ops::Range;

/// `e.blocks`.
pub fn blocks(e: &Expr) -> Mat {
    if e.is_cls(C::BlockMatrix) {
        return e
            .arg(0)
            .as_mat()
            .unwrap_or_else(|| not_ported("a BlockMatrix of this"))
            .clone();
    }
    let m = e.args();
    Mat::from_fn(MatClass::ImmutableDense, m.len(), m.len(), |i, j| {
        if i == j {
            m[i].clone()
        } else {
            special::zero_matrix(&rows(&m[i]), &cols(&m[j]))
        }
    })
}

/// `BlockMatrix(rows)` for rows of matrices.
pub fn from_rows(v: Vec<Vec<Expr>>) -> Expr {
    let invalid = || -> ! {
        raise(
            ErrorKind::ValueError,
            "expecting a sequence of 1 or more rows containing Matrices.",
        )
    };
    if v.is_empty() {
        invalid();
    }
    let distinct = |v: Vec<Expr>| v.iter().any(|x| *x != v[0]);
    let mut ok = v.iter().all(|r| r.len() == v[0].len());
    let mut blocky = ok;
    if ok {
        let columns = v[0].len();
        ok = v
            .iter()
            .all(|r| !r.is_empty() && !distinct(r.iter().map(rows).collect()));
        blocky = ok;
        if ok {
            ok = (0..columns).all(|c| !distinct(v.iter().map(|r| cols(&r[c])).collect()));
        }
    }
    if !ok {
        let width = |r: &Vec<Expr>| total(r.iter().map(cols).collect());
        let same = !distinct(v.iter().map(width).collect());
        raise(
            ErrorKind::ValueError,
            if blocky && same {
                "Although this matrix is comprised of blocks, the blocks do not fill the matrix \
                 in a size-symmetric fashion."
            } else {
                "When there are not the same number of rows in each row's matrices or there are \
                 not the same number of total columns in each row, the matrix is not a block \
                 matrix."
            },
        );
    }
    let (r, c) = (v.len(), v[0].len());
    let flat = v.into_iter().flatten().collect();
    raw(
        C::BlockMatrix,
        vec![Mat::new(MatClass::ImmutableDense, r, c, flat).to_expr()],
    )
}

/// `BlockMatrix(m)` for an explicit matrix of matrices.
pub fn block_matrix(m: &Mat) -> Expr {
    if m.is_empty() {
        raise(
            ErrorKind::ValueError,
            "expecting a sequence of 1 or more rows containing Matrices.",
        );
    }
    let flat = m.flat();
    let count = flat.iter().filter(|e| e.is_Matrix()).count();
    if count == 0 {
        // rows = args[0] has scalars: they have no .rows
        raise(ErrorKind::AttributeError, "object has no attribute 'rows'");
    }
    if count != flat.len() {
        raise(
            ErrorKind::ValueError,
            "expecting a sequence of 1 or more rows containing Matrices.",
        );
    }
    // (args[0] is a matrix itself: its sizes are not looked at)
    raw(
        C::BlockMatrix,
        vec![m.convert(MatClass::ImmutableDense).to_expr()],
    )
}

/// `BlockMatrix(arg)`.
pub fn block_matrix_of(arg: &Expr) -> Expr {
    match arg.as_mat() {
        Some(m) => block_matrix(m),
        None => not_ported("BlockMatrix of this"),
    }
}

/// `e.rowblocksizes`.
pub(crate) fn row_sizes(e: &Expr) -> Vec<Expr> {
    let b = blocks(e);
    (0..b.rows())
        .map(|i| rows(&b.get(i, if e.is_cls(C::BlockMatrix) { 0 } else { i })))
        .collect()
}

/// `e.colblocksizes`.
pub(crate) fn col_sizes(e: &Expr) -> Vec<Expr> {
    let b = blocks(e);
    (0..b.cols())
        .map(|i| cols(&b.get(if e.is_cls(C::BlockMatrix) { 0 } else { i }, i)))
        .collect()
}

pub(super) fn shape(e: &Expr) -> (Expr, Expr) {
    (total(row_sizes(e)), total(col_sizes(e)))
}

/// `e.blockshape`.
pub fn block_shape(e: &Expr) -> (usize, usize) {
    blocks(e).shape()
}

pub(super) fn is_identity(e: &Expr) -> bool {
    let b = blocks(e);
    b.rows() == b.cols()
        && (0..b.rows()).all(|i| {
            (0..b.cols()).all(|j| {
                let x = b.get(i, j);
                if i == j {
                    super::is_identity(&x) == Some(true)
                } else if is_explicit(&x) {
                    // (its is_ZeroMatrix is the False of MatrixExpr)
                    false
                } else {
                    is_zero_matrix(&x)
                }
            })
        })
}

pub fn structurally_equal(a: &Expr, b: &Expr) -> bool {
    is_block(b)
        && super::shape(a) == super::shape(b)
        && block_shape(a) == block_shape(b)
        && row_sizes(a) == row_sizes(b)
        && col_sizes(a) == col_sizes(b)
}

pub(crate) fn blockmul(a: &Expr, b: &Expr) -> Expr {
    if is_block(b) && col_sizes(a) == row_sizes(b) {
        if a.is_cls(C::BlockDiagMatrix) && b.is_cls(C::BlockDiagMatrix) {
            let v = a.args().iter().zip(b.args()).map(|(x, y)| ops::mul(x, y));
            return raw(C::BlockDiagMatrix, v.collect());
        }
        return block_matrix(&blocks(a).matmul(&blocks(b)));
    }
    ops::mul(a, b)
}

pub(crate) fn blockadd(a: &Expr, b: &Expr) -> Expr {
    if structurally_equal(a, b) {
        if a.is_cls(C::BlockDiagMatrix) && b.is_cls(C::BlockDiagMatrix) {
            let v = a.args().iter().zip(b.args()).map(|(x, y)| ops::add(x, y));
            return raw(C::BlockDiagMatrix, v.collect());
        }
        return block_matrix(&blocks(a).add(&blocks(b)));
    }
    ops::add(a, b)
}

/// The four blocks of a 2x2 one.
fn four(e: &Expr) -> Option<[Expr; 4]> {
    let b = blocks(e);
    (b.shape() == (2, 2)).then(|| [b.get(0, 0), b.get(0, 1), b.get(1, 0), b.get(1, 1)])
}

fn mul3(a: &Expr, b: &Expr, c: &Expr) -> Expr {
    ops::mul(&ops::mul(a, b), c)
}

/// `d - c*a.I*b`.
fn complement(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Expr {
    ops::sub(d, &mul3(c, &inverse(a), b))
}

pub(super) fn eval_determinant(e: &Expr) -> Expr {
    let b = blocks(e);
    if b.shape() == (1, 1) {
        return det(&b.get(0, 0));
    }
    if let Some([a, b, c, d]) = four(e) {
        if asks::invertible(&a) == Some(true) {
            return ops::mul(&det(&a), &det(&complement(&a, &b, &c, &d)));
        } else if asks::invertible(&d) == Some(true) {
            return ops::mul(&det(&d), &det(&complement(&d, &c, &b, &a)));
        }
    }
    determinant(e)
}

/// `Q.invertible` of a square block matrix; `invertible` asks it of another.
pub(crate) fn ask_invertible(e: &Expr, invertible: &dyn Fn(&Expr) -> Option<bool>) -> Option<bool> {
    let b = blocks(e);
    if b.shape() == (1, 1) {
        return invertible(&b.get(0, 0));
    }
    let [a, b, c, d] = four(&reblock_2x2(e))?;
    // (the block to invert, and the complement of the others around it)
    for [p, q, r, t] in [
        [&a, &b, &c, &d],
        [&b, &a, &d, &c],
        [&c, &d, &a, &b],
        [&d, &c, &b, &a],
    ] {
        if invertible(p) == Some(true) {
            let v = invertible(&complement(p, q, r, t));
            if v.is_some() {
                return v;
            }
        }
    }
    None
}

pub(super) fn entry(e: &Expr, i: &Expr, j: &Expr) -> Expr {
    // the block an index is in, and the index within it
    let find = |i: &Expr, sizes: Vec<Expr>| -> Option<(usize, Expr)> {
        let mut i = i.clone();
        let last = sizes.len() - 1;
        for (k, n) in sizes.iter().enumerate() {
            let cmp = ops::lt(&i, n);
            if is_true(&cmp) {
                return Some((k, i));
            } else if is_false(&cmp) {
                i = ops::sub(&i, n);
            } else if k < last {
                return None;
            }
        }
        Some((last, i))
    };
    let (Some((r, i2)), Some((c, j2))) = (find(i, row_sizes(e)), find(j, col_sizes(e))) else {
        return matrix_element(e, i, j);
    };
    getitem(&blocks(e).get(r, c), &i2, &j2)
}

/// `e.schur(mat, generalized)`, with `mat` the number of the block; a
/// generalized one takes the Moore-Penrose inverse.
pub fn schur(e: &Expr, mat: usize, generalized: bool) -> Expr {
    let Some([a, b, c, d]) = four(e) else {
        raise(
            ErrorKind::ShapeError,
            "Schur Complement can only be calculated for 2x2 block matrices",
        );
    };
    if generalized {
        let (m, right, left, whole) = match mat {
            0 => (a, b, c, d),
            1 => (b, a, d, c),
            2 => (c, d, a, b),
            _ => (d, c, b, a),
        };
        let t = transpose_method(&m);
        let inv = ops::mul(&inverse(&ops::mul(&t, &m)), &t);
        return ops::sub(&whole, &mul3(&left, &inv, &right));
    }
    match mat {
        0 => complement(&a, &b, &c, &d),
        1 => complement(&b, &a, &d, &c),
        2 => complement(&c, &d, &a, &b),
        _ => complement(&d, &c, &b, &a),
    }
}

fn bc_unpack(e: &Expr) -> Expr {
    if is_block(e) && block_shape(e) == (1, 1) {
        blocks(e).get(0, 0)
    } else {
        e.clone()
    }
}

pub fn bc_matadd(e: &Expr) -> Expr {
    let (b, rest): (Vec<Expr>, Vec<Expr>) = e.args().iter().cloned().partition(is_block);
    let Some(sum) = b.into_iter().reduce(|a, b| blockadd(&a, &b)) else {
        return e.clone();
    };
    if rest.is_empty() {
        sum
    } else {
        ops::add(&mat_add(rest), &sum)
    }
}

pub fn bc_block_plus_ident(e: &Expr) -> Expr {
    let id = |a: &Expr| super::is_identity(a) == Some(true);
    let idents = e.args().iter().filter(|a| id(a)).count();
    let b: Vec<Expr> = e.args().iter().filter(|a| is_block(a)).cloned().collect();
    if idents == 0
        || b.is_empty()
        || !b.iter().all(|x| structurally_equal(x, &b[0]))
        || row_sizes(&b[0]) != col_sizes(&b[0])
    {
        return e.clone();
    }
    let block_id = raw(
        C::BlockDiagMatrix,
        row_sizes(&b[0]).iter().map(special::identity).collect(),
    );
    let mut v = vec![ops::mul(&block_id, &number(idents))];
    v.extend(b);
    v.extend(e.args().iter().filter(|a| !id(a) && !is_block(a)).cloned());
    doit(&mat_add(v))
}

pub fn bc_dist(e: &Expr) -> Expr {
    let (factor, m) = as_coeff_mmul(e);
    if factor == s::one() {
        return e.clone();
    }
    let m = unpack(&m);
    let by = |x: &Expr| ops::mul(&factor, x);
    match m.cls() {
        C::BlockDiagMatrix => raw(C::BlockDiagMatrix, m.args().iter().map(by).collect()),
        C::BlockMatrix => from_rows(
            blocks(&m)
                .tolist()
                .iter()
                .map(|r| r.iter().map(by).collect())
                .collect(),
        ),
        _ => e.clone(),
    }
}

fn single(e: &Expr) -> Expr {
    from_rows(vec![vec![e.clone()]])
}

pub fn bc_matmul(e: &Expr) -> Expr {
    let (factor, mut m) = if is_matpow(e) {
        let n = e.arg(1);
        if !n.is_Integer() || n.is_positive() != Some(true) {
            return e.clone();
        }
        let n = n
            .p()
            .as_usize()
            .filter(|n| *n < 1000)
            .unwrap_or_else(|| not_ported("a large power of a BlockMatrix"));
        (s::one(), vec![e.arg(0).clone(); n])
    } else {
        as_coeff_matrices(e)
    };
    let mut i = 0;
    while i + 1 < m.len() {
        let (a, b) = (is_block(&m[i]), is_block(&m[i + 1]));
        if !a && !b {
            i += 1;
            continue;
        }
        let right = m.remove(i + 1);
        let right = if b { right } else { single(&right) };
        let left = if a { m[i].clone() } else { single(&m[i]) };
        m[i] = blockmul(&left, &right);
    }
    m.insert(0, factor);
    doit(&mat_mul(m))
}

/// `_choose_2x2_inversion_formula`: the number of a block.
fn choose_formula(v: &[Expr; 4]) -> Option<usize> {
    let mut answers = Vec::new();
    for x in v {
        let a = asks::invertible(x);
        if a == Some(true) {
            return Some(answers.len());
        }
        answers.push(a);
    }
    answers.iter().position(|a| *a != Some(false))
}

/// `reblock_2x2(e)`.
pub fn reblock_2x2(e: &Expr) -> Expr {
    if !is_block(e) {
        return e.clone();
    }
    let b = blocks(e);
    let (r, c) = b.shape();
    if r <= 2 || c <= 2 {
        return e.clone();
    }
    let part = |rows: Range<usize>, cols: Range<usize>| block_matrix(&b.block(rows, cols));
    let two = |v: [Expr; 4]| {
        let [a, b, c, d] = v;
        from_rows(vec![vec![a, b], vec![c, d]])
    };
    for i in 1..r {
        for j in 1..c {
            let v = [
                bc_unpack(&part(0..i, 0..j)),
                bc_unpack(&part(0..i, j..c)),
                bc_unpack(&part(i..r, 0..j)),
                bc_unpack(&part(i..r, j..c)),
            ];
            if choose_formula(&v).is_some() {
                return two(v);
            }
        }
    }
    two([
        b.get(0, 0),
        part(0..1, 1..c),
        part(1..r, 0..1),
        part(1..r, 1..c),
    ])
}

fn blockinverse_2x2(e: &Expr) -> Expr {
    let arg = e.arg(0);
    let Some(v) = is_block(arg).then(|| four(arg)).flatten() else {
        return e.clone();
    };
    let Some(f) = choose_formula(&v) else {
        return e.clone();
    };
    let mi = inverse(&schur(arg, f, false));
    let [a, b, c, d] = v;
    let m = |v: &[&Expr]| v[1..].iter().fold(v[0].clone(), |acc, x| ops::mul(&acc, x));
    let neg = |x: &Expr| ops::neg(x);
    let rows = match f {
        0 => {
            let ai = inverse(&a);
            vec![
                vec![
                    ops::add(&ai, &m(&[&ai, &b, &mi, &c, &ai])),
                    m(&[&neg(&ai), &b, &mi]),
                ],
                vec![m(&[&neg(&mi), &c, &ai]), mi],
            ]
        }
        1 => {
            let bi = inverse(&b);
            vec![
                vec![m(&[&neg(&mi), &d, &bi]), mi.clone()],
                vec![
                    ops::add(&bi, &m(&[&bi, &a, &mi, &d, &bi])),
                    m(&[&neg(&bi), &a, &mi]),
                ],
            ]
        }
        2 => {
            let ci = inverse(&c);
            vec![
                vec![
                    m(&[&neg(&ci), &d, &mi]),
                    ops::add(&ci, &m(&[&ci, &d, &mi, &a, &ci])),
                ],
                vec![mi.clone(), m(&[&neg(&mi), &a, &ci])],
            ]
        }
        _ => {
            let di = inverse(&d);
            vec![
                vec![mi.clone(), m(&[&neg(&mi), &b, &di])],
                vec![
                    m(&[&neg(&di), &c, &mi]),
                    ops::add(&di, &m(&[&di, &c, &mi, &b, &di])),
                ],
            ]
        }
    };
    from_rows(rows)
}

pub fn bc_inverse(e: &Expr) -> Expr {
    let arg = e.arg(0);
    if arg.is_cls(C::BlockDiagMatrix) {
        // expr.inverse() is Inverse._eval_inverse
        return inverse(e);
    }
    if is_block(arg) && block_shape(arg) == (1, 1) {
        let one = single(&inverse(&blocks(arg).get(0, 0)));
        if one != *e {
            return one;
        }
    }
    blockinverse_2x2(&inverse_node(&reblock_2x2(arg)))
}

/// `deblock(B)`.
pub fn deblock(e: &Expr) -> Expr {
    if !is_block(e) {
        return e.clone();
    }
    let b = blocks(e);
    if !b.has(&[
        Pattern::Class(C::BlockMatrix),
        Pattern::Class(C::BlockDiagMatrix),
    ]) {
        return e.clone();
    }
    let inner = |i, j| {
        let x = b.get(i, j);
        blocks(&if is_block(&x) { x } else { single(&x) })
    };
    let join = || {
        let mut all: Option<Mat> = None;
        for i in 0..b.rows() {
            let mut row = inner(i, 0);
            for j in 1..b.cols() {
                row = row.row_join(&inner(i, j));
            }
            all = Some(match all {
                None => row,
                Some(m) => m.col_join(&row),
            });
        }
        block_matrix(&all.expect("a row"))
    };
    catch_kind(ErrorKind::ShapeError, join).unwrap_or_else(|| e.clone())
}

/// `bc_transpose(e)`.
pub fn bc_transpose(e: &Expr) -> Expr {
    eval_transpose(&block_collapse(e.arg(0))).expect("a matrix")
}

/// `block_collapse(e)`.
pub fn block_collapse(e: &Expr) -> Expr {
    fn or(e: &Expr, a: fn(&Expr) -> Expr, b: fn(&Expr) -> Expr) -> Expr {
        let n = a(e);
        if n == *e { b(e) } else { n }
    }
    fn rule(e: &Expr) -> Expr {
        let mut e = e.clone();
        loop {
            let has = [
                Pattern::Class(C::BlockMatrix),
                Pattern::Class(C::BlockDiagMatrix),
            ];
            if !is_matrix(&e) || !super::has(&e, &has) {
                return e;
            }
            let n = match e.cls() {
                C::MatAdd => or(&e, bc_matadd, bc_block_plus_ident),
                C::MatMul => or(&e, bc_matmul, bc_dist),
                C::MatPow => bc_matmul(&e),
                C::MatTranspose => bc_transpose(&e),
                C::MatInverse => bc_inverse(&e),
                C::BlockMatrix => or(&e, bc_unpack, deblock),
                _ => return e,
            };
            if n == e {
                return e;
            }
            e = n;
        }
    }
    fn bottom_up(e: &Expr) -> Expr {
        // expr_fns: op(*args)
        if e.is_Atom() {
            return rule(e);
        }
        rule(&e.func(e.args().iter().map(bottom_up).collect()))
    }
    let mut e = e.clone();
    loop {
        let n = bottom_up(&e);
        if n == e {
            break;
        }
        e = n;
    }
    doit(&e)
}

/// `LDUdecomposition`, `UDLdecomposition` and `LUdecomposition`.
pub fn decomposition(e: &Expr, name: &str) -> Vec<Expr> {
    let Some([a, b, c, d]) = four(e) else {
        raise(
            ErrorKind::ShapeError,
            "Block decomposition is supported only for 2x2 block matrices",
        );
    };
    let (br, bc) = super::shape(&b);
    let z = special::zero_matrix(&br, &bc);
    let zt = transpose_method(&z);
    let two = |a, b, c, d| from_rows(vec![vec![a, b], vec![c, d]]);
    let diag = |a, b| raw(C::BlockDiagMatrix, vec![a, b]);
    match name {
        "LDUdecomposition" => {
            let ai = inverse(&a);
            let (ip, iq) = (special::identity(&br), special::identity(&bc));
            vec![
                two(ip.clone(), z, ops::mul(&c, &ai), iq.clone()),
                diag(a, schur(e, 0, false)),
                two(ip, ops::mul(&ai, &b), zt, iq),
            ]
        }
        "UDLdecomposition" => {
            let di = inverse(&d);
            let (ip, iq) = (special::identity(&rows(&a)), special::identity(&bc));
            vec![
                two(ip.clone(), ops::mul(&b, &di), zt, iq.clone()),
                diag(schur(e, 3, false), d),
                two(ip, z, ops::mul(&di, &c), iq),
            ]
        }
        _ => {
            let a = ops::pow(&a, &s::half());
            let ai = inverse(&a);
            let q = ops::pow(&schur(e, 0, false), &s::half());
            vec![
                two(a.clone(), z, ops::mul(&c, &ai), q.clone()),
                two(a, ops::mul(&ai, &b), zt, q),
            ]
        }
    }
}
