//! `kronecker.py`.

use super::*;

/// `KroneckerProduct(*args)`.
pub fn kronecker_product_new(args: Vec<Expr>) -> Expr {
    let identity = |a: &Expr| {
        if !a.is_a(Tag::MatrixExpr) {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'is_Identity'", a.class_name()),
            );
        }
        is_identity(a) == Some(true)
    };
    if args.iter().all(identity) {
        let n = args
            .iter()
            .map(rows)
            .fold(s::one(), |a, b| ops::mul(&a, &b));
        let ret = special::identity(&n);
        return if args.iter().all(is_explicit) {
            as_explicit(&ret).to_expr()
        } else {
            ret
        };
    }
    if !args.iter().all(|a| a.is_Matrix()) {
        raise(ErrorKind::TypeError, "Mix of Matrix and Scalar symbols");
    }
    raw(C::KroneckerProduct, args)
}

/// `kronecker_product(*matrices)`.
pub fn kronecker_product(mut args: Vec<Expr>) -> Expr {
    match args.len() {
        0 => raise(ErrorKind::TypeError, "Empty Kronecker product is undefined"),
        1 => args.pop().expect("one arg"),
        _ => doit(&kronecker_product_new(args)),
    }
}

/// `matrix_kronecker_product(*matrices)`.
pub fn matrix_kronecker_product(m: &[Mat]) -> Mat {
    let (last, init) = m.split_last().expect("a matrix");
    let mut out = last.clone();
    for a in init.iter().rev() {
        let mut all: Option<Mat> = None;
        for i in 0..a.rows() {
            let mut row = out.scalar_mul(&a.get(i, 0));
            for j in 1..a.cols() {
                row = row.row_join(&out.scalar_mul(&a.get(i, j)));
            }
            all = Some(match all {
                None => row,
                Some(m) => m.col_join(&row),
            });
        }
        out = all.unwrap_or_else(|| not_ported("a Kronecker product of empty matrices"));
    }
    // max(matrices, key=_class_priority)
    let cls = m
        .iter()
        .map(|m| m.cls)
        .reduce(|a, b| if a == b { a } else { b.of(a) })
        .expect("a matrix");
    if out.cls == cls {
        out
    } else {
        out.convert(cls)
    }
}

pub fn explicit_kronecker_product(e: &Expr) -> Expr {
    if !e.args().iter().all(is_explicit) {
        return e.clone();
    }
    let m: Vec<Mat> = e.args().iter().filter_map(Expr::as_mat).cloned().collect();
    matrix_kronecker_product(&m).to_expr()
}

pub fn extract_commutative(e: &Expr) -> Expr {
    let mut c_part = Vec::new();
    let mut nc_part = Vec::new();
    for a in e.args() {
        if a.is_cls(C::MatMul) {
            let (nc, c): (Vec<Expr>, Vec<Expr>) = a
                .args()
                .iter()
                .cloned()
                .partition(|x| x.is_commutative() != Some(true));
            c_part.extend(c);
            nc_part.push(crate::construct::assoc_from_args(C::Mul, nc, None));
        } else {
            nc_part.push(a.clone());
        }
    }
    let c = crate::mul::mul(c_part);
    if c == s::one() {
        return e.clone();
    }
    ops::mul(&c, &kronecker_product_new(nc_part))
}

/// `canonicalize(e)`.
pub fn canonicalize(e: &Expr) -> Expr {
    let rules: [fn(&Expr) -> Expr; 4] = [
        unpack,
        explicit_kronecker_product,
        |e| flatten(e),
        extract_commutative,
    ];
    let mut e = e.clone();
    while e.is_cls(C::KroneckerProduct) {
        match rules.iter().map(|r| r(&e)).find(|r| *r != e) {
            Some(r) => e = r,
            None => break,
        }
    }
    e
}

/// `e._eval_expand_kroneckerproduct()`.
pub(crate) fn eval_expand(e: &Expr) -> Expr {
    // canon: top_down over the tree, until nothing changes
    fn distribute(e: &Expr) -> Expr {
        if e.is_cls(C::KroneckerProduct)
            && let Some(i) = e.args().iter().position(|a| a.is_cls(C::MatAdd))
        {
            let with = |b: &Expr| {
                let mut v = e.args().to_vec();
                v[i] = b.clone();
                kronecker_product_new(v)
            };
            return mat_add(e.arg(i).args().iter().map(with).collect());
        }
        e.clone()
    }
    fn top_down(e: &Expr) -> Expr {
        let mut e = e.clone();
        loop {
            let n = distribute(&e);
            if n == e {
                break;
            }
            e = n;
        }
        if e.is_Atom() || e.args().is_empty() || is_explicit(&e) {
            return e;
        }
        raw_like(&e, e.args().iter().map(top_down).collect())
    }
    let mut e = e.clone();
    loop {
        let n = top_down(&e);
        if n == e {
            break;
        }
        e = n;
    }
    flatten_any(&e)
}

/// `Basic.__new__(type(e), *args)`.
fn raw_like(e: &Expr, args: Vec<Expr>) -> Expr {
    if e.args() == args.as_slice() {
        return e.clone();
    }
    raw(e.cls(), args)
}

fn flatten_any(e: &Expr) -> Expr {
    if e.is_Atom() || is_explicit(e) {
        return e.clone();
    }
    raw_like(e, flatten(e).args().to_vec())
}

fn shapes(e: &Expr) -> Vec<(Expr, Expr)> {
    e.args().iter().map(shape).collect()
}

fn kron_pair(a: &Expr, b: &Expr, op: fn(&Expr, &Expr) -> Expr) -> Expr {
    let v = a.args().iter().zip(b.args()).map(|(x, y)| op(x, y));
    kronecker_product_new(v.collect())
}

pub fn mat_add_rule(e: &Expr) -> Expr {
    let is_kron = |a: &Expr| a.is_cls(C::KroneckerProduct);
    let mut groups: Vec<(Vec<(Expr, Expr)>, Expr)> = Vec::new();
    let mut rest = Vec::new();
    for a in e.args() {
        if !is_kron(a) {
            rest.push(a.clone());
            continue;
        }
        let key = shapes(a);
        match groups.iter_mut().find(|(k, _)| *k == key) {
            Some((_, sum)) if is_kron(sum) => *sum = kron_pair(sum, a, ops::add),
            Some(_) => not_ported("kronecker_mat_add of an identity"),
            None => groups.push((key, a.clone())),
        }
    }
    if groups.is_empty() {
        return e.clone();
    }
    let krons = mat_add(groups.into_iter().map(|(_, k)| k).collect());
    if rest.is_empty() {
        krons
    } else {
        // MatAdd(*krons) + nonkrons: a list
        raise(
            ErrorKind::TypeError,
            "unsupported operand type(s) for +: 'MatAdd' and 'list'",
        )
    }
}

pub fn mat_mul_rule(e: &Expr) -> Expr {
    let (factor, mut m) = as_coeff_matrices(e);
    let is_kron = |a: &Expr| a.is_cls(C::KroneckerProduct);
    let mut i = 0;
    while i + 1 < m.len() {
        if is_kron(&m[i]) && is_kron(&m[i + 1]) {
            let (a, b) = (m[i].clone(), m.remove(i + 1));
            let fits = cols(&a) == rows(&b)
                && a.args().len() == b.args().len()
                && a.args()
                    .iter()
                    .zip(b.args())
                    .all(|(x, y)| cols(x) == rows(y));
            m[i] = if fits {
                kron_pair(&a, &b, ops::mul)
            } else {
                ops::mul(&a, &b)
            };
        } else {
            i += 1;
        }
    }
    ops::mul(&factor, &mat_mul(m))
}

pub fn mat_pow_rule(e: &Expr) -> Expr {
    let b = e.arg(0);
    if b.is_cls(C::KroneckerProduct) && b.args().iter().all(|a| is_square(a) == Some(true)) {
        kronecker_product_new(b.args().iter().map(|a| mat_pow(a, e.arg(1))).collect())
    } else {
        e.clone()
    }
}

/// `combine_kronecker(e)`.
pub fn combine_kronecker(e: &Expr) -> Expr {
    fn rule(e: &Expr) -> Expr {
        let mut e = e.clone();
        loop {
            if !is_matrix(&e) || !has(&e, &[crate::basic::Pattern::Class(C::KroneckerProduct)]) {
                return e;
            }
            let n = match e.cls() {
                C::MatAdd => mat_add_rule(&e),
                C::MatMul => mat_mul_rule(&e),
                C::MatPow => mat_pow_rule(&e),
                _ => return e,
            };
            if n == e {
                return e;
            }
            e = n;
        }
    }
    fn bottom_up(e: &Expr) -> Expr {
        if e.is_Atom() || e.args().is_empty() || is_explicit(e) {
            return rule(e);
        }
        rule(&raw_like(e, e.args().iter().map(bottom_up).collect()))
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
