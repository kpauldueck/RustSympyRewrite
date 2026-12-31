//! `hadamard.py`.

use super::*;

/// `HadamardProduct(*args)`.
pub fn hadamard_product_new(args: Vec<Expr>) -> Expr {
    hadamard_product_checked(args, true)
}

/// `HadamardProduct(*args, check=check)`.
pub fn hadamard_product_checked(args: Vec<Expr>, check: bool) -> Expr {
    if args.is_empty() {
        raise(
            ErrorKind::ValueError,
            "HadamardProduct needs at least one argument",
        );
    }
    if !args.iter().all(is_matrix) {
        raise(ErrorKind::TypeError, "Mix of Matrix and Scalar symbols");
    }
    if check {
        matadd::validate(&args);
    }
    raw(C::HadamardProduct, args)
}

/// `hadamard_product(*matrices)`.
pub fn hadamard_product(mut args: Vec<Expr>) -> Expr {
    match args.len() {
        0 => raise(ErrorKind::TypeError, "Empty Hadamard product is undefined"),
        1 => args.pop().expect("one arg"),
        _ => super::doit(&hadamard_product_new(args)),
    }
}

pub(crate) fn doit(e: &Expr, hints: &Hints) -> Expr {
    // self.func(*(i.doit(**hints) for i in self.args))
    let args: Vec<Expr> = e.args().iter().map(|a| a.doit(hints)).collect();
    let mut e = hadamard_product_new(args);
    let explicit: Vec<Expr> = e
        .args()
        .iter()
        .filter(|a| is_explicit(a))
        .cloned()
        .collect();
    if !explicit.is_empty() {
        let m: Vec<&Mat> = explicit.iter().filter_map(Expr::as_mat).collect();
        let (r, c) = m[0].shape();
        if r * c == 0 {
            not_ported("HadamardProduct of empty matrices");
        }
        let entry = |i, j| {
            m.iter()
                .map(|m| m.get(i, j))
                .reduce(|a, b| crate::mul::mul(vec![a, b]))
                .expect("a matrix")
        };
        let mut args = vec![Mat::from_fn(MatClass::ImmutableDense, r, c, entry).to_expr()];
        args.extend(e.args().iter().filter(|a| !explicit.contains(a)).cloned());
        e = hadamard_product_new(args);
    }
    canonicalize(&e)
}

/// `canonicalize(x)`.
pub fn canonicalize(e: &Expr) -> Expr {
    let mut e = e.clone();
    loop {
        let f = flatten(&e);
        if f == e {
            break;
        }
        e = f;
    }
    e = super::rm_id(&e, |a| a.is_cls(C::OneMatrix));
    if e.args().iter().any(is_zero_matrix) {
        let (r, c) = shape(&e);
        return special::zero_matrix(&r, &c);
    }
    let mut tally: Vec<(Expr, i64)> = Vec::new();
    for a in e.args() {
        match tally.iter_mut().find(|(b, _)| b == a) {
            Some((_, n)) => *n += 1,
            None => tally.push((a.clone(), 1)),
        }
    }
    let args = tally
        .into_iter()
        .map(|(b, n)| {
            if n == 1 {
                b
            } else {
                hadamard_power_new(&b, &Expr::integer(n))
            }
        })
        .collect();
    e = hadamard_product_new(args);
    e = raw(C::HadamardProduct, matadd::sorted(e.args()));
    unpack(&e)
}

/// `hadamard_power(base, exp)`.
pub fn hadamard_power(base: &Expr, exp: &Expr) -> Expr {
    if *exp == s::one() {
        return base.clone();
    }
    if !base.is_Matrix() {
        return ops::pow(base, exp);
    }
    if exp.is_Matrix() {
        raise(ErrorKind::ValueError, "cannot raise expression to a matrix");
    }
    hadamard_power_new(base, exp)
}

/// `e.is_scalar`.
fn is_scalar(e: &Expr) -> bool {
    if !e.is_a(Tag::Expr) {
        not_ported("is_scalar");
    }
    !is_matrix(e)
}

/// `HadamardPower(base, exp)`.
pub fn hadamard_power_new(base: &Expr, exp: &Expr) -> Expr {
    if is_scalar(base) && is_scalar(exp) {
        return ops::pow(base, exp);
    }
    if is_matrix(base) && is_matrix(exp) {
        matadd::validate(&[base.clone(), exp.clone()]);
    }
    raw(C::HadamardPower, vec![base.clone(), exp.clone()])
}
