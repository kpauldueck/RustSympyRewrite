//! Python's operators where an operand is a matrix.
//!
//! `call_highest_priority` hands `a <op> b` to the operand with the larger
//! `_op_priority`: a matrix expression (11.0), then an explicit matrix
//! (10.01, or 10.001 for an `ImmutableDenseMatrix`), then an ordinary
//! expression (10.0).

use super::{Mat, expressions as mex, py_sum, shape_error};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::numbers::s;
use crate::ops;
use crate::polys::poly::Poly;

/// An operand, or a result.
#[derive(Clone, Debug)]
pub enum Operand {
    Mat(Mat),
    Expr(Expr),
}

impl Operand {
    /// The operand, with an immutable matrix as a [`Mat`].
    pub fn of(e: &Expr) -> Operand {
        match e.as_mat() {
            Some(m) => Operand::Mat(m.clone()),
            None => Operand::Expr(e.clone()),
        }
    }

    pub fn to_expr(&self) -> Expr {
        match self {
            Operand::Mat(m) => m.to_expr(),
            Operand::Expr(e) => e.clone(),
        }
    }

    fn name(&self) -> &str {
        match self {
            Operand::Mat(m) => m.cls.name(),
            Operand::Expr(e) => e.class_name(),
        }
    }
}

fn unsupported(op: &str, a: &Operand, b: &Operand) -> ! {
    raise(
        ErrorKind::TypeError,
        format!(
            "unsupported operand type(s) for {op}: '{}' and '{}'",
            a.name(),
            b.name()
        ),
    )
}

/// Whether this is a matrix that is no explicit one.
pub fn is_symbolic(e: &Expr) -> bool {
    e.is_a(Tag::MatrixExpr) && e.as_mat().is_none()
}

/// `a <op> b` where at least one of the two `Expr`s is a matrix.
pub(crate) fn binary(op: &str, a: &Expr, b: &Expr) -> Expr {
    binary_operands(op, &Operand::of(a), &Operand::of(b)).to_expr()
}

/// `a <op> b` where at least one is a matrix.
pub fn binary_operands(op: &str, a: &Operand, b: &Operand) -> Operand {
    let unknown = || -> ! { not_ported(format!("the operator {op} on matrices")) };
    if let (Operand::Mat(x), Operand::Mat(y)) = (a, b) {
        let reflected = y.cls.op_priority() > x.cls.op_priority();
        return Operand::Mat(match op {
            "add" if reflected => y.add(x),
            "add" => x.add(y),
            "sub" if reflected => y.neg().add(x),
            "sub" => x.sub(y),
            "mul" | "matmul" if reflected => y.rmatmul(x),
            "mul" | "matmul" => x.matmul(y),
            // self*(self.one/other), and one/other finds no method
            "truediv" if y.cls.is_mutable() => unsupported(op, a, b),
            "truediv" | "pow" => {
                if op == "pow" && y.cls.is_mutable() && !reflected {
                    // the exponent is sympified
                    unknown();
                }
                raise(ErrorKind::NotImplementedError, "")
            }
            _ => unknown(),
        });
    }
    if op == "mul"
        && let Some(m) = poly_multiple(a, b)
    {
        return Operand::Mat(m);
    }
    for x in [a, b] {
        if let Operand::Expr(e) = x
            && !e.is_a(Tag::Expr)
        {
            not_ported(format!("a matrix {op} a {}", e.class_name()));
        }
    }
    match (a, b) {
        (_, Operand::Expr(y))
            if is_symbolic(y) && !matches!(a, Operand::Expr(x) if is_symbolic(x)) =>
        {
            // y's reflected method
            let a = a.to_expr();
            Operand::of(&match op {
                "add" => mex::doit(&mex::mat_add(vec![a, y.clone()])),
                "sub" => mex::doit(&mex::mat_add(vec![a, ops::neg(y)])),
                "mul" | "matmul" => mex::doit(&mex::mat_mul(vec![a, y.clone()])),
                "truediv" | "pow" => raise(ErrorKind::NotImplementedError, ""),
                _ => unknown(),
            })
        }
        (Operand::Expr(x), _) if is_symbolic(x) => {
            let b = b.to_expr();
            Operand::of(&match op {
                "add" => mex::doit(&mex::mat_add(vec![x.clone(), b])),
                "sub" => mex::doit(&mex::mat_add(vec![x.clone(), ops::neg(&b)])),
                "mul" | "matmul" => mex::doit(&mex::mat_mul(vec![x.clone(), b])),
                "truediv" => ops::mul(x, &ops::pow(&b, &s::negative_one())),
                "pow" => mex::doit(&mex::mat_pow(x, &b)),
                _ => unknown(),
            })
        }
        (Operand::Mat(x), Operand::Expr(y)) if op == "pow" => x.pow_or_expr(y, None),
        (Operand::Mat(x), Operand::Expr(y)) => Operand::Mat(match op {
            "mul" => x.scalar_mul(y),
            "truediv" => x.scalar_mul(&ops::div(&s::one(), y)),
            "mod" => x.applyfunc(&mut |e| ops::rem(e, y)),
            "add" | "sub" | "matmul" => unsupported(op, a, b),
            _ if x.cls.is_mutable() => unsupported(op, a, b),
            _ => unknown(),
        }),
        (Operand::Expr(x), Operand::Mat(y)) => match op {
            "mul" => Operand::Mat(y.scalar_rmul(x)),
            "add" | "sub" | "matmul" => unsupported(op, a, b),
            _ if y.cls.is_mutable() => unsupported(op, a, b),
            "truediv" | "pow" => raise(ErrorKind::NotImplementedError, ""),
            _ => unknown(),
        },
        _ => unreachable!("one operand is a matrix"),
    }
}

/// `a*b` where one is a matrix of Polys and the other is a Poly.
fn poly_multiple(a: &Operand, b: &Operand) -> Option<Mat> {
    let (m, p, left) = match (a, b) {
        (Operand::Mat(m), Operand::Expr(p)) => (m, p, true),
        (Operand::Expr(p), Operand::Mat(m)) => (m, p, false),
        _ => return None,
    };
    let p = Poly::of(p)?;
    if !m.rep.to_flat().iter().all(|e| Poly::of(e).is_some()) {
        return None;
    }
    // ("non-Expr objects in a Matrix")
    crate::ctx::warn_deprecated();
    Some(m.applyfunc(&mut |e| {
        let e = Poly::of(e).expect("a Poly");
        if left { e.mul(p) } else { p.mul(e) }.expr()
    }))
}

/// `-e` of a matrix.
pub(crate) fn neg(e: &Expr) -> Expr {
    match e.as_mat() {
        Some(m) => m.neg().to_expr(),
        None => mex::doit(&mex::mat_mul(vec![s::negative_one(), e.clone()])),
    }
}

/// `abs(e)` of a matrix.
pub(crate) fn abs(e: &Expr) -> Expr {
    match e.as_mat() {
        Some(m) => m.abs().to_expr(),
        None => raise(ErrorKind::NotImplementedError, ""),
    }
}

impl Mat {
    /// `self.rmultiply(other)`: `other*self`, entry by entry.
    pub fn rmatmul(&self, other: &Mat) -> Mat {
        if self.rows() != other.cols() {
            shape_error("Matrix size mismatch.");
        }
        Mat::from_fn(self.cls.of(other.cls), other.rows(), self.cols(), |i, j| {
            py_sum((0..other.cols()).map(|k| ops::mul(&other.get(i, k), &self.get(k, j))))
        })
        .simplified_products()
    }
}
