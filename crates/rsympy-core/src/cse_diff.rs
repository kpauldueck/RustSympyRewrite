//! `sympy.simplify._cse_diff`: the Jacobian of a vector by forward
//! accumulation over its common subexpressions.

use std::collections::HashSet;

use crate::cse::{CseOptions, Replacement, cse};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::{Mat, MatClass};
use crate::py::PyDict;

/// What [`forward_jacobian_cse`] returns.
pub struct ReducedJacobian {
    /// The replacements, without replacement symbols inside of Derivatives.
    pub replacements: Vec<Replacement>,
    /// The Jacobian matrix, with replacement symbols.
    pub jacobian: Mat,
    /// The replacement symbols in each replaced expression (empty if there
    /// is no replacement).
    pub precomputed_fs: Vec<Vec<Expr>>,
}

/// `replace_all(node, repl_dict)`: until no replacement symbol is left.
fn replace_all(node: &Expr, replacements: &PyDict<Expr, Expr>) -> Expr {
    let mut result = node.clone();
    loop {
        let symbols: PyDict<Expr, Expr> = result
            .free_symbols()
            .into_iter()
            .filter_map(|k| replacements.get(&k).cloned().map(|v| (k, v)))
            .collect();
        if symbols.is_empty() {
            return result;
        }
        result = result.xreplace(&symbols);
    }
}

/// `traverse(node, repl_dict)`.
fn traverse(node: &Expr, replacements: &PyDict<Expr, Expr>) -> Expr {
    if node.is_cls(C::Derivative) {
        return replace_all(node, replacements);
    }
    if node.args().is_empty() {
        return node.clone();
    }
    node.func(
        node.args()
            .iter()
            .map(|a| traverse(a, replacements))
            .collect(),
    )
}

/// `_remove_cse_from_derivative(replacements, reduced_expressions)`: takes
/// the replacement symbols out of the Derivatives. Each reduced expression is
/// a matrix (a column in the answer, of the same class).
pub fn remove_cse_from_derivative(
    replacements: &[Replacement],
    reduced: &[Mat],
) -> (Vec<Replacement>, Vec<Mat>) {
    let dict: PyDict<Expr, Expr> = replacements.iter().cloned().collect();
    let processed = replacements
        .iter()
        .map(|(symbol, e)| (symbol.clone(), traverse(e, &dict)))
        .collect();
    let column = |m: &Mat| {
        let entries: Vec<Expr> = m.flat().iter().map(|e| traverse(e, &dict)).collect();
        // (Matrix([]) is 0 x 0)
        let cols = usize::from(!entries.is_empty());
        Mat::new(m.cls, entries.len(), cols, entries)
    };
    (processed, reduced.iter().map(column).collect())
}

/// `cls.from_dok(rows, cols, {(i, j): d})` for the nonzero derivatives.
fn derivatives(
    cls: MatClass,
    rows: &[Expr],
    cols: &[Expr],
    wanted: impl Fn(usize, usize) -> bool,
) -> Mat {
    let mut dok = Vec::new();
    for (i, r) in rows.iter().enumerate() {
        for (j, w) in cols.iter().enumerate() {
            if !wanted(i, j) {
                continue;
            }
            let d = r.diff(w);
            if !d.is_cls(C::Zero) {
                dok.push(((i, j), d));
            }
        }
    }
    Mat::from_dok(cls, rows.len(), cols.len(), dok)
}

fn is_vector(m: &Mat) -> bool {
    m.rows() == 1 || m.cols() == 1
}

/// `_forward_jacobian_cse(replacements, reduced_expr, wrt)`: the Jacobian
/// matrix of `reduced` with respect to `wrt` from the output of a [`cse`].
pub fn forward_jacobian_cse(
    replacements: &[Replacement],
    reduced: &Mat,
    wrt: &Mat,
) -> ReducedJacobian {
    if !is_vector(reduced) {
        raise(
            ErrorKind::TypeError,
            "``expr`` must be a row or a column matrix",
        );
    }
    if !is_vector(wrt) {
        raise(
            ErrorKind::TypeError,
            "``wrt`` must be a row or a column matrix",
        );
    }
    let (replacements, reduced) =
        remove_cse_from_derivative(replacements, std::slice::from_ref(reduced));
    let cls = reduced[0].cls;
    let (reduced, wrt) = (reduced[0].flat(), wrt.flat());

    let f1 = derivatives(cls, &reduced, &wrt, |_, _| true);
    if replacements.is_empty() {
        return ReducedJacobian {
            replacements,
            jacobian: f1,
            precomputed_fs: vec![],
        };
    }
    let (rep_sym, sub_expr): (Vec<Expr>, Vec<Expr>) = replacements.iter().cloned().unzip();
    let symbols_of = |e: &Expr| -> HashSet<Expr> { e.free_symbols().into_iter().collect() };

    let fs: Vec<HashSet<Expr>> = reduced.iter().map(symbols_of).collect();
    let f2 = derivatives(MatClass::Dense, &reduced, &rep_sym, |i, j| {
        fs[i].contains(&rep_sym[j])
    });
    let precomputed_fs: Vec<Vec<Expr>> = sub_expr
        .iter()
        .map(|e| {
            let free = symbols_of(e);
            rep_sym
                .iter()
                .filter(|s| free.contains(*s))
                .cloned()
                .collect()
        })
        .collect();

    let row = |i: usize| std::slice::from_ref(&sub_expr[i]);
    let mut c_matrix = derivatives(MatClass::Dense, row(0), &wrt, |_, _| true);
    for i in 1..sub_expr.len() {
        let bi_matrix = derivatives(MatClass::Dense, row(i), &rep_sym[..i], |_, j| {
            precomputed_fs[i].contains(&rep_sym[j])
        });
        let ai_matrix = derivatives(MatClass::Dense, row(i), &wrt, |_, _| true);
        let ci_matrix = if bi_matrix.rep.nnz() > 0 {
            bi_matrix.matmul(&c_matrix).add(&ai_matrix)
        } else {
            ai_matrix
        };
        c_matrix = Mat::vstack(MatClass::Dense, &[c_matrix, ci_matrix]);
    }
    let jacobian = f2.matmul(&c_matrix).add(&f1);
    ReducedJacobian {
        replacements,
        jacobian: jacobian.convert(cls),
        precomputed_fs,
    }
}

/// `cse(expr)` of a matrix.
fn cse_matrix(e: &Mat) -> (Vec<Replacement>, Mat) {
    let (replacements, reduced) = cse(&[e.to_expr()], CseOptions::default());
    let reduced = reduced[0].as_mat().expect("a matrix again").convert(e.cls);
    (replacements, reduced)
}

/// `_forward_jacobian_norm_in_cse_out(expr, wrt)`: the Jacobian matrix in
/// reduced form.
pub fn forward_jacobian_norm_in_cse_out(e: &Mat, wrt: &Mat) -> ReducedJacobian {
    let (replacements, reduced) = cse_matrix(e);
    forward_jacobian_cse(&replacements, &reduced, wrt)
}

/// `_forward_jacobian(expr, wrt)`: the Jacobian matrix of the vector `e`
/// with respect to the vector `wrt`.
pub fn forward_jacobian(e: &Mat, wrt: &Mat) -> Mat {
    let ReducedJacobian {
        replacements,
        jacobian,
        precomputed_fs,
    } = forward_jacobian_norm_in_cse_out(e, wrt);
    if replacements.is_empty() {
        return jacobian;
    }
    let rep_sym: Vec<Expr> = replacements.iter().map(|(s, _)| s.clone()).collect();
    let mut sub_rep: PyDict<Expr, Expr> = replacements.into_iter().collect();
    let current = |sub_rep: &PyDict<Expr, Expr>, symbol: &Expr| {
        let value = sub_rep.get(symbol).expect("a replacement symbol");
        value.clone()
    };
    for (symbol, free) in rep_sym.iter().zip(&precomputed_fs) {
        let rule: PyDict<Expr, Expr> = free
            .iter()
            .map(|j| (j.clone(), current(&sub_rep, j)))
            .collect();
        let full = current(&sub_rep, symbol).xreplace(&rule);
        sub_rep.insert(symbol.clone(), full);
    }
    jacobian.applyfunc(&mut |x| x.xreplace(&sub_rep))
}
