//! The printers' methods for matrices and matrix expressions.

use super::latex::LatexPrinter;
use super::precedence::{
    PREC_ATOM, PREC_MUL, PREC_POW, prec_traditional, precedence, precedence_traditional,
};
use super::repr::ReprPrinter;
use super::str::{StrPrinter, StrSettings};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::Mat;
use crate::matrices::expressions as mex;
use crate::numbers::s;
use crate::ops;
use crate::tensor::array::NDimArray;

/// `str(M)`: `MatrixBase.__str__`.
pub fn matrix_str(m: &Mat) -> String {
    if m.is_empty() {
        return format!("Matrix({}, {}, [])", m.rows(), m.cols());
    }
    let rows: Vec<String> = m
        .tolist()
        .iter()
        .map(|r| {
            let r: Vec<String> = r.iter().map(super::str_of).collect();
            format!("[{}]", r.join(", "))
        })
        .collect();
    format!("Matrix([{}])", rows.join(", "))
}

/// `repr(M)`: `M._format_str()`.
pub(crate) fn matrix_repr(m: &Mat) -> String {
    StrPrinter::new(StrSettings::default()).print_mat(m)
}

/// `x[1:]` of a normalized slice, with the parts that are the default left
/// out (`strslice`, `latexslice`).
pub(super) fn slice_parts(x: &Expr, dim: &Expr) -> Vec<Option<Expr>> {
    let mut v: Vec<Option<Expr>> = x.args().iter().cloned().map(Some).collect();
    if v[2] == Some(s::one()) {
        v.pop();
    }
    if v[0] == Some(s::zero()) {
        v[0] = None;
    }
    if v[1].as_ref() == Some(dim) {
        v[1] = None;
    }
    v
}

/// The blocks of a `BlockMatrix` or `BlockDiagMatrix`.
fn blocks(e: &Expr) -> Mat {
    mex::blockmatrix::blocks(e)
}

impl StrPrinter {
    /// `expr._format_str(self)`.
    pub(crate) fn print_mat(&self, m: &Mat) -> String {
        if m.is_empty() {
            return format!("Matrix({}, {}, [])", m.rows(), m.cols());
        }
        let cells: Vec<Vec<String>> = m
            .tolist()
            .iter()
            .map(|r| r.iter().map(|e| self.print(e)).collect())
            .collect();
        let width: Vec<usize> = (0..m.cols())
            .map(|j| {
                let of = |r: &Vec<String>| r[j].chars().count();
                cells.iter().map(of).max().unwrap_or(0)
            })
            .collect();
        let rows: Vec<String> = cells
            .iter()
            .map(|r| {
                let r: Vec<String> = r
                    .iter()
                    .zip(&width)
                    .map(|(c, w)| format!("{c:>w$}"))
                    .collect();
                format!("[{}]", r.join(", "))
            })
            .collect();
        if m.rows() == 1 {
            format!("Matrix([{}])", rows[0])
        } else {
            format!("Matrix([\n{}])", rows.join(",\n"))
        }
    }

    /// The matrix classes' `_print_` methods; `None` for another method.
    pub(super) fn print_matrix_expr(&self, method: &str, e: &Expr) -> Option<String> {
        Some(match method {
            "_print_MatrixBase" => self.print_mat(e.as_mat().expect("a matrix")),
            "_print_MatrixSymbol" => mex::name(e),
            "_print_MatrixElement" => format!(
                "{}[{}, {}]",
                self.parenthesize(e.arg(0), PREC_ATOM, true),
                self.print(e.arg(1)),
                self.print(e.arg(2))
            ),
            "_print_MatrixSlice" => {
                let (rows, cols) = mex::shape(e.arg(0));
                let slice = |x: &Expr, dim: &Expr| {
                    let v: Vec<String> = slice_parts(x, dim)
                        .iter()
                        .map(|p| p.as_ref().map_or(String::new(), |p| self.print(p)))
                        .collect();
                    v.join(":")
                };
                format!(
                    "{}[{}, {}]",
                    self.parenthesize(e.arg(0), PREC_ATOM, true),
                    slice(e.arg(1), &rows),
                    slice(e.arg(2), &cols)
                )
            }
            "_print_BlockMatrix" => self.print_mat(&blocks(e)),
            "_print_Inverse" => {
                format!("{}**(-1)", self.parenthesize(e.arg(0), PREC_POW, false))
            }
            "_print_Transpose" => format!("{}.T", self.parenthesize(e.arg(0), PREC_POW, false)),
            "_print_Identity" => "I".to_string(),
            "_print_ZeroMatrix" => "0".to_string(),
            "_print_OneMatrix" => "1".to_string(),
            "_print_MatPow" => {
                let p = precedence(e);
                format!(
                    "{}**{}",
                    self.parenthesize(e.arg(0), p, false),
                    self.parenthesize(e.arg(1), p, false)
                )
            }
            "_print_ElementwiseApplyFunction" => {
                format!("{}.({})", super::str_of(e.arg(0)), self.print(e.arg(1)))
            }
            "_print_MatMul" => {
                let (c, m) = mex::as_coeff_mmul(e);
                let mut e = e.clone();
                let mut sign = "";
                if c.is_number() {
                    let (re, im) = c.as_real_imag();
                    if im.is_zero() == Some(true) && re.is_negative() == Some(true)
                        || re.is_zero() == Some(true) && im.is_negative() == Some(true)
                    {
                        e = crate::mul::keep_coeff(&ops::neg(&c), &m, true, false);
                        sign = "-";
                    }
                }
                let p = precedence(&e);
                let v: Vec<String> = e
                    .args()
                    .iter()
                    .map(|a| self.parenthesize(a, p, false))
                    .collect();
                format!("{sign}{}", v.join("*"))
            }
            _ => return None,
        })
    }
}

impl ReprPrinter {
    /// `_print_MatrixBase`.
    pub(crate) fn print_mat(&self, m: &Mat) -> String {
        let name = m.cls.name();
        if (m.rows() == 0) != (m.cols() == 0) {
            return format!("{name}({}, {}, [])", m.rows(), m.cols());
        }
        let rows: Vec<String> = m
            .tolist()
            .iter()
            .map(|r| {
                let r: Vec<String> = r.iter().map(|e| self.print(e)).collect();
                format!("[{}]", r.join(", "))
            })
            .collect();
        format!("{name}([{}])", rows.join(", "))
    }
}

impl LatexPrinter {
    /// `_print_matrix_contents`.
    fn print_matrix_contents(&self, m: &Mat) -> String {
        let lines: Vec<String> = m
            .tolist()
            .iter()
            .map(|r| {
                let r: Vec<String> = r.iter().map(|e| self.print(e)).collect();
                r.join(" & ")
            })
            .collect();
        let env = match &self.settings.mat_str {
            Some(t) => t.as_str(),
            None if self.settings.mode == "inline" => "smallmatrix",
            // (`cols <= 10` of an Integer is SymPy's true, which is not True)
            None if m.cols() <= 10 && !m.integer_size => "matrix",
            None => "array",
        };
        let columns = if env == "array" {
            format!("{{{}}}", "c".repeat(m.cols()))
        } else {
            String::new()
        };
        format!(
            r"\begin{{{env}}}{columns}{}\end{{{env}}}",
            lines.join(r"\\")
        )
    }

    /// `_print_MatrixBase`.
    pub(crate) fn print_mat(&self, m: &Mat) -> String {
        self.delimited(self.print_matrix_contents(m))
    }

    /// What `mat_delim` puts around a matrix.
    fn delimited(&self, out: String) -> String {
        let left = self.settings.mat_delim.as_str();
        let right = match left {
            "" => return out,
            "(" => ")",
            "[" => "]",
            _ => raise(ErrorKind::KeyError, left.to_string()),
        };
        format!(r"\left{left}{out}\right{right}")
    }

    /// `_print_NDimArray`: matrices within matrices, the last axis along
    /// the rows.
    pub(crate) fn print_ndim_array(&self, a: &NDimArray) -> String {
        let rank = a.rank();
        if rank == 0 {
            return self.print_obj(&super::obj_from_py(&a.values()[0]));
        }
        let dims = a.dims();
        let env = match &self.settings.mat_str {
            Some(t) => t.as_str(),
            None if self.settings.mode == "inline" => "smallmatrix",
            None if dims[rank - 1] <= 10 => "matrix",
            None => "array",
        };
        let columns = if env == "array" {
            format!("{{{}}}", "c".repeat(dims[0].max(0) as usize))
        } else {
            String::new()
        };
        let block =
            |rows: &str| self.delimited(format!(r"\begin{{{env}}}{columns}{rows}\end{{{env}}}"));
        let mut levels: Vec<Vec<String>> = vec![Vec::new(); rank + 1];
        for item in a.values() {
            levels[rank].push(self.print_obj(&super::obj_from_py(&item)));
            let mut even = true;
            for i in (0..rank).rev() {
                if (levels[i + 1].len() as i64) < dims[i] {
                    break;
                }
                let inner = std::mem::take(&mut levels[i + 1]);
                let mut s = if even {
                    inner.join(" & ")
                } else {
                    block(&inner.join(r"\\"))
                };
                if !even && inner.len() == 1 {
                    s = format!(r"\left[{s}\right]");
                }
                levels[i].push(s);
                even = !even;
            }
        }
        let Some(out) = levels[0].first() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        if rank % 2 == 1 {
            block(out)
        } else {
            out.clone()
        }
    }

    /// A postfix `^{...}` on the argument (`_print_Transpose`,
    /// `_print_Adjoint`).
    fn print_superscript(&self, e: &Expr, sup: &str) -> String {
        let m = e.arg(0);
        let plain = matches!(
            m.cls(),
            C::MatrixSymbol | C::BlockMatrix | C::BlockDiagMatrix
        );
        if !plain && mex::is_matrix_expr(m) {
            return format!(r"\left({}\right)^{{{sup}}}", self.print(m));
        }
        let t = self.parenthesize(m, precedence_traditional(e), true);
        if t.contains('^') {
            format!(r"\left({t}\right)^{{{sup}}}")
        } else {
            format!("{t}^{{{sup}}}")
        }
    }

    /// The matrix classes' `_print_` methods; `None` for another method.
    pub(super) fn print_matrix_expr(&self, method: &str, e: &Expr) -> Option<String> {
        let plain = self.settings.mat_symbol_style == "plain";
        let join = |sep: &str| {
            let v: Vec<String> = e
                .args()
                .iter()
                .map(|a| self.parenthesize(a, PREC_POW, true))
                .collect();
            v.join(sep)
        };
        Some(match method {
            "_print_MatrixBase" => self.print_mat(e.as_mat().expect("a matrix")),
            "_print_MatrixSymbol" => self.print_MatrixSymbol(e),
            "_print_MatrixElement" => format!(
                "{{{}}}_{{{},{}}}",
                self.parenthesize(e.arg(0), PREC_ATOM, true),
                self.print(e.arg(1)),
                self.print(e.arg(2))
            ),
            "_print_MatrixSlice" => {
                let (rows, cols) = mex::shape(e.arg(0));
                let slice = |x: &Expr, dim: &Expr| {
                    let v: Vec<String> = slice_parts(x, dim)
                        .iter()
                        .map(|p| p.as_ref().map_or(String::new(), |p| self.print(p)))
                        .collect();
                    v.join(":")
                };
                format!(
                    r"{}\left[{}, {}\right]",
                    self.parenthesize(e.arg(0), PREC_ATOM, true),
                    slice(e.arg(1), &rows),
                    slice(e.arg(2), &cols)
                )
            }
            "_print_BlockMatrix" => self.print_mat(&blocks(e)),
            "_print_Transpose" => self.print_superscript(e, "T"),
            "_print_Adjoint" => self.print_superscript(
                e,
                match self.settings.adjoint_style.as_str() {
                    "star" => r"\ast",
                    "hermitian" => r"\mathsf{H}",
                    _ => r"\dagger",
                },
            ),
            "_print_Trace" => format!(r"\operatorname{{tr}}\left({} \right)", self.print(e.arg(0))),
            "_print_Determinant" => {
                let m = e.arg(0);
                let inner = if let Some(m) = m.as_mat().filter(|_| !mex::is_matrix_expr(m)) {
                    self.print_matrix_contents(m)
                } else if matches!(m.cls(), C::BlockMatrix | C::BlockDiagMatrix) {
                    self.print_matrix_contents(&blocks(m))
                } else {
                    self.print(m)
                };
                format!(r"\left|{{{inner}}}\right|")
            }
            "_print_MatMul" => {
                let p = precedence_traditional(e);
                let one = |x: &Expr| {
                    if x.is_Mul() && !x.is_cls(C::MatMul) {
                        self.print(x)
                    } else {
                        self.parenthesize(x, p, false)
                    }
                };
                let mut args = e.args().to_vec();
                let mut sign = "";
                if e.could_extract_minus_sign() {
                    if args[0].is_cls(C::NegativeOne) {
                        args.remove(0);
                    } else {
                        args[0] = ops::neg(&args[0]);
                    }
                    sign = "- ";
                }
                let v: Vec<String> = args.iter().map(one).collect();
                format!("{sign}{}", v.join(" "))
            }
            "_print_HadamardProduct" => join(r" \circ "),
            "_print_KroneckerProduct" => join(r" \otimes "),
            "_print_DotProduct" => {
                let p = precedence_traditional(e);
                format!(
                    r"{} \cdot {}",
                    self.parenthesize(e.arg(0), p, false),
                    self.parenthesize(e.arg(1), p, false)
                )
            }
            "_print_HadamardPower" => {
                let exp = self.print(e.arg(1));
                let exp = if prec_traditional(e.arg(1)) < f64::from(PREC_MUL) {
                    format!(r"\left({{{exp}}}\right)")
                } else {
                    format!("{{{exp}}}")
                };
                self.standard_power(e.arg(0), |base| format!(r"{base}^{{\circ {exp}}}"))
            }
            "_print_MatPow" => {
                let (base, exp) = (self.print(e.arg(0)), self.print(e.arg(1)));
                let b = e.arg(0);
                if !b.is_cls(C::MatrixSymbol) && mex::is_matrix_expr(b) || base.contains('^') {
                    format!(r"\left({base}\right)^{{{exp}}}")
                } else {
                    format!("{base}^{{{exp}}}")
                }
            }
            "_print_ZeroMatrix" if plain => "0".to_string(),
            "_print_ZeroMatrix" => r"\mathbf{0}".to_string(),
            "_print_OneMatrix" if plain => "1".to_string(),
            "_print_OneMatrix" => r"\mathbf{1}".to_string(),
            "_print_Identity" if plain => r"\mathbb{I}".to_string(),
            "_print_Identity" => r"\mathbf{I}".to_string(),
            "_print_ElementwiseApplyFunction" => format!(
                r"{{{}}}_{{\circ}}\left({{{}}}\right)",
                self.print(e.arg(0)),
                self.print(e.arg(1))
            ),
            _ => return None,
        })
    }
}
