//! The code printers' methods for matrices and matrix expressions.

use super::codeprinter::CodePrinter;
use super::precedence::{PREC_ATOM, PREC_MUL};
use super::{Obj, str_of};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::expressions as mex;
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::ops;

fn plus_one(e: &Expr) -> Expr {
    ops::add(e, &s::one())
}

/// Whether the class of `e` has methods here.
pub(super) fn is_matrix_like(e: &Expr) -> bool {
    mex::is_matrix(e)
        || matches!(
            e.cls(),
            C::MatrixElement | C::MatTrace | C::MatDeterminant | C::DotProduct
        )
}

/// A range that takes a Python int: a dimension that is one.
fn dimension(e: &Expr) -> usize {
    match e.as_int().and_then(|i| i.as_i64()) {
        Some(n) => usize::try_from(n).unwrap_or(0),
        None => raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                e.class_name()
            ),
        ),
    }
}

/// `_check_args` of an assignment: whether both sides are matrices of the
/// same shape, or neither is one.
pub(super) fn check_shapes(lhs: &Expr, rhs: &Expr) {
    // `hasattr(e, 'shape')` lets the IndexException of an Indexed through.
    for e in [lhs, rhs] {
        if e.is_cls(C::Indexed) {
            crate::tensor::indexed::shape(e);
        }
    }
    if rhs.is_cls(C::IndexedBase) {
        let message = match mex::is_matrix(lhs) {
            true => "Dimensions of lhs and rhs do not align.",
            false => "Cannot assign a matrix to a scalar.",
        };
        raise(ErrorKind::ValueError, message)
    }
    let shape = |e: &Expr| mex::is_matrix(e).then(|| mex::shape(e));
    let message = match (shape(lhs), shape(rhs)) {
        (Some(_), None) => "Cannot assign a scalar to a matrix.",
        (Some(l), Some(r)) if l != r => "Dimensions of lhs and rhs do not align.",
        (None, Some(_)) => "Cannot assign a matrix to a scalar.",
        // (an array)
        (None, None) if !rhs.is_cls(C::Indexed) && has_shape(rhs) => {
            "Cannot assign a matrix to a scalar."
        }
        _ => return,
    };
    raise(ErrorKind::ValueError, message)
}

fn has_shape(e: &Expr) -> bool {
    crate::parsing::calls::class_has_attribute(e, "shape")
}

/// The settings of the `table` method.
struct Table<'a> {
    row_start: &'a str,
    row_end: &'a str,
    row_sep: &'a str,
    col_sep: &'a str,
}

impl CodePrinter {
    /// `_print_Assignment` with a MatrixSymbol on the left: an assignment
    /// for each element.
    pub(super) fn print_matrix_assignment(&self, lhs: &Expr, rhs: &Expr) -> String {
        let (r, c) = mex::shape(lhs);
        let (r, c) = (dimension(&r), dimension(&c));
        // _traverse_matrix_indices(lhs)
        let by_rows = |r: usize, c: usize| (0..r).flat_map(move |i| (0..c).map(move |j| (i, j)));
        let indices: Vec<(usize, usize)> = match self.language() {
            "C" | "C++" | "JavaScript" | "R" => by_rows(r, c).collect(),
            "Fortran" => by_rows(c, r).map(|(j, i)| (i, j)).collect(),
            "GLSL" if self.flag("mat_transpose") => by_rows(c, r).collect(),
            "GLSL" => by_rows(r, c).collect(),
            l => not_ported(format!("assigning to the elements of a matrix in {l}")),
        };
        let at = |e: &Expr, i: usize, j: usize| {
            mex::getitem(e, &Expr::integer(i as i64), &Expr::integer(j as i64))
        };
        let line = |(i, j): (usize, usize)| {
            let (lhs, rhs) = (at(lhs, i, j), at(rhs, i, j));
            check_shapes(&lhs, &rhs);
            self.print_assignment(&lhs, &rhs)
        };
        let lines: Vec<String> = indices.into_iter().map(line).collect();
        lines.join("\n")
    }

    /// `m.table(self, rowstart, rowend, rowsep, colsep)`.
    fn table(&self, m: &Mat, t: &Table<'_>) -> String {
        if m.is_empty() {
            return "[]".to_string();
        }
        let cells: Vec<Vec<String>> = m.tolist().iter().map(|r| self.print_all(r)).collect();
        let length = |s: &String| s.chars().count();
        let width = |j: usize| cells.iter().map(|r| length(&r[j])).max().unwrap_or(0);
        let widths: Vec<usize> = (0..m.cols()).map(width).collect();
        let row = |r: &Vec<String>| {
            let r: Vec<String> = r
                .iter()
                .zip(&widths)
                .map(|(c, w)| rsympy_num::rjust(c, *w, ' '))
                .collect();
            format!("{}{}{}", t.row_start, r.join(t.col_sep), t.row_end)
        };
        let rows: Vec<String> = cells.iter().map(row).collect();
        rows.join(t.row_sep)
    }

    /// `self._print(m.tolist())`.
    fn nested_list(&self, m: &Mat) -> String {
        let row = |r: &Vec<Expr>| format!("[{}]", self.comma(r));
        let rows: Vec<String> = m.tolist().iter().map(row).collect();
        format!("[{}]", rows.join(", "))
    }

    /// `self.parenthesize(expr.parent, PRECEDENCE["Atom"], strict=True)`.
    fn parent(&self, e: &Expr) -> String {
        self.base
            .parenthesize_at(e.arg(0), f64::from(PREC_ATOM), true)
    }

    /// `f(f(a, b), c)`.
    pub(super) fn fold_binary(&self, op: &str, args: &[Expr]) -> String {
        match args {
            [] => raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            ),
            [x] => self.print(x),
            [rest @ .., x] => {
                let f = self.module_format(op);
                format!("{f}({}, {})", self.fold_binary(op, rest), self.print(x))
            }
        }
    }

    /// `self._print(e.shape)`.
    fn print_shape(&self, e: &Expr) -> String {
        let (r, c) = mex::shape(e);
        self.print(&crate::containers::tuple(vec![r, c]))
    }

    /// `strslice` of `_print_MatrixSlice`.
    fn matlab_slice(&self, x: &Expr, lim: &Expr) -> String {
        let (l, h, step) = (plus_one(x.arg(0)), x.arg(1), x.arg(2));
        let first = self.print(&l);
        let last = match h == lim {
            true => "end".to_string(),
            false => self.print(h),
        };
        if *step != s::one() {
            return format!("{first}:{}:{last}", self.print(step));
        }
        if l == s::one() && h == lim {
            ":".to_string()
        } else if l == *h {
            first
        } else {
            format!("{first}:{last}")
        }
    }

    fn glsl_matrix(&self, m: &Mat) -> String {
        let separator = self.str_setting("mat_separator").to_string();
        let transpose = self.flag("mat_transpose");
        let column_vector = if transpose { m.rows() } else { m.cols() } == 1;
        let a = match transpose != column_vector {
            true => m.transpose(),
            false => m.clone(),
        };
        let kind = self.str_setting("array_type");
        let (rows, cols) = a.shape();
        let constructor = format!("{kind}[{}]", rows * cols);
        let table = |row_sep: &str, row_start: &str, row_end: &str| {
            self.table(
                &a,
                &Table {
                    row_start,
                    row_end,
                    row_sep,
                    col_sep: ", ",
                },
            )
        };
        if cols == 1 {
            return self.print(&mex::getitem(&a.to_expr(), &s::zero(), &s::zero()));
        }
        if rows <= 4 && cols <= 4 && self.flag("glsl_types") {
            if rows == 1 {
                format!("vec{cols}{}", table("\n", "(", ")"))
            } else if rows == cols {
                format!("mat{rows}({})", table(", ", "", ""))
            } else {
                format!("mat{cols}x{rows}({})", table(", ", "", ""))
            }
        } else if rows == 1 {
            format!("{constructor}({})", table(&separator, "", ""))
        } else if !self.flag("mat_nested") {
            format!(
                "{constructor}(\n{}\n) /* a {rows}x{cols} matrix */",
                table(&separator, "", "")
            )
        } else {
            format!(
                "{kind}[{rows}][{cols}](\n{}\n)",
                table(&separator, "float[](", ")")
            )
        }
    }

    fn glsl_element(&self, e: &Expr) -> String {
        let nest = self.flag("mat_nested");
        let (r, c) = mex::shape(e.arg(0));
        let (rows, cols, i, j) = match self.flag("mat_transpose") {
            true => (c, r, e.arg(2), e.arg(1)),
            false => (r, c, e.arg(1), e.arg(2)),
        };
        let parent = self.print(e.arg(0));
        let four = Expr::integer(4);
        let small = || {
            crate::relational::le(&rows, &four).truthy()
                && crate::relational::le(&cols, &four).truthy()
        };
        if self.flag("glsl_types") && (small() || nest) {
            return format!("{parent}[{}][{}]", str_of(i), str_of(j));
        }
        let index = ops::add(i, &ops::mul(j, &rows));
        format!("{parent}[{}]", str_of(&index))
    }

    fn julia_matrix(&self, m: &Mat) -> String {
        let table = |row_sep: &str| {
            self.table(
                m,
                &Table {
                    row_start: "",
                    row_end: "",
                    row_sep,
                    col_sep: " ",
                },
            )
        };
        match m.shape() {
            (r, c) if r * c == 0 => format!("zeros({r}, {c})"),
            (1, 1) => format!("[{}]", str_of(&m.get(0, 0))),
            (1, _) => format!("[{}]", table("\n")),
            // note .table would unnecessarily equispace the rows
            (_, 1) => format!("[{}]", self.comma(&m.flat())),
            _ => format!("[{}]", table(";\n")),
        }
    }

    fn octave_matrix(&self, m: &Mat) -> String {
        match m.shape() {
            (0, 0) => "[]".to_string(),
            (r, c) if r * c == 0 => format!("zeros({r}, {c})"),
            // Octave does not distinguish between scalars and 1x1 matrices
            (1, 1) => self.print(&m.get(0, 0)),
            _ => {
                let row = |r: &Vec<Expr>| self.print_all(r).join(" ");
                let rows: Vec<String> = m.tolist().iter().map(row).collect();
                format!("[{}]", rows.join("; "))
            }
        }
    }

    /// `_get_matrix(expr, sparse)`.
    fn maple_matrix(&self, m: &Mat, sparse: bool) -> String {
        let storage = if sparse { "sparse" } else { "rectangular" };
        let list = match m.is_empty() {
            true => "[]".to_string(),
            false => self.nested_list(m),
        };
        format!("Matrix({list}, storage = {storage})")
    }

    /// `_print_MatMul` of TensorFlow and PyTorch.
    fn tensor_product(&self, op: &str, e: &Expr) -> String {
        let (matrices, scalars): (Vec<Expr>, Vec<Expr>) =
            e.args().iter().cloned().partition(mex::is_matrix);
        let product = self.fold_binary(op, &matrices);
        if scalars.is_empty() {
            return product;
        }
        let scalars = crate::mul::mul(scalars);
        let scalars = self
            .base
            .parenthesize_at(&scalars, f64::from(PREC_MUL), false);
        format!("{scalars}*{product}")
    }

    fn numpy_matrix_method(&self, name: &str, e: &Expr) -> Option<String> {
        let f = |f: &str| self.module_format(&format!("{}.{f}", self.info.module));
        let arg = |i: usize| self.print(e.arg(i));
        let nested = |name: &str| {
            let f = f(name);
            let (last, rest) = e.args().split_last().expect("args");
            let rest: Vec<String> = rest
                .iter()
                .map(|a| format!("{f}({}, ", self.print(a)))
                .collect();
            format!(
                "{}{}{}",
                rest.concat(),
                self.print(last),
                ")".repeat(rest.len())
            )
        };
        let zeros = |m: &Mat| {
            let (r, c) = m.shape();
            format!("{}(({r}, {c}))", f("zeros"))
        };
        Some(match name {
            "_print_MatMul" => {
                let (c, mut v) = mex::as_coeff_matrices(e);
                if c.is_cls(C::One) {
                    v = e.args().to_vec();
                } else {
                    v.push(c);
                }
                format!("({})", self.print_all(&v).join(").dot("))
            }
            "_print_MatPow" => format!("{}({}, {})", f("linalg.matrix_power"), arg(0), arg(1)),
            "_print_MatrixSolve" => format!("{}({}, {})", f("linalg.solve"), arg(0), arg(1)),
            "_print_Inverse" => format!("{}({})", f("linalg.inv"), arg(0)),
            "_print_DotProduct" => {
                let (mut a, mut b) = (e.arg(0).clone(), e.arg(1).clone());
                if mex::shape(&a).0 != s::one() {
                    a = mex::transpose_method(&a);
                }
                if mex::shape(&b).1 != s::one() {
                    b = mex::transpose_method(&b);
                }
                format!("{}({}, {})", f("dot"), self.print(&a), self.print(&b))
            }
            "_print_ZeroMatrix" => format!("{}({})", f("zeros"), self.print_shape(e)),
            "_print_OneMatrix" => format!("{}({})", f("ones"), self.print_shape(e)),
            // (`FunctionMatrix.__new__` makes a Lambda of any function)
            "_print_FunctionMatrix" => {
                let lamda = e.arg(2);
                format!(
                    "{}(lambda {}: {}, {})",
                    f("fromfunction"),
                    self.comma(lamda.arg(0).args()),
                    self.print(lamda.arg(1)),
                    self.print_shape(e)
                )
            }
            "_print_HadamardProduct" => nested("multiply"),
            "_print_KroneckerProduct" => nested("kron"),
            "_print_Adjoint" => format!("{}({}({}))", f("conjugate"), f("transpose"), arg(0)),
            "_print_DiagonalOf" => format!("{}({}({}), (-1, 1))", f("reshape"), f("diag"), arg(0)),
            "_print_DiagMatrix" => format!("{}({})", f("diagflat"), arg(0)),
            "_print_DiagonalMatrix" => {
                let (r, c) = mex::shape(e);
                format!(
                    "{}({}, {}({}, {}))",
                    f("multiply"),
                    arg(0),
                    f("eye"),
                    self.print(&r),
                    self.print(&c)
                )
            }
            "_print_MatrixBase" => {
                let m = e.as_mat()?;
                if m.is_empty() {
                    return Some(zeros(m));
                }
                let f = match self.known_function(e.class_name()) {
                    Some(_) => self.known_name(e.class_name()),
                    None => f("array"),
                };
                format!("{f}({})", self.nested_list(m))
            }
            "_print_Identity" => {
                let n = mex::shape(e).0;
                if !n.is_Integer() {
                    raise(
                        ErrorKind::NotImplementedError,
                        "Symbolic matrix dimensions are not yet supported for identity matrices",
                    );
                }
                format!("{}({})", f("eye"), self.print(&n))
            }
            "_print_BlockMatrix" => {
                // (the first argument is one of the blocks)
                if e.is_cls(C::BlockDiagMatrix) && e.arg(0).as_mat().is_none() {
                    raise(ErrorKind::AttributeError, "no attribute 'tolist'");
                }
                let blocks = mex::blockmatrix::blocks(e);
                format!("{}({})", f("block"), self.nested_list(&blocks))
            }
            _ => return None,
        })
    }

    /// The method `function` for a matrix, if it is one of the methods for
    /// matrices.
    pub(super) fn matrix_method(&self, function: &str, e: &Expr) -> Option<String> {
        let (class, name) = function.split_once('.')?;
        let mat = || e.as_mat().expect("an explicit matrix");
        let p = |x: &Expr| self.paren(x, e);
        let join = |sep: &str| {
            let v: Vec<String> = e.args().iter().map(p).collect();
            v.join(sep)
        };
        // expr.j + expr.i*expr.parent.shape[1]
        let flat = || {
            let cols = mex::shape(e.arg(0)).1;
            str_of(&ops::add(e.arg(2), &ops::mul(e.arg(1), &cols)))
        };
        let next = |i: usize| str_of(&plus_one(e.arg(i)));
        Some(match (class, name) {
            ("StrPrinter", "_print_BlockMatrix") if e.is_cls(C::BlockMatrix) => {
                // expr.blocks
                self.print(e.arg(0))
            }
            ("StrPrinter" | "CodePrinter", _) => return None,
            (
                "C89CodePrinter" | "JavascriptCodePrinter" | "RCodePrinter",
                "_print_MatrixElement",
            ) => {
                format!("{}[{}]", self.parent(e), flat())
            }
            ("RustCodePrinter", "_print_MatrixElement") => {
                format!("{}[{}]", str_of(e.arg(0)), flat())
            }
            ("RustCodePrinter", "_print_MatrixBase") => {
                if mat().cols() != 1 {
                    raise(
                        ErrorKind::ValueError,
                        "Full Matrix Support in Rust need Crates \
                         (https://crates.io/keywords/matrix).",
                    );
                }
                format!("[{}]", self.comma(&mat().flat()))
            }
            ("RustCodePrinter" | "GLSLPrinter", "_print_SparseRepMatrix") => {
                // do not allow sparse matrices to be made dense
                self.print_not_supported(e)
            }
            ("FCodePrinter", "_print_MatrixElement") => {
                format!("{}({}, {})", self.parent(e), next(1), next(2))
            }
            ("GLSLPrinter", "_print_MatrixBase") => self.glsl_matrix(mat()),
            ("GLSLPrinter", "_print_MatrixElement") => self.glsl_element(e),

            ("JuliaCodePrinter", "_print_MatPow") => format!("{} ^ {}", p(e.arg(0)), p(e.arg(1))),
            ("JuliaCodePrinter", "_print_MatrixBase") => self.julia_matrix(mat()),
            ("JuliaCodePrinter", "_print_MatrixElement") => {
                format!("{}[{},{}]", self.parent(e), next(1), next(2))
            }
            ("JuliaCodePrinter" | "OctaveCodePrinter", "_print_SparseRepMatrix") => {
                self.matlab_sparse(mat(), class == "JuliaCodePrinter")
            }
            ("JuliaCodePrinter" | "OctaveCodePrinter", "_print_MatrixSlice") => {
                let (r, c) = mex::shape(e.arg(0));
                let parent = self.print(e.arg(0));
                let rows = self.matlab_slice(e.arg(1), &r);
                let cols = self.matlab_slice(e.arg(2), &c);
                match class {
                    "JuliaCodePrinter" => format!("{parent}[{rows},{cols}]"),
                    _ => format!("{parent}({rows}, {cols})"),
                }
            }
            ("JuliaCodePrinter" | "OctaveCodePrinter", "_print_Identity") => {
                format!("eye({})", self.print(&mex::shape(e).0))
            }
            ("JuliaCodePrinter", "_print_HadamardProduct") => join(" .* "),
            ("OctaveCodePrinter", "_print_HadamardProduct") => join(".*"),
            ("JuliaCodePrinter" | "OctaveCodePrinter", "_print_HadamardPower") => join(".**"),
            ("JuliaCodePrinter", "_print_MatMul") => {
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
                let v: Vec<String> = e.args().iter().map(|x| self.paren(x, &e)).collect();
                format!("{sign}{}", v.join(" * "))
            }
            ("OctaveCodePrinter", "_print_MatrixSolve") => {
                format!("{} \\ {}", p(e.arg(0)), p(e.arg(1)))
            }
            ("OctaveCodePrinter", "_print_MatPow") => format!("{}^{}", p(e.arg(0)), p(e.arg(1))),
            ("OctaveCodePrinter", "_print_MatrixBase") => self.octave_matrix(mat()),
            ("OctaveCodePrinter", "_print_MatrixElement") => {
                format!("{}({}, {})", self.parent(e), next(1), next(2))
            }

            ("SciPyPrinter", "_print_SparseRepMatrix") => {
                let (mut rows, mut cols, mut data) = (vec![], vec![], vec![]);
                for ((r, c), v) in mat().todok() {
                    rows.push(r.to_string());
                    cols.push(c.to_string());
                    data.push(str_of(&v));
                }
                format!(
                    "{}(([{}], ([{}], [{}])), shape=({}, {}))",
                    self.module_format("scipy.sparse.coo_matrix"),
                    data.join(", "),
                    rows.join(", "),
                    cols.join(", "),
                    mat().rows(),
                    mat().cols()
                )
            }
            ("MCodePrinter", "_print_ImmutableDenseMatrix") => {
                self.mathematica_matrix(mat(), false)
            }
            ("MCodePrinter", "_print_ImmutableSparseMatrix") => {
                self.mathematica_matrix(mat(), true)
            }

            ("MapleCodePrinter", "_print_MatrixBase") => self.maple_matrix(mat(), false),
            ("MapleCodePrinter", "_print_SparseRepMatrix") => self.maple_matrix(mat(), true),
            ("MapleCodePrinter", "_print_MatrixElement") => format!(
                "{}[{}, {}]",
                self.parent(e),
                self.print(&plus_one(e.arg(1))),
                self.print(&plus_one(e.arg(2)))
            ),
            ("MapleCodePrinter", "_print_Identity") => {
                let n = mex::shape(e).0;
                match n.is_Integer() {
                    true => self.maple_matrix(
                        &crate::matrices::special::eye(
                            MatClass::Sparse,
                            dimension(&n),
                            dimension(&n),
                        ),
                        true,
                    ),
                    false => format!("Matrix({}, shape = identity)", self.print(&n)),
                }
            }
            ("MapleCodePrinter", "_print_MatMul") => {
                let (constant, matrices) = match e.args() {
                    [c, rest @ ..] if !mex::is_matrix(c) => (Some(c), rest),
                    v => (None, v),
                };
                let m: Vec<String> = matrices.iter().map(p).collect();
                let m = m.join(".");
                match constant {
                    Some(c) if *c != s::one() => format!("{}*{m}", str_of(c)),
                    _ => m,
                }
            }
            ("MapleCodePrinter", "_print_MatPow") => {
                // This function requires LinearAlgebra Function in Maple
                let (b, x) = (self.print(e.arg(0)), self.print(e.arg(1)));
                format!("MatrixPower({b}, {x})")
            }
            ("MapleCodePrinter", "_print_HadamardProduct") => join("*"),

            ("AbstractPythonCodePrinter", "<lambda>") => self.method("MatrixBase", e),
            ("AbstractPythonCodePrinter", "_print_MatrixBase") => {
                let name = e.class_name();
                if self.known_function(name).is_some() {
                    not_ported("a matrix class among the known functions");
                }
                format!("{name}({})", self.nested_list(mat()))
            }
            ("NumExprPrinter", "blacklisted") => raise(
                ErrorKind::TypeError,
                format!("numexpr cannot be used with {}", e.class_name()),
            ),
            ("NumPyPrinter", _) => return self.numpy_matrix_method(name, e),

            ("TensorflowPrinter" | "TorchPrinter", "_print_Inverse") => {
                let f = match class {
                    "TorchPrinter" => "torch.linalg.inv",
                    _ => "tensorflow.linalg.inv",
                };
                format!("{}({})", self.module_format(f), self.print(e.arg(0)))
            }
            ("TensorflowPrinter", "_print_MatMul") => {
                self.tensor_product("tensorflow.linalg.matmul", e)
            }
            ("TorchPrinter", "_print_MatMul") => self.tensor_product("torch.matmul", e),
            ("TensorflowPrinter" | "TorchPrinter", "_print_MatPow") => {
                let n = dimension(e.arg(1));
                let op = match class {
                    "TorchPrinter" => "torch.mm",
                    _ => "tensorflow.linalg.matmul",
                };
                self.fold_binary(op, &vec![e.arg(0).clone(); n])
            }
            ("TorchPrinter", "_print_Transpose") => {
                let (rows, cols) = mex::shape(e.arg(0));
                let m = self.print(e.arg(0));
                match rows == cols {
                    true => format!("torch.transpose({m}).t()"),
                    // (the text "0, 1" from its end to its start)
                    false => format!("{m}.permute(1 ,0)"),
                }
            }
            ("TorchPrinter", "_print_MatrixBase") => {
                let mut params = vec![self.nested_list(mat())];
                params.push(format!("dtype={}", self.str_setting("dtype")));
                if self.flag("requires_grad") {
                    params.push("requires_grad=True".to_string());
                }
                let f = self.module_format("torch.tensor");
                format!("{f}({})", params.join(", "))
            }
            ("TorchPrinter", "_print_Identity") => {
                let (rows, cols) = mex::shape(e);
                let f = self.module_format("torch.eye");
                match rows.is_Integer() && cols.is_Integer() {
                    true => format!("{f}({})", self.print(&rows)),
                    false => format!("{f}({}, {})", self.print(&rows), self.print(&cols)),
                }
            }
            ("TorchPrinter", "_print_ZeroMatrix" | "_print_OneMatrix") => {
                let f = self.module_format(match name {
                    "_print_ZeroMatrix" => "torch.zeros",
                    _ => "torch.ones",
                });
                let (rows, cols) = mex::shape(e);
                let shape = Obj::Tuple(vec![Obj::Expr(rows), Obj::Expr(cols)]);
                format!("{f}({})", self.base.print_obj(&shape))
            }
            ("TensorflowPrinter", "_print_MatrixBase") => {
                let f = match e.free_symbols().is_empty() {
                    true => "tensorflow.constant",
                    false => "tensorflow.Variable",
                };
                format!("{}({})", self.module_format(f), self.nested_list(mat()))
            }
            _ => return None,
        })
    }
}
