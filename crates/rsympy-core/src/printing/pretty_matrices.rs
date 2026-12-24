//! The pretty printer's methods for matrices and matrix expressions.

use super::latex::unpack;
use super::precedence::{PREC_MUL, precedence, precedence_traditional};
use super::pretty::{Item, PrettyPrinter, SEQ, Seq};
use super::stringpict::{FUNC, Pict};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::{Mat, expressions as mex};

/// `isinstance(e, MatrixSymbol)`
fn is_symbol(e: &Expr) -> bool {
    matches!(e.cls(), C::MatrixSymbol | C::RandomMatrixSymbol)
}

/// `x**e` prints the base in parentheses.
fn needs_parens(base: &Expr) -> bool {
    mex::is_matrix_expr(base) && !is_symbol(base)
}

impl PrettyPrinter {
    /// `_print_MatrixBase`.
    pub(super) fn print_mat(&self, m: &Mat, left: &str, right: &str) -> Pict {
        // (rows without columns are nothing at all)
        let rows = match m.cols() {
            0 => Vec::new(),
            _ => m.tolist(),
        };
        let cells = |r: &Vec<Expr>| r.iter().map(|e| self.print(e)).collect();
        self.cells(&rows.iter().map(cells).collect::<Vec<_>>(), left, right)
    }

    /// A matrix of these cells.
    fn cells(&self, rows: &[Vec<Pict>], left: &str, right: &str) -> Pict {
        let d = self.grid(rows);
        let middle = d.height() / 2;
        d.base(middle).brackets(self.sym, left, right, false)
    }

    /// `_print_seq(args, None, None, delimiter, parenthesize)`.
    fn operator_seq(
        &self,
        e: &Expr,
        delimiter: &str,
        parenthesize: impl Fn(&Expr) -> bool,
    ) -> Pict {
        let item = |x: &Expr| {
            let p = self.print(x);
            Item::P(if parenthesize(x) {
                p.parens(self.sym)
            } else {
                p
            })
        };
        let items = e.args().iter().map(item).collect();
        self.print_seq(items, &Seq { delimiter, ..SEQ })
    }

    /// The method `name` for a matrix expression, or `None` for another
    /// method.
    pub(super) fn matrix_method(&self, name: &str, e: &Expr) -> Option<Pict> {
        let sym = self.sym;
        let unicode = sym.unicode;
        let square = |p: Pict| p.brackets(sym, "[", "]", false);
        let with_power = |base: &Expr, exp: &Pict| {
            let mut p = self.print(base);
            if !is_symbol(base)
                && !base.is_cls(C::BlockMatrix)
                && super::matrices::is_matrix_expr(base)
            {
                p = p.parens(sym);
            }
            p.pow(sym, exp)
        };
        Some(match name {
            "_print_MatrixSymbol" => {
                if self
                    .custom
                    .as_ref()
                    .is_some_and(|c| c.defines("_print_Symbol"))
                {
                    // (`self._print_Symbol(e, bold)`)
                    crate::error::not_ported("a MatrixSymbol with another _print_Symbol");
                }
                let bold = self.settings.mat_symbol_style == "bold";
                Pict::from(sym.pretty_symbol(&mex::name(e), bold))
            }
            "_print_MatrixBase" => self.print_mat(e.as_mat().expect("a matrix"), "[", "]"),
            "_print_Determinant" => {
                let m = e.arg(0);
                let explicit = match m.as_mat() {
                    Some(m) => Some(m.clone()),
                    None if matches!(m.cls(), C::BlockMatrix | C::BlockDiagMatrix) => {
                        Some(mex::blockmatrix::blocks(m))
                    }
                    None => None,
                };
                if let Some(m) = explicit {
                    return Some(self.print_mat(&m, "|", "|"));
                }
                let d = self.print(m);
                let middle = d.height() / 2;
                d.base(middle).brackets(sym, "|", "|", false)
            }
            "_print_TensorProduct" => {
                let times = if unicode { "\u{2297}" } else { ".*" };
                self.operator_seq(e, times, |x| precedence_traditional(x) <= PREC_MUL)
            }
            "_print_WedgeProduct" => {
                let wedge = if unicode { "\u{2227}" } else { "/\\" };
                self.operator_seq(e, wedge, |x| precedence_traditional(x) <= PREC_MUL)
            }
            "_print_Trace" => {
                let d = self.print(e.arg(0)).parens(sym);
                let middle = d.height() / 2;
                d.base(middle).left("tr")
            }
            "_print_MatrixElement" => {
                let [m, i, j] = unpack(e);
                if is_symbol(m) && i.is_number() && j.is_number() {
                    // ('_%d%d' takes the integer part)
                    let int = |x: &Expr| match x.is_Integer() {
                        true => x.p().to_string(),
                        false => crate::error::not_ported("'%d' of an index that is no Integer"),
                    };
                    let name = format!("{}_{}{}", mex::name(m), int(i), int(j));
                    return Some(self.print(&crate::symbol::symbol(&name)));
                }
                let func = self.print(m).parens(sym);
                let indices = self.print_seq(vec![Item::E(i), Item::E(j)], &SEQ);
                // (only the text: the baseline is lost)
                let indices = Pict::from(square(indices).text());
                let mut p = Pict::next(vec![func.clone(), indices.clone()]).bind(FUNC);
                p.func = Some(Box::new((func, indices)));
                p
            }
            "_print_MatrixSlice" => {
                let m = e.arg(0);
                let mut func = self.print(m);
                if !is_symbol(m) {
                    func = func.parens(sym);
                }
                let (rows, cols) = mex::shape(m);
                let slice = |x: &Expr, dim: &Expr| {
                    let v: Vec<Item<'_>> = super::matrices::slice_parts(x, dim)
                        .iter()
                        .map(|p| match p {
                            Some(p) => Item::P(self.print(p)),
                            None => Item::P(Pict::from("")),
                        })
                        .collect();
                    let how = Seq {
                        delimiter: ":",
                        ..SEQ
                    };
                    Item::P(self.print_seq(v, &how))
                };
                let args = vec![slice(e.arg(1), &rows), slice(e.arg(2), &cols)];
                let args = Pict::from(square(self.print_seq(args, &SEQ)).text());
                let mut p = Pict::next(vec![func.clone(), args.clone()]).bind(FUNC);
                p.func = Some(Box::new((func, args)));
                p
            }
            "_print_Transpose" => with_power(e.arg(0), &Pict::from("T")),
            "_print_Adjoint" => with_power(e.arg(0), &Pict::from(sym.atom_or("Dagger", "+"))),
            "_print_BlockMatrix" => {
                let b = mex::blockmatrix::blocks(e);
                match b.shape() {
                    (1, 1) => self.print(&b.get(0, 0)),
                    _ => self.print(&b.to_expr()),
                }
            }
            "_print_MatAdd" => {
                let mut out: Option<Pict> = None;
                for item in e.args() {
                    let p = self.print(item);
                    out = Some(match out {
                        None => p,
                        Some(d) => {
                            let (coeff, _) = mex::as_coeff_mmul(item);
                            let sign = match coeff.could_extract_minus_sign() {
                                true => " ",
                                false => " + ",
                            };
                            d.right(sign).right(p)
                        }
                    });
                }
                out?
            }
            "_print_MatMul" => {
                let args = e.args();
                let item = |a: &Expr| {
                    let p = self.print(a);
                    let sum = matches!(
                        a.cls(),
                        C::Add | C::MatAdd | C::HadamardProduct | C::KroneckerProduct
                    );
                    if sum && args.len() > 1 {
                        p.parens(sym)
                    } else {
                        p
                    }
                };
                Pict::mul(sym, args.iter().map(item).collect())
            }
            "_print_DotProduct" => Pict::mul(sym, e.args().iter().map(|a| self.print(a)).collect()),
            "_print_Identity" => Pict::from(sym.atom_or("IdentityMatrix", "I")),
            "_print_ZeroMatrix" => Pict::from(sym.atom_or("ZeroMatrix", "0")),
            "_print_OneMatrix" => Pict::from(sym.atom_or("OneMatrix", "1")),
            "_print_MatPow" => {
                let mut p = self.print(e.arg(0));
                if needs_parens(e.arg(0)) {
                    p = p.parens(sym);
                }
                p.pow(sym, &self.print(e.arg(1)))
            }
            "_print_HadamardProduct" => self.operator_seq(e, sym.atom_or("Ring", ".*"), |x| {
                matches!(x.cls(), C::MatAdd | C::MatMul | C::HadamardProduct)
            }),
            "_print_HadamardPower" => {
                let base = self.print(e.arg(0));
                let mut exp = self.print(e.arg(1));
                if precedence(e.arg(1)) < PREC_MUL {
                    exp = exp.parens(sym);
                }
                let circ = Pict::from(sym.atom_or("Ring", "."));
                base.pow(sym, &circ.right(exp))
            }
            "_print_KroneckerProduct" => {
                let times = match unicode {
                    true => format!(" {} ", sym.atom_or("TensorProduct", "x")),
                    false => " x ".to_string(),
                };
                self.operator_seq(e, &times, |x| matches!(x.cls(), C::MatAdd | C::MatMul))
            }
            "_print_FunctionMatrix" => {
                let f = e.arg(2);
                square(self.print(f.arg(1)))
            }
            _ => return None,
        })
    }
}
