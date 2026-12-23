//! `sympy.polys.matrices.rref`: which algorithm finds the reduced row
//! echelon form of a matrix.

use rsympy_num::Int;
use rsympy_poly::{Dom, El};

use super::ddm;
use super::sdm::{sdm_irref, sdm_rref_den};
use super::{DDM, DomainMatrix, Rep, SDM};
use crate::error::{ErrorKind, raise};

type Pivots = Vec<usize>;

/// The algorithms: Gauss-Jordan with division, fraction-free, and
/// fraction-free after the denominators are cleared.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Method {
    GJ,
    FF,
    CD,
}

impl DomainMatrix {
    /// `self.rref(method=...)`; `None` is `'auto'`.
    pub fn rref(&self, method: Option<&str>) -> (DomainMatrix, Pivots) {
        let (method, sparse) = choose_method(self, method, false);
        let m = self.clone().with_fmt(sparse);
        let (rref, pivots) = match method {
            Method::GJ => gauss_jordan(&m.in_field()),
            Method::FF => {
                let (r, den, pivots) = fraction_free(&m);
                (r.in_field().div(&den, r.domain()), pivots)
            }
            Method::CD => {
                let (_, mr) = m.clear_denoms_rowwise(true);
                let (r, den, pivots) = fraction_free(&mr);
                (r.in_field().div(&den, r.domain()), pivots)
            }
        };
        (rref.with_fmt(self.is_sparse()), pivots)
    }

    /// `self.rref_den(method=..., keep_domain=...)`.
    pub fn rref_den(&self, method: Option<&str>, keep_domain: bool) -> (DomainMatrix, El, Pivots) {
        let (method, sparse) = choose_method(self, method, true);
        let m = self.clone().with_fmt(sparse);
        let first = |r: &DomainMatrix, p: &[usize]| match p.first() {
            Some(p) => r.getitem(0, *p as i64),
            None => r.domain().one(),
        };
        let (rref, den, pivots) = match method {
            Method::FF => fraction_free(&m),
            Method::GJ => {
                let (r, pivots) = gauss_jordan(&m.in_field());
                if keep_domain && r.domain() != m.domain() {
                    let (_, r) = r.clear_denoms(true);
                    let den = first(&r, &pivots);
                    (r, den, pivots)
                } else {
                    let one = r.domain().one();
                    (r, one, pivots)
                }
            }
            Method::CD => {
                let (_, mr) = m.clear_denoms_rowwise(true);
                let (r, den, pivots) = fraction_free(&mr);
                if keep_domain && r.domain() != m.domain() {
                    let r = r.in_field().div(&den, r.domain());
                    (r, m.domain().one(), pivots)
                } else {
                    let den = first(&r, &pivots);
                    (r, den, pivots)
                }
            }
        };
        (rref.with_fmt(self.is_sparse()), den, pivots)
    }

    /// `_to_field(M)`.
    fn in_field(&self) -> DomainMatrix {
        if self.domain().has_assoc_field() {
            self.to_field()
        } else {
            self.clone()
        }
    }
}

/// `_dm_rref_GJ(M)`.
fn gauss_jordan(m: &DomainMatrix) -> (DomainMatrix, Pivots) {
    let k = m.domain();
    match &m.rep {
        Rep::Sparse(a) => {
            let (map, pivots, _) = sdm_irref(&a.map, k);
            (DomainMatrix::sparse(SDM::new(map, a.shape(), k)), pivots)
        }
        Rep::Dense(a) => {
            let mut list = a.list.clone();
            let pivots = ddm::irref(&mut list, k.is_rr() || k.is_cc(), k);
            (DomainMatrix::dense(DDM::new(list, a.shape(), k)), pivots)
        }
    }
}

/// `_dm_rref_den_FF(M)`.
fn fraction_free(m: &DomainMatrix) -> (DomainMatrix, El, Pivots) {
    let k = m.domain();
    match &m.rep {
        Rep::Sparse(a) => {
            let (map, den, pivots) = sdm_rref_den(&a.map, k);
            let r = DomainMatrix::sparse(SDM::new(map, a.shape(), k));
            (r, den, pivots)
        }
        Rep::Dense(a) => {
            let mut list = a.list.clone();
            let (den, pivots) = ddm::irref_den(&mut list, k);
            let r = DomainMatrix::dense(DDM::new(list, a.shape(), k));
            (r, den, pivots)
        }
    }
}

/// `_dm_rref_choose_method(M, method, denominator)`: the algorithm, and
/// whether it runs on the sparse format.
fn choose_method(m: &DomainMatrix, method: Option<&str>, denominator: bool) -> (Method, bool) {
    if let Some(name) = method.filter(|m| *m != "auto") {
        let (short, sparse) = match name.strip_suffix("_dense") {
            Some(s) => (s, false),
            None => (name, true),
        };
        let method = match short {
            "GJ" => Method::GJ,
            "FF" => Method::FF,
            "CD" => Method::CD,
            _ => raise(
                ErrorKind::ValueError,
                format!("Unknown method for rref: {short}"),
            ),
        };
        return (method, sparse);
    }
    let k = m.domain();
    match k {
        Dom::ZZ => (choose_method_zz(m), true),
        Dom::QQ => (choose_method_qq(m), true),
        Dom::RR(_) | Dom::CC(_) => (Method::GJ, false),
        Dom::EX(_) if !m.is_sparse() && !denominator => (Method::GJ, false),
        _ if denominator => (Method::FF, true),
        _ => (Method::GJ, true),
    }
}

/// `_dm_rref_choose_method_QQ(M)`.
fn choose_method_qq(m: &DomainMatrix) -> Method {
    let (density, _, ncols) = row_density(m);
    if density < f64::min(5.0, ncols as f64 / 2.0) {
        return Method::GJ;
    }
    let (elements, _) = m.to_flat_nz();
    let rat = |e: &El| match e {
        El::Rat(q) => q.clone(),
        _ => unreachable!("an element of QQ"),
    };
    let numer_bits = (elements.iter().map(|e| rat(e).numer().bit_length()))
        .max()
        .unwrap_or(1);
    let mut denom_lcm = Int::ONE;
    for e in &elements {
        denom_lcm = rsympy_poly::domain::int_lcm(&denom_lcm, rat(e).denom());
        if denom_lcm.bit_length() > 5 * numer_bits {
            return Method::GJ;
        }
    }
    if denom_lcm.bit_length() < 50 {
        Method::CD
    } else {
        Method::FF
    }
}

/// `_dm_rref_choose_method_ZZ(M)`.
fn choose_method_zz(m: &DomainMatrix) -> Method {
    const PARAM: f64 = 10000.0;
    let (density, nrows, ncols) = row_density(m);
    let (rows, ncols) = (nrows as f64, ncols as f64);
    let by = |gj: bool| if gj { Method::GJ } else { Method::FF };
    if nrows < 10 {
        return by(density < ncols / 2.0);
    }
    if density < 5.0 {
        return Method::GJ;
    }
    if density > 5.0 + PARAM / rows {
        return Method::FF;
    }
    let (elements, _) = m.to_flat_nz();
    let bits = (elements.iter().map(|e| e.as_int().bit_length()))
        .max()
        .unwrap_or(1) as f64;
    let wideness = f64::max(1.0, 2.0 / 3.0 * ncols / rows);
    by(density < (5.0 + PARAM / (rows * bits * bits)) * wideness)
}

/// `_dm_row_density(M)`: the mean number of entries in a row that is not
/// zero, the number of those rows, and the number of columns.
fn row_density(m: &DomainMatrix) -> (f64, usize, usize) {
    let sdm = m.to_sdm();
    let nrows = sdm.map.len();
    if nrows == 0 {
        return (0.0, 0, sdm.cols);
    }
    (sdm.nnz() as f64 / nrows as f64, nrows, sdm.cols)
}
