//! What the explicit matrices do through a `DomainMatrix` over a domain
//! found for their entries: `to_DM`, `charpoly`, `det` with "domain-ge",
//! `inv` with "DM" and "DMNC", and `sympy.matrices.normalforms`.

use rsympy_poly::{Dom as K, El};

use super::{Dom, Mat, MatClass, Sdm, non_invertible, non_square, simp};
use crate::error::{ErrorKind, catch_any, catch_kind, raise};
use crate::expr::Expr;
use crate::polys::constructor::construct_domain;
use crate::polys::domains::{ex_domain, to_sympy};
use crate::polys::matrices::sdm::Rows;
use crate::polys::matrices::{DomainMatrix, SDM};
use crate::polys::options::{Extension, Options};
use crate::polys::poly::Poly;
use crate::py::PyDict;
use rsympy_num::Int;

/// `field=True, extension=True`.
pub fn algebraic_options() -> Options {
    Options {
        field: Some(true),
        extension: Some(Extension::True),
        ..Options::default()
    }
}

impl Mat {
    /// `DomainMatrix.from_Matrix(self, fmt, **opts)`.
    pub fn domain_matrix(&self, dense: bool, opts: &Options) -> DomainMatrix {
        let shape = self.shape();
        if dense {
            let (k, items) = construct_domain(&self.flat(), opts);
            let mut items = items.into_iter();
            let rows = (0..shape.0).map(|_| items.by_ref().take(shape.1).collect());
            return DomainMatrix::new(rows.collect(), shape, &k);
        }
        // (`todod` goes by rows and leaves out what is false, as 0.0)
        let mut dok = self.todok();
        dok.retain(|(_, e)| super::sdm::nonzero(e));
        dok.sort_by_key(|(at, _)| *at);
        let (at, items): (Vec<_>, Vec<_>) = dok.into_iter().unzip();
        let (k, items) = construct_domain(&items, opts);
        let mut map = Rows::new();
        for ((i, j), e) in at.into_iter().zip(items) {
            map.setdefault_with(i, PyDict::new).insert(j, e);
        }
        DomainMatrix::sparse(SDM::new(map, shape, &k))
    }

    /// `self.to_DM(**opts)`; `None` if there are no options. Expressions
    /// that only fit into EX stay in EXRAW.
    pub fn to_dm(&self, opts: Option<&Options>) -> DomainMatrix {
        let rep = self.rep.to_dm();
        if opts.is_none() {
            match self.rep.dom() {
                Dom::ZZ => return rep,
                Dom::QQ => {
                    let zz = || rep.convert_to(&K::ZZ);
                    return catch_any(&[ErrorKind::CoercionFailed], zz).unwrap_or(rep);
                }
                Dom::EXRAW => {}
            }
        }
        // self._rep.choose_domain(**opts)
        let (at, items): (Vec<_>, Vec<_>) = self.todok().into_iter().unzip();
        let (k, items) = construct_domain(&items, opts.unwrap_or(&Options::default()));
        let dok: Vec<_> = at.into_iter().zip(items).collect();
        let found = DomainMatrix::sparse(SDM::from_dok(dok, self.shape(), &k));
        if found.domain().is_ex() {
            return rep.to_sympy();
        }
        found
    }

    /// The matrix of a `DomainMatrix`: `dM.to_Matrix()`.
    pub fn of_dm(dm: &DomainMatrix) -> Mat {
        Mat::from_rep(MatClass::Dense, Sdm::new(dm))
    }

    /// `self.charpoly(x, simplify)`: a `PurePoly`. `simplify` is a function
    /// other than SymPy's own.
    pub fn charpoly(&self, x: &Expr, simplify: Option<&dyn Fn(&Expr) -> Expr>) -> Poly {
        if !self.is_square() {
            non_square();
        }
        let dm = self.to_dm(None);
        let k = dm.domain().clone();
        let cp = dm.charpoly();
        let x = uniquely_named_symbol(x, self);
        let p = if k.is_exraw() || simplify.is_some() {
            let simplify = simplify.unwrap_or(&simp::simplify);
            let v: Vec<Expr> = cp.iter().map(|c| simplify(&to_sympy(&k, c))).collect();
            let (k, v) = construct_domain(&v, &Options::default());
            of_coefficients(v, &k, &x)
        } else {
            of_coefficients(cp, &k, &x)
        };
        Poly { pure: true, ..p }
    }

    /// `_det_DOM(M)`.
    pub(super) fn det_dom(&self) -> Expr {
        let dm = self.domain_matrix(false, &algebraic_options());
        to_sympy(dm.domain(), &dm.det())
    }

    /// `_try_DM(M, use_EX)`.
    pub(super) fn try_dm(&self, use_ex: bool) -> Option<DomainMatrix> {
        let dm = self.to_dm(None);
        match (dm.domain().is_exraw(), use_ex) {
            (false, _) => Some(dm),
            (true, true) => Some(dm.convert_to(&ex_domain())),
            (true, false) => None,
        }
    }
}

/// `Poly(coeffs, x, domain=K)`, the highest power first.
fn of_coefficients(coeffs: Vec<El>, k: &K, x: &Expr) -> Poly {
    Poly::from_list(coeffs, k, &Options::with_gens(std::slice::from_ref(x)))
}

/// `uniquely_named_symbol(x, [M], modify=lambda s: '_' + s)`: a Symbol
/// without the assumptions of `x`.
pub fn uniquely_named_symbol(x: &Expr, m: &Mat) -> Expr {
    use crate::basic::Pattern;
    use crate::generated::{ClassId, Tag};
    let used: Vec<String> = m
        .atoms(&[
            Pattern::Tag(Tag::Symbol),
            Pattern::Class(ClassId::AppliedUndef),
        ])
        .iter()
        .map(|x| match x.symbol_data() {
            Some(d) => d.name.to_string(),
            None => x.class_name().to_string(),
        })
        .collect();
    let mut fresh = crate::printing::str::sstr(x);
    while used.contains(&fresh) {
        fresh.insert(0, '_');
    }
    crate::symbol::symbol(&fresh)
}

/// `_inv_DM(dM, cancel)`.
pub(super) fn inv_dm(dm: &DomainMatrix, cancel: bool) -> Mat {
    let dom = dm.domain().clone();
    if !dm.is_square() {
        raise(
            ErrorKind::NonSquareMatrixError,
            "A Matrix must be square to invert.",
        );
    }
    let exact = (!matches!(dom, K::RR(_) | K::CC(_)) && !dom.is_exact()).then(|| dom.get_exact());
    let converted;
    let dm = match &exact {
        Some(k) => {
            converted = dm.convert_to(k);
            &converted
        }
        None => dm,
    };
    let found = catch_any(&[ErrorKind::DMNonInvertibleMatrixError], || {
        dm.inv_den(None)
    });
    let Ok((mut dmi, mut den)) = found else {
        non_invertible();
    };
    if let Some(k) = &exact {
        dmi = dmi.convert_to(&dom);
        den = dom.convert_from(&den, k);
    }
    if cancel {
        return Mat::of_dm(&dmi.div(&den, &dom));
    }
    Mat::of_dm(&dmi).scalar_div(&to_sympy(dmi.domain(), &den))
}

// ---------------------------------------------------------------------------
// sympy.matrices.normalforms

/// `_to_domain(m, domain)`.
fn to_domain(m: &Mat, domain: Option<&K>) -> DomainMatrix {
    let m = m.applyfunc(&mut |e| Poly::of(e).map_or_else(|| e.clone(), Poly::as_expr));
    let dm = m.domain_matrix(false, &Options::default());
    match domain {
        Some(k) => dm.convert_to(k),
        None => dm,
    }
}

/// `smith_normal_form(m, domain)`.
pub fn smith_normal_form(m: &Mat, domain: Option<&K>) -> Mat {
    use crate::polys::matrices::normalforms as nf;
    Mat::of_dm(&nf::smith_normal_form(&to_domain(m, domain)))
}

/// `is_smith_normal_form(m, domain)`.
pub fn is_smith_normal_form(m: &Mat, domain: Option<&K>) -> bool {
    crate::polys::matrices::normalforms::is_smith_normal_form(&to_domain(m, domain))
}

/// `smith_normal_decomp(m, domain)`.
pub fn smith_normal_decomp(m: &Mat, domain: Option<&K>) -> [Mat; 3] {
    use crate::polys::matrices::normalforms as nf;
    let (a, s, t) = nf::smith_normal_decomp(&to_domain(m, domain));
    [a, s, t].map(|m| Mat::of_dm(&m))
}

/// `invariant_factors(m, domain)`.
pub fn invariant_factors(m: &Mat, domain: Option<&K>) -> Vec<Expr> {
    let dm = to_domain(m, domain);
    let v = crate::polys::matrices::normalforms::invariant_factors(&dm);
    v.iter().map(|f| to_sympy(dm.domain(), f)).collect()
}

/// `hermite_normal_form(A, D=D, check_rank=check_rank)`.
pub fn hermite_normal_form(m: &Mat, d: Option<&Int>, check_rank: bool) -> Mat {
    use crate::polys::matrices::normalforms as nf;
    Mat::of_dm(&nf::hermite_normal_form(&m.rep.to_dm(), d, check_rank))
}

/// `M.inv_mod(m)` of a square matrix.
pub fn inv_mod(m: &Mat, modulus: &Int) -> Mat {
    let k = K::gf(modulus.clone(), false);
    let dm = catch_kind(ErrorKind::CoercionFailed, || m.rep.to_dm().convert_to(&k));
    let Some(dm) = dm else {
        raise(
            ErrorKind::ValueError,
            "inv_mod: matrix entries must be integers",
        );
    };
    let singular = || -> ! {
        raise(
            ErrorKind::NonInvertibleMatrixError,
            format!("Matrix is not invertible (mod {modulus})"),
        )
    };
    let inverse = if k.is_field() {
        catch_kind(ErrorKind::DMNonInvertibleMatrixError, || dm.inv()).unwrap_or_else(|| singular())
    } else {
        let (adj, det) = dm.adj_det();
        let inv = catch_kind(ErrorKind::NotInvertible, || k.truediv(&k.one(), &det));
        adj.scalarmul(&inv.unwrap_or_else(|| singular()), false)
    };
    Mat::of_dm(&inverse)
}
