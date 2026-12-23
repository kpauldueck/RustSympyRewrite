//! `sympy.polys.constructor`: the domain a list of coefficients lies in.

use rsympy_poly::{Dom, El, FracElem};

use crate::compare::ordered;
use crate::evalf::pure_complex;
use crate::expr::Expr;
use crate::ops;

use super::domains::{algebraic_field_of, ex_domain, ex_el, frac_field, from_sympy, poly_ring};
use super::numberfields::primitive_element_ex;
use super::options::{Extension, Options};
use super::polyutils::{Rep, parallel_dict_from_expr};

/// What the coefficients are made of.
#[derive(Default)]
struct Kinds {
    rationals: bool,
    floats: bool,
    complexes: bool,
    prec: Option<i64>,
}

impl Kinds {
    /// Counts a Float.
    fn float(&mut self, c: &Expr) {
        let prec = c.as_float().expect("a Float").1;
        self.floats = true;
        self.prec = Some(self.prec.map_or(prec, |p| p.max(prec)));
    }

    /// Counts a coefficient `x + I*y`.
    fn complex(&mut self, x: &Expr, y: &Expr) {
        self.complexes = true;
        if x.is_Rational() && y.is_Rational() {
            if !(x.is_Integer() && y.is_Integer()) {
                self.rationals = true;
            }
        } else {
            self.floats = true;
            for part in [x, y] {
                if part.is_Float() {
                    self.float(part);
                }
            }
        }
    }

    fn domain(&self, field: bool) -> Dom {
        let prec = self.prec.unwrap_or(53);
        match (self.floats, self.complexes) {
            (true, true) => Dom::CC(prec),
            (true, false) => Dom::RR(prec),
            (false, true) if self.rationals || field => Dom::QQI,
            (false, true) => Dom::ZZI,
            (false, false) if self.rationals || field => Dom::QQ,
            (false, false) => Dom::ZZ,
        }
    }
}

/// `_construct_simple` gives a domain, `False` or `None`.
enum Simple {
    Found(Dom, Vec<El>),
    False,
    None,
}

/// `_construct_simple(coeffs, opt)`.
fn construct_simple(coeffs: &[Expr], opt: &Options) -> Simple {
    let mut kinds = Kinds::default();
    let mut algebraics = false;
    let extension = opt.extension == Some(Extension::True);
    for c in coeffs {
        if c.is_Rational() {
            kinds.rationals |= !c.is_Integer();
        } else if c.is_Float() {
            if algebraics {
                // there are no exact algebraics and floats together
                return Simple::False;
            }
            kinds.float(c);
        } else if let Some((x, y)) = pure_complex(c, false) {
            kinds.complex(&x, &y);
        } else if extension && c.is_number() && c.is_algebraic() == Some(true) {
            if kinds.floats {
                return Simple::False;
            }
            algebraics = true;
        } else {
            // this is a composite domain, e.g. ZZ[X], EX
            return Simple::None;
        }
    }
    if algebraics {
        let (d, v) = construct_algebraic(coeffs);
        return Simple::Found(d, v);
    }
    let d = kinds.domain(opt.field == Some(true));
    let v = coeffs.iter().map(|c| from_sympy(&d, c)).collect();
    Simple::Found(d, v)
}

/// `_construct_algebraic(coeffs, opt)`.
fn construct_algebraic(coeffs: &[Expr]) -> (Dom, Vec<El>) {
    fn extensions(args: &[Expr], exts: &mut Vec<Expr>) {
        for a in args {
            if a.is_Rational() {
            } else if a.is_Add() || a.is_Mul() {
                extensions(a.args(), exts);
            } else if !exts.contains(a) {
                exts.push(a.clone());
            }
        }
    }
    fn convert(k: &Dom, exts: &[Expr], reps: &[El], a: &Expr) -> El {
        let each = |a: &Expr| -> Vec<El> {
            let v = a.args().iter();
            v.map(|b| convert(k, exts, reps, b)).collect()
        };
        if a.is_Rational() {
            k.convert(&from_sympy(&Dom::QQ, a), &Dom::QQ)
        } else if a.is_Add() {
            each(a).iter().fold(k.zero(), |s, b| k.add(&s, b))
        } else if a.is_Mul() {
            let v = each(a).into_iter();
            v.reduce(|p, b| k.mul(&p, &b)).expect("args")
        } else {
            reps[exts.iter().position(|e| e == a).expect("found")].clone()
        }
    }
    let mut exts = Vec::new();
    extensions(coeffs, &mut exts);
    let exts = ordered(exts);
    let x = crate::symbol::dummy(Some("x"), &[]);
    let (g, span, h) = primitive_element_ex(&exts, &x);
    let terms = span.iter().zip(&exts).map(|(c, e)| Expr::integer(*c) * e);
    let root = terms.fold(crate::numbers::s::zero(), |t, e| t + e);
    let d = algebraic_field_of(g.rep.convert(&Dom::QQ).rep, &root);
    let reps: Vec<El> = h.into_iter().map(El::Alg).collect();
    let v = coeffs
        .iter()
        .map(|c| convert(&d, &exts, &reps, c))
        .collect();
    (d, v)
}

/// `_construct_composite(coeffs, opt)`.
fn construct_composite(coeffs: &[Expr], opt: &Options) -> Option<(Dom, Vec<El>)> {
    let (numers, denoms): (Vec<Expr>, Vec<Expr>) = coeffs.iter().map(Expr::as_numer_denom).unzip();
    let k = numers.len();
    let all: Vec<Expr> = numers.into_iter().chain(denoms).collect();
    let (mut polys, popt) = parallel_dict_from_expr(&all, &Options::default());
    let gens = popt.gens;
    if gens.is_empty() {
        return None;
    }
    if opt.composite.is_none() {
        // generators are number-like so lets better use EX
        if gens
            .iter()
            .any(|g| g.is_number() && g.is_algebraic() == Some(true))
        {
            return None;
        }
        let mut symbols: Vec<Expr> = Vec::new();
        for g in &gens {
            let own = g.free_symbols();
            // there could be algebraic relations between generators
            if own.iter().any(|x| symbols.contains(x)) {
                return None;
            }
            symbols.extend(own);
        }
    }
    let zeros = vec![0; gens.len()];
    let denoms = polys.split_off(k);
    let mut numers = polys;
    let fractions = opt.field == Some(true)
        || denoms
            .iter()
            .any(|d| d.len() > 1 || d.get(&zeros).is_none());
    if !fractions {
        for (n, d) in numers.iter_mut().zip(&denoms) {
            let d = d.get(&zeros).expect("a constant");
            let mut new = Rep::new();
            for (m, c) in n.iter() {
                new.insert(m.clone(), ops::div(c, d));
            }
            *n = new;
        }
    }
    let mut kinds = Kinds::default();
    let used: &[Rep] = if fractions { &denoms } else { &[] };
    for c in numers
        .iter()
        .chain(used)
        .flat_map(|p| p.iter().map(|(_, c)| c))
    {
        if c.is_Rational() {
            kinds.rationals |= !c.is_Integer();
        } else if c.is_Float() {
            kinds.float(c);
        } else if let Some((x, y)) = pure_complex(c, false) {
            kinds.complex(&x, &y);
        }
    }
    let ground = kinds.domain(false);
    let domain = if fractions {
        frac_field(&ground, &gens)
    } else {
        poly_ring(&ground, &gens)
    };
    let (Dom::Poly(ring) | Dom::Frac(ring)) = &domain else {
        unreachable!("a composite domain")
    };
    let poly =
        |rep: &Rep| ring.from_terms(rep.iter().map(|(m, c)| (m.clone(), from_sympy(&ground, c))));
    let v = numers
        .iter()
        .zip(&denoms)
        .map(|(n, d)| {
            if fractions {
                El::Frac(Box::new(FracElem::new(&poly(n), &poly(d))))
            } else {
                El::Poly(Box::new(poly(n)))
            }
        })
        .collect();
    Some((domain, v))
}

/// `construct_domain(coeffs, **args)`; only `field`, `composite` and
/// `extension` of the options count.
pub fn construct_domain(coeffs: &[Expr], opt: &Options) -> (Dom, Vec<El>) {
    match construct_simple(coeffs, opt) {
        Simple::Found(d, v) => return (d, v),
        Simple::False => {}
        Simple::None => {
            if opt.composite != Some(false)
                && let Some(r) = construct_composite(coeffs, opt)
            {
                return r;
            }
        }
    }
    (ex_domain(), coeffs.iter().map(ex_el).collect())
}
