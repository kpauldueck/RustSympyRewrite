//! The printers for modules, ideals, homomorphisms and the older rings of
//! `sympy.polys`, and for prime ideals of number fields.

use super::latex::LatexPrinter;
use super::obj_from_py;
use super::pretty::{Item, PrettyPrinter, SEQ, Seq};
use super::repr::ReprPrinter;
use super::stringpict::Pict;
use crate::error::{ErrorKind, raise};
use crate::parsing::pyop::P;
use crate::parsing::{Obj, numberfields, routes_agca, routes_modules};

const FRACTION_FIELD: &str = "sympy.polys.domains.old_fractionfield.FractionField";

/// The part of a printer's method name after `_print_`.
#[derive(Clone, Copy)]
enum Kind {
    FreeModule,
    FreeModuleElement,
    SubModule,
    SubQuotientModule,
    Ideal,
    QuotientRing,
    QuotientRingElement,
    QuotientModuleElement,
    QuotientModule,
    Homomorphism,
    OldRing,
    PrimeIdeal,
    /// `DMP` and `DMF`, whose methods ask for a ring that they do not have.
    Dense,
}

/// The class of `o`, if this module or `str(o)` prints it.
fn class(o: &Obj) -> Option<&str> {
    let path = match o {
        Obj::Py(p) => p.class(),
        Obj::Inst(i) => i.path(),
        Obj::Dmp(_) => return Some("DMP_Python"),
        _ => return None,
    };
    let ours = routes_modules::is_class(path)
        || routes_agca::is_class(path)
        || routes_agca::is_ring(path)
        || numberfields::is_class(path)
        || path == routes_agca::DMF;
    ours.then(|| path.rsplit('.').next().unwrap_or_default())
}

pub(super) fn is_ours(o: &Obj) -> bool {
    class(o).is_some()
}

fn kind(o: &Obj) -> Option<Kind> {
    Some(match class(o)? {
        "FreeModule" | "FreeModulePolyRing" | "FreeModuleQuotientRing" => Kind::FreeModule,
        "FreeModuleElement" => Kind::FreeModuleElement,
        "SubModulePolyRing" | "SubModuleQuotientRing" => Kind::SubModule,
        "SubQuotientModule" => Kind::SubQuotientModule,
        "ModuleImplementedIdeal" => Kind::Ideal,
        "QuotientRing" => Kind::QuotientRing,
        "QuotientRingElement" => Kind::QuotientRingElement,
        "QuotientModuleElement" => Kind::QuotientModuleElement,
        "QuotientModule" => Kind::QuotientModule,
        "FreeModuleHomomorphism" | "SubModuleHomomorphism" => Kind::Homomorphism,
        "GlobalPolynomialRing" | "GeneralizedPolynomialRing" => Kind::OldRing,
        "PrimeIdeal" => Kind::PrimeIdeal,
        "DMP_Python" | "DMF" => Kind::Dense,
        _ => return None,
    })
}

/// `[ring.to_sympy(x) for x in v]`
fn sympy_items(ring: &P, v: &P) -> Vec<P> {
    let v = v.items();
    v.iter().map(|x| ring.m("to_sympy", &[x])).collect()
}

/// `[ring.to_sympy(x) for [x] in ideal._module.gens]`
fn ideal_gens(o: &P) -> Vec<P> {
    let gens = o.a("_module").a("gens").items();
    let ring = o.a("ring");
    gens.iter()
        .map(|g| ring.m("to_sympy", &[&g.at(0)]))
        .collect()
}

fn no_ring(o: &Obj) -> ! {
    let class = class(o).unwrap_or_default();
    raise(
        ErrorKind::AttributeError,
        format!("'{class}' object has no attribute 'ring'"),
    )
}

impl LatexPrinter {
    fn part(&self, o: &P) -> String {
        self.print_obj(&obj_from_py(&o.0))
    }

    pub(super) fn print_module(&self, o: &Obj) -> String {
        // (`emptyPrinter`)
        let Some(kind) = kind(o) else {
            if matches!(o, Obj::Inst(i) if i.is(FRACTION_FIELD)) {
                // _print_FractionField
                let o = P(o.clone());
                let symbols = o.a("symbols").items();
                let symbols: Vec<String> = symbols.iter().map(|x| self.part(x)).collect();
                let domain = self.part(&o.a("domain"));
                return format!(r"{domain}\left({}\right)", symbols.join(", "));
            }
            return self.print_obj(&super::Obj::Str(P(o.clone()).text(false)));
        };
        let py = o;
        let o = P(o.clone());
        let part = |name: &str| self.part(&o.a(name));
        let curly = |v: Vec<P>| {
            let v: Vec<String> = v.iter().map(|x| format!("{{{}}}", self.part(x))).collect();
            v.join(",")
        };
        let angle = |s: String| format!(r"\left\langle {s} \right\rangle");
        let row = |s: String| format!(r"\left[ {s} \right]");
        match kind {
            Kind::FreeModule => format!("{{{}}}^{{{}}}", part("ring"), part("rank")),
            Kind::FreeModuleElement => row(curly(o.items())),
            Kind::SubModule => {
                let ring = o.a("ring");
                let gens = o.a("gens").items();
                let gens = gens
                    .iter()
                    .map(|g| format!("{{{}}}", row(curly(sympy_items(&ring, g)))));
                angle(gens.collect::<Vec<_>>().join(","))
            }
            Kind::SubQuotientModule => angle(curly(o.a("gens").items())),
            Kind::Ideal => angle(curly(ideal_gens(&o))),
            Kind::QuotientRing => {
                format!(r"\frac{{{}}}{{{}}}", part("ring"), part("base_ideal"))
            }
            Kind::QuotientRingElement => {
                let ring = o.a("ring");
                let x = self.part(&ring.m("to_sympy", &[&o]));
                format!("{{{x}}} + {{{}}}", self.part(&ring.a("base_ideal")))
            }
            Kind::QuotientModuleElement => {
                let module = o.a("module");
                let data = row(curly(sympy_items(&module.a("ring"), &o.a("data"))));
                let killed = self.part(&module.a("killed_module"));
                format!("{{{data}}} + {{{killed}}}")
            }
            Kind::QuotientModule => {
                format!(r"\frac{{{}}}{{{}}}", part("base"), part("killed_module"))
            }
            Kind::Homomorphism => {
                let matrix = self.part(&o.m("_sympy_matrix", &[]));
                let (from, to) = (part("domain"), part("codomain"));
                format!(r"{{{matrix}}} : {{{from}}} \to {{{to}}}")
            }
            Kind::OldRing => {
                let symbols = o.a("symbols").items();
                let symbols: Vec<String> = symbols.iter().map(|x| self.part(x)).collect();
                let inv = if o.a("is_Poly").truth() {
                    ""
                } else {
                    "S_<^{-1}"
                };
                let symbols = symbols.join(", ");
                format!(r"{inv}{}\left[{symbols}\right]", part("domain"))
            }
            Kind::PrimeIdeal => {
                let p = part("p");
                if o.a("is_inert").truth() {
                    return format!(r"\left({p}\right)");
                }
                let alpha = self.part(&o.a("alpha").m("as_expr", &[]));
                format!(r"\left({p}, {alpha}\right)")
            }
            Kind::Dense => no_ring(py),
        }
    }
}

impl PrettyPrinter {
    fn part(&self, o: &P) -> Pict {
        self.print_obj(&obj_from_py(&o.0))
    }

    pub(super) fn print_module(&self, o: &Obj) -> Pict {
        let py = o;
        let o = P(o.clone());
        let Some(kind) = kind(py) else {
            if matches!(py, Obj::Inst(i) if i.is(FRACTION_FIELD)) {
                // (`_print_FractionField` reads it)
                raise(
                    ErrorKind::AttributeError,
                    "'FractionField' object has no attribute 'order'",
                );
            }
            return Pict::from(o.text(false));
        };
        let part = |name: &str| self.part(&o.a(name));
        let between = |v: Vec<P>, left, right| {
            let v = v.iter().map(|x| Item::P(self.part(x))).collect();
            self.print_seq(v, &Seq { left, right, ..SEQ })
        };
        let sum = |a: Pict, b: Pict| Pict::add(self.sym, vec![a, b]);
        match kind {
            Kind::FreeModule => part("ring").pow(self.sym, &part("rank")),
            Kind::FreeModuleElement => between(o.items(), "[", "]"),
            // (the gens of a SubQuotientModule are not iterable)
            Kind::SubModule | Kind::SubQuotientModule => {
                let ring = o.a("ring");
                let gens = o.a("gens").items();
                let gens = gens.iter().map(|g| P::from(sympy_items(&ring, g)));
                between(gens.collect(), "<", ">")
            }
            Kind::Ideal => between(ideal_gens(&o), "<", ">"),
            Kind::QuotientRing => part("ring").div(self.sym, &part("base_ideal")),
            Kind::QuotientRingElement => {
                let ring = o.a("ring");
                let x = self.part(&ring.m("to_sympy", &[&o]));
                sum(x, self.part(&ring.a("base_ideal")))
            }
            Kind::QuotientModuleElement => {
                sum(part("data"), self.part(&o.a("module").a("killed_module")))
            }
            Kind::QuotientModule => part("base").div(self.sym, &part("killed_module")),
            Kind::Homomorphism => {
                let matrix = self.part(&o.m("_sympy_matrix", &[]));
                let baseline = matrix.height() / 2;
                let arrow = format!(" {}> ", self.sym.hobj("-", 2));
                Pict::next(vec![
                    matrix.base(baseline),
                    Pict::from(" : "),
                    part("domain"),
                    Pict::from(arrow),
                    part("codomain"),
                ])
            }
            Kind::OldRing => {
                let mut v: Vec<Item<'_>> = (o.a("symbols").items().iter())
                    .map(|x| Item::P(self.part(x)))
                    .collect();
                let order = o.a("order").text(false);
                if order != o.a("default_order").text(false) {
                    v.push(Item::P(Pict::from(format!("order={order}"))));
                }
                let how = Seq {
                    left: "[",
                    right: "]",
                    ..SEQ
                };
                self.print_seq(v, &how).left(part("domain"))
            }
            Kind::PrimeIdeal => Pict::from(o.text(false)),
            Kind::Dense => no_ring(py),
        }
    }
}

impl ReprPrinter {
    /// `_print_PolynomialRingBase`; `None` for the other classes.
    pub(super) fn print_old_ring(&self, o: &Obj) -> Option<String> {
        let Kind::OldRing = kind(o)? else {
            return None;
        };
        let class = class(o)?;
        let o = P(o.clone());
        let part = |o: &P| self.print_obj(&obj_from_py(&o.0));
        let gens: Vec<String> = o.a("gens").items().iter().map(part).collect();
        // (an order is not equal to the name of the default one)
        let order = o.a("order").text(false);
        let order = match order == o.a("default_order").text(false) {
            true => String::new(),
            false => format!(", order={order}"),
        };
        let domain = part(&o.a("domain"));
        Some(format!("{class}({domain}, {}{order})", gens.join(", ")))
    }
}
