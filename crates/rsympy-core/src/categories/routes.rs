//! The names, methods and operators of `sympy.categories` (see
//! `parsing::areas`).

use crate::containers::dict_items;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{self, Args, type_error, type_name};
use crate::parsing::namespace::NsKind;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, pair};
use crate::sets;

use super::baseclasses::{self as base, Given, is_morphism};
use super::grids;

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    eq,
    subscript,
    set_subscript,
    ..Area::NONE
};

const BASE: &str = "sympy.categories.baseclasses.";

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "builtins.isinstance"
        && let [o, Obj::Entry(e)] = args.pos.as_slice()
        && e.kind == NsKind::Type
        && e.target.starts_with(BASE)
        && args.kw.is_empty()
    {
        return Ok(Obj::Bool(
            matches!(o, Obj::Expr(x) if x.is_instance(e.target)),
        ));
    }
    if target == "builtins.str"
        && let [Obj::Inst(i)] = args.pos.as_slice()
        && let Some(s) = grids::str(i)
    {
        return Ok(Obj::str(&s));
    }
    let Some(name) = target.strip_prefix(BASE) else {
        return match target.strip_prefix("sympy.categories.diagram_drawing.") {
            Some(name) => grids::call(name, args),
            None => Err(args),
        };
    };
    Ok(match name {
        "Object" => {
            if !args.kw.is_empty() {
                not_ported("an Object with assumptions");
            }
            let [name] = args.bind(["name"], 1);
            match name.expect("required") {
                Obj::Str(n) => Obj::Expr(base::object(&n)),
                _ => type_error("name should be a string"),
            }
        }
        "Morphism" => {
            args.bind(["domain", "codomain"], 2);
            raise(
                ErrorKind::NotImplementedError,
                "Cannot instantiate Morphism.  Use derived classes instead.",
            )
        }
        "IdentityMorphism" => {
            let [domain] = args.bind(["domain"], 1);
            Obj::Expr(base::identity_morphism(&basic(domain, name)))
        }
        "NamedMorphism" => {
            let [domain, codomain, n] = args.bind(["domain", "codomain", "name"], 3);
            let n = text(&n.expect("required"));
            let (domain, codomain) = (basic(domain, name), basic(codomain, name));
            Obj::Expr(base::named_morphism(&domain, &codomain, &n))
        }
        "CompositeMorphism" => {
            args.no_more_keywords();
            Obj::Expr(composite(args.pos))
        }
        "Class" => {
            args.no_more_keywords();
            let args = args.pos.iter().map(eval::sympify_expr);
            Obj::Expr(base::class(args.collect()))
        }
        "Category" => {
            let [n, objects, diagrams] = args.bind(["name", "objects", "commutative_diagrams"], 1);
            let set = |o: Option<Obj>| o.map_or_else(s::empty_set, |o| basic(Some(o), name));
            // FiniteSet(*commutative_diagrams)
            let diagrams = match diagrams {
                Some(Obj::List(l)) => l.borrow().iter().map(eval::sympify_expr).collect(),
                d => {
                    let d = set(d);
                    if !matches!(d.cls(), C::EmptySet | C::FiniteSet) {
                        not_ported("a Category with these commutative_diagrams");
                    }
                    d.args().to_vec()
                }
            };
            Obj::Expr(base::category(
                &text(&n.expect("required")),
                &set(objects),
                diagrams,
            ))
        }
        "Diagram" => {
            args.no_more_keywords();
            let mut given = args.pos.iter().map(given);
            let premises = given.next().unwrap_or_else(|| Given::List(vec![]));
            let conclusions = given.next();
            Obj::Expr(base::diagram(&premises, conclusions.as_ref()))
        }
        _ => return Err(args),
    })
}

/// A name: a string or a Str.
fn text(o: &Obj) -> String {
    match o {
        Obj::Str(t) => t.to_string(),
        Obj::Expr(e) if e.is_cls(C::Str) => e.name().expect("a Str").to_string(),
        _ => not_ported("a name that is no string"),
    }
}

/// `CompositeMorphism(*components)`.
fn composite(components: Vec<Obj>) -> Expr {
    match components.first() {
        Some(Obj::Expr(e)) if is_morphism(e) => {}
        None => {}
        // Maybe the user has explicitly supplied a list of morphisms.
        Some(Obj::List(l)) => return composite(l.borrow().clone()),
        Some(Obj::Tuple(t)) => return composite(t.to_vec()),
        Some(Obj::Expr(e)) if e.is_cls(C::Tuple) => {
            return composite(e.args().iter().cloned().map(Obj::Expr).collect());
        }
        Some(Obj::None | Obj::Int(_)) => type_error("Value after * must be an iterable"),
        Some(o) => not_ported(format!("CompositeMorphism of a {}", type_name(o))),
    }
    let components = components.iter().map(|o| match o {
        Obj::Expr(e) => e.clone(),
        _ => type_error("All components must be morphisms."),
    });
    base::composite_morphism(&components.collect::<Vec<Expr>>())
}

/// An argument of `Diagram`: a list or a dict.
fn given(o: &Obj) -> Given {
    let morphism = |o: &Obj| match o {
        Obj::Expr(e) if is_morphism(e) => e.clone(),
        _ => not_ported("a Diagram of what are no morphisms"),
    };
    match o {
        Obj::List(l) => Given::List(l.borrow().iter().map(morphism).collect()),
        Obj::Dict(d) => {
            let d = d.borrow();
            let items = d.iter().map(|(m, p)| (morphism(m), properties(p)));
            Given::Dict(items.collect())
        }
        Obj::Expr(e) if e.is_cls(C::Dict) => {
            let items = dict_items(e).into_iter();
            Given::Dict(items.map(|(m, p)| (m, base::properties(&p))).collect())
        }
        // (what is neither is left out)
        Obj::None | Obj::Tuple(_) | Obj::Set(_) => Given::List(vec![]),
        _ => not_ported(format!("a Diagram of a {}", type_name(o))),
    }
}

/// `FiniteSet(*props) if iterable(props) else FiniteSet(props)`.
fn properties(props: &Obj) -> Expr {
    let set = |v: &[Obj]| sets::finite_set(v.iter().map(eval::sympify_expr).collect());
    match props {
        Obj::Expr(e) => base::properties(e),
        // (iterable() excludes strings)
        Obj::Str(_) | Obj::Int(_) => set(std::slice::from_ref(props)),
        Obj::List(l) => set(&l.borrow()),
        Obj::Tuple(t) => set(t),
        _ => not_ported(format!("a {} as a property", type_name(props))),
    }
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Inst(i) = obj {
        return grids::method(i, name, args);
    }
    let Obj::Expr(e) = obj else { return Err(args) };
    Ok(match (e.cls(), name) {
        (C::NamedMorphism | C::IdentityMorphism | C::CompositeMorphism, "compose") => {
            let [other] = args.bind(["other"], 1);
            Obj::Expr(composite(vec![other.expect("required"), obj.clone()]))
        }
        (C::CompositeMorphism, "flatten") => {
            let [new_name] = args.bind(["new_name"], 1);
            Obj::Expr(base::flatten(e, &text(&new_name.expect("required"))))
        }
        (C::Category, "hom") => {
            args.bind(["A", "B"], 2);
            raise(
                ErrorKind::NotImplementedError,
                "hom-sets are not implemented in Category.",
            )
        }
        (C::Category, "all_morphisms") => {
            args.bind::<0>([], 0);
            raise(
                ErrorKind::NotImplementedError,
                "Obtaining the class of morphisms is not implemented in Category.",
            )
        }
        (C::Diagram, "hom") => {
            let [a, b] = args.bind(["A", "B"], 2);
            let (p, c) = base::hom(e, &basic(a, name), &basic(b, name));
            pair(p, c)
        }
        (C::Diagram, "is_subdiagram") => {
            let [d] = args.bind(["diagram"], 1);
            Obj::Bool(base::is_subdiagram(e, &diagram(d, name)))
        }
        (C::Diagram, "subdiagram_from_objects") => {
            let [objects] = args.bind(["objects"], 1);
            Obj::Expr(base::subdiagram_from_objects(e, &basic(objects, name)))
        }
        _ => return Err(args),
    })
}

fn diagram(o: Option<Obj>, what: &str) -> Expr {
    let d = basic(o, what);
    if !d.is_cls(C::Diagram) {
        not_ported(format!("{what} of a {}", d.class_name()));
    }
    d
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    if let Obj::Inst(i) = obj {
        return grids::attribute(i, name);
    }
    let Obj::Expr(e) = obj else { return None };
    let expr = |e: &Expr| Some(Obj::Expr(e.clone()));
    match (e.cls(), name) {
        (_, "domain") if is_morphism(e) => expr(&base::domain(e)),
        (_, "codomain") if is_morphism(e) => expr(&base::codomain(e)),
        (C::NamedMorphism, "name") => Some(Obj::str(base::name(e))),
        (C::CompositeMorphism, "components") => expr(e.arg(0)),
        (C::CategoryObject, "name") => e.name().map(Obj::str),
        (C::Category, "name") => e.arg(0).name().map(Obj::str),
        (C::Category, "objects") => expr(e.arg(1)),
        (C::Category, "commutative_diagrams") => expr(e.arg(2)),
        (C::Diagram, "premises") => expr(base::premises(e)),
        (C::Diagram, "conclusions") => expr(base::conclusions(e)),
        (C::Diagram, "objects") => expr(base::objects(e)),
        _ => None,
    }
}

fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    match obj {
        Obj::Inst(i) => grids::subscript(i, index),
        _ => None,
    }
}

fn set_subscript(obj: &Obj, index: &Obj, value: &Obj) -> bool {
    matches!(obj, Obj::Inst(i) if grids::set_subscript(i, index, value))
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    match (op, a) {
        (Kind::Mult, Obj::Expr(e)) if is_morphism(e) => {
            Some(Obj::Expr(composite(vec![b.clone(), a.clone()])))
        }
        _ => None,
    }
}

/// `Basic.__eq__`: by the class and the args. (An Object's
/// `_hashable_content` is its name.)
fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let ours = |e: &Expr| e.info().path.starts_with(BASE);
    match (a, b) {
        (Obj::Expr(x), Obj::Expr(y)) if ours(x) || ours(y) => Some(x == y),
        _ => None,
    }
}
