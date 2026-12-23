//! `sympy.categories.baseclasses`.

use crate::construct::raw;
use crate::containers::{dict, dict_get, dict_items, dict_keys, tuple};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::py::PyDict;
use crate::sets;
use crate::symbol;

/// `Object(name)`: an object of a category, a kind of Symbol.
pub fn object(name: &str) -> Expr {
    symbol::of_class(C::CategoryObject, name, &[])
}

/// `isinstance(m, Morphism)`.
pub fn is_morphism(m: &Expr) -> bool {
    matches!(
        m.cls(),
        C::NamedMorphism | C::IdentityMorphism | C::CompositeMorphism
    )
}

/// `IdentityMorphism(domain)`.
pub fn identity_morphism(domain: &Expr) -> Expr {
    raw(C::IdentityMorphism, vec![domain.clone()])
}

/// `NamedMorphism(domain, codomain, name)`.
pub fn named_morphism(domain: &Expr, codomain: &Expr, name: &str) -> Expr {
    if name.is_empty() {
        raise(ErrorKind::ValueError, "Empty morphism names not allowed.");
    }
    raw(
        C::NamedMorphism,
        vec![domain.clone(), codomain.clone(), symbol::str_(name)],
    )
}

/// `m.name` of a named morphism.
pub fn name(m: &Expr) -> &str {
    m.arg(2).name().expect("a Str")
}

/// `CompositeMorphism(*components)`: the components in the order in which
/// they are applied. An identity is left out; what remains of one component
/// is that component.
pub fn composite_morphism(components: &[Expr]) -> Expr {
    fn add_morphism(t: &mut Vec<Expr>, m: &Expr) {
        match m.cls() {
            C::CompositeMorphism => t.extend(self::components(m).iter().cloned()),
            C::IdentityMorphism => {}
            _ => t.push(m.clone()),
        }
    }
    let mut normalised = Vec::new();
    for w in components.windows(2) {
        let (current, following) = (&w[0], &w[1]);
        if !is_morphism(current) || !is_morphism(following) {
            raise(ErrorKind::TypeError, "All components must be morphisms.");
        }
        if codomain(current) != domain(following) {
            raise(ErrorKind::ValueError, "Uncomposable morphisms.");
        }
        add_morphism(&mut normalised, current);
    }
    let Some(last) = components.last() else {
        raise(ErrorKind::IndexError, "tuple index out of range");
    };
    add_morphism(&mut normalised, last);
    match normalised.len() {
        // (only identities: each is the identity of one object)
        0 => components[0].clone(),
        1 => normalised.pop().expect("one"),
        _ => raw(C::CompositeMorphism, vec![tuple(normalised)]),
    }
}

/// `m.components` of a composite morphism.
pub fn components(m: &Expr) -> &[Expr] {
    m.arg(0).args()
}

/// `m.domain`.
pub fn domain(m: &Expr) -> Expr {
    match m.cls() {
        C::CompositeMorphism => domain(&components(m)[0]),
        C::NamedMorphism | C::IdentityMorphism => m.arg(0).clone(),
        _ => no_attribute(m, "domain"),
    }
}

/// `m.codomain`.
pub fn codomain(m: &Expr) -> Expr {
    match m.cls() {
        C::CompositeMorphism => codomain(components(m).last().expect("two or more")),
        C::NamedMorphism => m.arg(1).clone(),
        C::IdentityMorphism => m.arg(0).clone(),
        _ => no_attribute(m, "codomain"),
    }
}

fn no_attribute(m: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", m.class_name()),
    )
}

/// `m.compose(other)`, `m * other`: first `other`, then `m`.
pub fn compose(m: &Expr, other: &Expr) -> Expr {
    composite_morphism(&[other.clone(), m.clone()])
}

/// `m.flatten(new_name)` of a composite morphism.
pub fn flatten(m: &Expr, new_name: &str) -> Expr {
    named_morphism(&domain(m), &codomain(m), new_name)
}

/// `Class(*args)`: `Basic.__new__`, which checks nothing.
pub fn class(args: Vec<Expr>) -> Expr {
    raw(C::CategoryClass, args)
}

/// `Category(name, objects, commutative_diagrams)`, `objects` a set and
/// the diagrams the items of another.
pub fn category(name: &str, objects: &Expr, commutative_diagrams: Vec<Expr>) -> Expr {
    if name.is_empty() {
        raise(
            ErrorKind::ValueError,
            "A Category cannot have an empty name.",
        );
    }
    let objects = if objects.is_cls(C::CategoryClass) {
        objects.clone()
    } else {
        class(vec![objects.clone()])
    };
    raw(
        C::Category,
        vec![
            symbol::str_(name),
            objects,
            sets::finite_set(commutative_diagrams),
        ],
    )
}

/// A `dict` of morphisms and their properties, a set each.
pub type Morphisms = PyDict<Expr, Expr>;

fn union(a: &Expr, b: &Expr) -> Expr {
    sets::union(vec![a.clone(), b.clone()])
}

/// `Diagram._set_dict_union(dictionary, key, value)`: whether the key was
/// there.
fn set_dict_union(dictionary: &mut Morphisms, key: Expr, value: &Expr) -> bool {
    match dictionary.get_mut(&key) {
        Some(v) => {
            *v = union(v, value);
            true
        }
        None => {
            dictionary.insert(key, value.clone());
            false
        }
    }
}

/// `Diagram._add_morphism_closure(morphisms, morphism, props, ...)`: adds a
/// morphism, and its compositions with those that are there.
fn add_morphism_closure(
    morphisms: &mut Morphisms,
    morphism: &Expr,
    props: &Expr,
    add_identities: bool,
    recurse_composites: bool,
) {
    if set_dict_union(morphisms, morphism.clone(), props) {
        return;
    }
    let empty = s::empty_set();
    if morphism.is_cls(C::IdentityMorphism) {
        // `if props`: an empty set has the length 0
        if !props.is_cls(C::EmptySet) {
            raise(
                ErrorKind::ValueError,
                "Instances of IdentityMorphism cannot have properties.",
            );
        }
        return;
    }
    if add_identities {
        set_dict_union(morphisms, identity_morphism(&domain(morphism)), &empty);
        set_dict_union(morphisms, identity_morphism(&codomain(morphism)), &empty);
    }
    let there: Vec<(Expr, Expr)> = morphisms
        .iter()
        .map(|(m, p)| (m.clone(), p.clone()))
        .collect();
    for (existing, existing_props) in there {
        let new_props = sets::intersection(vec![existing_props, props.clone()]);
        if domain(morphism) == codomain(&existing) {
            let left = compose(morphism, &existing);
            set_dict_union(morphisms, left, &new_props);
        }
        if codomain(morphism) == domain(&existing) {
            let right = compose(&existing, morphism);
            set_dict_union(morphisms, right, &new_props);
        }
    }
    if morphism.is_cls(C::CompositeMorphism) && recurse_composites {
        for component in components(morphism) {
            add_morphism_closure(morphisms, component, &empty, add_identities, true);
        }
    }
}

/// `sympify(set.contains(x)) is S.true`.
fn surely_contains(set: &Expr, x: &Expr) -> bool {
    sets::contains(set, x).is_cls(C::BooleanTrue)
}

/// `x in set`.
fn is_in(set: &Expr, x: &Expr) -> bool {
    match sets::contains(set, x).cls() {
        C::BooleanTrue => true,
        C::BooleanFalse => false,
        _ => raise(ErrorKind::TypeError, "did not evaluate to a bool: None"),
    }
}

/// An argument of [`diagram`].
pub enum Given {
    /// A list of morphisms, which have no properties.
    List(Vec<Expr>),
    /// A dict from morphisms to the sets of their properties.
    Dict(Vec<(Expr, Expr)>),
}

/// `Diagram(premises, conclusions)`.
pub fn diagram(premises: &Given, conclusions: Option<&Given>) -> Expr {
    let mut given: Morphisms = PyDict::new();
    let mut found: Morphisms = PyDict::new();
    let mut objects = s::empty_set();
    let empty = s::empty_set();
    let mut premise = |morphism: &Expr, props: &Expr| {
        let ends = sets::finite_set(vec![domain(morphism), codomain(morphism)]);
        objects = union(&objects, &ends);
        add_morphism_closure(&mut given, morphism, props, true, true);
    };
    match premises {
        Given::List(v) => v.iter().for_each(|m| premise(m, &empty)),
        Given::Dict(d) => d.iter().for_each(|(m, p)| premise(m, p)),
    }
    match conclusions {
        None => {}
        Some(Given::List(v)) => {
            for m in v {
                if surely_contains(&objects, &domain(m)) && surely_contains(&objects, &codomain(m))
                {
                    add_morphism_closure(&mut found, m, &empty, false, false);
                }
            }
        }
        Some(Given::Dict(d)) => {
            for (m, props) in d {
                if is_in(&objects, &domain(m)) && is_in(&objects, &codomain(m)) {
                    add_morphism_closure(&mut found, m, props, false, false);
                }
            }
        }
    }
    raw(
        C::Diagram,
        vec![sympy_dict(&given), sympy_dict(&found), objects],
    )
}

/// `Dict(d)`.
fn sympy_dict(d: &Morphisms) -> Expr {
    let items = d.iter().map(|(k, v)| tuple(vec![k.clone(), v.clone()]));
    dict(items.collect())
}

/// `d.premises`.
pub fn premises(d: &Expr) -> &Expr {
    d.arg(0)
}

/// `d.conclusions`.
pub fn conclusions(d: &Expr) -> &Expr {
    d.arg(1)
}

/// `d.objects` of a diagram.
pub fn objects(d: &Expr) -> &Expr {
    d.arg(2)
}

/// `d.hom(A, B)`: the premises and the conclusions from `A` to `B`.
pub fn hom(d: &Expr, a: &Expr, b: &Expr) -> (Expr, Expr) {
    let between = |morphisms: &Expr| {
        dict_keys(morphisms)
            .into_iter()
            .filter(|m| domain(m) == *a && codomain(m) == *b)
            .fold(s::empty_set(), |set, m| {
                union(&set, &sets::finite_set(vec![m]))
            })
    };
    (between(premises(d)), between(conclusions(d)))
}

/// `d.is_subdiagram(diagram)`: whether `diagram` is one of `d`.
pub fn is_subdiagram(d: &Expr, diagram: &Expr) -> bool {
    let within = |all: &Expr, some: &Expr| {
        dict_items(some)
            .iter()
            .all(|(m, props)| dict_get(all, m).as_ref() == Some(props))
    };
    within(premises(d), premises(diagram)) && within(conclusions(d), conclusions(diagram))
}

/// `d.subdiagram_from_objects(objects)`.
pub fn subdiagram_from_objects(d: &Expr, objects: &Expr) -> Expr {
    if sets::is_subset(objects, self::objects(d)) != Some(true) {
        raise(
            ErrorKind::ValueError,
            "Supplied objects should all belong to the diagram.",
        );
    }
    let within = |morphisms: &Expr| {
        let items = dict_items(morphisms).into_iter().filter(|(m, _)| {
            surely_contains(objects, &domain(m)) && surely_contains(objects, &codomain(m))
        });
        // (Diagram gives each set of properties to FiniteSet again)
        Given::Dict(items.collect())
    };
    diagram(&within(premises(d)), Some(&within(conclusions(d))))
}

/// `FiniteSet(*props) if iterable(props) else FiniteSet(props)` for a SymPy
/// object.
pub fn properties(props: &Expr) -> Expr {
    match props.cls() {
        C::EmptySet | C::FiniteSet | C::Tuple => sets::finite_set(props.args().to_vec()),
        C::Symbol | C::CategoryObject => sets::finite_set(vec![props.clone()]),
        _ => not_ported(format!("a {} as a property", props.class_name())),
    }
}
