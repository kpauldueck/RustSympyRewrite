//! `sympy.polys.polymatrix`: matrices of polynomials, a class over
//! `DomainMatrix`. Written over [`P`], as the module is a program on
//! `DomainMatrix` and `Poly` objects.

use std::rc::Rc;

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::polys::Poly;
use crate::polys::options::{self, Options};
use crate::polys::polytools::parallel_poly_from_expr;

use super::dispatch;
use super::eval::{self, Args, sympify_expr, type_error};
use super::instance::{Inst, Instance};
use super::protocol::{ObjectArea, not_implemented};
use super::pyobj::Obj;
use super::pyop::{P, call_path, slice, tuple};

pub(super) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.polys.polymatrix.",
    method,
    property,
    class_method,
    ..ObjectArea::NONE
};

const PATH: &str = "sympy.polys.polymatrix.MutablePolyDenseMatrix";
const DM: &str = "sympy.polys.matrices.domainmatrix.DomainMatrix";
const SCALAR: &str = "sympy.polys.matrices.domainscalar.DomainScalar";

fn dm(obj: &Rc<Inst>) -> P {
    P(obj.attr("_dm"))
}

fn ring(obj: &Rc<Inst>) -> P {
    P(obj.attr("ring"))
}

fn other(o: &Obj) -> Option<&Rc<Inst>> {
    match o {
        Obj::Inst(i) if i.is_instance(PATH) => Some(i),
        _ => None,
    }
}

/// `K[gens]`
fn poly_ring(k: &P, gens: &P) -> P {
    let gens = match &gens.0 {
        Obj::Tuple(_) | Obj::List(_) => gens.items(),
        _ => vec![gens.clone()],
    };
    k.m("poly_ring", &gens.iter().collect::<Vec<_>>())
}

/// `cls.from_dm(dm)`
fn from_dm(dm: &P) -> P {
    let dm = dm.m("to_sparse", &[]);
    let r = dm.a("domain");
    if !matches!(&r.0, Obj::Domain(rsympy_poly::Dom::Poly(_))) {
        raise(ErrorKind::AttributeError, "no attribute 'domain'");
    }
    P(Obj::Inst(Instance::new(
        PATH,
        Obj::None,
        vec![
            ("_dm", dm.0.clone()),
            ("ring", r.0.clone()),
            ("domain", r.a("domain").0),
            ("gens", r.a("symbols").0),
        ],
    )))
}

fn class() -> P {
    P(dispatch::object(PATH, true))
}

/// `cls(*args, ring=ring)`
fn new(args: Vec<Obj>, ring: Option<Obj>) -> P {
    let ring = ring.filter(|r| !matches!(r, Obj::None));
    let int = |o: Option<&Obj>| match o {
        Some(Obj::Int(n)) => n.as_i64(),
        _ => None,
    };
    let (rows, cols, items, mut gens);
    if args.is_empty() {
        if ring.is_none() {
            type_error("The ring needs to be specified for an empty PolyMatrix");
        }
        (rows, cols, items, gens) = (0, 0, vec![], vec![]);
    } else if let Obj::List(l) = &args[0] {
        let l = l.borrow();
        gens = args[1..].to_vec();
        match l.first() {
            None => (rows, cols, items) = (0, 0, vec![]),
            Some(first @ (Obj::List(_) | Obj::Tuple(_))) => {
                rows = l.len() as i64;
                cols = dispatch::iterate(first).len() as i64;
                items = l.iter().flat_map(dispatch::iterate).collect();
            }
            Some(_) => (rows, cols, items) = (l.len() as i64, 1, l.clone()),
        }
    } else if let (Some(r), Some(c), Some(third)) =
        (int(args.first()), int(args.get(1)), args.get(2))
    {
        (rows, cols) = (r, c);
        gens = args[3..].to_vec();
        items = match third {
            Obj::List(l) => l.borrow().clone(),
            f @ (Obj::Lambda(_) | Obj::Method(_)) => (0..r)
                .flat_map(|i| (0..c).map(move |j| (i, j)))
                .map(|(i, j)| eval::call(f, vec![P::from(i).0, P::from(j).0], vec![]))
                .collect(),
            _ => type_error("Invalid arguments"),
        };
    } else {
        type_error("Invalid arguments");
    }
    if let [Obj::Tuple(t)] = &gens[..] {
        gens = t.to_vec();
    }
    from_list(rows, cols, items, gens, ring)
}

/// `cls.from_list(rows, cols, items, gens, ring)`
fn from_list(rows: i64, cols: i64, items: Vec<Obj>, gens: Vec<Obj>, ring: Option<Obj>) -> P {
    let mut items: Vec<_> = items.iter().map(sympify_expr).collect();
    let polys = |v: &[crate::expr::Expr]| -> Option<Vec<Poly>> {
        v.iter().map(|e| Poly::of(e).cloned()).collect()
    };
    let mut made = polys(&items).filter(|v| !v.is_empty());
    let of = |k: &rsympy_poly::Dom, gens: &[crate::expr::Expr]| {
        let gens = gens.iter().map(|g| Obj::Expr(g.clone())).collect();
        poly_ring(&P(Obj::Domain(k.clone())), &P(Obj::tuple(gens)))
    };
    let ring = match ring {
        Some(r @ Obj::Str(_)) => P(Obj::Domain(options::domain(&r))),
        Some(r) => P(r),
        None => match &made {
            Some(v) => {
                let mut p = v[0].clone();
                for p2 in &v[1..] {
                    p = p.unify(p2).0;
                }
                of(p.dom(), &p.gens)
            }
            None => {
                let field = vec![("field".to_string(), Obj::Bool(true))];
                let opt = Options::build(&[Obj::tuple(gens)], &field);
                let (v, opt) = parallel_poly_from_expr(&items, &opt).unwrap_or_else(|e| e.raise());
                let ring = of(opt.dom(), &opt.gens);
                items = v.iter().map(Poly::expr).collect();
                made = Some(v);
                ring
            }
        },
    };
    let elements: Vec<P> = match made {
        Some(v) => {
            let Obj::Domain(rsympy_poly::Dom::Poly(r)) = &ring.0 else {
                not_ported("a PolyMatrix over this ring");
            };
            let symbols: Vec<_> = (ring.a("symbols").items().iter())
                .map(|s| sympify_expr(&s.0))
                .collect();
            let zero = Poly::with_domain(&crate::numbers::s::zero(), &symbols, &r.domain);
            v.iter()
                .map(|p| {
                    let p = p.unify(&zero).0;
                    if p.gens.len() != symbols.len() {
                        not_ported("a Poly with more generators than the PolyMatrix");
                    }
                    let list = P(Obj::Dmp(Rc::new(p.rep.clone()))).m("to_list", &[]);
                    ring.a("ring").m("from_list", &[&list])
                })
                .collect()
        }
        None => (items.iter())
            .map(|e| {
                let e = Poly::of(e).map_or_else(|| e.clone(), Poly::as_expr);
                ring.m("from_sympy", &[&P::from(e)])
            })
            .collect(),
    };
    let row = |i: i64| -> P {
        let at = |j: i64| match elements.get((i * cols + j) as usize) {
            Some(e) => e.clone(),
            None => raise(ErrorKind::IndexError, "list index out of range"),
        };
        P::from((0..cols).map(at).collect::<Vec<P>>())
    };
    let lol = P::from((0..rows).map(row).collect::<Vec<P>>());
    let shape = tuple(vec![rows.into(), cols.into()]);
    from_dm(&call_path(DM, &[&lol, &shape, &ring]))
}

fn shape(obj: &Rc<Inst>) -> (i64, i64) {
    let s = dm(obj).a("shape");
    (s.at(0).int(), s.at(1).int())
}

fn to_matrix(obj: &Rc<Inst>) -> P {
    dm(obj).m("to_Matrix", &[])
}

fn to_poly(ring: &P, v: &P) -> P {
    let terms = v.m("to_dict", &[]);
    super::pyop::call_with(
        "Poly",
        &[&terms, &ring.a("symbols")],
        &[("domain", &ring.a("domain"))],
    )
}

fn get_item(obj: &Rc<Inst>, key: &Obj) -> P {
    let (dm, ring) = (dm(obj), ring(obj));
    match key {
        Obj::Slice(_) => {
            let items = dm.m("flat", &[]).at(P(key.clone())).items();
            items
                .iter()
                .map(|v| to_poly(&ring, v))
                .collect::<Vec<P>>()
                .into()
        }
        Obj::Int(n) => {
            let n = n.as_i64().unwrap_or(i64::MAX);
            let cols = shape(obj).1;
            if cols == 0 {
                raise(ErrorKind::ZeroDivisionError, "division by zero");
            }
            let e = dm.at2(n.div_euclid(cols), n.rem_euclid(cols));
            to_poly(&ring, &e.a("element"))
        }
        Obj::Tuple(t) if t.len() == 2 => {
            let v = dm.at(P(key.clone()));
            if matches!(&t[..], [Obj::Int(_), Obj::Int(_)]) {
                to_poly(&ring, &v.a("element"))
            } else {
                from_dm(&v)
            }
        }
        _ => not_ported("this index of a PolyMatrix"),
    }
}

/// `int`, or an expression, as an expression.
fn number(o: &Obj) -> Option<P> {
    match o {
        Obj::Int(_) => Some(P::from(sympify_expr(o))),
        Obj::Expr(e) if e.is_a(crate::generated::Tag::Expr) => Some(P(o.clone())),
        _ => None,
    }
}

fn scalar(e: &P) -> P {
    P(dispatch::object(SCALAR, true)).m("from_sympy", &[e])
}

/// Whether the entries are of the ground field, as `rref` and `nullspace` want.
fn check_ground(obj: &Rc<Inst>, name: &str) {
    let ground = || {
        let (rows, cols) = shape(obj);
        if cols == 0 {
            get_item(obj, &P::from(0).0);
        }
        (0..rows * cols).all(|i| get_item(obj, &P::from(i).0).a("is_ground").truth())
    };
    if !(P(obj.attr("domain")).a("is_Field").truth() && ground()) {
        raise(
            ErrorKind::ValueError,
            format!("PolyMatrix {name} is only for ground field elements"),
        );
    }
}

fn nullspace(obj: &Rc<Inst>) -> Vec<P> {
    check_ground(obj, "nullspace");
    let k = P(obj.attr("domain"));
    let rows = dm(obj)
        .m("convert_to", &[&k])
        .m_with("nullspace", &[], &[("divide_last", &P(Obj::Bool(true)))])
        .m("convert_to", &[&ring(obj)]);
    let null = rows.m("transpose", &[]);
    (0..null.a("shape").at(1).int())
        .map(|i| from_dm(&null.at2(slice(None, None), i)))
        .collect()
}

fn method(_: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let first = args.pos.first().cloned();
    let one = || {
        first
            .clone()
            .unwrap_or_else(|| type_error("a missing argument"))
    };
    let no = |v: Option<P>| v.map_or_else(not_implemented, |v| v.0);
    let v = match name {
        "to_Matrix" => to_matrix(obj),
        "set_gens" => class().m("from_Matrix", &[&to_matrix(obj), &P(one())]),
        "__repr__" => {
            let (rows, cols) = shape(obj);
            let ring = ring(obj).text(false);
            let text = if rows * cols != 0 {
                let m = to_matrix(obj).text(true);
                format!("Poly{}, ring={ring})", &m[..m.len() - 1])
            } else {
                format!("PolyMatrix({rows}, {cols}, [], ring={ring})")
            };
            P::from(text.as_str())
        }
        "__len__" => {
            let (rows, cols) = shape(obj);
            P::from(rows * cols)
        }
        "__getitem__" => get_item(obj, &one()),
        "__eq__" => {
            let o = one();
            let same = other(&o).map(|o| P(Obj::Bool(dm(obj).eq(dm(o)))));
            return Some(no(same));
        }
        "__add__" => return Some(no(other(&one()).map(|o| from_dm(&(&dm(obj) + dm(o)))))),
        "__sub__" => return Some(no(other(&one()).map(|o| from_dm(&(&dm(obj) - dm(o)))))),
        "__mul__" => {
            let o = one();
            if let Some(o) = other(&o) {
                return Some(from_dm(&(&dm(obj) * dm(o))).0);
            }
            return Some(no(number(&o).map(|e| {
                let kx = ring(obj);
                let kinds = [ErrorKind::CoercionFailed, ErrorKind::ValueError];
                let s = catch_any(&kinds, || {
                    call_path(SCALAR, &[&kx.m("from_sympy", &[&e]), &kx])
                });
                from_dm(&(&dm(obj) * s.unwrap_or_else(|_| scalar(&e))))
            })));
        }
        "__rmul__" => {
            return Some(no(number(&one()).map(|e| from_dm(&(&scalar(&e) * dm(obj))))));
        }
        "__truediv__" => {
            let o = match one() {
                Obj::Expr(e) => Obj::Expr(Poly::of(&e).map_or_else(|| e.clone(), Poly::as_expr)),
                o => o,
            };
            return Some(no(number(&o).map(|e| {
                let k = P(obj.attr("domain"));
                let e = k.m("from_sympy", &[&e]);
                if !k.a("is_Field").truth() {
                    not_ported("a PolyMatrix over a ring divided by a number");
                }
                let inverse = &P::from(1) / e;
                let r = ring(obj);
                let inverse = r.m("convert_from", &[&inverse, &k]);
                from_dm(&(&dm(obj) * call_path(SCALAR, &[&inverse, &r])))
            })));
        }
        "__neg__" => from_dm(&-dm(obj)),
        "transpose" => from_dm(&dm(obj).m("transpose", &[])),
        "row_join" | "col_join" => {
            let o = one();
            let o =
                other(&o).unwrap_or_else(|| raise(ErrorKind::AttributeError, "no attribute '_dm'"));
            let f = if name == "row_join" {
                "hstack"
            } else {
                "vstack"
            };
            from_dm(&P(dispatch::object(DM, true)).m(f, &[&dm(obj), &dm(o)]))
        }
        "applyfunc" => {
            let m = to_matrix(obj).m("applyfunc", &[&P(one())]);
            class().m("from_Matrix", &[&m, &P(obj.attr("gens"))])
        }
        "rref" => {
            check_ground(obj, "rref");
            let v = dm(obj)
                .m("convert_to", &[&P(obj.attr("domain"))])
                .m("rref", &[]);
            let m = v.at(0).m("convert_to", &[&ring(obj)]);
            tuple(vec![from_dm(&m), v.at(1)])
        }
        "nullspace" => nullspace(obj).into(),
        "rank" => P::from(shape(obj).1 - nullspace(obj).len() as i64),
        _ => return None,
    };
    Some(v.0)
}

fn property(_: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let s = dm(obj).a("shape");
    Some(match name {
        "shape" => s.0,
        "rows" => s.at(0).0,
        "cols" => s.at(1).0,
        _ => return None,
    })
}

fn class_method(_: &str, name: &str, _: &str, args: &mut Args) -> Option<Obj> {
    let ring_of = |gens: &Obj| poly_ring(&P(Obj::Domain(rsympy_poly::Dom::QQ)), &P(gens.clone()));
    let dm = || P(dispatch::object(DM, true));
    let v = match name {
        "__new__" => {
            let ring = args.take("ring");
            args.no_more_keywords();
            new(std::mem::take(&mut args.pos), ring)
        }
        "from_dm" => {
            let [m] = args.bind(["dm"], 1);
            from_dm(&P(m.expect("required")))
        }
        "from_list" => {
            let [rows, cols, items, gens, ring] =
                args.bind(["rows", "cols", "items", "gens", "ring"], 5);
            let [rows, cols, items, gens] =
                [rows, cols, items, gens].map(|o| P(o.expect("required")));
            let list = |p: P| p.items().into_iter().map(|p| p.0).collect();
            let ring = ring.filter(|r| !matches!(r, Obj::None));
            from_list(rows.int(), cols.int(), list(items), list(gens), ring)
        }
        "from_Matrix" => {
            let ring = args.take("ring");
            args.no_more_keywords();
            let mut pos = std::mem::take(&mut args.pos).into_iter();
            let m = P(pos
                .next()
                .unwrap_or_else(|| type_error("from_Matrix() needs a matrix")));
            let shape = m.a("shape");
            let mut v = vec![shape.at(0).0, shape.at(1).0, m.m("flat", &[]).0];
            v.extend(pos);
            new(v, ring)
        }
        "eye" => {
            let [n, gens] = args.bind(["n", "gens"], 2);
            let k = ring_of(&gens.expect("required"));
            from_dm(&dm().m("eye", &[&P(n.expect("required")), &k]))
        }
        "zeros" => {
            let [m, n, gens] = args.bind(["m", "n", "gens"], 3);
            let k = ring_of(&gens.expect("required"));
            let shape = tuple(vec![P(m.expect("required")), P(n.expect("required"))]);
            from_dm(&dm().m("zeros", &[&shape, &k]))
        }
        _ => return None,
    };
    Some(v.0)
}
