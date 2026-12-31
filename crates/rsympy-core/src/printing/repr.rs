//! `sympy.printing.repr.ReprPrinter`.

use rsympy_mpf as mlib;
use rsympy_poly::{Dom, El, Order, PolyElem, PolyRing};

use std::rc::{Rc, Weak};

use super::str::Derived;
use super::{Obj, obj_from_py, others, str_of, wild_function_name};
use crate::codegen::printing::Printer;
use crate::combinatorics::perm;
use crate::error::{ErrorKind, needs_set_order, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId;
use crate::generated_printing::PRINT_INFO;
use crate::parsing::objects::perm::cycle_text;
use crate::parsing::printers::{self, Custom, PrinterObj};
use crate::polys::domains;
use crate::py::repr_str;

/// `ReprPrinter._default_settings`.
#[derive(Clone, Debug, PartialEq)]
pub struct ReprSettings {
    /// `order`: as [`super::str::StrSettings::order`].
    pub order: Option<String>,
    pub perm_cyclic: bool,
}

impl Default for ReprSettings {
    fn default() -> Self {
        ReprSettings {
            order: None,
            perm_cyclic: true,
        }
    }
}

/// A `ReprPrinter(settings)`.
pub struct ReprPrinter {
    pub settings: ReprSettings,
    /// `_context['indent_level']`, which the nodes of `sympy.codegen` set.
    pub(crate) indent_level: std::cell::Cell<i64>,
    /// The printer this is the `ReprPrinter` part of: its methods come first.
    derived: Option<Weak<dyn Derived>>,
    /// The class that Python code derives from this one: its methods come
    /// first.
    pub(crate) custom: Option<Custom>,
}

#[allow(non_snake_case)]
impl ReprPrinter {
    pub fn new(settings: ReprSettings) -> ReprPrinter {
        ReprPrinter {
            settings,
            indent_level: std::cell::Cell::new(0),
            derived: None,
            custom: None,
        }
    }

    /// The `ReprPrinter` part of `derived`.
    pub(super) fn of_derived(settings: ReprSettings, derived: Weak<dyn Derived>) -> Self {
        ReprPrinter {
            settings,
            indent_level: std::cell::Cell::new(0),
            derived: Some(derived),
            custom: None,
        }
    }

    /// Whether this is the `ReprPrinter` part of a `PythonPrinter`.
    pub(crate) fn is_derived(&self) -> bool {
        self.derived.is_some()
    }

    fn derived(&self) -> Option<Rc<dyn Derived>> {
        self.derived.as_ref()?.upgrade()
    }

    /// `self` as Python code gets it.
    fn object(&self) -> Rc<PrinterObj> {
        if let Some(c) = &self.custom {
            return c.0.clone();
        }
        use crate::parsing::Obj as Py;
        let order = self.settings.order.as_deref();
        let settings = vec![
            ("order".to_string(), order.map_or(Py::None, Py::str)),
            (
                "perm_cyclic".to_string(),
                Py::Bool(self.settings.perm_cyclic),
            ),
        ];
        PrinterObj::with_settings("sympy.printing.repr.ReprPrinter", settings)
    }

    /// What the class that Python code derives prints for `o`, if it has a
    /// method of its own for it.
    fn custom_text(&self, o: &Obj) -> Option<String> {
        // (no method of this printer looks at the level)
        let v = self.custom.as_ref()?.print(o, 1, None)?;
        Some(printers::as_text(v))
    }

    /// `self._print_<Class>(e)`, without asking the methods of a derived
    /// class.
    pub(crate) fn bare(&self, e: &Expr) -> String {
        self.method(PRINT_INFO[e.cls() as usize].repr_print(), e)
    }

    /// `self.doprint(expr)`.
    pub fn doprint(&self, e: &Expr) -> String {
        self.print(e)
    }

    /// `self._print(expr)`.
    pub fn print(&self, e: &Expr) -> String {
        if let Some(text) = self.custom_text(&Obj::Expr(e.clone())) {
            return text;
        }
        if e.has_hooks()
            && let Some(t) = crate::vector::sympyrepr(self, e)
        {
            return t;
        }
        match self.derived() {
            Some(p) => p.dispatch(e),
            None if e.has_hooks()
                && let Some(s) = crate::parsing::areas::sympyrepr(self, e) =>
            {
                s
            }
            None => self.method(PRINT_INFO[e.cls() as usize].repr_print(), e),
        }
    }

    /// `self.<method>(e)`.
    pub(crate) fn method(&self, method: &str, e: &Expr) -> String {
        match method {
            "emptyPrinter" => self.call(e.class_name(), e.args()),
            "_print_Integer" => format!("Integer({})", super::py_int_str(&e.p())),
            "_print_Rational" => {
                let (p, q) = (super::py_int_str(&e.p()), super::py_int_str(&e.q()));
                format!("Rational({p}, {q})")
            }
            "_print_Half" => "Rational(1, 2)".to_string(),
            "_print_Float" => {
                let (m, prec) = e.as_float().expect("a Float");
                let r = mlib::to_str(m, mlib::repr_dps(prec), true, None, None, false);
                format!("{}('{r}', precision={prec})", e.class_name())
            }
            "_print_NaN" => "nan".to_string(),
            "_print_AtomicExpr" | "_print_NumberSymbol" => str_of(e),
            "_print_BooleanTrue" => "true".to_string(),
            "_print_BooleanFalse" => "false".to_string(),
            "_print_EmptySet"
            | "_print_UniversalSet"
            | "_print_EmptySequence"
            | "_print_Naturals"
            | "_print_Naturals0"
            | "_print_Integers"
            | "_print_Rationals"
            | "_print_Reals"
            | "_print_Complexes" => e.class_name().to_string(),
            "_print_Predicate" => format!("Q.{}", crate::assumptions::name(e)),
            "_print_AppliedPredicate" => self.call(e.class_name(), e.args()),
            "_print_Str" if e.is_py_none() => "None".into(),
            "_print_Str" => format!("Str({})", repr_str(e.name().expect("a Str"))),
            "_print_AlgebraicNumber" => {
                let a = crate::polys::algebraicnumber::number(e).expect("an AlgebraicNumber");
                let coeffs: Vec<String> = a.coeffs().iter().map(|c| self.print(c)).collect();
                let root = self.print(a.root());
                format!("AlgebraicNumber({root}, [{}])", coeffs.join(", "))
            }
            "_print_CoordinateSymbol" => {
                let (sys, index) = crate::diffgeom::coords::system_and_index(e);
                let facts: String = crate::diffgeom::coords::generator(e)
                    .iter()
                    .map(|(f, v)| format!(", {}={}", f.name(), if *v { "True" } else { "False" }))
                    .collect();
                format!("CoordinateSymbol({}, {index}{facts})", self.print(&sys))
            }
            "_print_Permutation" => {
                let a = e.permutation().expect("a Permutation");
                match crate::ctx::perm_cyclic(self.settings.perm_cyclic) {
                    true if a.is_empty() => "Permutation()".to_string(),
                    true => format!("Permutation{}", perm::cyclic_text(a)),
                    false => perm::array_text(a),
                }
            }
            "_print_Symbol" => self.print_Symbol(e),
            "_print_Add" => {
                let args = super::as_ordered_terms(self.settings.order.as_deref(), e, None);
                self.call(e.class_name(), &args)
            }
            "_print_Mul" => {
                let args = if !matches!(self.settings.order.as_deref(), Some("old" | "none")) {
                    crate::compare::as_ordered_factors(e, None)
                } else {
                    e.mul_args()
                };
                self.call(e.class_name(), &args)
            }
            "_print_Function" => {
                let name = match e.undef_data() {
                    Some(u) => undefined_function(&u.name),
                    // (the class itself, without a name of its own)
                    None if e.is_cls(ClassId::AppliedUndef) => undefined_function(e.class_name()),
                    None => e.class_name().to_string(),
                };
                self.call(&name, e.args())
            }
            "_print_Heaviside" => self.call("Heaviside", super::pargs(e)),
            "_print_WildFunction" => {
                format!("WildFunction('{}')", wild_function_name(e, false))
            }
            "Token._sympyrepr" => Printer::Repr(self).token(e, ", "),
            "CodeBlock._sympyrepr" => Printer::Repr(self).code_block(e),
            "_print_MatrixBase" => self.print_mat(e.as_mat().expect("a matrix")),
            m => not_ported(format!("ReprPrinter.{m}")),
        }
    }

    /// `name(arg, arg, ...)`.
    fn call(&self, name: &str, args: &[Expr]) -> String {
        let l: Vec<String> = args.iter().map(|a| self.print(a)).collect();
        format!("{name}({})", l.join(", "))
    }

    /// `_print_Symbol`.
    pub fn print_Symbol(&self, e: &Expr) -> String {
        let d = e.symbol_data().expect("a symbol");
        let mut out = format!("{}({}", e.class_name(), repr_str(&d.name));
        for (k, v) in &d.assumptions_orig {
            let v = if *v { "True" } else { "False" };
            out.push_str(&format!(", {}={v}", k.name()));
        }
        // print the dummy_index like it was an assumption
        if let Some(i) = d.dummy_index {
            out.push_str(&format!(", dummy_index={i}"));
        }
        out.push(')');
        out
    }

    /// `self._print(expr)` for any Python object.
    pub fn print_obj(&self, o: &Obj) -> String {
        match self.derived() {
            Some(p) => p.print_py(o),
            None => self.print_builtin(o),
        }
    }

    /// The `ReprPrinter` method for a Python object.
    pub(super) fn print_builtin(&self, o: &Obj) -> String {
        let all = |v: &[Obj]| -> String {
            let l: Vec<String> = v
                .iter()
                .inspect(|_| rsympy_num::limit::tick())
                .map(|x| self.print_obj(x))
                .collect();
            l.join(", ")
        };
        if !matches!(o, Obj::Expr(_))
            && let Some(text) = self.custom_text(o)
        {
            return text;
        }
        match o {
            Obj::Expr(e) => self.print(e),
            Obj::Matrix(m) => self.print_mat(m),
            Obj::Str(s) => repr_str(s),
            Obj::List(v) => format!("[{}]", all(v)),
            Obj::Tuple(v) if v.len() == 1 => format!("({},)", self.print_obj(&v[0])),
            Obj::Tuple(v) => format!("({})", all(v)),
            Obj::Dict(d) => {
                let l: Vec<String> = d
                    .iter()
                    .map(|(k, v)| format!("{}: {}", self.print_obj(k), self.print_obj(v)))
                    .collect();
                format!("{{{}}}", l.join(", "))
            }
            Obj::Set(v) if v.is_empty() => "set()".to_string(),
            Obj::Set(v) if v.len() == 1 => format!("{{{}}}", self.print_obj(&v[0])),
            Obj::Set(v) => {
                let hashes: Option<Vec<u64>> = v.iter().map(fixed_hash).collect();
                let order = hashes.and_then(|h| crate::py::py_set_order(&h));
                let order = order.unwrap_or_else(|| {
                    needs_set_order("ReprPrinter._print_set: Python's set order");
                    (0..v.len()).collect()
                });
                let v: Vec<String> = order.iter().map(|i| self.print_obj(&v[*i])).collect();
                format!("{{{}}}", v.join(", "))
            }
            Obj::UndefFunction(u) => undefined_function(&u.name),
            Obj::Other(x) if printers::python_class(x).is_some() => {
                printers::text(&self.object(), x, None, &|o| self.print_obj(o))
                    .expect("an object of Python code's class")
            }
            Obj::Other(crate::parsing::Obj::Inst(i))
                if i.path().starts_with(super::others::WILD) =>
            {
                let name = super::obj_from_py(&i.get("name")).py_repr();
                format!("{}({name})", i.class_name())
            }
            Obj::Other(o) if let Some(set) = super::others::context_set(o) => self.print_obj(&set),
            // NDimArray.__repr__
            Obj::Other(crate::parsing::Obj::Array(_)) => {
                super::str::sstr_obj(o, super::str::StrSettings::default())
            }
            // (emptyPrinter for what has a module and a name)
            Obj::Other(crate::parsing::Obj::Entry(e))
                if e.target.starts_with("math.") || e.target.starts_with("cmath.") =>
            {
                format!("<'{}'>", e.target)
            }
            Obj::Other(p) => (self.print_polys(p))
                .unwrap_or_else(|| others::repr(p, &|x| self.print_obj(&obj_from_py(x)))),
            // _print_FunctionClass, and emptyPrinter: str(expr)
            o => o.py_str(),
        }
    }
}

/// `hash(o)`, if it is the same in every process.
fn fixed_hash(o: &Obj) -> Option<u64> {
    match o {
        Obj::Int(i) => Some(crate::py::py_int_hash(i)),
        Obj::Tuple(v) => {
            let items: Option<Vec<u64>> = v.iter().map(fixed_hash).collect();
            Some(crate::py::py_tuple_hash(&items?))
        }
        Obj::Expr(e) => crate::py::py_expr_hash(e),
        _ => None,
    }
}

/// The objects of `sympy.polys`.
impl ReprPrinter {
    fn print_polys(&self, o: &crate::parsing::Obj) -> Option<String> {
        use crate::parsing::Obj as O;
        Some(match o {
            O::Ring(r) => self.print_ring("PolyRing", r),
            O::Field(r) | O::Domain(Dom::Frac(r)) => {
                let field = self.print_ring("FracField", r);
                match o {
                    O::Field(_) => field,
                    _ => format!("FractionField({field})"),
                }
            }
            O::Inst(i) if i.is("sympy.polys.domains.old_fractionfield.FractionField") => raise(
                ErrorKind::AttributeError,
                "'FractionField' object has no attribute 'field'",
            ),
            O::Elem(e) => match &e.1 {
                El::Poly(p) => format!(
                    "PolyElement({}, {})",
                    self.print_ring("PolyRing", &p.ring),
                    self.print_terms(p)
                ),
                El::Frac(f) => format!(
                    "FracElement({}, {}, {})",
                    self.print_ring("FracField", &f.ring),
                    self.print_terms(&f.numer),
                    self.print_terms(&f.denom)
                ),
                El::Ext(v) => {
                    let Dom::Ext(k) = &e.0 else {
                        unreachable!("an element of an extension")
                    };
                    let rep = self.print_dmp(v, &k.domain);
                    format!("ExtElem({rep}, {})", self.print_domain(&e.0))
                }
                // emptyPrinter: str(expr)
                El::Ff(n) if let Dom::FF(k) = &e.0 => format!("{n} mod {}", k.modulus),
                _ => return None,
            },
            O::Domain(k @ Dom::Ext(_)) => self.print_domain(k),
            O::Dmp(p) => self.print_dmp(&p.rep, &p.dom),
            o if let Some(t) = cycle_text(o) => format!("Cycle{t}"),
            // emptyPrinter of the class `FF(n).tp`
            o if let Some(name) = crate::parsing::ff_class_name(o) => {
                format!("<'sympy.polys.domains.modularinteger.{name}'>")
            }
            // emptyPrinter of a function: its module and name
            o if let Some((class, name, _)) = crate::parsing::bound_method(o) => {
                let module = class.rsplit_once('.').map_or("builtins", |(m, _)| m);
                format!("<'{module}.{name}'>")
            }
            // emptyPrinter of an object with `args`
            O::Inst(i) if i.is("sympy.simplify.cse_main.Unevaluated") => {
                let args = crate::parsing::dispatch::iterate(&i.get("args"));
                let args: Vec<String> = (args.iter())
                    .map(|a| self.print_obj(&obj_from_py(a)))
                    .collect();
                format!("Unevaluated({})", args.join(", "))
            }
            o if let Some(t) = self.print_old_ring(o) => t,
            o if super::modules::is_ours(o) => crate::parsing::pyop::P(o.clone()).text(false),
            _ => return None,
        })
    }

    /// `self._print(K)`.
    fn print_domain(&self, k: &Dom) -> String {
        match k {
            Dom::Frac(r) => format!("FractionField({})", self.print_ring("FracField", r)),
            // _print_MonogenicFiniteExtension
            Dom::Ext(k) => {
                let modulus =
                    super::str_of(&crate::polys::agca::extensions::modulus(k).into_expr());
                format!("FiniteExtension({modulus})")
            }
            k => domains::name(k),
        }
    }

    /// `_print_DMP`.
    fn print_dmp(&self, rep: &[El], k: &Dom) -> String {
        fn list(p: &ReprPrinter, v: &[El], k: &Dom) -> String {
            let item = |c: &El| match c {
                El::List(v) => list(p, v, k),
                c => p.print_coeff(c, k),
            };
            format!("[{}]", v.iter().map(item).collect::<Vec<_>>().join(", "))
        }
        format!(
            "DMP_Python({}, {})",
            list(self, rep, k),
            self.print_domain(k)
        )
    }

    /// `self._print(c)` for an element of `k`.
    fn print_coeff(&self, c: &El, k: &Dom) -> String {
        match c {
            El::Ex(_) if k.is_exraw() => self.print(&domains::ex(c)),
            El::Poly(_) | El::Frac(_) | El::Ext(_) => {
                let c = crate::parsing::Obj::Elem(std::rc::Rc::new((k.clone(), c.clone())));
                self.print_obj(&Obj::Other(c))
            }
            // emptyPrinter
            c => domains::elem_text(k, c, false),
        }
    }

    /// `_print_PolyRing` and `_print_FracField`.
    fn print_ring(&self, what: &str, r: &PolyRing) -> String {
        let symbols = domains::unwrap_all(&r.symbols);
        format!(
            "{what}({}, {}, {})",
            self.print_obj(&Obj::Tuple(symbols.into_iter().map(Obj::Expr).collect())),
            self.print_domain(&r.domain),
            r.order.name()
        )
    }

    /// A list of elements of the domain, or of such lists.
    fn print_elements(&self, k: &Dom, v: &[El]) -> String {
        let v = v.iter().map(|c| match c {
            El::List(v) => self.print_elements(k, v),
            c => self.print_coeff(c, k),
        });
        format!("[{}]", v.collect::<Vec<_>>().join(", "))
    }

    fn print_element(&self, k: &Dom, c: &El) -> String {
        match c {
            El::Ex(_) if k.is_exraw() => self.print(&domains::ex(c)),
            El::Alg(_) | El::Real(_) | El::Cplx(_) => domains::elem_text(k, c, false),
            c => {
                let c = crate::parsing::Obj::Elem(std::rc::Rc::new((k.clone(), c.clone())));
                self.print_obj(&Obj::Other(c))
            }
        }
    }

    fn print_terms(&self, p: &PolyElem) -> String {
        // SymPy asks the order for the key of `(monom, coeff)`, not of the
        // monomial: the graded orders add the two.
        fn takes_pairs(order: &Order) -> bool {
            match order {
                Order::Lex => true,
                Order::Grlex | Order::Grevlex => false,
                Order::Inverse(o) => takes_pairs(o),
                Order::Product(_) => not_ported("srepr of an element of a ring with this order"),
            }
        }
        if !p.is_zero() && !takes_pairs(&p.ring.order) {
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for +: 'int' and 'tuple'",
            );
        }
        let terms = p.terms(None).into_iter().map(|(m, c)| {
            let m: Vec<String> = m.iter().map(ToString::to_string).collect();
            let comma = if m.len() == 1 { "," } else { "" };
            let c = self.print_coeff(&c, &p.ring.domain);
            format!("(({}{comma}), {c})", m.join(", "))
        });
        format!("[{}]", terms.collect::<Vec<_>>().join(", "))
    }
}

/// `_print_FunctionClass` for an undefined function.
fn undefined_function(name: &str) -> String {
    format!("Function({})", repr_str(name))
}

/// `srepr(expr)`.
pub fn srepr(e: &Expr) -> String {
    srepr_with(e, ReprSettings::default())
}

/// `srepr(expr, **settings)`.
pub fn srepr_with(e: &Expr, settings: ReprSettings) -> String {
    ReprPrinter::new(settings).doprint(e)
}

/// `srepr(obj, **settings)` for any Python object.
pub fn srepr_obj(o: &Obj, settings: ReprSettings) -> String {
    ReprPrinter::new(settings).print_obj(o)
}
