//! `sympy.printing.str.StrPrinter`.
//!
//! [`StrPrinter::print`] is `Printer._print`: it counts `_print_level` and
//! dispatches to the `_print_<Class>` method that `Printer._print` picks
//! for the node's class (recorded per class in `generated_compare.rs`,
//! including the `AppliedUndef`/`Function` MRO exceptions). Each method is
//! one `print_<Class>` function here.

use std::cell::Cell;
use std::rc::{Rc, Weak};

use rsympy_mpf as mlib;

use super::precedence::{
    PREC_BITWISE_AND, PREC_BITWISE_OR, PREC_BITWISE_XOR, PREC_MUL, PREC_NOT, prec,
};
use super::{Obj, items, lt_zero, neg, sorted_keys, sorted_objs, str_of, wild_function_name};
use crate::codegen::printing::{self as codegen, Printer};
use crate::combinatorics::perm;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::generated_compare::COMPARE_INFO;
use crate::numbers::s;
use crate::ops;
use crate::parsing::printers::{self, Custom, PrinterObj};

/// `StrPrinter`'s `full_prec` setting: `True`, `False` or `"auto"`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FullPrec {
    True,
    False,
    Auto,
}

/// `StrPrinter._default_settings`, with values as given to `sstr(expr,
/// **settings)`.
#[derive(Clone, Debug, PartialEq)]
pub struct StrSettings {
    /// `order`: a monomial order name, `'none'`, `'old'`, or `None`.
    pub order: Option<String>,
    pub full_prec: FullPrec,
    pub sympy_integers: bool,
    pub abbrev: bool,
    pub perm_cyclic: bool,
    /// `min`: `min_fixed` for Floats.
    pub min: Option<i64>,
    /// `max`: `max_fixed` for Floats.
    pub max: Option<i64>,
    /// `dps`: the digits Floats print with (default: from their precision).
    pub dps: Option<i64>,
}

impl Default for StrSettings {
    fn default() -> Self {
        StrSettings {
            order: None,
            full_prec: FullPrec::Auto,
            sympy_integers: false,
            abbrev: false,
            perm_cyclic: true,
            min: None,
            max: None,
            dps: None,
        }
    }
}

impl StrSettings {
    /// The settings as a printer object has them.
    fn pairs(&self) -> Vec<(String, crate::parsing::Obj)> {
        use crate::parsing::Obj as Py;
        let int = |x: Option<i64>| x.map_or(Py::None, |i| Py::Int(i.into()));
        let all = [
            ("order", self.order.as_deref().map_or(Py::None, Py::str)),
            ("full_prec", self.full_prec.object()),
            ("sympy_integers", Py::Bool(self.sympy_integers)),
            ("abbrev", Py::Bool(self.abbrev)),
            ("perm_cyclic", Py::Bool(self.perm_cyclic)),
            ("min", int(self.min)),
            ("max", int(self.max)),
            ("dps", int(self.dps)),
        ];
        all.map(|(k, v)| (k.to_string(), v)).to_vec()
    }
}

impl FullPrec {
    /// The setting as Python has it.
    pub(crate) fn object(self) -> crate::parsing::Obj {
        match self {
            FullPrec::Auto => crate::parsing::Obj::str("auto"),
            p => crate::parsing::Obj::Bool(p == FullPrec::True),
        }
    }
}

/// A subclass of `StrPrinter` or `ReprPrinter`: what its `_print` does.
pub(super) trait Derived {
    /// The method for a SymPy object.
    fn dispatch(&self, e: &Expr) -> String;
    /// The method for any Python object.
    fn print_py(&self, o: &Obj) -> String;
    /// Its own `_print_Add(e, order=...)`, if it has one.
    fn own_add(&self, _e: &Expr, _order: &str) -> Option<String> {
        None
    }
}

/// A `StrPrinter(settings)`.
pub struct StrPrinter {
    pub settings: StrSettings,
    /// Whether this is a `StrReprPrinter` (see [`sstrrepr`]).
    repr_strings: bool,
    /// How Dummies print, which SymPy's subclasses of `StrPrinter` change.
    dummies: DummyStyle,
    /// Whether this is a `VectorStrPrinter` (see
    /// [`crate::physics::vector::printing`]).
    vector: bool,
    /// `_print_level`: how deep `_print` calls are nested.
    print_level: Cell<usize>,
    /// `_context['indent_level']`, which the nodes of `sympy.codegen` set.
    pub(crate) indent_level: Cell<i64>,
    /// The printer this is the `StrPrinter` part of: its methods come first.
    derived: Option<Weak<dyn Derived>>,
    /// The class that Python code derives from this one: its methods come
    /// first.
    pub(crate) custom: Option<Custom>,
}

/// `_print_Dummy` of the printer.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum DummyStyle {
    /// `_x`
    Name,
    /// `_x7`: the `CustomStrPrinter` in `Subs.__new__`.
    Index,
    /// `(x_7)`: `sympy.physics.secondquant.KeyPrinter`.
    Key,
}

/// Restores `_print_level` when a `_print` call ends (the `finally:`).
struct LevelGuard<'a>(&'a Cell<usize>);

impl Drop for LevelGuard<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() - 1);
    }
}

#[allow(non_snake_case)]
impl StrPrinter {
    pub fn new(settings: StrSettings) -> StrPrinter {
        StrPrinter {
            settings,
            repr_strings: false,
            dummies: DummyStyle::Name,
            vector: false,
            print_level: Cell::new(0),
            indent_level: Cell::new(0),
            derived: None,
            custom: None,
        }
    }

    /// `sympy.physics.secondquant.KeyPrinter()`.
    pub(crate) fn key_printer() -> StrPrinter {
        StrPrinter {
            dummies: DummyStyle::Key,
            ..StrPrinter::new(StrSettings::default())
        }
    }

    /// `VectorStrPrinter(settings)`, or `VectorStrReprPrinter(settings)`.
    pub(crate) fn vector(settings: StrSettings, repr_strings: bool) -> StrPrinter {
        StrPrinter {
            vector: true,
            repr_strings,
            ..StrPrinter::new(settings)
        }
    }

    pub(crate) fn set_vector(&mut self, vector: bool) {
        self.vector = vector;
    }

    /// `self` as Python code gets it.
    fn object(&self) -> Rc<PrinterObj> {
        let p = match &self.custom {
            Some(c) => c.0.clone(),
            None => {
                let class = match (self.vector, self.repr_strings) {
                    (false, false) => "sympy.printing.str.StrPrinter",
                    (false, true) => "sympy.printing.str.StrReprPrinter",
                    (true, false) => "sympy.physics.vector.printing.VectorStrPrinter",
                    (true, true) => "sympy.physics.vector.printing.VectorStrReprPrinter",
                };
                PrinterObj::with_settings(class, self.settings.pairs())
            }
        };
        p.level.set(self.print_level());
        p
    }

    /// What the class that Python code derives prints for `o`, if it has a
    /// method of its own for it.
    fn custom_text(&self, o: &Obj) -> Option<String> {
        let v = self.custom.as_ref()?.print(o, self.print_level(), None)?;
        Some(printers::as_text(v))
    }

    /// `self._print_<Class>(e)`: without counting a level, or asking the
    /// methods of a derived class.
    pub(crate) fn bare(&self, e: &Expr) -> String {
        self.method(COMPARE_INFO[e.cls() as usize].str_print(), e)
    }

    /// The `StrPrinter` part of `derived`.
    pub(super) fn of_derived(settings: StrSettings, derived: Weak<dyn Derived>) -> Self {
        StrPrinter {
            derived: Some(derived),
            ..StrPrinter::new(settings)
        }
    }

    fn derived(&self) -> Option<Rc<dyn Derived>> {
        self.derived.as_ref()?.upgrade()
    }

    /// `f()` one `_print` call deeper.
    pub(super) fn nested<T>(&self, f: impl FnOnce() -> T) -> T {
        self.print_level.set(self.print_level.get() + 1);
        let _guard = LevelGuard(&self.print_level);
        f()
    }

    /// `self._print_level`.
    pub fn print_level(&self) -> usize {
        self.print_level.get()
    }

    /// `self._print_level = level`.
    pub fn set_print_level(&self, level: usize) {
        self.print_level.set(level);
    }

    /// `self.doprint(expr)`.
    pub fn doprint(&self, e: &Expr) -> String {
        self.print(e)
    }

    /// `self._print(expr)`: `Printer._print` for a SymPy object.
    pub fn print(&self, e: &Expr) -> String {
        self.print_level.set(self.print_level.get() + 1);
        let _guard = LevelGuard(&self.print_level);
        self.dispatch(e)
    }

    /// `self._print(s)` for a Python `str` (`_print_str`).
    pub fn print_py_str(&self, s: &str) -> String {
        self.print_level.set(self.print_level.get() + 1);
        let _guard = LevelGuard(&self.print_level);
        if let Some(p) = self.derived() {
            return p.print_py(&Obj::Str(s.to_string()));
        }
        self.print_str(s)
    }

    /// `self._print(expr)` for any Python object.
    pub fn print_obj(&self, o: &Obj) -> String {
        if let Obj::Expr(e) = o {
            return self.print(e);
        }
        self.print_level.set(self.print_level.get() + 1);
        let _guard = LevelGuard(&self.print_level);
        if let Some(p) = self.derived() {
            return p.print_py(o);
        }
        self.print_builtin(o)
    }

    /// The `StrPrinter` method for a Python object.
    pub(super) fn print_builtin(&self, o: &Obj) -> String {
        if let Some(text) = self.custom_text(o) {
            return text;
        }
        match o {
            Obj::Expr(_) => unreachable!("SymPy objects are dispatched by class"),
            Obj::Matrix(m) => self.print_mat(m),
            Obj::Str(s) => self.print_str(s),
            // _print_Basic
            Obj::Other(o @ crate::parsing::Obj::Inst(i))
                if i.class.name() == "IntegerPartition" =>
            {
                use crate::parsing::dispatch;
                let args = dispatch::iterate(&dispatch::attribute(o, "args"));
                let args = args.iter().map(|a| self.print_obj(&super::obj_from_py(a)));
                format!("IntegerPartition({})", args.collect::<Vec<_>>().join(", "))
            }
            Obj::List(v) => format!("[{}]", self.stringify_objs(v)),
            Obj::Tuple(v) if v.len() == 1 => format!("({},)", self.print_obj(&v[0])),
            Obj::Tuple(v) => format!("({})", self.stringify_objs(v)),
            Obj::Dict(d) => {
                let items: Vec<String> = sorted_keys(d)
                    .into_iter()
                    .map(|(k, v)| format!("{}: {}", self.print_obj(k), self.print_obj(v)))
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            Obj::Set(v) if v.is_empty() => "set()".to_string(),
            Obj::Set(v) => {
                let args: Vec<String> = sorted_objs(v)
                    .into_iter()
                    .map(|x| self.print_obj(x))
                    .collect();
                format!("{{{}}}", args.join(", "))
            }
            // (`'frozenset(%s)' % self._print_set(s)`)
            Obj::FrozenSet(v) if v.is_empty() => "frozenset()".to_string(),
            Obj::FrozenSet(v) => {
                let args: Vec<String> = sorted_objs(v)
                    .into_iter()
                    .map(|x| self.print_obj(x))
                    .collect();
                format!("frozenset({{{}}})", args.join(", "))
            }
            Obj::Other(x) if let Some(t) = self.python_text(x) => t,
            Obj::Other(o) => self.print_polys(o),
            // _print_int, and emptyPrinter: str(expr)
            o => o.py_str(),
        }
    }

    /// The text of an object of a class that Python code defines.
    fn python_text(&self, o: &crate::parsing::Obj) -> Option<String> {
        printers::python_class(o)?;
        printers::text(&self.object(), o, None, &|o| self.print_obj(o))
    }

    /// `self.stringify(objs, ", ")` for a list or tuple (level 0, which no
    /// Python object's precedence is under).
    fn stringify_objs(&self, v: &[Obj]) -> String {
        let parts: Vec<String> = v
            .iter()
            .inspect(|_| rsympy_num::limit::tick())
            .map(|o| match o {
                Obj::Expr(e) => self.parenthesize(e, 0, false),
                o => self.print_obj(o),
            })
            .collect();
        parts.join(", ")
    }

    /// `self.parenthesize(item, level, strict)`.
    pub fn parenthesize(&self, item: &Expr, level: i32, strict: bool) -> String {
        self.parenthesize_at(item, f64::from(level), strict)
    }

    /// `self.parenthesize(item, level, strict)` for a level between two
    /// classes'.
    pub(crate) fn parenthesize_at(&self, item: &Expr, level: f64, strict: bool) -> String {
        let p = prec(item);
        if p < level || (!strict && p <= level) {
            format!("({})", self.print(item))
        } else {
            self.print(item)
        }
    }

    /// `self.stringify(args, sep, level)`.
    pub fn stringify(&self, args: &[Expr], sep: &str, level: i32) -> String {
        let parts: Vec<String> = args
            .iter()
            .map(|a| self.parenthesize(a, level, false))
            .collect();
        parts.join(sep)
    }

    /// The method `Printer._print` finds for `e`'s class.
    fn dispatch(&self, e: &Expr) -> String {
        if let Some(text) = self.custom_text(&Obj::Expr(e.clone())) {
            return text;
        }
        // (a derived printer looks for a method of another name)
        if let Some(p) = self.derived() {
            return p.dispatch(e);
        }
        if e.info().area
            && let Some(t) = crate::vector::sympystr(self, e)
        {
            return t;
        }
        match () {
            () if e.has_hooks()
                && let Some(s) = crate::parsing::areas::sympystr(self, e) =>
            {
                s
            }
            () => {
                let method = COMPARE_INFO[e.cls() as usize].str_print();
                if self.vector
                    && let Some(text) = crate::physics::vector::printing::str(self, method, e)
                {
                    return text;
                }
                self.method(method, e)
            }
        }
    }

    /// `self.<method>(e)`.
    pub(super) fn method(&self, method: &str, e: &Expr) -> String {
        match method {
            "_print_Integer" => self.print_Integer(e),
            "_print_Zero" => self.print_Zero(e),
            "_print_Rational" => self.print_Rational(e),
            "_print_Float" => self.print_Float(e),
            "_print_Infinity" => self.print_Infinity(e),
            "_print_NegativeInfinity" => self.print_NegativeInfinity(e),
            "_print_NaN" => self.print_NaN(e),
            "_print_ComplexInfinity" => self.print_ComplexInfinity(e),
            "_print_ImaginaryUnit" => self.print_ImaginaryUnit(e),
            "_print_Exp1" => self.print_Exp1(e),
            "_print_Pi" => self.print_Pi(e),
            "_print_EulerGamma" => self.print_EulerGamma(e),
            "_print_Catalan" => self.print_Catalan(e),
            "_print_GoldenRatio" => self.print_GoldenRatio(e),
            "_print_TribonacciConstant" => self.print_TribonacciConstant(e),
            "_print_Symbol" => self.print_Symbol(e),
            "_print_RandomSymbol" => match e.arg(0).name() {
                // `_print_Symbol` of this class, not of one derived from it
                Some(_) if self.custom.is_some() => self.bare(e.arg(0)),
                _ => self.print(e.arg(0)),
            },
            "_print_RandomDomain" => match crate::stats::rv::printed_domain(e) {
                Ok(b) => format!("Domain: {}", self.print(&b)),
                Err([symbols, set]) => {
                    format!("Domain: {} in {}", self.print(&symbols), self.print(&set))
                }
            },
            "_print_Object" => format!("Object(\"{}\")", e.name().expect("an Object")),
            "_print_IdentityMorphism" => format!("IdentityMorphism({})", e.arg(0)),
            "_print_NamedMorphism" => format!(
                "NamedMorphism({}, {}, \"{}\")",
                e.arg(0),
                e.arg(1),
                e.arg(2).name().expect("a Str")
            ),
            "_print_Category" => {
                format!("Category(\"{}\")", e.arg(0).name().expect("a Str"))
            }
            "_print_Dummy" => self.print_Dummy(e),
            "_print_Wild" => self.print_Wild(e),
            "_print_BooleanTrue" => self.print_BooleanTrue(e),
            "_print_BooleanFalse" => self.print_BooleanFalse(e),
            "_print_Tr" => format!("Tr({})", self.print(e.arg(0))),
            "_print_Str" => self.print_Str(e),
            "_print_Permutation" => {
                let a = e.permutation().expect("a Permutation");
                match crate::ctx::perm_cyclic(self.settings.perm_cyclic) {
                    true if a.is_empty() => "()".to_string(),
                    true => perm::cyclic_text(a).replace(',', ""),
                    false => perm::array_text(a),
                }
            }
            "_print_Add" => self.print_Add(e, None),
            "_print_Mul" => self.print_Mul(e),
            "_print_Pow" => self.print_Pow(e, false),
            "_print_Function" => self.print_Function(e),
            "_print_Heaviside" => self.print_Heaviside(e),
            "_print_WildFunction" => format!("{}_", wild_function_name(e, true)),
            "_print_Relational" => self.print_Relational(e),
            "_print_Not" => format!("~{}", self.parenthesize(e.arg(0), PREC_NOT, false)),
            "_print_And" => self.print_And(e),
            "_print_Or" => self.stringify(e.args(), " | ", PREC_BITWISE_OR),
            "_print_Xor" => self.stringify(e.args(), " ^ ", PREC_BITWISE_XOR),
            "_print_Predicate" => format!("Q.{}", crate::assumptions::name(e)),
            "_print_AppliedPredicate" | "_print_AppliedBinaryRelation" => format!(
                "{}({})",
                self.print(e.arg(0)),
                self.stringify(&e.args()[1..], ", ", 0)
            ),
            "_print_LatticeOp" => self.print_LatticeOp(e),
            "_print_Basic" => self.print_Basic(e),
            "_print_Tuple" => self.print_tuple(e.args()),
            "_print_ExprCondPair" => {
                format!("({}, {})", self.print(e.arg(0)), self.print(e.arg(1)))
            }
            "_print_Derivative" => self.print_Derivative(e),
            "_print_Subs" => self.print_Subs(e),
            "_print_Integral" => self.print_limits_expr("Integral", e),
            "_print_Sum" => self.print_limits_expr("Sum", e),
            "_print_Limit" => self.print_Limit(e),
            "_print_Order" => self.print_Order(e),
            "_print_Lambda" => self.print_Lambda(e),
            "_print_Ordinal" => crate::sets::ordinals::text(e),
            "_print_Interval" => self.print_Interval(e),
            "_print_AccumulationBounds" => {
                format!(
                    "AccumBounds({}, {})",
                    self.print(e.arg(0)),
                    self.print(e.arg(1))
                )
            }
            "_print_FiniteSet" => self.print_FiniteSet(e),
            "_print_EmptySet"
            | "_print_UniversalSet"
            | "_print_EmptySequence"
            | "_print_Naturals"
            | "_print_Naturals0"
            | "_print_Integers"
            | "_print_Rationals"
            | "_print_Reals"
            | "_print_Complexes" => e.class_name().to_string(),
            "_print_ConditionSet" => {
                let args = match e.arg(2).is_cls(C::UniversalSet) {
                    true => &e.args()[..2],
                    false => e.args(),
                };
                let args: Vec<String> = args.iter().map(|a| self.print(a)).collect();
                format!("ConditionSet({})", args.join(", "))
            }
            "_print_Quaternion" => {
                let p = |i: usize| self.parenthesize(e.arg(i), PREC_MUL, true);
                format!("{} + {}*i + {}*j + {}*k", p(0), p(1), p(2), p(3))
            }
            "_print_Manifold" | "_print_Patch" | "_print_CoordSystem" => {
                crate::diffgeom::name(e).to_string()
            }
            "_print_BaseScalarField" => coordinate_name(e).to_string(),
            "_print_BaseVectorField" => format!("e_{}", coordinate_name(e)),
            "_print_Differential" => {
                let field = e.arg(0);
                if crate::diffgeom::has_coord_sys(field) {
                    format!("d{}", coordinate_name(field))
                } else {
                    format!("d({})", self.print(field))
                }
            }
            "_print_UnevaluatedExpr" => self.print(e.arg(0)),
            "_print_Dict" => self.print_obj(&super::dict_obj(e)),
            "_print_Poly" => self.print_Poly(crate::polys::poly::Poly::of(e).expect("a Poly")),
            "_print_GroebnerBasis" => self.print_GroebnerBasis(e),
            "_print_AlgebraicNumber" => {
                let a = crate::polys::algebraicnumber::number(e).expect("an AlgebraicNumber");
                self.print(&a.printed())
            }
            "_print_ComplexRootOf" => {
                let f = self.print_sum(e.arg(0), "lex");
                // ('%d', whatever the printer makes of an Integer)
                format!("CRootOf({f}, {})", str_of(e.arg(1)))
            }
            "_print_RootSum" => {
                let mut args = vec![self.print_sum(e.arg(0), "lex")];
                if !crate::functions::lambda::is_identity_function(e.arg(1)) {
                    args.push(self.print(e.arg(1)));
                }
                format!("RootSum({})", args.join(", "))
            }
            // An object printing itself.
            "Indexed._sympystr" => {
                let indices: Vec<String> = e.args()[1..].iter().map(|i| self.doprint(i)).collect();
                format!("{}[{}]", self.doprint(e.arg(0)), indices.join(", "))
            }
            "_print_List" => format!("[{}]", self.stringify(e.args(), ", ", 0)),
            "Token._sympystr" => Printer::Str(self).token(e, ", "),
            "CodeBlock._sympystr" => Printer::Str(self).code_block(e),
            "String._sympystr" => crate::codegen::ast::text(e).to_string(),
            "Type._sympystr" => crate::codegen::ast::text(e.arg(0)).to_string(),
            "Attribute._sympystr" => codegen::attribute_str(self, e),
            "Extent._sympystr" => codegen::extent_str(e),
            "NDimArray._sympystr" => crate::tensor::array::NDimArray::of_expr(e)
                .expect("an array")
                .text(&|o| self.print_obj(&super::obj_from_py(o))),
            "IndexedBase._sympystr" | "Idx._sympystr" => self.doprint(e.arg(0)),
            "_print_TensorIndex" | "_print_TensorHead" | "_print_Tensor" | "_print_TensAdd" => {
                crate::tensor::printing::own_str(e)
            }
            "_print_TensMul" => {
                let (minus, args) = crate::tensor::tensor::args_for_printer(e);
                let sign = if minus { "-" } else { "" };
                format!("{sign}{}", self.stringify(&args, "*", PREC_MUL))
            }
            m => self
                .print_matrix_expr(m, e)
                .or_else(|| self.print_array_expr(m, e))
                .unwrap_or_else(|| not_ported(format!("StrPrinter.{m}"))),
        }
    }

    /// `_print_Integer`.
    pub fn print_Integer(&self, e: &Expr) -> String {
        if self.settings.sympy_integers {
            // "S(%s)" % (expr): str(expr) with default settings
            return format!("S({})", sstr(e));
        }
        super::py_int_str(&e.p())
    }

    /// `_print_Zero`.
    pub fn print_Zero(&self, e: &Expr) -> String {
        if self.settings.sympy_integers {
            return "S(0)".to_string();
        }
        // self._print_Integer(Integer(0))
        self.print_Integer(e)
    }

    /// `_print_Rational`.
    pub fn print_Rational(&self, e: &Expr) -> String {
        let (p, q) = (e.p(), e.q());
        if q.is_one() {
            return super::py_int_str(&p);
        }
        // "%s/%s" % (expr.p, expr.q) converts p before q
        let (p, q) = (super::py_int_str(&p), super::py_int_str(&q));
        if self.settings.sympy_integers {
            return format!("S({p})/{q}");
        }
        format!("{p}/{q}")
    }

    /// `_print_Float`.
    pub fn print_Float(&self, e: &Expr) -> String {
        let (mpf, prec) = e.as_float().expect("a Float");
        let dps = match self.settings.dps {
            Some(d) => d,
            None if prec < 5 => 0,
            None => mlib::prec_to_dps(prec),
        };
        let strip = match self.settings.full_prec {
            FullPrec::True => false,
            FullPrec::False => true,
            FullPrec::Auto => self.print_level() > 1,
        };
        let rv = mlib::to_str(mpf, dps, strip, self.settings.min, self.settings.max, false);
        let rv = if let Some(rest) = rv.strip_prefix("-.0") {
            format!("-0.{rest}")
        } else if let Some(rest) = rv.strip_prefix(".0") {
            format!("0.{rest}")
        } else {
            rv
        };
        // e.g., +inf -> inf
        match rv.strip_prefix('+') {
            Some(rest) => rest.to_string(),
            None => rv,
        }
    }

    /// `_print_Infinity`.
    pub fn print_Infinity(&self, _e: &Expr) -> String {
        "oo".to_string()
    }

    /// `_print_NegativeInfinity`.
    pub fn print_NegativeInfinity(&self, _e: &Expr) -> String {
        "-oo".to_string()
    }

    /// `_print_NaN`.
    pub fn print_NaN(&self, _e: &Expr) -> String {
        "nan".to_string()
    }

    /// `_print_ComplexInfinity`.
    pub fn print_ComplexInfinity(&self, _e: &Expr) -> String {
        "zoo".to_string()
    }

    /// `_print_ImaginaryUnit`.
    pub fn print_ImaginaryUnit(&self, _e: &Expr) -> String {
        "I".to_string()
    }

    /// `_print_Exp1`.
    pub fn print_Exp1(&self, _e: &Expr) -> String {
        "E".to_string()
    }

    /// `_print_Pi`.
    pub fn print_Pi(&self, _e: &Expr) -> String {
        "pi".to_string()
    }

    /// `_print_EulerGamma`.
    pub fn print_EulerGamma(&self, _e: &Expr) -> String {
        "EulerGamma".to_string()
    }

    /// `_print_Catalan`.
    pub fn print_Catalan(&self, _e: &Expr) -> String {
        "Catalan".to_string()
    }

    /// `_print_GoldenRatio`.
    pub fn print_GoldenRatio(&self, _e: &Expr) -> String {
        "GoldenRatio".to_string()
    }

    /// `_print_TribonacciConstant`.
    pub fn print_TribonacciConstant(&self, _e: &Expr) -> String {
        "TribonacciConstant".to_string()
    }

    /// `_print_Symbol`.
    pub fn print_Symbol(&self, e: &Expr) -> String {
        match e.name() {
            Some(name) => name.to_string(),
            // `_print_MatrixSymbol`
            None => crate::matrices::expressions::name(e),
        }
    }

    /// `_print_Dummy`.
    pub fn print_Dummy(&self, e: &Expr) -> String {
        let name = format!("_{}", e.name().expect("a Dummy"));
        match e.symbol_data().and_then(|d| d.dummy_index) {
            Some(i) if self.dummies == DummyStyle::Index => format!("{name}{i}"),
            Some(i) if self.dummies == DummyStyle::Key => format!("({}_{i})", &name[1..]),
            _ => name,
        }
    }

    /// `_print_Wild`.
    pub fn print_Wild(&self, e: &Expr) -> String {
        format!("{}_", e.name().expect("a Wild"))
    }

    /// `_print_BooleanTrue`.
    pub fn print_BooleanTrue(&self, _e: &Expr) -> String {
        "True".to_string()
    }

    /// `_print_BooleanFalse`.
    pub fn print_BooleanFalse(&self, _e: &Expr) -> String {
        "False".to_string()
    }

    /// `_print_Str`: `self._print(s.name)`.
    pub fn print_Str(&self, e: &Expr) -> String {
        if self.repr_strings {
            // Str does not to be printed same as str here
            return format!("Str({})", self.print_py_str(e.name().expect("a Str")));
        }
        self.print_py_str(e.name().expect("a Str"))
    }

    /// `_print_str`.
    pub fn print_str(&self, s: &str) -> String {
        if self.repr_strings {
            return crate::py::repr_str(s);
        }
        s.to_string()
    }

    /// `self._print_Add(expr, order=order)`.
    pub(super) fn print_sum(&self, e: &Expr, order: &str) -> String {
        let own = self.derived().and_then(|p| p.own_add(e, order));
        own.unwrap_or_else(|| self.print_Add(e, Some(order)))
    }

    /// `_print_Add(expr, order)`.
    pub fn print_Add(&self, e: &Expr, order: Option<&str>) -> String {
        let terms = super::as_ordered_terms(self.settings.order.as_deref(), e, order);
        let precedence = prec(e);
        let mut l: Vec<String> = Vec::new();
        for term in &terms {
            let mut t = self.print(term);
            let mut sign = "+";
            if t.starts_with('-') && !term.is_Add() {
                sign = "-";
                t.remove(0);
            }
            l.push(sign.to_string());
            if prec(term) < precedence || term.is_Add() {
                l.push(format!("({t})"));
            } else {
                l.push(t);
            }
        }
        if l.is_empty() {
            raise(ErrorKind::IndexError, "pop from empty list");
        }
        let sign = l.remove(0);
        let sign = if sign == "+" { "" } else { &sign };
        format!("{sign}{}", l.join(" "))
    }

    /// `_print_And`.
    pub fn print_And(&self, e: &Expr) -> String {
        let mut args = e.args().to_vec();
        // `for j, i in enumerate(args)` sees the list as it is changed
        for j in 0..args.len() {
            let i = &args[j];
            if i.is_a(Tag::Relational)
                && crate::relational::rhs(&crate::relational::canonical(i))
                    .is_cls(C::NegativeInfinity)
            {
                let x = args.remove(j);
                args.insert(0, x);
            }
        }
        self.stringify(&args, " & ", PREC_BITWISE_AND)
    }

    /// `_print_Basic`.
    pub fn print_Basic(&self, e: &Expr) -> String {
        let l: Vec<String> = e.args().iter().map(|o| self.print(o)).collect();
        format!("{}({})", e.class_name(), l.join(", "))
    }

    /// `_print_tuple` (and `_print_Tuple`).
    fn print_tuple(&self, v: &[Expr]) -> String {
        if v.len() == 1 {
            format!("({},)", self.print(&v[0]))
        } else {
            format!("({})", self.stringify(v, ", ", 0))
        }
    }

    /// `self._print(tuple(v))`.
    fn print_py_tuple(&self, v: &[Expr]) -> String {
        self.print_level.set(self.print_level.get() + 1);
        let _guard = LevelGuard(&self.print_level);
        if let Some(p) = self.derived() {
            return p.print_py(&Obj::Tuple(v.iter().cloned().map(Obj::Expr).collect()));
        }
        self.print_tuple(v)
    }

    /// `_print_Derivative`.
    pub fn print_Derivative(&self, e: &Expr) -> String {
        let mut parts = vec![self.print(e.arg(0))];
        for i in &e.args()[1..] {
            let vc = items(i, 2);
            parts.push(if vc[1] == s::one() {
                self.print(&vc[0])
            } else {
                self.print(i)
            });
        }
        format!("Derivative({})", parts.join(", "))
    }

    /// `_print_Function`.
    pub fn print_Function(&self, e: &Expr) -> String {
        format!("{}({})", e.class_name(), self.stringify(e.args(), ", ", 0))
    }

    /// `_print_Heaviside`: like `_print_Function`, but `pargs` leaves out
    /// the default second argument 1/2.
    pub fn print_Heaviside(&self, e: &Expr) -> String {
        format!("Heaviside({})", self.stringify(super::pargs(e), ", ", 0))
    }

    /// `_print_Integral` and `_print_Sum`.
    fn print_limits_expr(&self, name: &str, e: &Expr) -> String {
        let l: Vec<String> = e.args()[1..]
            .iter()
            .map(|xab| {
                let v = items(xab, 1);
                if v.len() == 1 {
                    self.print(&v[0])
                } else {
                    self.print_py_tuple(v)
                }
            })
            .collect();
        format!("{name}({}, {})", self.print(e.arg(0)), l.join(", "))
    }

    /// `_print_Interval`.
    pub fn print_Interval(&self, i: &Expr) -> String {
        let [a, b, l, r] = i.args() else {
            raise(ErrorKind::ValueError, "cannot unpack the Interval's args")
        };
        let (l, r) = (l.truthy(), r.truthy());
        let a_inf = a.is_infinite() == Some(true);
        let b_inf = b.is_infinite() == Some(true);
        let m = if a_inf && b_inf {
            ""
        } else if a_inf && !r {
            ""
        } else if b_inf && !l {
            ""
        } else if !l && !r {
            ""
        } else if l && r {
            ".open"
        } else if l {
            ".Lopen"
        } else {
            ".Ropen"
        };
        format!("Interval{m}({}, {})", format_of(a), format_of(b))
    }

    /// `_print_Lambda`.
    pub fn print_Lambda(&self, e: &Expr) -> String {
        let sig = crate::functions::lambda::signature(e);
        let body = crate::functions::lambda::expr(e);
        let v = items(&sig, 0);
        let sig = if v.len() == 1 && v[0].is_symbol() {
            v[0].clone()
        } else {
            sig.clone()
        };
        format!("Lambda({}, {})", self.print(&sig), self.print(&body))
    }

    /// `_print_LatticeOp`.
    pub fn print_LatticeOp(&self, e: &Expr) -> String {
        let mut args = e.args().to_vec();
        crate::compare::sorted_default(&mut args);
        let args: Vec<String> = args.iter().map(|a| self.print(a)).collect();
        format!("{}({})", e.class_name(), args.join(", "))
    }

    /// `_print_Limit`.
    pub fn print_Limit(&self, e: &Expr) -> String {
        let [x, z, z0, dir] = e.args() else {
            raise(ErrorKind::ValueError, "cannot unpack the Limit's args")
        };
        format!(
            "Limit({}, {}, {}, dir='{}')",
            self.print(x),
            self.print(z),
            self.print(z0),
            self.print(dir)
        )
    }

    /// `_print_Mul`.
    pub fn print_Mul(&self, e: &Expr) -> String {
        let precedence = prec(e) as i32;

        // Check for unevaluated Mul. In this case we need to make sure the
        // identities are visible, multiple Rational factors are not combined
        // etc so we display in a straight-forward form that fully preserves
        // all args and their order.
        let args = e.args();
        if args[0].is_cls(C::One)
            || args[1..].iter().any(|a| {
                a.is_a(Tag::Number) || a.is_Pow() && a.args().iter().all(|ai| ai.is_Integer())
            })
        {
            return self.print_unevaluated_Mul(args, precedence);
        }

        let (c, x) = e.as_coeff_Mul(false);
        let (expr, sign) = if lt_zero(&c) {
            (crate::mul::keep_coeff(&neg(&c), &x, true, false), "-")
        } else {
            (e.clone(), "")
        };

        let mut a: Vec<Expr> = Vec::new(); // items in the numerator
        let mut b: Vec<Expr> = Vec::new(); // items that are in the denominator (if any)
        // Will collect all pow with more than one base element and exp = -1
        let mut pow_paren: Vec<Expr> = Vec::new();

        let args = if !matches!(self.settings.order.as_deref(), Some("old" | "none")) {
            crate::compare::as_ordered_factors(&expr, None)
        } else {
            // use make_args in case expr was something like -x -> x
            expr.mul_args()
        };

        // Gather args for numerator/denominator
        for item in args {
            if item.is_commutative() == Some(true)
                && item.is_Pow()
                && lt_zero(&item.arg(1).as_coeff_Mul(false).0)
            {
                let (base, exp) = (item.arg(0), item.arg(1));
                if !exp.is_cls(C::NegativeOne) {
                    // apow(item)
                    let (base, exp) = item.as_base_exp();
                    let mut eargs = exp.mul_args();
                    if eargs[0].is_cls(C::NegativeOne) {
                        eargs.remove(0);
                    } else {
                        eargs[0] = neg(&eargs[0]);
                    }
                    let exp = crate::mul::from_args(eargs, None);
                    b.push(crate::power::pow_with(&base, &exp, false));
                } else {
                    if base.args().len() != 1 && (base.is_Mul() || base.is_Pow()) {
                        // To avoid situations like #14160
                        pow_paren.push(item.clone());
                    }
                    b.push(base.clone());
                }
            } else if item.is_Rational() {
                let (p, q) = (item.p(), item.q());
                if !p.is_one() {
                    a.push(Expr::integer(p));
                }
                if !q.is_one() {
                    b.push(Expr::integer(q));
                }
            } else {
                a.push(item);
            }
        }
        if a.is_empty() {
            a.push(s::one());
        }

        let paren = |x: &Expr| self.parenthesize(x, precedence, false);
        let a_str: Vec<String> = a.iter().map(paren).collect();
        let mut b_str: Vec<String> = b.iter().map(paren).collect();

        // To parenthesize Pow with exp = -1 and having more than one Symbol
        for item in &pow_paren {
            if let Some(i) = b.iter().position(|x| x == item.arg(0)) {
                b_str[i] = format!("({})", b_str[i]);
            }
        }

        let a_str = a_str.join("*");
        match b.len() {
            0 => format!("{sign}{a_str}"),
            1 => format!("{sign}{a_str}/{}", b_str[0]),
            _ => format!("{sign}{a_str}/({})", b_str.join("*")),
        }
    }

    /// The first part of `_print_Mul`, for a Mul that evaluation would
    /// change.
    fn print_unevaluated_Mul(&self, args: &[Expr], precedence: i32) -> String {
        let (d, mut n): (Vec<Expr>, Vec<Expr>) = args
            .iter()
            .cloned()
            .partition(|x| x.is_Pow() && lt_zero(&x.arg(1).as_coeff_Mul(false).0));
        let mut d: Vec<Expr> = d
            .into_iter()
            .map(|di| {
                let (base, exp) = (di.arg(0), di.arg(1));
                let e = if exp.is_Number() {
                    neg(exp)
                } else {
                    let mut dargs = exp.args().to_vec();
                    dargs[0] = neg(&dargs[0]);
                    crate::mul::from_args(dargs, None)
                };
                if ops::sub(&e, &s::one()).truthy() {
                    crate::power::pow_with(base, &e, false)
                } else {
                    base.clone()
                }
            })
            .collect();

        let mut nfactors = Vec::new();
        // don't parenthesize first factor if negative
        if !n.is_empty() && !n[0].is_Add() && n[0].could_extract_minus_sign() {
            nfactors.push(self.print(&n.remove(0)));
        }
        nfactors.extend(n.iter().map(|a| self.parenthesize(a, precedence, false)));
        if nfactors.is_empty() {
            nfactors.push("1".to_string());
        }

        // don't parenthesize first of denominator unless singleton
        let mut dfactors = Vec::new();
        if d.len() > 1 && d[0].could_extract_minus_sign() {
            dfactors.push(self.print(&d.remove(0)));
        }
        dfactors.extend(d.iter().map(|a| self.parenthesize(a, precedence, false)));

        let n = nfactors.join("*");
        let d = dfactors.join("*");
        match dfactors.len() {
            0 => n,
            1 => format!("{n}/{d}"),
            _ => format!("{n}/({d})"),
        }
    }

    /// `_print_Order`.
    pub fn print_Order(&self, e: &Expr) -> String {
        let vp: Vec<&[Expr]> = e.args()[1..].iter().map(|x| items(x, 2)).collect();
        if vp.iter().all(|x| x[1].is_cls(C::Zero)) {
            if vp.len() <= 1 {
                format!("O({})", self.print(e.arg(0)))
            } else {
                let mut v = vec![e.arg(0).clone()];
                v.extend(vp.iter().map(|x| x[0].clone()));
                format!("O({})", self.stringify(&v, ", ", 0))
            }
        } else {
            format!("O({})", self.stringify(e.args(), ", ", 0))
        }
    }

    /// `_print_Subs`.
    pub fn print_Subs(&self, e: &Expr) -> String {
        let [expr, old, new] = e.args() else {
            raise(ErrorKind::ValueError, "cannot unpack the Subs' args")
        };
        let (old, new) = if items(new, 0).len() == 1 {
            (&items(old, 1)[0], &items(new, 1)[0])
        } else {
            (old, new)
        };
        format!(
            "Subs({}, {}, {})",
            self.print(expr),
            self.print(old),
            self.print(new)
        )
    }

    /// `_print_Pow(expr, rational)`.
    pub fn print_Pow(&self, e: &Expr, rational: bool) -> String {
        let precedence = prec(e) as i32;
        let (base, exp) = (e.arg(0), e.arg(1));

        if exp.is_cls(C::Half) && !rational {
            return format!("sqrt({})", self.print(base));
        }

        if e.is_commutative() == Some(true) {
            if neg(exp).is_cls(C::Half) && !rational {
                // Note: Don't test "expr.exp == -S.Half" here, because that
                // will match -0.5, which we don't want.
                return format!("{}/sqrt({})", self.print(&s::one()), self.print(base));
            }
            if exp.is_cls(C::NegativeOne) {
                // Similarly to the S.Half case, don't test with "==" here.
                return format!(
                    "{}/{}",
                    self.print(&s::one()),
                    self.parenthesize(base, precedence, false)
                );
            }
        }
        let x = self.parenthesize(exp, precedence, false);
        format!("{}**{x}", self.parenthesize(base, precedence, false))
    }

    /// `_print_Relational`.
    pub fn print_Relational(&self, e: &Expr) -> String {
        let (lhs, rhs) = (e.arg(0), e.arg(1));
        let op = crate::relational::rel_op(e);
        let name = match op {
            "==" => "Eq",
            "!=" => "Ne",
            _ => {
                let precedence = prec(e) as i32;
                return format!(
                    "{} {op} {}",
                    self.parenthesize(lhs, precedence, false),
                    self.parenthesize(rhs, precedence, false)
                );
            }
        };
        format!("{name}({}, {})", self.print(lhs), self.print(rhs))
    }

    /// `_print_FiniteSet`.
    pub fn print_FiniteSet(&self, e: &Expr) -> String {
        let mut v = e.args().to_vec();
        crate::compare::sorted_default(&mut v);
        let args: Vec<String> = v.iter().map(|x| self.print(x)).collect();
        let args = args.join(", ");
        if v.iter().any(|x| x.has_cls(C::FiniteSet)) {
            format!("FiniteSet({args})")
        } else {
            format!("{{{args}}}")
        }
    }
}

/// The name of the coordinate that a field of `sympy.diffgeom` belongs to:
/// `field._coord_sys.symbols[field._index].name`.
fn coordinate_name(field: &Expr) -> &str {
    crate::diffgeom::symbol_name(field.arg(0), field.arg(1))
}

/// `format(e, "")`, which `str.format` prints `e` with: `str(e)`, but
/// `str(Decimal(str(e)))` for a Float.
pub(super) fn format_of(e: &Expr) -> String {
    let s = str_of(e);
    if !e.is_Float() {
        return s;
    }
    // Decimal.__str__
    let (sign, body) = match s.strip_prefix('-') {
        Some(body) => ("-", body),
        None => ("", s.as_str()),
    };
    if body == "inf" {
        return format!("{sign}Infinity");
    }
    let (mantissa, exp) = body.split_once('e').unwrap_or((body, "0"));
    let mut exp: i64 = exp.parse().expect("a decimal exponent");
    let (int, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    exp -= frac.len() as i64;
    let digits = format!("{int}{frac}");
    let digits = match digits.trim_start_matches('0') {
        "" => "0",
        d => d,
    };
    let n = digits.len() as i64;
    let leftdigits = exp + n;
    let dotplace = if exp <= 0 && leftdigits > -6 {
        leftdigits
    } else {
        1
    };
    let (int, frac) = if dotplace <= 0 {
        (
            "0".to_string(),
            format!(".{}{digits}", "0".repeat(-dotplace as usize)),
        )
    } else if dotplace >= n {
        let zeros = "0".repeat((dotplace - n) as usize);
        (format!("{digits}{zeros}"), String::new())
    } else {
        let (a, b) = digits.split_at(dotplace as usize);
        (a.to_string(), format!(".{b}"))
    };
    let exp = if leftdigits == dotplace {
        String::new()
    } else {
        format!("E{:+}", leftdigits - dotplace)
    };
    format!("{sign}{int}{frac}{exp}")
}

/// `sstr(expr, **settings)`.
pub fn sstr_with(e: &Expr, settings: StrSettings) -> String {
    StrPrinter::new(settings).doprint(e)
}

/// `sstr(expr)` (`str(expr)`) with default settings.
pub fn sstr(e: &Expr) -> String {
    sstr_with(e, StrSettings::default())
}

/// `str(expr)` with the index of each Dummy after its name.
pub(crate) fn sstr_dummy_index(e: &Expr) -> String {
    let mut p = StrPrinter::new(StrSettings::default());
    p.dummies = DummyStyle::Index;
    p.doprint(e)
}

/// `sstr(obj, **settings)` for any Python object.
pub fn sstr_obj(o: &Obj, settings: StrSettings) -> String {
    StrPrinter::new(settings).print_obj(o)
}

/// `sstrrepr(obj, **settings)`: like [`sstr_obj`], but strings print as
/// `repr` prints them.
pub fn sstrrepr(o: &Obj, settings: StrSettings) -> String {
    let mut p = StrPrinter::new(settings);
    p.repr_strings = true;
    p.print_obj(o)
}
