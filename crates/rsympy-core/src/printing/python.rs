//! `sympy.printing.pycode`, `numpy`, `lambdarepr`, `tensorflow` and
//! `pytorch`: the printers of Python code, and of code for the modules it
//! is used with.

use super::codeprinter::{CodePrinter, Target};
use super::{Obj, items, str_of};
use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::functions::{Hints, piecewise};
use crate::generated::ClassId as C;
use crate::generated_codeprinters::{NUMEXPR_FUNCTIONS, TENSORFLOW_MAPPING, TORCH_MAPPING};
use crate::names::module_of;
use crate::numbers::s;
use crate::ops;
use crate::relational::rel_op;
use crate::tensor::{self, array::expressions as arrays};

fn find(table: &[(&str, &'static str)], key: &str) -> Option<&'static str> {
    table.iter().find(|(k, _)| *k == key).map(|(_, v)| *v)
}

/// `version_tuple(version) < than` for the first two numbers.
fn older(version: &str, than: (u32, u32)) -> bool {
    let mut parts = version
        .split(['.', '-', '+'])
        .map(|p| p.parse().unwrap_or(0));
    let mut next = || parts.next().unwrap_or(0);
    (next(), next()) < than
}

/// `_unpack_integral_limits(integral_expr)`: the variables of integration,
/// and the lower and upper limits.
fn unpack_integral_limits(e: &Expr) -> (Vec<Expr>, Vec<&[Expr]>) {
    crate::concrete::limits(e)
        .iter()
        .map(|l| match l.args() {
            [x, limits @ ..] if limits.len() == 2 => (x.clone(), limits),
            _ => raise(
                ErrorKind::NotImplementedError,
                "Only definite integrals are supported",
            ),
        })
        .unzip()
}

/// `ArrayPrinter._get_letter_generator_for_einsum()`.
fn einsum_letters() -> impl FnMut() -> char {
    let mut letters = ('a'..='z').chain('A'..='Z');
    move || {
        letters
            .next()
            .unwrap_or_else(|| raise(ErrorKind::ValueError, "out of letters"))
    }
}

/// `ArrayPrinter._get_einsum_string(subranks, contraction_indices)`.
fn einsum_string(subranks: &[i64], groups: &[Vec<i64>]) -> (String, Vec<char>, Vec<char>) {
    let mut letters = einsum_letters();
    let first = |j: i64| {
        let group = groups.iter().rev().find(|g| g.contains(&j));
        group.and_then(|g| g.iter().min()).copied()
    };
    let mut mapping: Vec<(i64, char)> = Vec::new();
    let (mut words, mut free, mut dummies) = (Vec::new(), Vec::new(), Vec::new());
    let mut counter = 0;
    for rank in subranks {
        let mut word = String::new();
        for i in counter..counter + rank {
            let j = first(i).unwrap_or(i);
            let l = match mapping.iter().find(|(k, _)| *k == j) {
                Some((_, l)) => *l,
                None => {
                    let l = letters();
                    mapping.push((j, l));
                    l
                }
            };
            word.push(l);
            if first(j).is_none() {
                free.push(l);
            } else if !dummies.contains(&l) {
                dummies.push(l);
            }
        }
        counter += rank;
        words.push(word);
    }
    (words.join(","), free, dummies)
}

#[allow(non_snake_case)]
impl CodePrinter {
    /// The methods of the Python printers.
    pub(super) fn python_method(&self, class: &str, name: &str, e: &Expr) -> String {
        match class {
            "" => self.print_known(name, e),
            "AbstractPythonCodePrinter" => self.abstract_python_method(name, e),
            "PythonCodePrinter" => self.plain_python_method(name, e),
            "CmathPrinter" => self.cmath_method(name, e),
            "MpmathPrinter" => self.mpmath_method(name, e),
            "SymPyPrinter" => match name {
                "_print_Function" => {
                    let module = module_of(e.cls());
                    let module = match e.is_cls(C::AppliedUndef) || module.is_empty() {
                        true => String::new(),
                        false => format!("{module}."),
                    };
                    let f = self.module_format(&format!("{module}{}", e.class_name()));
                    format!("{f}({})", self.comma(e.args()))
                }
                _ => self.print_python_Pow(e, false, "sympy.sqrt"),
            },
            "NumPyPrinter" | "SciPyPrinter" | "JaxPrinter" => self.numpy_method(class, name, e),
            "LambdaPrinter" => self.lambda_method(name, e),
            "NumExprPrinter" => self.numexpr_method(name, e),
            "IntervalPrinter" => match name {
                "_print_Integer" => format!("mpi('{}')", self.base.print_Integer(e)),
                "_print_Pow" => self.base.print_Pow(e, true),
                _ => format!("mpi('{}')", self.base.print_Rational(e)),
            },
            "TensorflowPrinter" => self.tensorflow_method(name, e),
            "TorchPrinter" => self.torch_method(name, e),
            "ArrayPrinter" => self.array_method(name, e),
            _ => not_ported(format!("printing with {class}.{name}")),
        }
    }

    /// `AbstractPythonCodePrinter._print_Piecewise`.
    pub(super) fn print_python_piecewise(&self, e: &Expr, target: Target<'_>) -> String {
        let mut result = String::from("(");
        let mut ends_true = false;
        for (i, p) in e.args().iter().enumerate() {
            if i > 0 {
                result += " else ";
            }
            result += &format!("({})", self.print_piece(p.arg(0), target));
            let c = self.print(p.arg(1));
            ends_true = i + 1 == e.args().len() && c == "True";
            if !ends_true {
                result += &format!(" if {c}");
            }
        }
        result + if ends_true { ")" } else { " else None)" }
    }

    /// `_print_known_func` and `_print_known_const`.
    fn print_known(&self, name: &str, e: &Expr) -> String {
        if name == "_print_known_func" {
            let known = self.known_name(e.class_name());
            return self.python_call(&known, e.args());
        }
        let known = find(self.info.known_constants, e.class_name());
        self.module_format(
            known.unwrap_or_else(|| raise(ErrorKind::KeyError, format!("'{}'", e.class_name()))),
        )
    }

    /// `"{}({})".format(self._module_format(f), ...)`.
    fn python_call(&self, f: &str, args: &[Expr]) -> String {
        format!("{}({})", self.module_format(f), self.comma(args))
    }

    /// The name of a function of the array module.
    fn array_function(&self, name: &str) -> String {
        self.module_format(&format!("{}.{name}", self.info.module))
    }

    /// `AbstractPythonCodePrinter`.
    fn abstract_python_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_NaN" => "float('nan')".to_string(),
            "_print_Infinity" => "float('inf')".to_string(),
            "_print_NegativeInfinity" => "float('-inf')".to_string(),
            "_print_ComplexInfinity" => self.method("NaN", e),
            "_print_Mod" => {
                let args: Vec<String> = e.args().iter().map(|x| self.paren(x, e)).collect();
                if args.len() < 2 {
                    raise(
                        ErrorKind::IndexError,
                        "Replacement index 1 out of range for positional args tuple",
                    );
                }
                format!("{} % {}", args[0], args[1])
            }
            "_print_Piecewise" => self.print_python_piecewise(e, Target::Expression),
            "_print_Relational" => {
                let (lhs, rhs) = (self.print(e.arg(0)), self.print(e.arg(1)));
                format!("({lhs} {} {rhs})", rel_op(e))
            }
            "_print_ITE" => self.print(&e.rewrite("Piecewise")),
            "_print_Sum" => {
                let function = self.print(e.arg(0));
                let loops: Vec<String> = crate::concrete::limits(e)
                    .iter()
                    .rev()
                    .map(|l| match items(l, 0) {
                        [i, a, b] => {
                            let (i, a, b) = (self.print(i), self.print(a), self.print(b));
                            format!("for {i} in range({a}, {b}+1)")
                        }
                        _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
                    })
                    .collect();
                format!("(builtins.sum({function} {}))", loops.join(" "))
            }
            "_print_ImaginaryUnit" => "1j".to_string(),
            "_print_KroneckerDelta" => {
                let [a, b] = e.args() else {
                    raise(
                        ErrorKind::ValueError,
                        "too many values to unpack (expected 2)",
                    )
                };
                format!("(1 if {} == {} else 0)", self.print(a), self.print(b))
            }
            _ => not_ported(format!("AbstractPythonCodePrinter.{name}")),
        }
    }

    /// `AbstractPythonCodePrinter._hprint_Pow(expr, rational, sqrt)`: this
    /// preprocesses the `sqrt` as math formatter and prints division.
    pub(crate) fn print_python_Pow(&self, e: &Expr, rational: bool, sqrt: &str) -> String {
        let (base, exp) = (e.arg(0), e.arg(1));
        if exp.is_cls(C::Half) && !rational {
            return self.python_call(sqrt, std::slice::from_ref(base));
        }
        if e.is_commutative() == Some(true) && !rational {
            if super::neg(exp).is_cls(C::Half) {
                let func = self.module_format(sqrt);
                return format!("{}/{func}({})", self.print(&s::one()), self.print(base));
            }
            if exp.is_cls(C::NegativeOne) {
                return format!("{}/{}", self.print(&s::one()), self.paren(base, e));
            }
        }
        format!("{}**{}", self.paren(base, e), self.paren(exp, e))
    }

    /// `PythonCodePrinter`.
    fn plain_python_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_sign" => {
                let f = self.module_format("math.copysign");
                let x = self.print(e.arg(0));
                format!("(0.0 if {x} == 0 else {f}(1, {x}))")
            }
            "_print_Not" => format!("not {}", self.paren(e.arg(0), e)),
            "_print_IndexedBase" => str_of(e.arg(0)),
            "_print_Indexed" => format!("{}[{}]", str_of(e.arg(0)), self.comma(&e.args()[1..])),
            "_print_Pow" => self.print_python_Pow(e, false, "math.sqrt"),
            "_print_Rational" => format!(
                "{}/{}",
                super::py_int_str(&e.p()),
                super::py_int_str(&e.q())
            ),
            "_print_Half" => self.method("Rational", e),
            "_print_frac" => self.method("Mod", &crate::functions::mod_(e.arg(0), &s::one())),
            "_print_Symbol" => {
                let name = self.print_Symbol(e);
                if self.info.reserved_words.contains(&&*name) {
                    return self.reserved_name(name);
                }
                // Remove curly braces from subscripted variables
                match name.contains('{') {
                    true => name.replace(['{', '}'], ""),
                    false => name,
                }
            }
            _ => not_ported(format!("PythonCodePrinter.{name}")),
        }
    }

    fn cmath_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_Pow" => self.print_python_Pow(e, false, "cmath.sqrt"),
            // self._print(e) of a Float is this method again
            "_print_Float" => raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            ),
            "_print_known_func" => {
                let name = e.class_name();
                match self.info.known_functions.iter().find(|f| f.0 == name) {
                    Some((_, super::codeprinter::Known::Name(f))) => {
                        format!("cmath.{f}({})", self.comma(e.args()))
                    }
                    _ => self.print_Function(e),
                }
            }
            "_print_known_const" => find(self.info.known_constants, e.class_name())
                .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("'{}'", e.class_name())))
                .to_string(),
            "_print_re" => format!("({}).real", self.print(e.arg(0))),
            "_print_im" => format!("({}).imag", self.print(e.arg(0))),
            _ => not_ported(format!("CmathPrinter.{name}")),
        }
    }

    fn mpmath_method(&self, name: &str, e: &Expr) -> String {
        match name {
            // This does not handle setting mpmath.mp.dps. It is assumed that
            // the caller of the lambdified function will have set it to
            // sufficient precision to match the Floats in the expression.
            "_print_Float" => {
                let (m, _) = e.as_float().expect("a Float");
                let f = self.module_format("mpmath.mpf");
                format!("{f}(({}, {}, {}, {}))", m.sign, m.man, m.exp, m.bc)
            }
            "_print_Rational" | "_print_Half" => {
                let f = self.module_format("mpmath.mpf");
                format!("{f}({})/{f}({})", e.p(), e.q())
            }
            "_print_uppergamma" => format!(
                "{}({}, {}, {})",
                self.module_format("mpmath.gammainc"),
                self.print(e.arg(0)),
                self.print(e.arg(1)),
                self.module_format("mpmath.inf")
            ),
            "_print_lowergamma" => format!(
                "{}({}, 0, {})",
                self.module_format("mpmath.gammainc"),
                self.print(e.arg(0)),
                self.print(e.arg(1))
            ),
            "_print_Pow" => self.print_python_Pow(e, false, "mpmath.sqrt"),
            "_print_Integral" => {
                let (variables, limits) = unpack_integral_limits(e);
                format!(
                    "{}(lambda {}: {}, {})",
                    self.module_format("mpmath.quad"),
                    self.comma(&variables),
                    self.print(e.arg(0)),
                    self.print_limits(&limits)
                )
            }
            _ => not_ported(format!("MpmathPrinter.{name}")),
        }
    }

    /// `(a, b), (c, d)`.
    fn print_limits(&self, limits: &[&[Expr]]) -> String {
        let limits: Vec<String> = limits
            .iter()
            .map(|l| format!("({})", self.comma(l)))
            .collect();
        limits.join(", ")
    }

    /// The class attributes `_add`, `_einsum`, `_transpose`, `_ones` and
    /// `_zeros` with the module in front.
    fn array_operation(&self, name: &'static str) -> String {
        let name = match (self.info.module, name) {
            ("tensorflow", "add") => "math.add",
            ("tensorflow", "einsum") => "linalg.einsum",
            ("torch", "transpose") => "t",
            _ => name,
        };
        format!("{}.{name}", self.info.module)
    }

    /// The methods of `ArrayPrinter`.
    fn array_method(&self, name: &str, e: &Expr) -> String {
        let f = |name| self.module_format(&self.array_operation(name));
        let commas = |v: &[Expr]| self.print_all(v).join(",");
        match name {
            "_print_ArrayTensorProduct" => {
                let mut letters = einsum_letters();
                let words: Vec<String> = (arrays::subranks(e).iter())
                    .map(|i| (0..*i).map(|_| letters()).collect())
                    .collect();
                let args = self.comma(e.args());
                format!("{}(\"{}\", {args})", f("einsum"), words.join(","))
            }
            "_print_ArrayContraction" => {
                let base = e.arg(0);
                let (elems, ranks) = match base.is_cls(C::ArrayTensorProduct) {
                    true => (commas(base.args()), arrays::subranks(base)),
                    false => {
                        let n = arrays::shape(base).map_or_else(
                            || {
                                raise(
                                    ErrorKind::TypeError,
                                    "object of type 'NoneType' has no len()",
                                )
                            },
                            |s| s.len(),
                        );
                        (self.print(base), vec![n as i64])
                    }
                };
                let groups = arrays::classes::groups(e);
                let (text, mut free, _) = einsum_string(&ranks, &groups);
                if groups.is_empty() {
                    return self.print(base);
                }
                free.sort_unstable();
                let free: String = free.iter().collect();
                format!("{}(\"{text}->{free}\", {elems})", f("einsum"))
            }
            "_print_ArrayDiagonal" => {
                let base = e.arg(0);
                let (elems, ranks) = match base.is_cls(C::ArrayTensorProduct) {
                    true => (base.args(), arrays::subranks(base)),
                    false => (std::slice::from_ref(base), arrays::subranks(e)),
                };
                let groups = arrays::classes::groups(e);
                let (text, free, dummies) = einsum_string(&ranks, &groups);
                let out: String = free.iter().chain(&dummies).collect();
                let elems = self.comma(elems);
                format!("{}(\"{text}->{out}\", {elems})", f("einsum"))
            }
            "_print_PermuteDims" => {
                let form = arrays::classes::permutation(e).iter();
                let form: Vec<Expr> = form.map(|i| Expr::integer(*i as i64)).collect();
                let base = self.print(e.arg(0));
                format!("{}({base}, [{}])", f("transpose"), self.comma(&form))
            }
            "_print_ArrayAdd" => self.fold_binary(&self.array_operation("add"), e.args()),
            "_print_OneArray" => format!("{}(({},))", f("ones"), commas(e.args())),
            "_print_ZeroArray" => format!("{}(({},))", f("zeros"), commas(e.args())),
            // self._print_ArraySymbol(expr)
            "_print_IndexedBase" => str_of(e.arg(0)),
            _ => not_ported(format!("ArrayPrinter.{name}")),
        }
    }

    /// `ArrayPrinter._print_Assignment`.
    pub(super) fn print_array_assignment(&self, lhs: &Expr, rhs: &Expr) -> String {
        let arrayify = |e: &Expr| match catch(|| arrays::indexed::convert_indexed_to_array(e, &[]))
        {
            Err(err) if err.kind == ErrorKind::NotPortedYet => reraise(err),
            r => r.unwrap_or_else(|_| e.clone()),
        };
        let (lhs, rhs) = (self.print(&arrayify(lhs)), self.print(&arrayify(rhs)));
        format!("{lhs} = {rhs}")
    }

    /// `NumPyPrinter._print_NDimArray`.
    fn print_numpy_array(&self, e: &Expr) -> String {
        let shape = tensor::array::shape(e);
        let ints = |v: &[i64]| v.iter().map(|i| Obj::Expr(Expr::integer(*i))).collect();
        if shape.is_empty() {
            let x = self.print(&tensor::array::getitem(e, &[]));
            return format!("{}({x})", self.array_function("array"));
        }
        if shape.contains(&0) {
            let shape = self.print_list_item(&Obj::Tuple(ints(&shape)));
            let f = self.module_format(&self.array_operation("zeros"));
            return format!("{f}({shape})");
        }
        let list = tensor::array::nested_list(e);
        format!(
            "{}({})",
            self.array_function("array"),
            self.print_list_item(&list)
        )
    }

    /// `NumPyPrinter`, `SciPyPrinter` and `JaxPrinter`.
    fn numpy_method(&self, class: &str, name: &str, e: &Expr) -> String {
        let of = |f: &str| format!("{}({})", self.array_function(f), self.print(e.arg(0)));
        let scipy = |f: &str| self.module_format(&format!("scipy.special.{f}"));
        // One of the functions the scipy function returns
        let part = |f: &str, i: usize| format!("{}({})[{i}]", scipy(f), self.print(e.arg(0)));
        let junction = |all: &str, f: &str| {
            let args = self.print_all(e.args()).join(",");
            if class == "JaxPrinter" {
                // These need specific override to allow for the lack of
                // "jax.numpy.reduce"
                return format!(
                    "{}({}.asarray([{args}]), axis=0)",
                    self.array_function(all),
                    self.module_format(self.info.module)
                );
            }
            format!("{}.reduce(({args}))", self.array_function(f))
        };
        match name {
            "_print_NDimArray" => self.print_numpy_array(e),
            "_print_MatrixSolve" => format!(
                "{}({})",
                self.array_function("linalg.solve"),
                self.comma(e.args())
            ),
            "_print_NegativeInfinity" => format!("-{}", self.print(&s::infinity())),
            "_print_Piecewise" => {
                let cond = |c: &Expr| match c.has_cls(C::ITE) {
                    // Problem having an ITE in the cond.
                    true => {
                        self.print(&crate::logic::boolalg::simplify_logic(c, None, true, false))
                    }
                    false => self.print(c),
                };
                let exprs: Vec<String> = e.args().iter().map(|p| self.print(p.arg(0))).collect();
                let conds: Vec<String> = e.args().iter().map(|p| cond(p.arg(1))).collect();
                format!(
                    "{}([{}], [{}], default={})",
                    self.array_function("select"),
                    conds.join(","),
                    exprs.join(","),
                    self.print(&s::nan())
                )
            }
            "_print_Relational" => {
                let op = match rel_op(e) {
                    "==" => "equal",
                    "!=" => "not_equal",
                    "<" => "less",
                    "<=" => "less_equal",
                    ">" => "greater",
                    _ => "greater_equal",
                };
                format!("{}({})", self.array_function(op), self.comma(e.args()))
            }
            "_print_And" => junction("all", "logical_and"),
            "_print_Or" => junction("any", "logical_or"),
            "_print_Not" => of("logical_not"),
            "_print_Pow" => {
                // XXX Workaround for negative integer power error
                let exp = e.arg(1);
                let sqrt = format!("{}.sqrt", self.info.module);
                if exp.is_integer() == Some(true) && exp.is_negative() == Some(true) {
                    let exp = crate::evalf::evalf(exp, 15);
                    let e = crate::power::pow_with(e.arg(0), &exp, false);
                    return self.print_python_Pow(&e, false, &sqrt);
                }
                self.print_python_Pow(e, false, &sqrt)
            }
            "_print_Min" | "_print_minimum" => self.print_minimum_maximum("minimum", e),
            "_print_Max" | "_print_maximum" => self.print_minimum_maximum("maximum", e),
            "_print_arg" => of("angle"),
            "_print_im" => of("imag"),
            "_print_re" => of("real"),
            "_print_Mod" => format!("{}({})", self.array_function("mod"), self.comma(e.args())),
            "_print_sinc" => format!(
                "{}({})",
                self.array_function("sinc"),
                self.print(&ops::div(e.arg(0), &s::pi()))
            ),
            // SciPy's lpmv has a different order of arguments from
            // assoc_legendre
            "_print_assoc_legendre" => format!(
                "{}({}, {}, {})",
                scipy("lpmv"),
                self.print(e.arg(1)),
                self.print(e.arg(0)),
                self.print(e.arg(2))
            ),
            "_print_lowergamma" | "_print_uppergamma" => {
                let f = if name == "_print_lowergamma" {
                    "gammainc"
                } else {
                    "gammaincc"
                };
                let (a, x) = (self.print(e.arg(0)), self.print(e.arg(1)));
                format!("{}({a})*{}({a}, {x})", scipy("gamma"), scipy(f))
            }
            "_print_betainc" | "_print_betainc_regularized" => {
                let f = scipy("betainc");
                let [a, b, x1, x2] = [0, 1, 2, 3].map(|i| self.print(e.arg(i)));
                if name == "_print_betainc_regularized" {
                    return format!("{f}({a}, {b}, {x2}) - {f}({a}, {b}, {x1})");
                }
                let beta = scipy("beta");
                format!(
                    "({f}({a}, {b}, {x2}) - {f}({a}, {b}, {x1})) \
                     \x20           * {beta}({a}, {b})"
                )
            }
            "_print_fresnels" => part("fresnel", 0),
            "_print_fresnelc" => part("fresnel", 1),
            "_print_airyai" => part("airy", 0),
            "_print_airyaiprime" => part("airy", 1),
            "_print_airybi" => part("airy", 2),
            "_print_airybiprime" => part("airy", 3),
            "_print_Si" => part("sici", 0),
            "_print_Ci" => part("sici", 1),
            // scipy's bernoulli is inconsistent with SymPy's so rewrite
            "_print_bernoulli" | "_print_harmonic" => {
                let new =
                    crate::functions::eval_rewrite_as_of(e, "zeta", e.args(), &Hints::default());
                match new.flatten() {
                    Some(new) => self.print(&new),
                    None => not_ported(format!("rewriting {} as zeta", e.class_name())),
                }
            }
            "_print_Integral" => {
                let (variables, limits) = unpack_integral_limits(e);
                // nicer (but not necessary) to prefer quad over nquad for 1D
                // case
                let f = match limits.len() {
                    1 => "scipy.integrate.quad",
                    _ => "scipy.integrate.nquad",
                };
                let f = self.module_format(f);
                let text = match &*limits {
                    [l] => self.comma(l),
                    l => format!("({})", self.print_limits(l)),
                };
                format!(
                    "{f}(lambda {}: {}, {text})[0]",
                    self.comma(&variables),
                    self.print(e.arg(0))
                )
            }
            _ => not_ported(format!("{class}.{name}")),
        }
    }

    /// `NumPyPrinter._print_minimum` and `_print_maximum`.
    fn print_minimum_maximum(&self, name: &str, e: &Expr) -> String {
        let op = self.array_function(name);
        match e.args() {
            [] => raise(
                ErrorKind::NotImplementedError,
                format!("Need at least one argument for {op}"),
            ),
            [x] => self.print(x),
            args => format!(
                "{}({op}, [{}])",
                self.module_format("functools.reduce"),
                self.comma(args)
            ),
        }
    }

    fn lambda_method(&self, name: &str, e: &Expr) -> String {
        let junction = |op: &str| {
            let mut args = e.args().to_vec();
            crate::compare::sorted_default(&mut args);
            let args: Vec<String> = args
                .iter()
                .map(|a| format!("({})", self.print(a)))
                .collect();
            format!("({})", args.join(op))
        };
        match name {
            "_print_And" => junction(" and "),
            "_print_Or" => junction(" or "),
            "_print_Not" => format!("(not ({}))", self.print(e.arg(0))),
            "_print_BooleanTrue" => "True".to_string(),
            "_print_BooleanFalse" => "False".to_string(),
            "_print_ITE" => format!(
                "(({}) if ({}) else ({}))",
                self.print(e.arg(1)),
                self.print(e.arg(0)),
                self.print(e.arg(2))
            ),
            "_print_NumberSymbol" => str_of(e),
            "_print_Pow" => self.base.print_Pow(e, false),
            _ => not_ported(format!("LambdaPrinter.{name}")),
        }
    }

    /// `NumExprPrinter`: numexpr works by altering the string passed to
    /// numexpr.evaluate rather than by populating a namespace.
    fn numexpr_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_ImaginaryUnit" => "1j".to_string(),
            "_print_Function" => match find(NUMEXPR_FUNCTIONS, e.class_name()) {
                Some(f) => format!("{f}({})", self.comma(e.args())),
                // check for implemented_function
                None if let Some(imp) = e.undef_data().and_then(|u| u.imp) => {
                    use crate::parsing::{Obj, dispatch};
                    let args = e.args().iter().cloned().map(Obj::Expr);
                    match dispatch::call(&imp.get(), args.collect(), vec![]) {
                        Obj::Expr(v) => format!("({})", self.print(&v)),
                        Obj::Int(v) => format!("({v})"),
                        _ => not_ported("numexpr code for this value of _imp_"),
                    }
                }
                None => raise(
                    ErrorKind::TypeError,
                    format!("numexpr does not support function '{}'", e.class_name()),
                ),
            },
            "_print_Piecewise" => {
                let exprs: Vec<String> = e.args().iter().map(|p| self.print(p.arg(0))).collect();
                let conds: Vec<String> = e.args().iter().map(|p| self.print(p.arg(1))).collect();
                let mut ans = String::new();
                for (i, (c, x)) in conds.iter().zip(&exprs).enumerate() {
                    if c == "True" {
                        return format!("{ans}{x}{}", ")".repeat(i));
                    }
                    ans += &format!("where({c}, {x}, ");
                }
                // simplest way to put a nan (numexpr issue 298)
                format!("{ans}log(-1){}", ")".repeat(conds.len()))
            }
            "_print_ITE" => self.print(&e.rewrite("Piecewise")),
            "blacklisted" => raise(
                ErrorKind::TypeError,
                format!("numexpr cannot be used with {}", e.class_name()),
            ),
            _ => not_ported(format!("NumExprPrinter.{name}")),
        }
    }

    /// `_print_Function` of the TensorFlow and PyTorch printers.
    fn print_mapped(&self, mapping: &[(&str, &'static str)], e: &Expr) -> String {
        // (the class itself, not one of the same name)
        let op = match e.is_cls(C::AppliedUndef) {
            true => None,
            false => find(mapping, e.class_name()),
        };
        let Some(op) = op else {
            return self.print_not_supported(e);
        };
        let children = self.print_all(e.args());
        let op = self.module_format(op);
        match &*children {
            [x] => format!("{op}({x})"),
            [] => raise(ErrorKind::IndexError, "list index out of range"),
            [first, rest @ ..] => {
                // _expand_fold_binary_op
                let open = format!("{op}(").repeat(rest.len());
                let rest: Vec<String> = rest.iter().map(|x| format!(", {x})")).collect();
                format!("{open}{first}{}", rest.concat())
            }
        }
    }

    /// `_print_Piecewise` of the TensorFlow and PyTorch printers.
    fn print_where(&self, f: &str, e: &Expr) -> String {
        let f = self.module_format(f);
        let first = e.arg(0);
        let (cond, value) = (self.print(first.arg(1)), self.print(first.arg(0)));
        let rest = match &e.args()[1..] {
            [] => "0".to_string(),
            rest => self.print(&piecewise::piecewise(
                rest.iter()
                    .map(|p| (p.arg(0).clone(), p.arg(1).clone()))
                    .collect(),
            )),
        };
        format!("{f}({cond}, {value}, {rest})")
    }

    /// `_print_Pow` of the TensorFlow and PyTorch printers.
    fn print_pow_function(&self, sqrt: &str, pow: &str, e: &Expr) -> String {
        match e.arg(1).is_cls(C::Half) {
            true => self.python_call(sqrt, &e.args()[..1]),
            false => self.python_call(pow, e.args()),
        }
    }

    fn tensorflow_method(&self, name: &str, e: &Expr) -> String {
        let old = |than| match self.setting("tensorflow_version") {
            None | Some(super::Obj::None) => false,
            Some(super::Obj::Str(v)) => !v.is_empty() && older(v, than),
            Some(_) => not_ported("this tensorflow_version"),
        };
        match name {
            "_print_Function" => self.print_mapped(TENSORFLOW_MAPPING, e),
            "_print_Derivative" => {
                let variables = crate::derivative::variables(e);
                let mut out = self.print(e.arg(0));
                for x in variables {
                    let f = self.module_format("tensorflow.gradients");
                    out = format!("{f}({out}, {})[0]", self.print(&x));
                }
                out
            }
            "_print_Transpose" => {
                let f = match old((1, 14)) {
                    true => "tensorflow.matrix_transpose",
                    false => "tensorflow.linalg.matrix_transpose",
                };
                format!("{}({})", self.module_format(f), self.print(e.arg(0)))
            }
            "_print_Piecewise" if old((1, 0)) => self.print_where("tensorflow.select", e),
            "_print_Piecewise" => self.print_where("tensorflow.where", e),
            "_print_Pow" => {
                self.print_pow_function("tensorflow.math.sqrt", "tensorflow.math.pow", e)
            }
            _ => not_ported(format!("TensorflowPrinter.{name}")),
        }
    }

    fn torch_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_Function" => self.print_mapped(TORCH_MAPPING, e),
            "_print_Derivative" => {
                let variables = crate::derivative::variables(e);
                let mut out = self.print(e.arg(0));
                if let [x] = &*variables {
                    return format!("torch.autograd.grad({out}, {})[0]", self.print(x));
                }
                // Group variables by base symbol
                let mut groups: Vec<(&Expr, usize)> = Vec::new();
                for x in &variables {
                    match groups.iter_mut().find(|g| g.0 == x) {
                        Some(g) => g.1 += 1,
                        None => groups.push((x, 1)),
                    }
                }
                for (x, order) in groups {
                    for _ in 0..order {
                        out = format!(
                            "torch.autograd.grad({out}, {}, create_graph=True)[0]",
                            self.print(x)
                        );
                    }
                }
                out
            }
            "_print_Piecewise" => self.print_where("torch.where", e),
            "_print_Pow" => self.print_pow_function("torch.sqrt", "torch.pow", e),
            "_print_conjugate" => self.python_call("torch.conj", &e.args()[..1]),
            "_print_ImaginaryUnit" => "1j".to_string(),
            "_print_Heaviside" => {
                let x = self.print(e.arg(0));
                let h = match e.args().get(1) {
                    Some(h) => self.print(h),
                    None => "0.5".to_string(),
                };
                format!("{}({x}, {h})", self.module_format("torch.heaviside"))
            }
            "_print_gamma" => self.python_call("torch.special.gamma", &e.args()[..1]),
            "_print_polygamma" => {
                if !e.arg(0).is_cls(C::Zero) {
                    raise(
                        ErrorKind::NotImplementedError,
                        "PyTorch only supports digamma (0th order polygamma)",
                    );
                }
                self.python_call("torch.special.digamma", &e.args()[1..2])
            }
            _ => not_ported(format!("TorchPrinter.{name}")),
        }
    }
}
