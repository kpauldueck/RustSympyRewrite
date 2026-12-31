# Moving from SymPy to rsympy

For the homework application: every call of SymPy in its code today, by the
application's own files (its audit of October 2026, section 1), with the call of
`rsympy` that takes its place. The Python line is the comment, the Rust line
below it does the same. [API.md](API.md) has the reasons and the rest.

Both sides are checked: `cargo test -p rsympy --doc` runs the Rust lines, and
`python oracle/moving.py` runs the Python lines in SymPy and compares them with
the values in the Rust ones.

Four things differ everywhere:

- Every function gives a `Result`: `?` passes the error on, where Python raises.
- `==` compares how expressions are built, as in Python. `equivalent` compares
  what they mean.
- There are no methods like `e.subs(...)`: they are functions, `subs(&e, ...)`.
- `&e` lends an expression, `e` gives it away. A clone is cheap.

## `normalization/latex_parser.py`

The file has two readers and a placeholder for `\pi`, because the Lark reader of
SymPy lacks it. In Rust one `Parser` does all of that.

```rust
use rsympy::{Parser, functions, symbol};

let reader = Parser::new().only(["x", "y", "t"]).name("e", functions::e());

// parse_latex(r"\frac{x}{2} + 1", backend="lark")
assert_eq!(reader.parse_latex(r"\frac{x}{2} + 1")?.to_string(), "x/2 + 1");

// parse_latex(r"2 PICONST x".replace("PICONST", "p"), backend="lark").subs(Symbol("p"), pi)
assert_eq!(reader.parse_latex(r"2 \pi x")?.to_string(), "2*pi*x");

// parse_latex(r"x y^{2}", backend="lark").free_symbols == {x, y}
let e = reader.parse_latex(r"x y^{2}")?;
assert!(e.free_symbols().len() == 2 && e.has(&symbol("x")) && e.has(&symbol("y")));
# Ok::<(), rsympy::Error>(())
```

`only` is also the check for allowed symbols and for unknown commands: `\Delta x`,
`\overline{AB}` and `\vec{v}` are errors that name the piece, unless you declare
them.

```rust
use rsympy::{Parser, functions, symbol};

let typed = Parser::new().implicit_multiplication().only(["x", "y"]);

// parse_expr("2x(x + 1)", transformations=standard_transformations + (implicit_multiplication_application,))
assert_eq!(typed.parse("2x(x + 1)")?.to_string(), "2*x*(x + 1)");

// parse_expr("x + pi", local_dict={"pi": pi, "oo": oo})
assert_eq!(typed.parse("x + pi")?.to_string(), "x + pi");

// parse_expr("3*x**2 - sqrt(2)/2")
assert_eq!(rsympy::parse("3*x**2 - sqrt(2)/2")?.to_string(), "3*x**2 - sqrt(2)/2");

// parse_expr("x_1 + e").subs(Symbol("e"), E)
let named = Parser::new().name("e", functions::e());
assert_eq!(named.parse("x_1 + e")?.to_string(), "x_1 + E");

// parse_latex("x_{1}").subs(Symbol("x_{1}"), Symbol("x_1"))
let named = Parser::new().name("x_{1}", symbol("x_1"));
assert_eq!(named.parse_latex("x_{1}")?.to_string(), "x_1");

// parse_latex(r"\left|x - 2\right|", backend="lark")
assert_eq!(typed.parse_latex(r"\left|x - 2\right|")?.to_string(), "Abs(x - 2)");

assert!(typed.parse("x + z").is_err());
assert!(typed.parse_latex(r"\Delta x").is_err());
assert!(typed.parse_latex(r"\overline{AB}").is_err());
# Ok::<(), rsympy::Error>(())
```

The comparison:

```rust
use rsympy::{equivalent, expand, parse, simplify, text};

// a, b = parse_expr("(x + 1)**2"), parse_expr("x**2 + 2*x + 1")
let (a, b) = (parse("(x + 1)**2")?, parse("x**2 + 2*x + 1")?);

// simplify(a - b) == 0
assert!(equivalent(&a, &b)?);

// simplify(a - b)
assert_eq!(simplify(&a - &b)?, 0.into());

// expand(a) == expand(b)
assert!(expand(&a)? == expand(&b)?);

// str(a)
assert_eq!(text(&a)?, "(x + 1)**2");
# Ok::<(), rsympy::Error>(())
```

> `a - b` with a typed `x = 2` is an error in Python and a panic in Rust. Use
> `equivalent(&a, &b)`, or `run(move || Ok(&a - &b))`, which makes it an `Error`.

Values that are not finite:

```rust
use rsympy::functions::{complex_infinity, infinity, not_a_number};
use rsympy::{parse, run};

// parse_expr("oo - oo") == S.NaN
assert_eq!(parse("oo - oo")?, not_a_number());

// parse_expr("1/0") == zoo
assert_eq!(parse("1/0")?, complex_infinity());

// (2 - oo).has(oo, -oo, zoo, S.NaN)
let e = run(|| Ok(2 - infinity()))?;
assert!([infinity(), -infinity(), complex_infinity(), not_a_number()].iter().any(|v| e.has(v)));
# Ok::<(), rsympy::Error>(())
```

`KeyLogBase` and the subclass of `LatexPrinter` become a function without a
meaning and a line that says how it is written:

```rust
use rsympy::{Latex, apply, latex_with, parse};

// latex(log(x), ln_notation=True)
assert_eq!(latex_with(parse("log(x)")?, [("ln_notation", true.into())])?, r"\ln{\left(x \right)}");

// type("P", (LatexPrinter,), {"_print_KeyLogBase": lambda s, e: r"\log_{%s} %s" % (s._print(e.args[0]), s._print(e.args[1]))})().doprint(type("KeyLogBase", (Function,), {})(2, x))
let course = Latex::new()
    .setting("ln_notation", true)
    .print("KeyLogBase", |e, inner| {
        format!(r"\log_{{{}}} {}", inner.latex(&e.arg(0)), inner.latex(&e.arg(1)))
    });
assert_eq!(course.latex(apply("KeyLogBase", [2.into(), parse("x")?])?)?, r"\log_{2} x");
# Ok::<(), rsympy::Error>(())
```

`rewrite` finds each `log(a)/log(b)` and puts `KeyLogBase(b, a)` in its place;
the documentation of `Latex` has the whole of it.

`equivalent` misses a few right answers, as `simplify` does in Python. Before you
call an answer wrong, ask `compare`, which has no counterpart in SymPy:

```rust
use rsympy::{Comparison, compare, parse};

let found = compare(parse("tan(x + 1)**2")?, parse("sec(x + 1)**2 - 1")?)?;
assert_eq!(found, Comparison::Equal);
# Ok::<(), rsympy::Error>(())
```

## `graders/expression.py`

```rust
use rsympy::{Parser, evalf, exact, parse, rational};

// e = parse_expr("0.5*x**2 + exp(x)")
let e = parse("0.5*x**2 + exp(x)")?;

// any(isinstance(p, Float) for p in preorder_traversal(e))
assert!(e.preorder().iter().any(|p| p.class_name() == "Float"));

// any(isinstance(p, Pow) for p in preorder_traversal(e))
assert!(e.preorder().iter().any(|p| p.class_name() == "Pow"));

// any(isinstance(p, exp) for p in preorder_traversal(e))
assert!(e.preorder().iter().any(|p| p.class_name() == "exp"));

// e.replace(lambda p: p.is_Float, lambda p: Rational(str(p)))
assert_eq!(exact(&e)?.to_string(), "x**2/2 + exp(x)");

// parse_expr("x**0.25", transformations=standard_transformations + (rationalize,))
assert_eq!(Parser::new().exact_decimals().parse("x**0.25")?.to_string(), "x**(1/4)");

// Rational(3, 4) + 1
assert_eq!((rational(3, 4) + 1).to_string(), "7/4");

// N(sqrt(2), 6)
assert_eq!(evalf(parse("sqrt(2)")?, 6)?.to_string(), "1.41421");
# Ok::<(), rsympy::Error>(())
```

Equations and inequalities, everything moved to one side:

```rust
use rsympy::{Parser, equivalent, parse_latex};

// left, right = [parse_latex(t) for t in "2 x + 4 = y".split("=")]
let reader = Parser::new().only(["x", "y"]);
let (left, right) = reader.parse_latex_equation("2 x + 4 = y")?;

// key = parse_expr("y - 2*x - 4")
let key = rsympy::parse("y - 2*x - 4")?;

// simplify((left - right) - key) == 0 or simplify((left - right) + key) == 0
let side = &left - &right;
assert!(equivalent(&side, &key)? || equivalent(&side, -&key)?);

// r = parse_latex(r"x \leq 2")
let r = parse_latex(r"x \leq 2")?;

// isinstance(r, Relational)
assert!(["Equality", "Unequality", "LessThan", "GreaterThan", "StrictLessThan", "StrictGreaterThan"].contains(&r.class_name().as_ref()));

// r.lhs - r.rhs
assert_eq!((r.arg(0) - r.arg(1)).to_string(), "x - 2");

// isinstance(parse_expr("1 < 2"), BooleanAtom)
assert!(["BooleanTrue", "BooleanFalse"].contains(&rsympy::parse("1 < 2")?.class_name().as_ref()));
# Ok::<(), rsympy::Error>(())
```

`expression_factors`, factor by factor and as a product:

```rust
use rsympy::{equivalent, parse};

// typed, keys = [parse_expr(t) for t in ("1 - x", "x + 2")], [parse_expr(t) for t in ("x - 1", "x + 2")]
let typed = [parse("1 - x")?, parse("x + 2")?];
let keys = [parse("x - 1")?, parse("x + 2")?];

// simplify(typed[0] - keys[0]) == 0
assert!(!equivalent(&typed[0], &keys[0])?);

// simplify(typed[0] + keys[0]) == 0
assert!(equivalent(&typed[0], -&keys[0])?);

// simplify(Mul(*typed) + Mul(*keys)) == 0
assert!(equivalent(&typed[0] * &typed[1], -(&keys[0] * &keys[1]))?);
# Ok::<(), rsympy::Error>(())
```

`400e^{\ln(0.75)t}` against `400(0.75)^t` is no equality for `simplify`, in
SymPy as here. Both as powers of a number are:

```rust
use rsympy::{call_method, equivalent, exact, parse};

// a, b = parse_expr("400*exp(log(Rational(3, 4))*t)"), parse_expr("400*Rational(3, 4)**t")
let (a, b) = (parse("400*exp(log(Rational(3, 4))*t)")?, exact(parse("400*0.75**t")?)?);

// simplify(a.rewrite(Pow) - b) == 0
let a = call_method(&a, "rewrite", ["Pow".into()])?.into_expr()?;
assert!(equivalent(a, b)?);
# Ok::<(), rsympy::Error>(())
```

The process pool that kills after 5 seconds becomes a time limit around the
whole submit; [API.md](API.md#what-one-submit-costs) says why 500 ms:

```rust
use std::time::Duration;
use rsympy::{Error, Parser, doit, equivalent, factor, latex, run_within};

fn mark(typed: String, key: String) -> Result<(bool, bool, String), Error> {
    run_within(Duration::from_millis(500), move || {
        let answer = Parser::new().only(["x"]).parse_latex(&typed)?;
        let right = equivalent(&answer, rsympy::parse(&key)?)?;
        let worked = doit(&answer)?;
        Ok((right, factor(&worked)? == worked, latex(&answer)?))
    })
}

assert_eq!(mark("(x + 1)^2".into(), "x**2 + 2*x + 1".into())?, (true, true, r"\left(x + 1\right)^{2}".into()));
assert_eq!(mark("99999999!".into(), "x".into()), Err(Error::TimeLimit));
# Ok::<(), Error>(())
```

## `normalization/form_checker.py`

`as_written` keeps what the student typed: without it `(2*x + 2)/2` is
`x + 1` before anyone can look at its form, in Python as in Rust.

```rust
use rsympy::{Parser, denom, expand, factor, gcd, numer, parse};

// e = parse_expr("2*x**2 - 2")
let e = parse("2*x**2 - 2")?;

// factor(e)
assert_eq!(factor(&e)?.to_string(), "2*(x - 1)*(x + 1)");

// factor(e) == e
assert!(factor(&e)? != e);

// expand((x + 1)*(x - 2))
assert_eq!(expand(parse("(x + 1)*(x - 2)")?)?.to_string(), "x**2 - x - 2");

// q = parse_expr("(2*x + 2)/(4*x)", evaluate=False)
let q = Parser::new().as_written().parse("(2*x + 2)/(4*x)")?;

// numer(q), denom(q)
assert_eq!(format!("({}, {})", numer(&q)?, denom(&q)?), "(2*x + 2, 4*x)");

// gcd(numer(q), denom(q))
assert_eq!(gcd(numer(&q)?, denom(&q)?)?.to_string(), "2");

// factor(e).func.__name__, len(factor(e).args)
let f = factor(&e)?;
assert_eq!(format!("({}, {})", f.class_name(), f.args().len()), "(Mul, 3)");

// isinstance(e, Add)
assert!(e.class_name() == "Add");
# Ok::<(), rsympy::Error>(())
```

## `normalization/exact_endpoint.py`

```rust
use rsympy::functions::{acos, asin, atan, e, pi, sqrt};
use rsympy::{evalf, latex, rational};

// pi - asin(Rational(1, 3))
let end = pi() - asin(rational(1, 3))?;
assert_eq!(end.to_string(), "pi - asin(1/3)");

// {type(p).__name__ for p in preorder_traversal(pi - asin(Rational(1, 3)))} <= {"Add", "Mul", "Pow", "Pi", "Exp1", "Integer", "NegativeOne", "Rational", "asin", "acos", "atan"}
let known = ["Add", "Mul", "Pow", "Pi", "Exp1", "Integer", "NegativeOne", "Rational", "asin", "acos", "atan"];
assert!(end.preorder().iter().all(|p| known.contains(&p.class_name().as_ref())));

// N(pi - asin(Rational(1, 3)), 15)
assert_eq!(evalf(&end, 15)?.to_string(), "2.80175574413567");

// latex(pi - asin(Rational(1, 3)))
assert_eq!(latex(&end)?, r"\pi - \operatorname{asin}{\left(\frac{1}{3} \right)}");

// sqrt(2)/2 + E
assert_eq!((sqrt(2)? / 2 + e()).to_string(), "sqrt(2)/2 + E");

// acos(Rational(-1, 2)) + atan(1)
assert_eq!((acos(rational(-1, 2))? + atan(1)?).to_string(), "11*pi/12");
# Ok::<(), rsympy::Error>(())
```

Mind the change of reader here. SymPy's Lark reader works out what it reads, the
usual one keeps what was typed: `\sqrt{50}` stays `sqrt(50)`, `x + x` stays, and
even `(x + 1)^2` is built in another order than what `factor` gives. That is
what a check for simplified radicals needs. A check like `factor(e) == e`
needs `doit` first:

```rust
use rsympy::{doit, factor, parse_latex};

// e = parse_latex(r"(x + 1)^2")
let e = parse_latex("(x + 1)^2")?;

// factor(e) == e
assert!(!(factor(&e)? == e));

// factor(e.doit()) == e.doit()
let worked = doit(&e)?;
assert!(factor(&worked)? == worked);

// e.doit() == parse_latex(r"(x + 1)^2", backend="lark")
assert!(worked == rsympy::parse("(x + 1)**2")?);

// parse_latex(r"\sqrt{50}")
assert_eq!(parse_latex(r"\sqrt{50}")?.to_string(), "sqrt(50)");

// parse_latex(r"\sqrt{50}").doit()
assert_eq!(doit(parse_latex(r"\sqrt{50}")?)?.to_string(), "5*sqrt(2)");
# Ok::<(), rsympy::Error>(())
```

## `graders/inequality_2d.py`, `graph_plot.py`, `free_response.py`

```rust
use rsympy::{Expr, parse, parse_latex, subs, subs_all, symbols, to_f64};

// x, y = symbols("x y")
let [x, y] = symbols(["x", "y"]);

// f = parse_expr("2*x + 1") - y
let f = parse("2*x + 1")? - &y;

// float(f.subs({x: 1.5, y: -2}))
let at = [(x.clone(), Expr::from(1.5)), (y.clone(), (-2).into())];
assert_eq!(to_f64(subs_all(&f, &at)?)?, 6.0);

// parse_latex(r"\frac{x^{2}}{4} - 1").subs(x, Integer(6))
assert_eq!(subs(parse_latex(r"\frac{x^{2}}{4} - 1")?, &x, 6)?.to_string(), "8");

// parse_latex("a x + 2").free_symbols - {x}
let typed = parse_latex("a x + 2")?.free_symbols();
let stray: Vec<_> = typed.iter().filter(|s| **s != x).map(|s| s.to_string()).collect();
assert_eq!(stray.join(", "), "a");
# Ok::<(), rsympy::Error>(())
```

## `normalization/answer_normalization.py`, `api/answer_display.py`

```rust
use rsympy::{latex, parse, subs, symbol};

// latex(parse_expr("(x + 1)/sqrt(3)"))
assert_eq!(latex(parse("(x + 1)/sqrt(3)")?)?, r"\frac{\sqrt{3} \left(x + 1\right)}{3}");

// parse_expr("x**2/3").subs(Symbol("x"), Integer(3))
assert_eq!(subs(parse("x**2/3")?, symbol("x"), 3)?, 3.into());
# Ok::<(), rsympy::Error>(())
```

## `content/stimulus_lint.py`

```rust
use rsympy::functions::{cos, pi, sin};
use rsympy::{coefficients, expand, parse, rational, real_roots, sets, subs, symbol, text};

// 3*sin(2*pi*Rational(1, 12)) + cos(0)
assert_eq!((3 * sin(2 * pi() * rational(1, 12))? + cos(0)?).to_string(), "5/2");

// p = Poly(parse_expr("(x - 1)*(2*x + 3)"), x)
let p = parse("(x - 1)*(2*x + 3)")?;

// p.all_coeffs()
let x = symbol("x");
assert_eq!(coefficients(&p, &x)?.iter().map(text).collect::<Result<Vec<_>, _>>()?.join(", "), "2, 1, -3");

// p.degree()
assert_eq!(coefficients(&p, &x)?.len() - 1, 2);

// p.eval(Rational(1, 2))
assert_eq!(subs(&p, &x, rational(1, 2))?.to_string(), "-2");

// real_roots(p) == [Rational(-3, 2), 1]
assert_eq!(real_roots(&p)?, [rational(-3, 2), 1.into()]);

// expand((x - 1)*(2*x + 3))
assert_eq!(expand(&p)?.to_string(), "2*x**2 + x - 3");

// singularities(1/(x**2 - 1), x)
let poles = sets::singularities(parse("1/(x**2 - 1)")?, &x)?;
assert_eq!(poles.to_string(), "{-1, 1}");

// singularities(1/(x**2 - 1), x) == FiniteSet(-1, 1)
assert_eq!(poles, sets::finite([-1, 1])?);

// Intersection(singularities(1/(x**2 - 1), x), Interval(0, 5))
assert_eq!(sets::intersection(&poles, sets::interval(0, 5)?)?.to_string(), "{1}");

// Rational(5, 2) in Interval(0, 5)
assert_eq!(sets::contains(sets::interval(0, 5)?, rational(5, 2))?.to_string(), "True");
# Ok::<(), rsympy::Error>(())
```

## `normalization/radical_form.py`, `bakeoff/deterministic.py`

```rust
use rsympy::{Parser, count_ops, srepr};

// sympify("sqrt(50)")
assert_eq!(rsympy::parse("sqrt(50)")?.to_string(), "5*sqrt(2)");

// srepr(sympify("sqrt(50)", evaluate=False))
let typed = Parser::new().as_written().parse("sqrt(50)")?;
assert_eq!(srepr(&typed)?, "Pow(Integer(50), Rational(1, 2))");

// count_ops(parse_expr("x^2 + 3*x - 1", transformations=standard_transformations + (convert_xor,)))
assert_eq!(count_ops(rsympy::parse("x^2 + 3*x - 1")?)?, 4);
# Ok::<(), rsympy::Error>(())
```
