# The Rust API

`rsympy` is what an application depends on. It is a thin layer: every answer
comes from the ported functions, called by their SymPy names on the way that
SymPy's own tests check. The layer adds what those lack for a Rust program:
errors as values, time limits, a stack that is large enough, and types.

`cargo doc -p rsympy --open` shows the functions with examples;
[`examples/homework.rs`](../crates/rsympy/examples/homework.rs) marks answers,
[`examples/steps.rs`](../crates/rsympy/examples/steps.rs) finds the first wrong
line of a worked solution and draws a curve.

```rust
use rsympy::{Parser, equivalent, latex, parse, set_time_limit};

set_time_limit(Some(Duration::from_secs(5)));
let reader = Parser::new().implicit_multiplication().only(["x"]);
let right = equivalent(parse("(x + 1)/2")?, reader.parse("0.5x + 1/2")?)?;
```

## What hurt before

A program outside the workspace, written with the functions as they were:

| It hurt that | Now |
|---|---|
| SymPy's exceptions unwound into the caller, so `parse("2 x")` ended the program unless it was wrapped in `catch` | Every function gives `Result<_, rsympy::Error>`, and a panic inside is `Error::Bug` |
| `9**9**9`, `factorial(10**9)` or `expand((a+b+c+d+e)**200)` ran for minutes, and `10**(10**10)` panicked | `set_time_limit`, `run_within`: `Error::TimeLimit` |
| `'a'*10**12` or `zeros(10**5)` ended the program, as Rust does when there is no memory | `Error::Raised` with SymPy's `MemoryError`; `set_memory_limit` |
| `open('/etc/passwd').read()` as a student's answer read the file | No text reaches files; `Parser::only` lets nothing but plain formulas through |
| Deep expressions overflowed the stack of an ordinary thread, which ends the program | Calculations run on a stack of 256 MB, and what is too deep even for it is an error |
| `factor`, `solve`, `integrate` had no Rust function; `dispatch::object("sympy.factor")` was "not ported", its full module path worked | Functions with SymPy's names; `call(name, ...)` for the rest |
| Answers were `Obj`, the evaluator's object, which cannot leave its thread | `Expr`, `Matrix`, `Vec<Expr>`, or `Value`; all can |
| `install()` had to be called first | It happens by itself |
| No `2 * &x`, no `impl Into<Expr>` for numbers | Both |

## Decisions

**Errors.** One type. Its variants are what a caller does something different
about: `Unreadable` and `NotAllowed` (tell who wrote the text: the first says `the
bracket ( is not closed` and at which character, not SymPy's `TokenError`,
which it keeps in a field), `Raised`
(SymPy's exception, with its kind), `TimeLimit`, `NotPorted`, `OtherKind` (the
answer is a list where an expression is expected) and `Bug`. A text that holds
no single expression (`1, 2`) is `Unreadable`.

**Where calculations run.** Each calling thread gets one helper thread with a
large stack, started by its first call and ended with it. Rust cannot enlarge
the stack of the caller nor tell how large it is, and an overflow cannot be
caught, so this is the only safe way without `unsafe`. The caller waits, so
nothing changes for it, and several threads calculate at the same time. A call
within a call (`run`) changes no thread.

**Time limits.** Long calculations look at the clock
(`rsympy_num::limit::tick`) in the recursion check that nearly every function
of the core has, in products of large numbers and in products of polynomials.
Without a limit this costs one comparison: 80
short problems take as long as before (less than 1% apart). A number of more than 2^26 bits is
refused under a limit, as one product of it cannot be stopped. If a
calculation does not look at the clock within 50 ms after its end, the caller
gets `TimeLimit` anyway and the next call another helper thread; the old one
ends with the step that it is in. The limit belongs to the calling thread and
holds for each call.

**Memory limits.** Rust ends the whole program when it gets no memory, and
that cannot be caught. So everything whose size a text can choose asks first
(`rsympy_num::limit::room`), and too much is Python's `MemoryError`: more than
512 MB in one block under a time limit, more than 16 GB without one, or what
`set_memory_limit` says.

That is a limit for each block and not for their sum. In a release build the
worst text of an audit filled 2 GB within half a second and more than 11 GB
within 5 seconds. Limits for the sum help, and a server that calculates for strangers
should have one of the first two and the last:

- `set_total_memory_limit(Some(bytes), used)` ends a call with a `MemoryError`
  when the whole program uses more. `used` is a function that counts, because
  only the application chooses the allocator. The crate `cap` (MIT or Apache)
  does it without `unsafe` in the application:

  ```rust
  #[global_allocator]
  static MEMORY: cap::Cap<std::alloc::System> =
      cap::Cap::new(std::alloc::System, usize::MAX);

  rsympy::set_total_memory_limit(Some(1 << 30), || MEMORY.allocated());
  ```

  It is looked at together with the clock. With 1 GB, no text of the audit got
  above 1.4 GB. Give `cap` itself no limit: it would end the program.
  Counting costs nothing that one can measure in one thread, but the threads
  share the counter, and that is slow when several calculate.
- `set_call_memory_limit(Some(bytes), count)` ends a call when it holds more
  itself, whatever the others use. **For a server this is the better one**: each
  thread counts for itself, which costs nothing, and a greedy text cannot take
  the room of an honest one. All together use at most the limit times the
  number of threads. No step of a homework session needed more than 21 MB. The
  crate `alloc-metrics` (MIT or Apache) counts:

  ```toml
  alloc-metrics = { version = "0.1", default-features = false, features = ["thread"] }
  ```

  ```rust
  use alloc_metrics::{MetricAlloc, thread_metrics};

  #[global_allocator]
  static MEMORY: MetricAlloc<std::alloc::System> = MetricAlloc::new(std::alloc::System);

  // in each thread that calls rsympy
  rsympy::set_call_memory_limit(Some(200 << 20), || thread_metrics().allocated_bytes);
  ```

  Leave out its other feature, `global`: that is a lock for all threads.

  | The server below, requests per second | Honest texts | 2% hostile |
  |---|---|---|
  | No limit | 2,330 | 1,400 to 1,480 |
  | `set_call_memory_limit`, `alloc-metrics` | 2,280 to 2,480 | 1,260 to 1,330 |
  | `set_total_memory_limit`, `cap` | 1,700 to 1,790 | 810 to 980 |

  What the system says the process has (`/proc/self/statm`) is no use as a
  count: it contains what the allocator keeps after a hostile text, and then
  three of four honest answers were refused.
- A process of its own with a limit of the operating system (`ulimit -v`, a
  container), for what nobody thought of.

NumPy, SciPy and Matplotlib keep both limits when they are switched on, and
reach no files either. `crates/rsympy/tests/limits.rs` has a text for each kind.

**Same call, same answer.** SymPy keeps state: caches, counters, settings that
a text can change. Each call starts as a new Python process would, so an
answer depends neither on earlier calls nor on strangers. Only the numbers of
`Dummy`s go on, so that those of two calls never coincide. Where SymPy's own
answer changes with Python's hash seed (`integrate(sin(x)*cos(x), x)` can be
`sin(x)**2/2` or `-cos(x)**2/2`), the API gives one of SymPy's answers, always
the same; `rsympy::raw` says "not ported" there, to keep the checks honest.

**Reading.** `parse` is `sympify`. A student's answer is something else:
`Parser` has the options SymPy has for it (implicit multiplication, exact
decimals, unevaluated, both LaTeX readers), `name` to give a name a meaning,
and `only`. That one checks the characters and names of the text before
anything is evaluated, and makes the variables symbols even where SymPy means
something else by `E`, `I`, `S`, `N`, `O` or `Q`. It is the switch for
untrusted text; `evaluate` and `parse` can call all of SymPy, only no files.

**Functions, not methods.** `Expr` has methods with SymPy's names (`e.subs`,
`e.diff`). They are the engine's own: they panic where SymPy raises, and see no
time limit. An application uses `subs(&e, ...)?`. The documentation of `Expr`
lists the methods that are safe.

**Expressions keep their operators.** `&x + 1` gives an `Expr`, not a
`Result`, as formulas would be unreadable otherwise. Operators and
`to_string()` run in the calling thread without the safety net. For what comes
from strangers, use `run(|| ...)` and `text(e)`.

> **A typed text can be an equation.** `y = x` in LaTeX is an `Eq`, and `a - b`
> with it panics in the application, as it is a `TypeError` in Python.
> `equivalent(a, b)` is safe. Around operators, `run` makes it an `Error`:
>
> ```rust
> let answer = Parser::new().only(["x", "y"]).parse_latex("y = x")?;
> let difference = run(move || Ok(&answer - &right)); // Err(Raised { .. })
> ```

**No methods on `Expr`.** `Expr` belongs to `rsympy-core`, whose methods of
the same names (`subs`, `diff`, `expand`) raise. So the API has functions, in
the order of SymPy's arguments.

**`rsympy::raw`** has the functions without the net, as they were, for the
tests of this repository and for speed.

## From SymPy to rsympy

What the homework application calls in SymPy today or plans to, by its audit
of October 2026. [MOVING.md](MOVING.md) goes through its files call by call,
with both lines as code. [`tests/app.rs`](../crates/rsympy/tests/app.rs) does all of
it with the API alone and compares with SymPy's answers.

| In Python | In Rust |
|---|---|
| `parse_latex(t, backend="lark")` | `parse_latex(t)`, SymPy's usual reader, which in Rust needs no `antlr4`. It keeps what was typed (`\sqrt{50}`), so take `doit(e)?` before a check like `factor(e) == e`. SymPy's lark reader gives a `Tree` of several meanings for ordinary texts like `\sin(x) + 1`. It is `.latex_backend(LatexBackend::Lark)`, with `.latex_readings(t)` for all its meanings |
| `parse_latex(t)`; `strict=True` | `parse_latex(t)`; `.strict()`, which `.only` includes: without it SymPy reads `x + 1)` as `x + 1` |
| `parse_expr(t, ... implicit_multiplication_application)` | `Parser::new().implicit_multiplication().parse(t)` |
| `parse_expr(t, evaluate=False)` | `.as_written()` |
| `local_dict={"x": Symbol("x", positive=True)}` | `.name("x", symbol_with("x", &[(Fact::Positive, true)])?)` |
| own checks before parsing: allowed symbols, unknown commands | `.only(["x", "y"])`, which also refuses `\Delta x`, `\overline{AB}` and `\frac{dy}{dx}` |
| `Eq(parse_expr(left), parse_expr(right))` after `t.split("=")` | `.parse_equation(t)` and `.parse_latex_equation(t)` give the two sides |
| `simplify(a - b) == 0`; `a.equals(b)` | `equivalent(a, b)?`; `equals(a, b)?` |
| `simplify`, `expand`, `factor`, `trigsimp`, `expand_trig`, `expand_log`, `numer`, `denom`, `gcd`, `count_ops`, `solve`, `solveset`, `nsolve`, `rsolve`, `limit`, `summation`, `real_roots`, `nroots` | functions of the same name; `solve(..., dict=True)` is `solve_system` |
| `sympy.simplify.fu.fu` | `fu(e)?` |
| `e.subs(x, 3)`, `e.subs({...})` | `subs(&e, &x, 3)?`, `subs_all(&e, &pairs)?` |
| `Float` to `Rational` | `exact(e)?`, or `.exact_decimals()` while reading |
| `e.free_symbols`, `e.has(p)`, `preorder_traversal(e)` | `e.free_symbols()`, `e.has(&p)`, `e.preorder()` |
| `isinstance(e, Pow)`, `e.args`, `rel.lhs` | `e.class_name() == "Pow"`, `e.args()`, `rel.arg(0)` |
| `e.replace(...)`, building a tree again | `rewrite(e, \|part\| ...)?` |
| `S.NaN`, `oo`, `zoo`, `pi` | `functions::{not_a_number, infinity, complex_infinity, pi}` |
| `lambdify(x, e)` for a plot | `sample(e, x, &[0.0, 0.1, ...])?`, with `None` where there is no value |
| `lambdify([x, y], [f, g])` for a simulation or a fit | `lambdify([&x, &y], [&f, &g])?` gives a function of `f64`s, `eval(&[1.0, 2.0])` |
| `solve_ivp`, `odeint`, `fsolve`, `curve_fit`, `minimize`, `brentq`, `quad` of SciPy | `rsympy::scipy`, see [SCIENCE.md](SCIENCE.md) |
| a program with frames and bodies of `sympy.physics.mechanics` | `python(program, "the result")?` runs it as it is, without Python |
| `N(e, 15)`, `float(e)` | `evalf(e, 15)?`, `to_f64(e)?` |
| `Poly(e, x).all_coeffs()` | `coefficients(e, x)?` |
| `singularities`, `continuous_domain`, `Interval`, `FiniteSet`, `Union` | `sets::{singularities, continuous_domain, interval, finite, union}` |
| `latex(e, ln_notation=True)` | `latex_with(e, [("ln_notation", true.into())])?` |
| a class derived from `LatexPrinter` and one from `Function`, for `\log_{2}` | `rewrite`, `apply` and `Latex::new().print("logbase", ...)`: the example of `Latex` is this case |
| `srepr(e)` | `srepr(e)?` |
| `Matrix`: `det`, `inv`, `*`, `**`, `.T`, `eigenvects`, `applyfunc` | `Matrix`: `det`, `inverse`, `mul`, `pow`, `transpose`, `eigenvectors`, `map` |
| `Point`, `Line`, `Circle`, `Triangle`, `Polygon` and their measures | `geometry::{point, line, circle, triangle, polygon, distance, angle, incenter, ...}` |
| `convert_to(q, [m, s])` and a parser for `12 m/s` | `units::convert_to`, `units::amount`, and the reader in its example |
| `Die`, `FiniteRV`, `P`, `E`, `variance`, `density` of `sympy.stats` | `stats::{die, finite, probability, probability_given, expectation, variance, distribution, ...}` |
| `circle.tangent_lines(p)`, `line.equation()`, `triangle.medians`, `.altitudes`, `.bisectors()` | functions of the same name in `geometry` |
| what else a class has | `call_method(circle, "random_point", [])`, `attribute(circle, "vradius")` |
| `sympy.physics.vector`: components, `magnitude`, `dot` | `Matrix::column([...])` with `norm` and `dot`; a `ReferenceFrame` cannot leave its call |
| the process pool that kills a submission after 5 s | `set_time_limit(Some(Duration::from_secs(5)))` |

## What SymPy misreads

SymPy's readers of LaTeX take apart what a course writes as one name. That
stays so by default; the application says what it means instead.
[`tests/misreadings.rs`](../crates/rsympy/tests/misreadings.rs) has a test for
each line of the audit's list.

| Typed | SymPy reads | `Parser` can |
|---|---|---|
| `\Delta x`, `v_{0x}`, `a_{n-1}` | `Delta*x`, `v_{0*x}`, `a_{n - 1}` | `.name(r"\Delta x", symbol("Delta_x"))`, or `.only([r"\Delta x"])` for a symbol called as it is written |
| `\overline{AB}`, `AB`, `\frac{dy}{dx}` | a conjugate, `A*B`, a derivative | the same; not declared, `.only` refuses them |
| `\vec{v}`, `\angle ABC`, `\mathrm{m/s}` | variables `vec`, `angle`, `mathrm` | the same; `.only` refuses the command by its name |
| `30^{\circ}` | `30**circ` | `.degrees()`, for `\degree` and `°` too |
| `2\pi`, `e^x` | variables `pi` and `e` | `.only` reads `\pi` as the number; `.name("e", e())` |
| `x + 1)`, `3 \cdot` | `x + 1`, `3` | `.strict()`, part of `.only` |
| `\left(x + 1\right)^2`, `\left\|x\right\|` | an error: the first only with `strict=True`, the second always (Lark reads both) | `.strict()` and `.only` read them as `(x + 1)^2` and `(\|x\|)` |
| `3.2×10^4`, `45\%` | an error | an error that names the sign |

| `x(x + 1)`, `4x\sqrt{2}`, `x^23`, `\sin x \cdot \cos x` | a function `x`, `4*sqrt(2)`, `x**23`, `sin(x*cos(x))` | `.only` reads what is meant: `x*(x + 1)`, `4*sqrt(2)*x`, `3*x**2`, `sin(x)*cos(x)` |
| `\sqrt5`, `\frac1x`, `.5`, `\ne`, `\operatorname{sin}`, `\exponentialE` | an error, or variables | `.only` reads them |
| `\log x` | the natural logarithm | `.log_base(10)` |
| `3\frac{1}{2}`, `1/2x`, `\sin x \cdot 2`, `\ln x(x + 1)` | `3/2`, `1/(2*x)`, `sin(2*x)`, `log(x*(x + 1))` | `.only` refuses what has two meanings, and says so |
| text: `sin x cos x`, `sin^2(cos^3(x))`, `sin^-1 x`, `3 1/2` | `sin(x*cos(x))`, wrong powers, `1/sin(x)`, `3/2` | `.implicit_multiplication().only(...)`: as meant; the last one is refused |

[`oracle/typed_answers.py`](../oracle/typed_answers.py) checks this with random
formulas, against values that don't come from SymPy.

`.only` with these goes through before SymPy sees the text, so a name can't
fall apart into factors. A power is of the whole name: `\Delta x^2` is the
square of `\Delta x`.

## Right answers that `simplify` misses

`equivalent` says what SymPy says, and SymPy does not see that `tan(x + 1)**2` is
`sec(x + 1)**2 - 1`. About 3 of 1,000 right answers of
`oracle/typed_answers.py mark` end that way. So ask `compare` before you call an
answer wrong:

```rust
use rsympy::{Comparison, Expr, Result, compare, equivalent, parse};

fn mark(answer: &Expr, key: &Expr) -> Result<&'static str> {
    if equivalent(answer, key)? {
        return Ok("right");
    }
    Ok(match compare(answer, key)? {
        Comparison::Equal => "right",
        Comparison::Different(_) => "wrong",
        // the same values, but no proof: somebody should look at it
        _ => "unsure",
    })
}

let key = parse("tan(x + 1)**2")?;
assert_eq!(mark(&parse("sec(x + 1)**2 - 1")?, &key)?, "right");
assert_eq!(mark(&parse("sec(x + 1)**2")?, &key)?, "wrong");
assert_eq!(mark(&parse("2*log(x)")?, &parse("log(x**2)")?)?, "unsure");
# Ok::<(), rsympy::Error>(())
```

It puts nine sets of numbers in for the variables, then looks for a proof with
`simplify`, exponentials and `expand_trig`, for 200 ms at most. Of 7,500 answers
it called none falsely right or wrong. A wrong answer takes about 0.4 ms more
(99%: 3 ms); a right one that `equivalent` sees costs nothing in this order. Only
real values count, where both have one: with `SameValues(0)` nothing is known.

## Is SymPy's answer right?

Where SymPy is known to be wrong and a fix is proved, rsympy gives the right
answer ([the list](SYMPY_MISTAKES.md)). `set_like_sympy(true)`, before the first
calculation, gives SymPy's own answers instead, for comparisons with it. Mistakes
that nobody has found or fixed yet are still there. `rsympy::check` puts numbers into
a question and its answer, with an arithmetic of its own that uses none of the
rules that found the answer. It never changes one:

```rust
use rsympy::check::{self, Verdict};
use rsympy::{integrate, parse, symbol};

let (e, x) = (parse("sqrt(x**2 + 1)/x")?, symbol("x"));
let answer = integrate(&e, &x)?;
match check::antiderivative(&e, &x, &answer)? {
    Verdict::Agrees { .. } => println!("{answer}"),
    // (like SymPy, it was wrong here for negative x:) don't show it, ask a person
    Verdict::Contradicted(d) => println!("at {:?}: {} not {}", d.at, d.expected, d.found),
    _ => println!("{answer} (not checked)"),
}
# Ok::<(), rsympy::Error>(())
```

| Question | Check | What it does |
|---|---|---|
| `integrate(e, x)` | `check::antiderivative` | derives the answer |
| `integrate_between` | `check::integral` | integrates numerically, twice |
| `diff` | `check::derivative` | derives the question |
| `solve` | `check::solutions` | puts each root into the equation; does not see that one is missing |
| `limit` | `check::limit` | goes near, to 1e-40 |
| `summation` | `check::sum` | adds; infinite sums with an extrapolation |
| `simplify`, `factor`, ... | `compare` | see above |

`Agrees` is no proof: it means 8 digits or more at up to six places. `CannotTell`
says why: an integral that SymPy left as it is, a function that has no numbers
here, a limit that is reached too slowly.

Of 40,000 random problems (`oracle/check_problems.py SEED N | check`, the example
[`check.rs`](../crates/rsympy/examples/check.rs)), 83% agreed, 15% could not be told
and 28 were contradicted, all of them integrals that SymPy 1.14 gets wrong in the
same way. Since those are fixed, none of 20,000 was. Mistakes put into 4,500 answers were contradicted or, for 15%, could not
be told; what passed were constants added to antiderivatives, which is right, and
numbers added to infinity or to more than 1e8. A check of a root, a derivative or
an antiderivative takes less than a millisecond (99%: 5 ms), of a definite
integral or a sum 1 ms (99%: 25 ms).

## What one submit costs

[`oracle/submit_time.py`](../oracle/submit_time.py) marks answers as the
homework application does: read the typed LaTeX and the key, `equivalent`,
`expand` both, `factor`, `nsimplify`, `numer`, `denom`, `gcd`, a value at a
place, `latex`; an equation by one side and by the quotient. One thread, release
build. Each number is a whole submit of 10 to 15 calls, not one call.

| Answers | Half below | 99% below | 99.9% below | Longest |
|---|---|---|---|---|
| 20,000 of a course, a fifth mistyped | 2.4 ms | 9.5 ms | 20.9 ms | 69 ms |
| 20,000 of three functions each, and identities of trigonometry | 4.7 ms | 10.7 ms | 19.0 ms | 54 ms |

The longest single calls: `equivalent` 64 ms, `simplify` 38 ms, reading 24 ms.
The very longest submits are simple answers that take 2 to 5 ms when repeated:
the machine was busy with something else for a moment.

**The limit for a submit is 500 ms, around all of its calls:**

```rust
use std::time::Duration;
use rsympy::{Parser, doit, equivalent, factor, latex, run_within};

let (typed, key) = (r"x^2 + 2x + 1".to_string(), "(x + 1)**2".to_string());
let marked = run_within(Duration::from_millis(500), move || {
    let answer = Parser::new().only(["x"]).parse_latex(&typed)?;
    let right = equivalent(&answer, rsympy::parse(&key)?)?;
    let worked = doit(&answer)?;
    Ok((right, factor(&worked)? == worked, latex(&answer)?))
})?;
```

That is 7 times the longest of 40,000 honest submits and nearly 50 times what 99
of 100 need, so there is room for a slow and busy server, and it is short enough
that a request can wait for it.
`set_time_limit` alone is not enough here: it holds for each call, and a hostile
answer like `(x + y + a + b + 1)^{60}` uses it up in `equivalent`, in `expand`
and again in `gcd`. With `Error::TimeLimit` the application says "too long to
check" and does not count the attempt; it is no wrong answer. What the
application does when it makes its questions (figures, statistics, `eigenvects`,
`integrate`) may have the 5 s of today.

## Several threads

An expression can go to any thread, and any number of threads can call at the
same time. [`oracle/threads.py`](../oracle/threads.py) compares their answers
with those of one thread: 100,000 marked answers (1.45 million calls) and 7,000
whole sessions with matrices, geometry, integrals and statistics (102,000
calls), by 8 threads on 4 processors. No answer differs, except for the numbers
of dummies.

| Threads, on 4 processors | One marked answer | Memory of the process |
|---|---|---|
| 1 | 4.4 to 4.6 ms | 13 MB |
| 4 | 0.8 ms | 35 MB |
| 8 | 0.8 to 1.0 ms | 63 MB |
| 16 | 1.0 ms | 112 MB |
| 32 | 1.2 ms | 195 MB |

- A thread that calls costs about 6 MB, its helper and what the allocator keeps
  for both together. The shared tables are there once.
- Threads beyond the number of processors gain nothing, and the time limit
  counts the clock, not the work: with 32 threads on 4 processors each gets an
  eighth of it.
- One calculation that runs for 20 s can fill 700 MB, and Linux's allocator
  keeps much of that for the process. With a limit of 2 s the same questions
  stayed at 60 MB: the time limit is also what holds the memory.
- After hostile texts the process can hold 1 GB although only 10 MB are in use:
  Linux's allocator keeps what was freed. It stayed there from 120,000 to
  200,000 requests of the server below. Without hostile texts it held 14 MB.
  **Start the server with `MALLOC_TRIM_THRESHOLD_=1000000`** in its environment
  (with the underscore at the end): after 12,000 requests, 2% of them hostile,
  it held 150 MB instead of 300, and answered as many. Without it, the
  allocator keeps up to 64 MB at the end of each of its regions once a large
  block was freed. An application that allows itself one line of `unsafe` can
  also call `libc::malloc_trim(0)` once in a while: with both it was 45 MB.
- `MALLOC_ARENA_MAX=1`, which some servers set to save memory, makes 4 threads
  2.4 times slower; `2` makes them 1.6 times slower and saves 18 MB.

## A server

[`examples/web.rs`](../crates/rsympy/examples/web.rs) is a whole one without a
framework: read an answer, mark it, check worked steps, make a question,
figures for statistics. `Lane` and `Desk` in it are the part to copy. The same
server was written with axum too, and got 200,000 mixed requests from 64
clients that never paused, 2% of them the hostile texts of
`oracle/submit_time.py`: no wrong mark, no crash. How long an honest request
waited, in ms, on 4 processors that also ran the clients (30,000 requests):

| Where calculations run | Half | 99% | Longest | Honest ones refused |
|---|---|---|---|---|
| In 4 threads, limit 500 ms, no hostile texts | 30 | 37 | 42 | 0 |
| The same with hostile texts | 61 | 390 | 550 | 0 |
| In a thread for each request (`spawn_blocking`) | 36 | 119 | 922 | 15 |
| **Two lanes**: 4 threads with 30 ms, 1 behind with 500 ms | 45 | 81 | 114 | 0 |

- **As many threads as processors.** With a thread for each request, 64
  calculations share 4 processors, and as the limit counts the clock, honest
  answers reach it too. And the process held 950 MB.
- **Two lanes.** Honest answers take some milliseconds. What is not finished
  after 30 starts again in a second lane, so a hostile text holds up others for
  30 ms and not for 500. Only 4 may be in that lane; whoever comes then gets
  "too long to check" at once.
- Threads of an async framework must not calculate. Give the closure to a lane
  and wait for the answer in a channel (`tokio::sync::oneshot`).
- One `run_within` around the whole request, with operators and
  `to_string()` inside: what panics there is an `Error`.
- `e.is_unreadable()` is the student's mistake (`e.position()` says where),
  `e.is_too_much()` a limit of time or memory: no wrong answer. `Raised` and
  `NotPorted` are questions without an answer. Only `Bug` is worth an alarm.

`python oracle/web_load.py` tests the example. 200,000 requests, 2% of them
hostile: no wrong mark; 99% of the honest ones waited less than 103 ms, a few
that had to go to the second lane up to 1.3 s, and 6 were refused.

## Equations that never end

`solve` ends with `simplify`, as in SymPy. For `log(x, 5) = 10 - 3*x`, which a
student can type, the solution is found at once, and then `simplify` turns
`n*log(5)` into `log(5**n)`, with 20 million digits. So where a text of a
stranger is solved, there is a second attempt:

```rust
use rsympy::{Expr, Result, eq, parse, solve, solve_unsimplified, symbol, text};
use std::time::Duration;

fn solutions(equation: &Expr, x: &Expr) -> Result<Vec<String>> {
    let show = |found: Vec<Expr>| found.iter().map(text).collect();
    solve(equation, x).and_then(show).or_else(|_| show(solve_unsimplified(equation, x)?))
}

rsympy::set_time_limit(Some(Duration::from_millis(500)));
let equation = eq(parse("log(x, 5)")?, parse("10 - 3*x")?)?;
assert_eq!(solutions(&equation, &symbol("x"))?, ["LambertW(29296875*log(5))/(3*log(5))"]);
# Ok::<(), rsympy::Error>(())
```

## Not here

- Policy of an application: which form of an answer counts, how decimals are
  rounded. `equivalent` is the usual `simplify(a - b) == 0`, no more; `compare`
  is a second opinion, see "Right answers that `simplify` misses".
- Objects that are neither expressions nor Python's own (rings, domains,
  iterators, frames of `physics.vector`, objects of Python classes):
  `Value::Other` only shows them. Do the whole calculation in one `evaluate`,
  which knows what `from sympy import *` gives, or in one `python`, which runs
  a program of many lines.

## What it costs

The first build of a new program that uses rsympy, on 4 processors with nothing
else running:

| | `cargo build` | with `debug = false` for the packages | `--release` |
|---|---|---|---|
| Time | 3.5 min | 2.5 min | 8 min |
| Memory of all compilers together | 7.2 GB | | 6.2 GB |
| `target` | 4.7 GB | 0.8 GB | 0.4 GB |
| The program | 670 MB | 209 MB | 84 MB, stripped 64 MB |
| Run of a small one | 60 ms | | 21 ms |

So this belongs into its `Cargo.toml`. Panics of the program itself still name
the line; only the inside of rsympy is without debug information:

```toml
[profile.dev.package."*"]
debug = false
```

Our own `.cargo/config.toml` and profiles are not needed. The compiler needs
about 5 GB for `rsympy-core` alone, so `cargo build -j 1` helps little on a
machine with less. By git, cargo loads
the whole repository, 440 MB on the disk; 284 MB of that are the answers in
`oracle/diff` that our tests compare with.

`examples/homework.rs` as an application of its own, on 4 CPUs. A call of the
API that does nothing takes 0.04 ms (two changes of thread, and SymPy's state
as in a new process). The first call of a program takes 0.6 ms and the first
marked answer 2 ms. After a restart of the machine it is about 20 and 35 ms, because the
system has to read the used parts of the program from the disk. `warm_up()` at the
start of the application does that in the background: 1 to 2 ms for the first answer.

A server can run for as long as it likes: after 200,000 different submits the
process holds 4 to 7 MB of memory of its own, no more than after 30,000, and a
submit takes as long as at first (`python oracle/bench/server.py`). What stays
for ever are the names of attributes and exception classes in Python code given to
`evaluate`: some bytes for each new name.

| | Usual profile | `opt-level = "s"` |
|---|---|---|
| Program, stripped (with gzip) | 64 MB (25 MB) | 51 MB (18 MB) |
| Build from nothing | 6 to 10 min | 8 min |
| Build after a change of the application | 2 s | 2 s |
| Read and mark `0.5x + 1/2` | 0.25 ms | 0.37 ms |
| `solve(x**3 - 3*x + 1, x)` | 1.0 ms | 1.2 ms |
| `integrate(x**2*exp(x)*sin(x), x)` | 3.6 ms | 4.2 ms |

(One link-time optimized unit, `lto = "fat"` with `codegen-units = 1`, was
stopped after 25 minutes in `rsympy-core` alone. It does not pay.)

An application where size matters more puts this into its `Cargo.toml`; `strip`
is worth it in any case. It favours size in the packages with much code that
seldom runs, and leaves the arithmetic and the polynomials at full speed:

```toml
[profile.release]
strip = true

[profile.release.package.rsympy-core]
opt-level = "s"
[profile.release.package.rsympy-solvers]
opt-level = "s"
[profile.release.package.rsympy]
opt-level = "s"
```

Measured with the example `ask`, once the program no longer held tables and
sorting code several times ([PERFORMANCE.md](PERFORMANCE.md)): 48.8 MB (19 MB
with gzip) instead of 60.9 MB (24 MB). The 59 heavy problems are 22.6 times as
fast as SymPy instead of 24.2 times, five short ones take 10 to 30% longer.
Our own builds stay at full speed.

### What fills the program

Of the 64 MB:

| | MB |
|---|---|
| Machine code | 44 |
| What unwinding needs, for exceptions | 8 |
| Constants, with 1.4 MB of texts: the list of SymPy's modules and names, and the small Python functions that run as copies | 5 |
| Tables with addresses, and their relocations | 6 |

And of the code, by the module that it belongs to:

| | MB |
|---|---|
| `parsing`: Python's language for `parse` and `call`, and the table from names to functions | 10 |
| Functions, expressions, polynomials, integrals, printing, sets, solvers, numbers | 26 |
| `physics` | 2.7 |
| `stats`, `tensor`, `geometry`, `plotting`, `holonomic`, `codegen`, `vector`, `categories`, `diffgeom` | 3.9 |

No part of the tests is in it; the linker drops what nothing calls. But a name
in a text can call every function, so nothing that has a name is dropped.

### Leaving parts out

Cargo features for the areas that a homework application never needs (the last
two rows and the readers of Autolev, Maxima and Mathematica) would save about
7 MB of code and 3 MB of what belongs to it: 15%, less than `opt-level = "s"`
does without any change. They would cost a condition at each place where the
core knows these areas (comparison, printing, the tables of names, `simplify`
for vectors and quantities), and each combination would have to be built and
checked. So there are none.

NumPy and SciPy (`rsympy-numpy`, `rsympy-scipy`) add 1 MB, 1% of the program,
and no work: they are off, as SymPy works without them, until
`core::parsing::numpy::install(true)` in the thread that calculates. So they
have no feature either.

The larger step would be a build without the evaluator: `parsing` holds
Python's language, and every function that is known by name hangs on it. Then
functions could be called directly, and the linker could drop the rest. It
needs a reader for plain formulas of its own and typed functions in place of
`call`, as the functions here go by name too, because that is the way the
tests check.
