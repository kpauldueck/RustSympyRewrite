# Performance

The rule comes first: **an answer may not change**, not even the order of its
terms or the number of a `Dummy`. Everything here is a faster way to the same
object, and gives up (`None`) where it cannot be sure.

One shortcut is sure only up to a bound. `integrals/heurisch/modular.rs` says
that a linear system has no solution when two independent primes of 59 bits
both say so. That is wrong about once in 2^100 systems, less often than the
computer itself; then an integral that SymPy finds by `heurisch` would be
looked for by the methods that follow. Any doubt leads to the exact way.

## How to measure

| Command | What |
|---|---|
| `python oracle/bench/run.py` | Single operations, time and memory ([README](../oracle/bench/README.md)) |
| `python oracle/bench/heavy.py` | 62 problems that take SymPy from milliseconds to seconds |
| `python oracle/bench/sessions.py SEED COUNT` | How long a user waits: each step of homework sessions, half of them, 99 %, 99.9 %, the longest |
| `python oracle/bench/memory.py` | The same problems: the memory that only their process has |
| `python oracle/bench/server.py` | A server that marks for hours: whether its memory or its time per submit grow; the first call |
| `./ci.sh first` | The first problem of a process, in instructions and pages of memory. It fails if they rise, and refuses a release build with other settings; `direct` runs it too |
| `python oracle/bench/solvers.py` | One more equation of 65 kinds, against SymPy or an older build (`--old`) |
| `python oracle/fuzz.py SEED N` | Random problems; with `RSYMPY_ASK_TIMES=1` the example `ask` writes the nanoseconds of each line to stderr |

Use the release build on an idle machine. For a profile build with
`RUSTFLAGS="-Cforce-frame-pointers=yes -Crelocation-model=static"` and run `perf record --call-graph fp`
on `ask` with one line many times. Look at the *children* column: the time
itself is spread over thousands of small functions, and what pays is a
subtree that need not run.

## What there is

- **Numbers** (`rsympy-num`). `Int` is an `i64` or a `dashu` number; products
  and quotients up to 128 bits never reach `dashu`, and `a op &b` reuses the
  memory of `a`. `Rational` divides by gcds of the parts before it multiplies.
- **Floats** (`rsympy_num::limbs`, used by `rsympy-mpf`). One product, sum or
  quotient of mantissas of up to 1,024 bits, rounded, on the stack.
  `mul_shr` does the same for fixed-point series, and `dot_round` for
  `a*b + c*d`, which complex products, quotients and lengths are made of.
  Usual precisions (`LITTLE`) get a smaller stack frame: clearing and copying
  it was most of the time.
- **Floats that stay on the stack** (`rsympy_num::floats`): a number of 2 to 8
  words with the rounding of `mpmath`, for loops that stay at one precision.
  `polyroots`, behind `nroots`, runs on it, and starts again with the general
  numbers if one does not fit.
- **cos, sin and tan** (`rsympy-mpf/trig.rs`), three times as fast from the
  24th call at a precision on. mpmath's last bits depend on each of its steps,
  its rounded result hardly ever. So this takes a shorter way to the number
  (tables of angles, short series), adds the most that mpmath can be wrong by,
  and gives the result only if everything in between rounds to it. If not,
  mpmath's own way decides. The same trick would do for exp, log and atan.
- **PSLQ** (`rsympy-mpf/identification.rs`), behind `nsimplify` and `equals`:
  up to 50 digits it runs on `limbs::Fixed`, and starts again with `Int`s if
  something does not fit.
- **`evalf/rough.rs`**: SymPy evaluates every factor of a product twice, the
  first time only to find zeros and infinities. A look in machine floats
  replaces it where it is certain, and leaves the options as the evaluation
  would (the precision a symbol is kept with decides later accuracies).
- **Points of numerical integrals** (`evalf.rs`). Over a pole, `quadts` asks for
  the integrand at 10,000 to 25,000 points. `at_point` gives cot, sec and csc of
  `a*x + b` there without making the expression (0.9 to 0.2 s for `3*cot(9*x)`
  from 0 to 1, SymPy 60 s). With pi in the argument they go the general way.
  `atanh_series` (`elefun.rs`) sums the series of logarithms on the stack.
- **Expressions** (`expr.rs`). A node holds one or two args itself; its size is
  asserted. Small integers are shared.
- **`memo.rs`**: a small table of the last calls of constructors, `cancel`,
  `expand` and a few more, in place of `@cacheit`. A call is found again only
  with args that cannot be told apart (`same`, stricter than `==`), and never
  if it made a `Dummy` or if classes of Python code are around. `evalf.rs`
  and `compare.rs` have tables of their own for the same reason.
- **`expand_poly.rs`**: `expand` of polynomials in symbols by packed
  monomials, each term made once. Refuses objects made with
  `evaluate=False`.
- **Roots** (`rsympy-poly`). `sturm.rs`: signs of remainder sequences over the
  integers instead of the rationals. `rootdiscs.rs`: certified discs around all
  complex roots answer how many are in a rectangle; the rectangles stay those
  of SymPy, and their edges are worked out when somebody looks.
- **`heurisch`**: the equations for hundreds of unknown coefficients are
  sparse rows, not polynomials in all of the unknowns.
- **`parsing/direct.rs`**: the value of a plain formula in one pass over its
  text. SymPy rewrites the text into Python code and runs that; this does at
  once what the code would do. It looks through the whole text first and
  leaves everything else to the long way: `parsing/transform.rs` rewrites, and
  **`parsing/quick.rs`** makes the tree of plain code, dictionaries
  and sets included (the rest goes to CPython's grammar).
- **Tables** (`names.rs`, made by `oracle/pack.py`): a pointer in a constant
  table costs memory that no two processes share, and time at every start,
  because the system has to fill it in. So tables of names hold each text once
  and numbers of texts.
- **Linear systems with letters** (`without_fractions` in `polys/solvers.rs`):
  the reduced row echelon form over a field of fractions is computed with
  polynomials and exact division; fractions are made once, at the end. Systems
  with many zeros go the old way.
- **Cancelling** (`rsympy-poly/coprime.rs`): a fraction whose parts have
  nothing in common is recognised from values modulo a prime, without a gcd.
- **Fractions of symbols** (`polys/ratfunc.rs`): `cancel` reads them into
  polynomials directly instead of rewriting the expression first.
  `dotprodsimp`, which simplifies every entry of an elimination, does the
  same for a result too long to have come from fewer than 6 operations.
  Anything with other parts goes SymPy's way. The pivot search must keep its
  `equals`: that draws SymPy's shared random numbers.
- **Complex roots to many digits** (`rsympy-poly/rootdiscs.rs`): narrowing
  down one root asks only on which side of each halving line that root is,
  not how many roots each half holds. `which_roots` puts a `CRootOf` into the
  polynomial in one step instead of simplifying after each of Horner's.
- **Determinants** (`matrices/detpoly.rs`): of a matrix of polynomials, all
  steps of `_det_bareiss` are done in the ring of the entries, or from the
  minors of the first columns if there are many symbols. The one case where
  SymPy leaves a fraction in an intermediate step is left to the plain way.
- **Characteristic polynomials** (`rsympy-poly/matrices.rs`): over the integers
  modulo primes. For a matrix of polynomials the symbols become powers of two
  that are far enough apart to read the answer from its bits. The terms of
  such an element are in another order than in SymPy's dict, so only
  `Matrix.charpoly`, which sorts them, uses it, not `DomainMatrix.charpoly`.
- **Factors over the rational numbers and `I`** (`rsympy-poly/gauss_factor.rs`),
  which every `simplify` of hyperbolic functions asks for: no norm for a
  polynomial that has a variable of degree 1 or becomes real when `I` is moved
  into its variables.
- **Factors that were just found** (`rsympy-poly/factor_memo.rs`): 256 places,
  exact domains only. Wang's algorithm draws from SymPy's shared random
  numbers, so nothing that drew is kept once a program has seeded them
  (`NtCtx::seeded`).
- **Is this sum of roots zero?** (`polys/zero_test.rs`): a root separation
  bound says how many digits decide it. SymPy looks for the minimal
  polynomial, which can take hours. In `equals` only "not zero" comes before
  SymPy's step of solving for a surd: for some zeros that step says "not
  zero", which is copied.
- **Parts that stand in several places** (`expand.rs`, `basic::{atoms,
  xreplace}`, `matching::replace_shared`): expressions share equal parts, but a
  walk from the top meets them again each time. The roots of a cubic stand
  dozens of times in one entry of a matrix. These walks keep what they made of
  a shared node by its address while the walk lasts, unless it made a Dummy.
- **Functions that `lambdify` makes** (`parsing/pyrun/arithmetic.rs`): in a
  script they are Python code. The first call turns the code into steps on
  doubles, for the types of its arguments; arrays go through the steps in
  blocks of 256 items, without an array for each step in between. Whatever is
  unusual (integers that stay integers, other types, a division by zero, which
  is an error for one type and a warning for another) goes to the interpreter.
  A test compares the two.
- **NumPy on single numbers** (`parsing/numpy/mod.rs`, `pyrun/code.rs`): `a + b`,
  `y[0]`, `np.sin(x)` on a `float64` skip the general way through arrays.
- **Reading Python code** (`oracle/pegen_rs/gen_rs.py`): CPython's own grammar,
  which tries one rule after the other. Ours knows which tokens a rule can
  start with and skips the others, and reads `a + b + c` in one go. The second
  pass, which looks for the right error, has no shortcuts; a test compares the
  two ways on files of Python code (`PYTHON_FILES` names more).
- **Hash tables**: `rsympy_num::{HashMap, HashSet}` have a fast hash with a
  fixed seed. Never let their order reach an answer.

- **Set orders** (`integrals/set_order.rs`): where SymPy's answer depends on the
  order of a Python set, integrals are worked out in both orders, and refused if
  they differ. A program that can live with either of SymPy's answers calls
  `ctx::allow_any_set_order()` and saves the second time.

- **Places** (`places.rs`): where a name stands in a generated table, hashed by
  the compiler. No map is built at the first use: a `LazyLock` with a map of the
  8,800 signatures of `generated_signatures.rs` made the first call of every
  process 4 times slower. `./ci.sh first` finds such a map.

## Start and memory of a program

A process that has done nothing yet holds about 25 MB, nearly all of it the
program itself, which the system can drop, read again and share. Only 0.3 MB
are its own. `.cargo/config.toml` gives our programs on Linux a fixed address
(`-Crelocation-model=static`); without that the loader fills in the pointers of
the tables at each start, which takes as long as the rest of the start and
2.4 MB (5 before the tables were packed).

- The setting reaches only what is built in this workspace: our examples,
  benches and tests. A program elsewhere that uses these crates keeps the
  defaults of Rust (tried). It can have the 2.4 MB and the time back with the
  same setting in its own `.cargo/config.toml`.
- What it gives up: the system can't move a program with a fixed address to a
  random one, a protection against attacks through memory errors. We have no
  `unsafe` code, but such a program may have some, or C libraries.
- No tools are needed besides those of Rust itself: a C compiler that links.
- The setting breaks macros made with `proc-macro`, unless cargo gets
  `--target`. We use none.
- Tried without gain: `lto = "thin"` runs 3% fewer instructions, within the
  noise of the clock. `lto = "fat"` with one codegen unit ran out of 14.5 GB of
  address space.

## Size of a program

The example `ask` has 60.9 MB without symbols (24 MB with gzip): 43 MB of code,
8 MB for unwinding, 9.5 MB of tables and texts. The code is a long tail: the
largest function is 0.2% of it.

- A `const` that is a table or a text is copied into every part of the program
  that uses it; a `static` is there once. One text of 450 KB was there three
  times. New tables should be `static`.
- A derived `Debug` is copied with its tables too, so `ClassId` has its own.
- Each `sort_by` with a closure of its own is 8 KB. `rsympy_num::InOrder` sorts
  the same way (stable) with one shared function; std's sorts stay where the
  time counts.
- Applications can trade 5 to 25% of the speed for another 12 MB:
  [API.md](API.md), "What it costs".
- Tried without gain: programs without physics, statistics, tensors, geometry
  and so on in the tables of areas (2 MB, as everything can call everything);
  the linker's `--icf=all` (0.5 MB); `codegen-units = 1` (more than 8 GB for
  the compiler).

## The first call, and hours of calls

- The first call of a process is 0.6 ms, most of it a new thread and pages of
  the program that are used for the first time. A cold disk adds 10 to 30 ms: about
  100 places of the program are read for `1`, 250 for a marked answer. Hence
  `rsympy::warm_up()`.
- A table that is made at its first use is paid for then. The first call by name
  looked through the 950 KB of `generated_modules.txt` (3 of the 3.9 million
  instructions of a first marked answer; now 0.9 in all). The generator writes
  an index now.
- `ctx::reset` empties the caches of the thread that calculates before each
  call. Those of the calling thread, which prints and adds, had only their
  limits: 18 MB. `ctx::trim` empties them between calls when they are large.
- A Python function holds the scope it was made in, and the scope the function.
  Such circles stayed for ever, 2 to 40 KB for each session with a `def` or a
  `class`: 35 MB after 4,000 homework sessions. `pyrun::reset` empties the scopes
  that a function or class has caught (`free_scopes`). Only lists that contain
  themselves still stay.
- A new cache needs a limit or a place in `ctx::reset`; `server.py` shows it if
  it has neither, provided that a submit there reaches it.

## Time to build

All but ten seconds of a build are rsympy-core. Of its 350 seconds in a release
build on 4 CPUs, 100 are the front end on one of them, and 130 are ThinLTO: each
part of the crate is optimized once more, knowing the others.

- `lto = "off"` saves 100 seconds, for programs that are 10% slower. So tests
  are built that way (`[profile.dev]`), and nothing that is measured.
- Crates of their own for parts of the core would let the front end use more
  CPUs, but 202 of the 212 modules depend on each other in a circle: an
  expression can hold any object, and every class is known to the printers and
  to the comparison.
- What a test program costs is mostly the linking of the whole library: one
  program per crate, not per file.

## Memory of polynomials

`bench WORKLOAD once` runs the setup and one run and exits without cleaning up.
Under massif (`--time-unit=i`), take the peak after the end time of a copy of
the workload whose code is `0`, minus that copy's final heap. The bench's
`peak_kb` counts the program's pages, and peak minus peak hides everything
when the setup's own transient is the larger one. SymPy's side is the
tracemalloc peak of the code.

A term of a sparse polynomial costs about 130 bytes: a `PyDict` entry (hash,
`Vec<i64>` monomial, 56-byte `El`), the monomial's heap and the table. SymPy's
is about the same, so a polynomial that is kept is 1.2 to 1.7 times smaller
here (#78), not orders of magnitude. A compact layout would gain 4 to 5 times
over SymPy, no more, since the numbers themselves have to be stored:
- monomials packed in one `u64`/`u128` while the exponents fit (`packed.rs`
  has the layout), so the dict keys need no heap;
- `El` at 32 bytes by boxing `Rat` (QQ then allocates once more per
  coefficient), or 16 with small integers inline.
It would touch `El` everywhere in rsympy-poly and the rings and DMP in
polys/. Not done: few polynomials are large enough for it to matter.

## Large problems

`oracle/bench/large.py` times 74 large problems of the sciences against SymPy
(symbolic matrices, polynomial systems, equations of motion, code for other
languages, many digits), with their memory and the answers compared.
`oracle/bench/growth.py` runs 233 operations at three sizes each, to find what
grows too fast, or with `--compare` where rsympy wins least. What that led to:

- Long sums grow in place (`long_sum.rs`): a loop `total += term` and a text
  `a + b + c ...` made every partial sum anew. A text of 4,000 terms: 3.8 s and
  1.2 GB before, 0.02 s and 2 MB now.
- Every node knows which symbols, undefined functions and derivatives may be in
  it (`Node::symbols`, 64 bits by their hashes; a node is 88 bytes at most, for
  which `malloc` gives the same block as for 80). A part that is in a node has
  its bits in the node's. So `subs`, `has`, `xreplace` and `diff` skip what
  lacks the symbol (`Expr::lacks`) or any other part (`Expr::cannot_hold`).
  Only what holds nothing but its args has such bits; for all else every bit is
  set. A new class with an `_eval_subs` that acts although the symbol is absent
  must be left out in `OF_ARGS`, as `cot` is. A number has no bit: as the thing
  to look for it may be anywhere.
- The derivative of a sum is taken of the terms that may have the variable
  (`derivative::terms_with`).
- A product of symbols, functions and their powers, each once, needs no
  `Mul.flatten` (`mul::plain_product`).
- `Vector.dot` multiplies the matrices themselves, not through the evaluator,
  and the frames, points and bodies of `sympy.physics` are asked for their
  attributes first, not last (`ObjClass::is_mechanics`). A pendulum of 24 links
  on a cart (Lagrange: without the cart): Kane 1.17 s before, 0.69 s now;
  `linearize` 2.8 and 1.45 s; Lagrange 2.3 and 0.8 s.
- `as_ordered_terms` keeps the exponents of a term without the zeros: a sum of
  2,000 symbols needed 4 million of them.
- Ranks, determinants, `rref`, `inv`, `LUsolve` and `LDLsolve` of rational
  matrices are calculated modulo primes, where that is less work: a grid of 64
  unknowns 0.15 s before, 0.01 s now. The answer is the only one there is; a
  matrix without one goes the way SymPy goes, for its error.
- Products of matrices of integers and fractions add up in machine words
  (`words_product`), with the columns in the order of SymPy's dicts.
- Polynomials in dozens of variables: a term costs one list per variable, so
  products and exact quotients use one key per term (`wide.rs`). That nothing
  has a square, and that coefficients have no common divisor, is seen from one
  point modulo a prime (`coprime.rs`). `simplify` of 80 pairs
  `sin(v)**2 + cos(v)**2`: 24 s before, 0.07 s now.
- Determinants with letters are put together from minors where these are few,
  because most entries are 0 or because there are many letters
  (`detpoly.rs`): 9 x 9 with letters on the diagonal takes 0.8 ms, SymPy 5.7 s.
- `det(x - A)` goes the same way (`detpoly::charpoly`), but only for `Matrix`:
  a `DomainMatrix` shows the order of the terms in each coefficient, and that
  is another one.
- `expand` keeps monomials of up to 32 words (`expand_poly.rs`), so up to 2,048
  symbols: a cube of 160 symbols took 1,252 MB and 4.6 s, now 180 MB and 0.7 s.
- `interpolate` through rational points uses divided differences: 160 points
  5 s before, 0.05 s now.
- Sums of fractions take the gcds of their parts, not that of the result.
- Products of matrices of decimal numbers with 15 digits are done by the
  processor's own numbers, which round in the same way (`matmul_doubles`).
- The tree of `a + b + c ...` in Python code is as high as it is long. What
  walks such trees must use `ast::chain`; recursion ends the program in a small
  stack.

## What cannot be fast

`solve` for a letter both inside and outside of a power or logarithm:
`log(x, 5) = 10 - 3*x`, `12*12**x = 8 - x`. The answer with `LambertW` is there
in 0.02 s. Then `solve` calls `simplify`, which writes `n*log(5)` as
`log(5**n)`, here with n = 29,296,875: a number of 20 million digits (5 billion
for the second equation). SymPy does the same. It ends for the first equation
after about 6 minutes, and rsympy after 90 s, both with an answer that cannot
be printed: `ValueError`, more than 4,300 digits. A shorter way would be
another answer than SymPy's. `solve(..., simplify=False)` gives the short form
at once, in both. A program with a time limit should ask that way when the
plain `solve` runs out of time or its answer cannot be written.

## What to look out for

- What every call of a function does costs more than any algorithm: a text
  search in `python_object` once halved the speed of everything. After a merge
  compare the times of a few hundred short lines (`RSYMPY_ASK_TIMES=1`).
- A memo of a function that makes a `Dummy`, draws a random number or depends
  on a global setting changes answers. `memo::flags` lists the settings.
- `python oracle/bench/heavy.py` and the random problems found the mistakes
  that the test suite did not, and the other way round. Run all of them.
