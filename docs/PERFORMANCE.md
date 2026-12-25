# Performance

The rule comes first: **an answer may not change**, not even the order of its
terms or the number of a `Dummy`. Everything here is a faster way to the same
object, and gives up (`None`) where it cannot be sure.

## How to measure

| Command | What |
|---|---|
| `python oracle/bench/run.py` | Single operations, time and memory ([README](../oracle/bench/README.md)) |
| `python oracle/bench/heavy.py` | 59 problems that take SymPy from milliseconds to seconds |
| `python oracle/bench/memory.py` | The same problems: the memory that only their process has |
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
  `mul_shr` does the same for fixed-point series.
  Usual precisions (`LITTLE`) get a smaller stack frame: clearing and copying
  it was most of the time.
- **PSLQ** (`rsympy-mpf/identification.rs`), behind `nsimplify` and `equals`:
  up to 50 digits it runs on `limbs::Fixed`, and starts again with `Int`s if
  something does not fit.
- **`evalf/rough.rs`**: SymPy evaluates every factor of a product twice, the
  first time only to find zeros and infinities. A look in machine floats
  replaces it where it is certain, and leaves the options as the evaluation
  would (the precision a symbol is kept with decides later accuracies).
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
- **`parsing/quick.rs`**: reads plain expressions in one pass; everything else
  goes to CPython's grammar.
- **Hash tables**: `rsympy_num::{HashMap, HashSet}` have a fast hash with a
  fixed seed. Never let their order reach an answer.

- **Set orders** (`integrals/set_order.rs`): where SymPy's answer depends on the
  order of a Python set, integrals are worked out in both orders, and refused if
  they differ. A program that can live with either of SymPy's answers calls
  `ctx::allow_any_set_order()` and saves the second time.

- **Places** (`places.rs`): where a name stands in a generated table, hashed by
  the compiler. No map is built at the first use.
- **Build settings** (`.cargo/config.toml`): on Linux our programs have a fixed
  address (`-Crelocation-model=static`). The loader then has nothing to rewrite
  in the tables, which saves 5 MB for each process and half the time of its
  start. The price is that the system can't move the program to a random
  address, a protection against attacks through memory errors; there is no
  `unsafe` code here. **A program in another workspace that uses these crates
  needs the same setting in its own `.cargo/config.toml`.** It breaks macros
  made with `proc-macro`, unless cargo gets `--target`.
  Tried without gain: `lto = "thin"` runs 3% fewer instructions, within the
  noise of the clock. `lto = "fat"` with one codegen unit ran out of 14.5 GB of
  address space.

## What to look out for

- What every call of a function does costs more than any algorithm: a text
  search in `python_object` once halved the speed of everything. After a merge
  compare the times of a few hundred short lines (`RSYMPY_ASK_TIMES=1`).
- A memo of a function that makes a `Dummy`, draws a random number or depends
  on a global setting changes answers. `memo::flags` lists the settings.
- `python oracle/bench/heavy.py` and the random problems found the mistakes
  that the test suite did not, and the other way round. Run all of them.
