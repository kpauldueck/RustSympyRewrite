# Porting rules

The shared rulebook for everyone (people and agents) porting SymPy 1.14
into rsympy. `docs/PLAN.md` says what to build and in what order; this file
says how.

## The one rule

rsympy copies SymPy 1.14 exactly: same results, same argument order, same
errors, same quirks. When SymPy has a bug, port the bug. When you are not
sure what SymPy does, run it (see "The oracle environment") instead of
reasoning about it.

A proved mistake can then be fixed behind `rsympy_num::fixes::on()`, with an
entry in [SYMPY_MISTAKES.md](SYMPY_MISTAKES.md), which has the rules. Code under
it must leave SymPy's answer as it is when it is off, as it is in all
comparisons with SymPy.

## Porting a function

1. **Read the SymPy source first**, from the pinned install:
   `/home/claude/venv/lib/python3.13/site-packages/sympy/` (or `.venv/` after
   `./ci.sh oracle` has created it). Port the code that is there, branch by
   branch, in the same order. Don't restructure, simplify or "fix" while
   porting; a faithful port keeps each mistranslation findable.
2. **Cite the source** in the doc comment: the Python name, e.g.
   ``/// `Mul.flatten(seq)`.`` Keep SymPy's local variable names where you can.
3. **Never guess.** A path you have not ported calls
   `error::not_ported("Class.method: what is missing")`, which raises
   `NotPortedYet`. A wrong answer is far worse than a missing one, because
   tests and the golden runner count `NotPortedYet` as "not yet", and a
   wrong answer as a regression.
4. **Test against live SymPy** with a differential vector file (below).
   Every branch you port should be hit by at least one vector.

## Python semantics that change results

- **Exceptions.** Python exceptions are panics carrying a `SympyError`
  (`error::raise(ErrorKind::TypeError, msg)`); `error::catch` and
  `catch_kind` are `try/except`. Use the same exception class SymPy raises.
  Messages need not match.
- **Three-valued logic.** `is_<fact>` returns `Option<bool>`. Python's
  `if x.is_positive:` is `== Some(true)`; `if x.is_positive is False:` is
  `== Some(false)`; `if not x.is_positive:` is `!= Some(true)`. Use
  `assume::fuzzy_and/fuzzy_or/fuzzy_not` for SymPy's `fuzzy_*`.
- **Truthiness of expressions.** `Basic` has no `__bool__`, so `if expr:`
  is true for any expression, except `S.false` (false), empty containers
  such as `Tuple()` (false, through `__len__`) and Relationals (which raise
  `TypeError`).
- **Dict order.** Python dicts iterate in insertion order and SymPy builds
  results by iterating them. Use `py::PyDict`, never `HashMap`, wherever
  SymPy iterates a dict.
- **Set order.** SymPy sometimes iterates a `set` of expressions. That
  order depends on Python's string hashing, which differs between hash
  seeds. If a result depends on it, SymPy itself is not deterministic:
  the oracle catches this (it regenerates under two hash seeds), and you
  must sort the same way SymPy does afterwards or report it.
  `Basic.match` has such a case (`collect` on a set of symbols): see the
  docs of `matching.rs`, and `SetOrder` in `oracle/gen_diff_match.py` for
  how its vectors are kept out.
- **Sorting.** `list.sort` / `sorted` with a key or `cmp_to_key` must use
  `compare::py_sort_by`, a port of CPython's sort, because SymPy's keys are
  not always total orders and a different stable algorithm gives a
  different order. Use `compare::sort_args`, `sorted_default` and
  `ordered` for SymPy's own helpers.
- **Integer division.** Python's `//` and `%` floor; use the `Int` methods
  that say so (`floor_div`, ...).
- **Floats.** `Float` arithmetic goes through `rsympy-mpf` with the
  precision rules of `core.numbers`; never through `f64` unless SymPy does.
- **Global state.** `global_parameters` (`evaluate`, `distribute`), the RNG
  and caches live in `ctx`; `ctx::with_evaluate(false, ...)` is
  `with evaluate(False):`.
- **Cache.** SymPy's `@cacheit` doesn't change results, so don't port it
  unless profiling says so.

## Code layout and ownership

- Modules follow SymPy's (see `crates/rsympy-core/src/lib.rs`). Put a port
  where SymPy has it.
- **Stub signatures are contracts.** A skeleton function's signature is what
  other modules build against. If you need it changed, say so in your
  report rather than changing it silently; adding a new function is fine.
- **Work only in the files your task names.** Additive changes to shared
  files (a new `pub fn`, a new variant, a module declaration) are fine;
  list them in your report so they can be merged.
- **Never edit by hand:** any `generated*.rs` (each has a generator:
  `oracle/gen_core_tables.py`, or an `oracle/gen_tables_<area>.py` writing
  `generated_<area>.rs`), anything under `oracle/cases/` or `oracle/diff/`
  (run the generator), `oracle/baseline.json`, `oracle/divergences.json`,
  `ci.sh`. Tables that come from SymPy (names, class lists, constants) are
  generated, never typed in.
- No `unsafe`. No new dependencies without saying why; they must be pure
  Rust and MIT/Apache/BSD licensed (no GMP, FLINT, malachite).
- `cargo fmt`, and `cargo clippy --workspace --all-targets -- -D warnings`
  must be clean.

## Areas: packages outside the core

`sympy.geometry`, `sympy.stats`, `sympy.vector`, ... each have:

- `oracle/core_classes/<area>.py`: their classes (`CLASSES`) and, for the
  abstract ones code often asks about, `TAGS`. Rerun `gen_core_tables.py` and
  every `gen_tables_*.py` after a change. Two classes of one name need two
  `ClassId` names (`Point`, `VectorPoint`). For other abstract classes use
  `e.is_instance("sympy.stats.rv.PSpace")`, which reads the class's MRO.
- `crates/rsympy-core/src/<area>/routes.rs`: an `AREA` with the hooks of
  `parsing/areas.rs` (calls, methods, attributes, operators, `==`, `in`,
  indexing, iteration), listed in `AREAS` there.

What a hook declines goes to the core, unless the class overrides that method
in SymPy (`ClassInfo::own`): then it is `NotPortedYet`, never the core's
answer. Classes outside `from sympy import *` are written with their module in
the recordings (`sympy.vector.point.Point(...)`) and found by that path.
Python attributes that are neither args nor part of the hash are `Data::Attrs`
(`Expr::make_with_attrs`, `Expr::attr`).

The printers ask the hooks `sympystr`, `sympyrepr`, `latex` and `pretty` first;
`text` answers `str()`/`repr()` for a class with its own `__str__`. What SymPy
registers in `Basic._constructor_postprocessor_mapping` goes in `MAPPING` of
`postprocess.rs`.

## Objects: classes that are not `Basic`

`ReferenceFrame`, `FreeGroup`, `TransferFunction`'s helpers, ... are Python
objects with state. In rsympy each is an `Rc<Instance>` (also called `Inst`)
(`crates/rsympy-core/src/parsing/instance.rs`): a class, the value of a
builtin base (`tuple`, `list`, `dict`) or the args of a `Basic`, and
attributes by name (`i.attr("x")` or an `AttributeError`, `i.find("x")` for an
`Option`, `i.set("x", v)`). `crate::testing::parse_object` reads the recorded
texts and `instance::encode` writes them.

- `oracle/gen_tables_objects.py` writes `parsing/generated_objects.rs`: every
  such class with its MRO and what kind each member is (method, property,
  static, class attribute).
- `parsing/protocol.rs` runs Python's protocols on them: `C(...)` finds
  `__new__` and `__init__`, `a + b` tries `__add__` then `__radd__`, and so
  on. The code of a method comes from the package's `ObjectArea`
  (`physics::vector::OBJECTS` is one): `method(owner, name, self, args)` where `owner` is
  the class that defines it, `property`, `class_method`, `function`, ....
  `print` and `pretty` are `_sympystr`, `_latex` and `_pretty`; `str()` and
  `evalf()` of a class that is no `Basic` come from `parsing/mixins.rs`.
  Anything not matched there is `NotPortedYet`.
  (`parsing/objects/` has the classes of the core's own packages, such as
  `FreeGroup`; it asks `protocol` first.)
- In the recordings such an object is `New_(number, 'class', base, {attributes})`,
  and `Ref_(number)` where it comes again. A `Basic` with attributes its args
  do not give (`Quantity`, `CoordinateSym`) is written the same way.
  `suite --round-trip <area>` checks that all the texts of an area read and
  write back the same.

## The oracle environment

```
PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python /home/claude/venv/bin/python
```

(Python 3.13 with the pinned `sympy==1.14.0`, `mpmath==1.3.0`; `./ci.sh
oracle` builds the same thing in `.venv/`.) Always pass
`SYMPY_GROUND_TYPES=python`: rsympy copies SymPy's pure-Python ground types.

## Differential vectors

Every expected value comes from live SymPy, printed by a generator script;
nobody writes expected values by hand.

- A generator is `oracle/gen_diff_<area>.py`, writing
  `oracle/diff/core_<area>.json` through the helpers in
  `oracle/exprenc.py`. `./ci.sh oracle` runs every `gen_diff_*.py` under two
  hash seeds and fails if a committed file changes.
- Expressions travel as `exprenc.enc(e)`: `srepr(e, order='none')` (args in
  storage order) with undefined functions' assumptions spelled out. Rust
  reads them with `rsympy_core::testing::parse`, which builds the tree
  without evaluating it, so a vector can hand a function exactly the input
  SymPy's function received.
- Each vector runs from a fresh state (`exprenc.fresh_state()` in Python,
  `ctx::reset()` in Rust). Don't put `Dummy` objects in outputs (their
  indices are random in SymPy).
- The Rust side is `crates/rsympy-core/tests/diff_<area>.rs`, using
  `crate::common` (`tests/common/mod.rs`) to load the file and compare
  outcomes. All these files are one program, `tests/all.rs`, which needs a line
  for a new one (`cargo test -p rsympy-core --test all diff_<area>::`). A wrong
  answer (wrong value, wrong exception, Rust panic) always fails.
  `common::run` also fails on `NotPortedYet`; `common::run_partial(area, n,
  ...)` allows at most `n` vectors to reach unported code. That count only
  ever goes down: lower it when your port makes vectors pass (the test
  prints the new count with `--nocapture`), never raise it to hide a
  regression.

- A unit test inside rsympy-core is a `pub(crate) fn` in a
  `#[cfg(debug_assertions)] pub(crate) mod tests`, with a line in
  `src/unit_tests.rs`. A `#[test]` there would make cargo build the whole crate
  twice, so `tests/unit.rs` refuses it. The other crates have usual tests.

## SymPy's own tests

`./ci.sh suite` replays SymPy 1.14's own test files (`test_*.py`, all of
them) against rsympy and prints how many pass, how many give a wrong answer,
and how many need something that is not ported yet. It is the score of the
port as a whole. The other vectors in this file test what we thought of
testing; this one tests what SymPy's authors did.

**How it works.** The tests are Python, so they cannot run on rsympy.
Instead `oracle/suite/record.py` runs each test function on SymPy and writes
down every question the test's own code asks SymPy, with SymPy's answer: each
call, method call, operator, comparison, attribute and subscript. One such
question is an *event*. What SymPy does inside is not recorded, and neither
is plain Python around it. `crates/rsympy/tests/suite.rs` then asks rsympy
the same questions and compares the answers. The recordings hold inputs and
answers only, no SymPy source (`LICENSE-SYMPY` is the notice for them).

Every event stands alone: its inputs are written in full, so it can be
tested before the functions that made those inputs are ported, and one
missing function does not hide the rest of a test.

**When a test passes.** Only when every one of its events was compared and
gave exactly SymPy's answer: value, type, argument order, or exception
class. Each test function is in exactly one bucket, and the buckets add up
to the total:

| Bucket | Meaning |
| --- | --- |
| pass | every event matches |
| wrong | at least one event gives another answer (or crashes, or takes over 10 s) |
| not_ported | no wrong answer, but some event needs unported code |
| unencodable | an event uses a value that cannot be written down: a module, an open file, an object of another package |
| unstable | SymPy itself does not repeat its answer for an event |
| unportable | an event is about Python itself: pickling, `experimental_lambdify`, `hash()` |
| no_events | the test asks SymPy nothing that can be compared, or defers to a helper that is not recorded; never counted as a pass |
| xfail, xpass, skipped, needs_dependency, timeout, sympy_fails | what SymPy's own run of the test gave, when that is not a pass |

A test with several kinds of trouble is counted under the first that applies,
from top to bottom of the middle rows.

**Why the recordings can be trusted.** After a file is recorded,
`oracle/suite/verify.py` reads each event back from the recording and asks
SymPy again, alone, from a fresh state and under two other hash seeds. If
SymPy then answers differently because of what the test did before (its
caches, random numbers, Dummy counts), the test runs once more with that
event from a fresh state, and the answer it gives there is the one recorded.
Then a third hash seed is asked, since two items of a set come in the same
order half of the time. If only the order in which SymPy fills its dicts hangs
on hash values, the event keeps its answer and says so (`"u":true`), and the
order in dicts is not compared. What still differs is marked `unstable`
("hash order" or "history") and is not held against rsympy.
All others are proven to be complete: the recording holds everything the
answer depends on. The Rust program also checks itself on made-up events
before each run, including changed answers that it must reject.

**Dummies.** A Dummy's index is a running count, so only the order matters.
In an event's inputs the Dummies are numbered 1, 2, ... in the order of
their indices; new ones in an answer get 1000000, 1000001, ... in the order
they appear. Both sides are numbered the same way before comparing.
A name that `codegen.py` makes from `hash(expr)` (`result_5397460570204848505`)
is written `result_1`, and a name with ten digits or more in rsympy's answer is
numbered the same way. The tuples that SymPy makes in hash order (the args of
`sympy.core.logic.And`; `_HASH_ORDER` in `codec.py`) are written sorted.
Objects that no constructor rebuilds (a `ReferenceFrame`, a `FreeGroup`) are
written with their attributes as `New_(...)`; see `oracle/suite/codec.py`.
An open text file is written as all that is left to read of it (`{"file": text}`).

**Numbers of numpy's.** The tests of `sympy.plotting` and
`physics/control/tests/test_control_plots.py` compute with numpy, so they are
recorded with `oracle/suite/requirements-extra.txt` installed. Their arrays,
lambdas and functions made by `lambdify` are written as text
(`oracle/suite/numeric.py`), and `plotting/numeric.rs` computes the printed
code operation by operation. Floats are compared to the last bit. numpy picks
its own vector code by the processor, so `codec.py` tells it to use the C
library's functions. What samples at random points cannot be replayed.
`oracle/gen_tables_numpy.py` and `oracle/gen_diff_numeric.py` need numpy too,
and leave their files as they are without it.

**Functions and classes of a test.** A lambda, a local function or a class
that the test defines is written as its source with the values of the names
it uses: `PyFunc_(1, 'lambda x: x + a', {'a': Symbol('a')})`,
`PyClass_(2, 'class F(Function): ...', {'Function': Function}, {})`, and an
object of such a class as `New_(3, PyClass_(...), args, attributes)`. A
generator is `Gen_([...])`, the items it had left. rsympy runs the source
with its own interpreter (`crates/rsympy-core/src/parsing/pyrun/`: simple
statements, closures, classes with Python's method lookup). Where SymPy asks
an object for a method, the class's own method is asked first; the parts of
SymPy that know such objects are in `pyrun/derived.rs`, everything else is
`NotPortedYet`. `Closure_(...)` is a function that SymPy itself made (the
result of `strategies.chain(...)`, a decorator); the ones that are ported are
in `pyrun::Native`. Of a generator that gives more than 2,000 items the first
2,000 are recorded. An event's `m` is the object afterwards, if the call
changed it, and `ma` the lists and dicts among the arguments that it changed.

A function that `lambdify` made is a `PyFunc_` too, with its docstring as the
sixth argument, and is called like any other: `parsing/lambdify/` has the
modules `math`, `cmath` and `mpmath` as Python sees them. What such a source
uses is written `Module_('math')`, `math.sqrt` or `mpmath_('sqrt')`, an mpmath
number `mpf_(...)` or `mpc_(...)`, and `mp_prec` in an event's setting is
`mpmath.mp.prec`, if it is not 53. The function of an `implemented_function` is
`Function('f', _imp_=Static_(...))`. Only the first 200 calls of one lambdified
function are recorded: numerical integration makes tens of thousands.

**Working with it.**

```
./ci.sh suite                        # everything
./ci.sh suite core/tests/test_add.py # one file, or a directory: sets
./ci.sh suite --test test_Add_is_even_odd    # each event of a test
./ci.sh suite core --wrong           # every wrong answer in full
./ci.sh suite --reason "class Union" # the events that wait for something
./ci.sh suite --update               # keep a better score
./ci.sh suite core --dump /tmp/o.jsonl # every event's test and outcome, one JSON per line
./ci.sh suite-record                 # make the recordings that are missing
./ci.sh suite-record --force polys/agca   # one directory again
```

The list "Not ported" in the output says what to port next: for each missing
piece, the number of tests it stops, the number that nothing else stops, and
the number of events.

- `oracle/suite/baseline.json` has the number of tests and events that pass
  in each file. It only goes up: fewer passes fail the run. `--update`
  writes a better score.
- `oracle/suite/wrong.json` lists the wrong answers we know. It only gets
  shorter: a wrong answer that is not listed fails the run, and so does a
  listed one that is right now (`--update` removes it). `--update
  --accept-wrong` adds entries; use it only when a port makes more events
  reach old bugs, and say so in your report.
- A new function counts here once a call by its SymPy name reaches it. The
  parser's evaluator does that for the names in `from sympy import *`;
  everything else is in `crates/rsympy-core/src/parsing/routes.rs` (functions
  by module path, methods, attributes). When you port a function, add it
  there.

**The recordings.** One gzipped file of JSON lines for each test file, in
`oracle/suite/events/`: about 22 MB, in git. Two more are 19 MB between
them, loops over hundreds of thousands of numbers
(`external/tests/test_ntheory.py`, `ntheory/tests/test_primetest.py`), and
stay out of git. The run says so when they are missing, and does not count
them. To make them (about 15 minutes):

```
./ci.sh suite-record external/tests/test_ntheory.py ntheory/tests/test_primetest.py
```

**Changing an encoding.** When you teach `codec.py` to write a class, record
the directories whose tests use it again, and commit what changed:

```
./ci.sh suite-record --force polys/agca geometry/tests/test_point.py
```

This is the one command for it. It writes the shards of the files named and
no others, says `(changed)` for each that differs, and gives the same bytes
again if nothing about the file did: an event's text has no time, address or
hash order in it. An event that could be recorded before and cannot now is a
bug in the encoding.

`./ci.sh suite-record --force` with no path makes all of them again, in about
two hours with two processes (`-j 4` uses four). It saves file by file; run
it without `--force` to go on after a stop. A test gets 120 seconds of CPU
time on SymPy, else it is in the bucket `timeout` (one that takes about that
long can go either way).

`cargo test`, and so the default `./ci.sh`, replays everything that is in
git. `./ci.sh suite` adds the two large files, prints the same tables and
takes about a minute after the build. The events go to one process per CPU
in blocks (`RSYMPY_SUITE_JOBS` sets how many), and an event's limit of 90 s
is CPU time, so a busy machine changes how long a run takes and not what
passes.

## The examples in SymPy's documentation

`./ci.sh docs` runs the `>>>` lines of SymPy's docstrings and of its written
documentation (tutorials, guides, module pages) in SymPy and rsympy, both live,
and compares how the answers print: about 28,000 statements, two minutes on 4
CPUs. `./ci.sh docs sympy.series` takes one package or module, and
`./ci.sh docs doc/src/tutorials` a directory of the pages, which
`oracle/docs_examples.py` downloads with SymPy's source.

Each docstring or page is one session, statement by statement
(`pyrun::Session`): functions, classes, loops, `print` and objects that change
all count. After a statement that is not ported, what uses the names it would
have bound counts as not ported too. Each difference is asked again with other
hash seeds, and is left out if SymPy itself changes its answer.
`oracle/docs_baseline.json` holds, for each package, how many statements are not
the same (another answer, or not ported yet); these numbers only go down
(`./ci.sh docs --update`). SymPy has
numpy only for what uses `plotting`, `physics.control` or
`physics.continuum_mechanics` (`Numpy` in `oracle/fuzz.py`), and never
matplotlib: there `plot` draws with characters.

It finds other things than SymPy's tests do: what a function does with
arguments it is seldom called with, and how unusual objects print.

## Random comparison

`oracle/fuzz.py SEED N [KIND ...]` compares single random expressions of the
namespace of `from sympy import *`; its kind `domains` takes polynomials over
ZZ, QQ, GF(p), algebraic fields and rings. `oracle/fuzz_objects.py SEED N
[KIND ...]` makes sessions of several statements with elements of rings and
fields, domain matrices, number fields, shapes, transfer functions, beams,
optics and quantities. `oracle/homework.py SEED N [KIND ...]` makes the sessions
of a homework program: it reads what a student typed as text or LaTeX, checks
it against the expected answer, solves, differentiates, integrates and prints.
`oracle/homework_api.py SEED N [KIND ...]` does the same through the functions
of the crate `rsympy` (`examples/api_lines`, set in `RSYMPY_API`), also with
nonsense, and reports crashes and what runs past its time limit.
`oracle/science.py [NAME ...]` is no random one: it runs the whole programs of
`oracle/science/`, from the first symbol to the numbers, as physicists,
engineers and statisticians write them ([SCIENCE.md](SCIENCE.md)).
All of them print only what differs, and ask again with other
hash seeds first. They take the release build of `examples/ask` from
`RSYMPY_ASK`; the files say how to start them. Take a new seed each time.

`oracle/examples_vary.py SEED N [--mode=MODE] [MODULE ...]` changes SymPy's own
examples (docstrings and `api_calls.json`) a little: `wild` (any change),
`sensible` (positive numbers stay positive, the same number and name changed
the same way everywhere), `negative` (one number made negative: finds panics
and sizes read as huge unsigned numbers) and `types` (the same value as
another type: a list as a tuple, range, generator or dict view, an int as
Integer or bool, a str as a Symbol and back, a set as a frozenset, an
expression as its text). It writes `target/examples_vary_MODE_SEED.jsonl`.

### Known differences that stay (types mode)

Two kinds of difference are left on purpose; they break no answer that SymPy
gives to arguments of the types it documents. Seed 4000, 32,000 variations:

1. **rsympy takes what SymPy refuses** (470 of 31,986): SymPy raises, rsympy
   answers.
   - A str where SymPy needs a Symbol (343): rsympy sympifies it.
     `HolonomicFunction(Dx - 1, 'x', 0, [1]).evalf([0.1, 0.2])` and
     `cdf(Levy(x, mu, c))('z')` raise AttributeError and SympifyError in SymPy.
   - An Integer or bool where SymPy needs a Python int (127): `binomial_mod(17,
     Integer(9), 10)` and `list(alternating(Integer(3)))` raise TypeError in
     SymPy.
2. **The same value in another type** (91): SymPy keeps the type it was
   given, rsympy gives a Python int, a Symbol or a float. `gf_neg([3, 2, 1,
   Integer(0)], 5, ZZ)` is `[2, 3, 4, Integer(0)]` in SymPy and `[2, 3, 4, 0]`
   here; `random_integer_partition(10, seed=[True, 2, 3, 1, 5, 1])` is `[5, 3,
   True, True]` there and `[5, 3, 1, 1]` here; `TypeB(Integer(2)).basis()` is
   `Integer(1)` there and `1.0` here.

Where a str taken as a Symbol would give another answer than SymPy's, rsympy
follows SymPy (`cos('x').series('x')` is `cos(x)`) or says not ported (the
list `SYMBOL_NOT_STR` in `parsing/eval.rs`, Poly.new, the old polynomial
rings).

## The source of SymPy's own tests

`./ci.sh suite` replays recordings: each call of a test from a fresh state,
with the arguments that SymPy had. `./ci.sh direct` gives rsympy the source of
the test file instead: its imports, its helper functions and then the test,
statement by statement, in one session. rsympy runs it as Python would, and the
test's own `assert`s decide. So it also finds what a recording cannot show
(identity, state, what one call does to the next), and it needs no recording.
SymPy's slow tests run too. Give it modules or tests to run less:
`./ci.sh direct sympy.sets.tests.test_sets.test_union --show`. `--show` prints
the statement at which each test ends. How a test can end:

- `unported`, `error`, `panic`, `timeout` (20 s for a statement): rsympy. An
  `AssertionError` is a difference from SymPy.
- `skipped`: the test itself says that it cannot run here, as in SymPy.

An import that fails counts only for the tests that use the name. SymPy's
tests pass in any order of a Python set, so this step lets rsympy take the
order in which the items were added (`ctx::allow_any_set_order`); where answers
are compared, `error::needs_set_order` still says "not ported".

`oracle/direct_baseline.json` holds how many tests of each package pass; these
numbers only go up (`./ci.sh direct --update`).

## Every public name of SymPy

`./ci.sh api` asks SymPy and rsympy, both live, a real call or two for each
public function, class, method and property of SymPy, also those that no test
and no example uses. `./ci.sh api sympy.sets --names` lists what is not
answered alike in one package. The calls are in `oracle/api_calls.json`; one
that is odd or beside the point may be replaced by hand. A name there without
a call is one that SymPy could not be made to answer: add a call to the file,
or an object to `OBJECTS` in `oracle/api.py`, and run `./ci.sh api --find`,
which looks for the names that have none (up to an hour for all of SymPy).
`oracle/api_baseline.json` holds how many names of each package are not
answered alike; these numbers only go down (`./ci.sh api --update`). What only
makes sense in Python is in `PYTHON_ONLY`, with the reason.

## Reporting

When you finish a unit, report: what you ported (SymPy names), what you
left as `NotPortedYet` and why, the vector counts, any change to a shared
file or contract, and anything in SymPy you found surprising.
