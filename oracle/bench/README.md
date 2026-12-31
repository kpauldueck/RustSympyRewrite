# Benchmarks: SymPy against rsympy

The same workloads, run on both, with the output compared.

```
python oracle/bench/run.py --seconds 2 --out results.json   # everything
python oracle/bench/run.py --only 'expand|evalf'            # some
```

Use a Python that has the pinned SymPy (and set `SYMPY_GROUND_TYPES` as you
want it measured), on an otherwise idle machine. `run.py` builds the Rust side
in release mode. It exits with 1 if an output differs or a side raises, and
names the workload; rsympy's `not_ported` means that code is still missing.

| File | What |
|---|---|
| `workloads.json` | The workloads, shared by both sides |
| `bench_sympy.py` | Runs one workload on SymPy, prints one JSON object |
| `../../crates/rsympy/examples/bench.rs` | The same for rsympy |
| `run.py` | Runs each workload in fresh processes and prints the table |
| `heavy.py` | 59 problems that take SymPy milliseconds to seconds, answers compared |
| `large.py` | 74 large problems of the sciences, with their memory, answers compared |
| `growth.py` | 233 operations at three sizes each: what grows too fast; `--compare`: the largest size against SymPy |
| `memory.py` | The memory of the same problems, without what the system shares |
| `first_call.py` | What the first problem of a process costs, against `first_call.json` (`./ci.sh first`) |
| `server.py` | Hundreds of thousands of submits in one process through the API: whether memory or time grow; the first call after a restart |
| `solvers.py` | One more equation of a kind that was solved before: 65 kinds; also compares two builds |
| `scripts.py` | 15 small Python scripts (loops, classes, dicts, SymPy in a loop), what they print compared; `--ask` names the built example `ask` |

## What is measured

- **Time** is the median time of one run of the workload, divided by its
  number of items (texts parsed, terms added, facts asked, ...).
- **cold**: every run gets newly built inputs and, for SymPy, an empty cache
  (`clear_cache()`). Neither is timed. This is the cost of a new expression.
- **warm**: the same input objects again and again with SymPy's cache filled,
  which is often one cache lookup. rsympy keeps only the last few thousand calls
  and what an expression object remembers (its assumptions). A warm
  speed-up below 1 therefore compares a lookup with the real work.
- **Peak memory** is the process's largest resident size (`ru_maxrss`),
  interpreter and imports included. `--out` also records `base_kb`, the peak
  before the workload. `keep_20000` holds 20000 expressions, so
  `(peak_kb - base_kb) / 20000` is about the size of one.

Python's garbage collector stays on. Building the first result and turning it
into text for the comparison is not timed, but does count for the memory.

To add a workload, add a line to `workloads.json`; a new `op` needs the same
code in both runners. The op `python` needs none: `setup` is a list of Python
statements and `code` the expression that is timed; rsympy runs both itself.
The `poly_*` workloads are written this way.
