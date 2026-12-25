"""Vectors for the numbers of `numpy.random` (crates/rsympy-numpy/src/random.rs).

    python oracle/gen_diff_numpy.py

Writes oracle/diff/numpy_random.json, replayed by
crates/rsympy-numpy/tests/random.rs. Needs numpy, which only
oracle/suite/requirements-extra.txt installs; without it the file stays as it
is.

A vector is `[old, seed, distribution, parameters, shape, numbers or the name
and the text of the error]`, `old` for `numpy.random.RandomState`.
"""

import json
import os
import pathlib
import sys

os.environ["NPY_DISABLE_CPU_FEATURES"] = "X86_V3 X86_V4 AVX512_ICL AVX512_SPR"
try:
    import numpy as np
except ImportError:
    sys.exit(0)

DRAWS = [
    ("beta", [0.4, 0.7]), ("beta", [2.0, 3.5]), ("beta", [1.0, 1.0]), ("beta", [0.0, 1.0]),
    ("chisquare", [1.0]), ("chisquare", [5]), ("chisquare", [-1]),
    ("exponential", [2.5]), ("exponential", []), ("exponential", [-1.0]),
    ("standard_exponential", []),
    ("f", [3, 5]), ("f", [1, 0]),
    ("gamma", [0.3, 2.0]), ("gamma", [1, 2]), ("gamma", [7.5, 0.5]), ("gamma", [-1.0, 1.0]),
    ("standard_gamma", [0.0]), ("standard_gamma", [2.0]),
    ("gumbel", [1.0, 2.0]), ("laplace", [0.0, 1.0]), ("logistic", [3.0, 0.5]),
    ("lognormal", [0.0, 1.0]), ("normal", [10.0, 3.0]), ("normal", [0.0, -1.0]),
    ("standard_normal", []),
    ("pareto", [2.0]), ("power", [0.5]), ("rayleigh", [4.0]), ("standard_cauchy", []),
    ("standard_t", [4.0]), ("triangular", [0.0, 1.0, 4.0]), ("triangular", [2.0, 1.0, 4.0]),
    ("triangular", [1.0, 1.0, 1.0]), ("uniform", [-2.0, 5.0]), ("uniform", [5.0, -2.0]),
    ("vonmises", [1.0, 4.0]), ("vonmises", [0.0, 1e-9]), ("vonmises", [0.0, 5e-6]),
    ("vonmises", [0.5, 2e6]),
    ("wald", [1.0, 2.0]), ("weibull", [1.5]), ("weibull", [0.0]),
    ("noncentral_chisquare", [3.0, 2.0]), ("noncentral_chisquare", [0.5, 2.0]),
    ("noncentral_f", [3.0, 4.0, 1.0]),
    ("binomial", [10, 0.3]), ("binomial", [1000, 0.4]), ("binomial", [1000, 0.7]),
    ("binomial", [100000, 0.5]), ("binomial", [5, 1.0]), ("binomial", [5, 1.5]),
    ("negative_binomial", [5, 0.5]),
    ("geometric", [0.5]), ("geometric", [0.1]), ("geometric", [0.0]),
    ("hypergeometric", [10, 5, 3]), ("hypergeometric", [5, 100, 10]),
    ("hypergeometric", [500, 300, 200]), ("hypergeometric", [30, 60, 80]),
    ("hypergeometric", [3, 4, 9]), ("hypergeometric", [40, 700, 720]),
    ("logseries", [0.6]), ("logseries", [0.95]), ("logseries", [1.0]),
    ("poisson", [3.0]), ("poisson", [50.0]), ("poisson", [0.0]), ("poisson", [-1.0]),
    ("zipf", [2.0]), ("zipf", [1.2]), ("zipf", [1.0]),
    ("random", []),
    # rows and columns against each other
    ("normal", [[0.0, 10.0, 20.0], 1.0]), ("binomial", [[5, 50], [[0.5], [0.1]]]),
    ("uniform", [[0.0, 1.0], [1.0, 3.0, 5.0]]),
]


def outcome(call):
    try:
        got = call()
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        return [type(exc).__name__, str(exc)]
    return np.asarray(got).ravel().tolist()


def main():
    vectors = []
    for old in (False, True):
        for seed in (0, 42, 123456789012 if not old else 4294967295):
            def rng():
                return np.random.RandomState(seed) if old else np.random.default_rng(seed)

            for name, args in DRAWS:
                plain = not any(isinstance(a, list) for a in args)
                shape = [40] if plain else None
                g = rng()
                if plain:
                    out = outcome(lambda: getattr(g, name)(*args, size=40))
                else:
                    out = outcome(lambda: getattr(g, name)(*args))
                vectors.append([old, seed, name, args, shape, out])
            for low, high in [(0, 10), (-5, 6), (0, 2**32), (0, 2**32 - 1), (-2**40, 2**40),
                              (-2**63, 2**63), (0, 1), (3, 3), (0, 3 * 2**30), (0, 3 * 2**61)]:
                g = rng()
                f = g.randint if old else g.integers
                out = outcome(lambda: f(low, high, size=20, dtype=np.int64))
                vectors.append([old, seed, "integers", [str(low), str(high)], [20], out])
            for args in ([20, [0.2, 0.3, 0.5]], [1000, [0.1, 0.9]], [3, [0.8, 0.8, 0.1]]):
                g = rng()
                out = outcome(lambda: g.multinomial(*args, size=5))
                vectors.append([old, seed, "multinomial", args, [5], out])
            for args in ([[1.0, 2.0, 3.0]], [[0.01, 0.05]], [[0.5, 0.0]], [[-1.0, 1.0]]):
                g = rng()
                out = outcome(lambda: g.dirichlet(*args, size=5))
                vectors.append([old, seed, "dirichlet", args, [5], out])
            # one after the other: the bits left over from the last
            g = rng()
            out = []
            for _ in range(6):
                out += [float(g.normal()), float((g.randint if old else g.integers)(0, 100)),
                        float(g.uniform())]
            vectors.append([old, seed, "mixed", [], [], out])
    path = pathlib.Path(__file__).resolve().parent / "diff" / "numpy_random.json"
    body = {"doc": __doc__.split("\n")[0], "numpy": np.__version__}
    rows = ",\n".join("  " + json.dumps(v) for v in vectors)
    path.write_text(json.dumps(body, indent=1)[:-2] + ',\n "vectors": [\n' + rows + "\n ]\n}\n")
    print(f"wrote {path} ({len(vectors)} vectors)")


main()
